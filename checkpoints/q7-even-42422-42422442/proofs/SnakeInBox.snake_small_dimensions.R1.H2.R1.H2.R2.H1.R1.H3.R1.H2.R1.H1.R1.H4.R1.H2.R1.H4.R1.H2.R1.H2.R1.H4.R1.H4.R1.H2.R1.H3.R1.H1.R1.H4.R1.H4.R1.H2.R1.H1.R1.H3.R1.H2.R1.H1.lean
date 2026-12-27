import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s38563 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 11945869362) (lf 77978150488493595035746308)) (node (lf 11068532859376584917004) (lf 9371810767442782191646) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 12249124504285601153036) (lf 14966423564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13422895236) (lf 3506559) (lf 13422895236) (lf 13422895236)) (node (lf 134152365310100) (lf 1144026463994478632) (lf 134152365310100) (lf 134152365310100)) (node (lf 9003002018649834406036) (lf 14161412144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 130851816718356) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159251) (lf 1116992771199623222) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 8855301948771138011194) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 114359947821064) (lf 2056403) (lf 2056403)) (node (lf 1007675) (lf 8707610890496253411364) (lf 1007675) (lf 1007675))) (node (node (lf 352291) (lf 954875282128011340) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 8265069196502723313736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 738678309214519308) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 6789194546121779052586) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3539297) (lf 129754720993336) (lf 872488965)) (node (lf 16040419471) (lf 9371873817837565493278) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898083468) (lf 116009483894820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 747675607495917582) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 918841536971112478) (lf 13758472331) (lf 13758472331)) (node (lf 135802505339063) (lf 7379535399074901999670) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777863) (lf 1728572) (lf 1777863) (lf 1777863)) (node (lf 7852564565) (lf 93469226270762) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080595987) (lf 954865381221548067) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 8265069188806141919290) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 96768029491236) (lf 2089087) (lf 2089087))) (node (node (lf 15503515783) (lf 1080987063388209187) (lf 15503515783) (lf 15503515783)) (node (lf 5302181895) (lf 8265096220299510841420) (lf 5302181895) (lf 5302181895)) (node (lf 7449927719) (lf 8560027917512914272268) (lf 7449927719) (lf 7449927719)) (node (lf 3309875) (lf 114360618287146) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 1071986461069115452) (lf 11074183301)) (node (lf 4362477609) (lf 1008906378532012072) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 116009483075620) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 104463134605326) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1006739465) (lf 107214866432040) (lf 1006739465) (lf 1006739465)) (node (lf 8120705081) (lf 7527172402059630149686) (lf 8120705081) (lf 8120705081)) (node (lf 729173) (lf 15839518828) (lf 729173) (lf 729173)) (node (lf 16712130803) (lf 11946688562) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805747853) (lf 918841539252813888) (lf 10805747853) (lf 10805747853)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 828737102253850632) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260675) (lf 1044949473765949476) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999397) (lf 918821190502776862) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123534344) (lf 9150593983432754987092) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66527500509225) (lf 6789194529629104635916) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 801737494722134064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 133603213631667) (lf 954868679756480552) (lf 133603213631667) (lf 133603213631667)) (node (lf 942163) (lf 1044957720505810986) (lf 942163) (lf 942163)) (node (lf 1657386792662171752) (lf 765693304540315668) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5704425491) (lf 878304194132918326) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276715) (lf 9371873831031705026614) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 6493893499862860808200) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 1062957274937262148) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357582479) (lf 918844280247222307) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115624272032) (lf 8265096213702441074752) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990891) (lf 1044949471886901256) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 828753594928267302) (lf 3195157) (lf 3195157))) (node (node (lf 4093992997) (lf 7084387480700872769566) (lf 4093992997) (lf 4093992997)) (node (lf 5302231115) (lf 1062965519663857672) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621465800) (lf 882782497342455820) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375437) (lf 104465416306736) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 882806686598266936) (lf 1335429)) (node (lf 16040468651) (lf 8265042151815214858270) (lf 16040468651) (lf 16040468651)) (node (lf 130305886871693) (lf 1004396184921784334) (lf 130305886871693) (lf 130305886871693)) (node (lf 925805) (lf 936830095883141134) (lf 925805) (lf 925805))) (node (node (lf 2885804043) (lf 107212987236382) (lf 2885804043) (lf 2885804043)) (node (lf 31339772796967) (lf 1144027563506122792) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 116010825252920) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 828752502127525924) (lf 7852679219) (lf 7852679219))) (node (node (lf 819742003734659206) (lf 864793393975787578) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 7600959380553625829434) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 6125057697579801018376) (lf 2056347) (lf 2056347)) (node (lf 17114816699) (lf 765702100633337892) (lf 17114816699) (lf 17114816699))) (node (node (lf 1400995) (lf 1117004870861127756) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 87970325954572) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 8560081977201117233194) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3260771) (lf 1044939574134423612) (lf 2483134469)) (node (lf 855780697633505422) (lf 8855446048566051340318) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322920488879339946054) (lf 116010289201200) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438324303) (lf 8560054940210190172174) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080497675) (lf 954870333990141982) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 14161526846) (lf 2023635) (lf 2023635)) (node (lf 16712114405) (lf 1098971778305130538) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302683) (lf 1080966172666970147) (lf 1302683) (lf 1302683)) (node (lf 140200686117023) (lf 8265096210403906191418) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 765686707470549000) (lf 778319) (lf 778319)) (node (lf 14093884494345342271550) (lf 8707691955289546227748) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 8855446073854818779212) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 6272640659568023879692) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 11408998442) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3457393) (lf 16375513148) (lf 1105927)) (node (lf 16174817457) (lf 864793387331960872) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595529) (lf 1062972118612672548) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718443) (lf 1098992667818098702) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225005487863463944) (lf 112163272884264) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711622839) (lf 8855337975369133785142) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 6051162634893771505672) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 1062950677867495480) (lf 17114783987) (lf 17114783987))) (node (node (lf 87971266199692) (lf 927848738507571264) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738222010417) (lf 9371846814931498893376) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714698912) (lf 8707691939896383438856) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326211) (lf 127554355527716) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128457) (lf 1116979577059868702) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 9150666047623862812768) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 8707655913298387664908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 936849889374437424) (lf 3293509) (lf 3293509)))) (node (node (node (lf 73735) (lf 3375485) (lf 130857722298476) (lf 73735)) (node (lf 16443187379) (lf 1144019866924613672) (lf 16443187379) (lf 16443187379)) (node (lf 1990867) (lf 14161362986) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 8707655917696434176020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 900819985864613942) (lf 14295408787) (lf 14295408787)) (node (lf 138001260109995) (lf 9371900852629469298742) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 8559928836122088685576) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 1062977066146562152) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191075032088930599054) (lf 927851479636181059) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 9003056017858387312648) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 101166210285606) (lf 3408153) (lf 3408153))) (node (node (lf 7315365931) (lf 7822257243650597011486) (lf 7315365931) (lf 7315365931)) (node (lf 15772262603) (lf 122606285062156) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 1098955282677465100) (lf 7315742763) (lf 7315742763)) (node (lf 3490125) (lf 107763951239216) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 12348522552) (lf 1335431)) (node (lf 12819243151) (lf 7600977379558972555294) (lf 12819243151) (lf 12819243151)) (node (lf 130306155323533) (lf 1062965520066510862) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 87970460172302) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624254603) (lf 837759151492251678) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 1144030862041055272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679959) (lf 14966784056) (lf 679959) (lf 679959)) (node (lf 16846315699) (lf 1044925284241702948) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825377289) (lf 900822184887869498) (lf 3825377289) (lf 3825377289)) (node (lf 69823216705567) (lf 9150485882748046737466) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 738665109706276872) (lf 6510321741) (lf 6510321741)) (node (lf 8255348797) (lf 8707628904894762926116) (lf 8255348797) (lf 8255348797))) (node (node (lf 15369281669) (lf 1008919579315667022) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 9150593976835685220424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1062937482385784844) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 8707664936990316838954) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 114362363183164) (lf 4630814725)) (node (lf 1071961176328683662) (lf 9372026940224896368670) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644899552838074382) (lf 14966587452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 97866064740366) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 10671480971) (lf 10671480971)) (node (lf 1515577) (lf 7379562420672666271798) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 1827024) (lf 2023623) (lf 2023623)) (node (lf 2023543) (lf 96767761154096) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 1116999922454822970) (lf 10671579283) (lf 10671579283)) (node (lf 12819325087) (lf 8855446063959214129210) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 93467615510536) (lf 1827023) (lf 1827023)) (node (lf 1148555360443547838) (lf 114360215633956) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727649128487) (lf 1144046255204073507) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 9372062994310682837068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 6494019602851450667020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244351) (lf 1044949474168602666) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 1071971073677705284) (lf 4765048839)) (node (lf 11289920815357227327522) (lf 954865381221548072) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132506252353741) (lf 116009617293350) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911055) (lf 129751902421006) (lf 16040911055) (lf 16040911055))) (node (node (lf 149536802717704) (lf 131952334995496) (lf 149536802717704) (lf 149536802717704)) (node (lf 1531963) (lf 8265060179407863906358) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 7010393326728413020168) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 127554087092284) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 1008911880586788928) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441187619047669808) (lf 8855355995265201438784) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 1044909887320457224) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 8707628905994274553894) (lf 3547567) (lf 3547567))) (node (node (lf 10994736881380117200906) (lf 7379517371482252951582) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906121) (lf 1004392885984198664) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 97865930522636) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342663) (lf 855780690384879664) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598025) (lf 3473789) (lf 598025) (lf 598025)) (node (lf 12416491669) (lf 1008916274136809512) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 950367285326413872) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 114359141892116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 954870335600754742) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998013082) (lf 9150666024534118629430) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827037) (lf 81372987424776) (lf 1827037) (lf 1827037)) (node (lf 1121531563521802424) (lf 15839002732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8191210140077751713934) (lf 1008916274136809507) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9372026958916594040896) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 134149546344456) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 11140562982) (lf 3522841) (lf 3522841))) (node (node (lf 7315267621) (lf 9371783745845017919518) (lf 7315267621) (lf 7315267621)) (node (lf 8634004080183119200394) (lf 950356287794053132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 104463000387596) (lf 16846266603) (lf 16846266603)) (node (lf 3440975) (lf 8707908134668730171440) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 13960151096) (lf 1597579)) (node (lf 11476983951) (lf 9371864810638310735902) (lf 11476983951) (lf 11476983951)) (node (lf 8117504253868195217548) (lf 950356288330924052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218402152652) (lf 6272631653468280750094) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624500363) (lf 900806791724818462) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 1117024657037197352) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 974871) (lf 129756532932668) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 828753601639153702) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028832359645192) (lf 927843783054671907) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575611) (lf 8265060181606887161914) (lf 12953575611) (lf 12953575611)) (node (lf 761933) (lf 6272640657369000624136) (lf 761933) (lf 761933)) (node (lf 1711434936395595836) (lf 936845490522554404) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10847144904496058220550) (lf 1008922877850550356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670172895966150788) (lf 9372062992111659581512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 6789140486433576091660) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 8707691958588081111082) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3211631) (lf 134154378182716) (lf 13221568645)) (node (lf 7583703081) (lf 900819985864507432) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1004393987374891044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194347) (lf 1044913185855340558) (lf 16175194347) (lf 16175194347))) (node (node (lf 113810124955783) (lf 100066497314856) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279136297) (lf 8265006136212335362102) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 15571083368) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 1062946279820984368) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1144021520219095098) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 9372026955618059157562) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 8560081958509419560968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 1098968476816998436) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061861) (lf 819741997224230942) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 9150666037728258162766) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 936842190377009164) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440961) (lf 127554758180906) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 1062977069367787624) (lf 13355786375)) (node (lf 16308953267) (lf 1144016568389681192) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898670284) (lf 14966636582) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946281) (lf 1062937482922655764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 139646432772131) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 7822347328837284118582) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 720654014831771656) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 1044939577892864062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 1080969474624847936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691323553) (lf 8265069192104676802624) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925351) (lf 8707718961494147710984) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 8560081975002093977638) (lf 3457297) (lf 3457297))) (node (node (lf 3288686629) (lf 8264961087021922041886) (lf 3288686629) (lf 3288686629)) (node (lf 8560262138234951729288) (lf 74772361216008) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063176) (lf 8560117989505461846028) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457353) (lf 1062946276330930224) (lf 3457353) (lf 3457353)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 109960357789828) (lf 109960357789828)) (node (lf 101167016476820) (lf 954875276826345512) (lf 101167016476820) (lf 101167016476820)) (node (lf 134704738771141) (lf 1062965522348212272) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 107762072190996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 188423) (lf 1080963977066709046) (lf 188423) (lf 188423)) (node (lf 4362575931) (lf 7527136375461634375738) (lf 4362575931) (lf 4362575931)) (node (lf 1810587) (lf 828750301493657608) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 6789149506826970382372) (lf 2056315) (lf 2056315))) (node (node (lf 15101075617) (lf 1080973874818842696) (lf 15101075617) (lf 15101075617)) (node (lf 46734412161093) (lf 8855355999663247949896) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 936826797213990924) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 8707908129171172032550) (lf 3473695) (lf 3473695))) (node (node (lf 4093943821) (lf 7822284265248361283614) (lf 4093943821) (lf 4093943821)) (node (lf 59928551661581) (lf 122604942229516) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1044949472155336716) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 129754184122416) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 8707718984583891894322) (lf 1106053)) (node (lf 11879669927) (lf 7527172388865490616350) (lf 11879669927) (lf 11879669927)) (node (lf 12249124504285601103884) (lf 122606285078542) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 134152767963284) (lf 954876376337989672) (lf 134152767963284) (lf 134152767963284)) (node (lf 9002984002601856041108) (lf 14966718512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 747687708834709540) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546503) (lf 1116999922186387510) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244511) (lf 9150449853951027707962) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 1044923083607834632) (lf 1728667) (lf 1728667)) (node (lf 8523833403) (lf 91270471270436) (lf 8523833403) (lf 8523833403))) (node (node (lf 417827) (lf 954875284275494988) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 765699906978791436) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 792726996932493354) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 130854232637496) (lf 1409359877)) (node (lf 16040583335) (lf 8265096195010743402526) (lf 16040583335) (lf 16040583335)) (node (lf 1695823) (lf 122606553661476) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 8707610878401625505806) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758472325) (lf 927831144039825438) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669479) (lf 7527109351664846848054) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023641) (lf 778300) (lf 2023641) (lf 2023641)) (node (lf 13724918087124272316500) (lf 114360619106346) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080595979) (lf 954870335869190202) (lf 2080595979) (lf 2080595979)) (node (lf 140200686117047) (lf 8855364999165921312826) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810645) (lf 8707610875103090622472) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529118) (lf 828752495416639524) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035927981061849222) (lf 1080987066810892384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 8855392030659290234956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 8707601870102859120652) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 1044928579018129450) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 1099008059235991612) (lf 13221666949)) (node (lf 62126769446953) (lf 1080963973643681832) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573325) (lf 122606552842276) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114734831) (lf 936856484162600974) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288457229) (lf 105564055535656) (lf 3288457229) (lf 3288457229)) (node (lf 8120639529) (lf 7600959378354602573878) (lf 8120639529) (lf 8120639529)) (node (lf 6510288969) (lf 15973736558) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 101165807665208) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832378005) (lf 927847081589604387) (lf 14832378005) (lf 14832378005)) (node (lf 35738356260921) (lf 8265042170506912530496) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013431976714764496) (lf 7010591485112017682440) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3285391) (lf 1062963872275464228) (lf 3285391) (lf 3285391))) (node (node (lf 57727112224777) (lf 954849988058611742) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123517960) (lf 9371954912317672259668) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751488355205487820872) (lf 792710504258076684) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178821) (lf 8707664940288851722288) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 129757942218856) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 1008911876090232872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 679955) (lf 1062965521945559082) (lf 679955) (lf 679955)) (node (lf 1657386792662171696) (lf 936842190913880084) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5704425477) (lf 878307492667850806) (lf 5704425477) (lf 5704425477)) (node (lf 105015911211163) (lf 8265096208204882935862) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 639585917903945736) (lf 680011) (lf 680011)) (node (lf 13872496542763149099064) (lf 13154648132) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014166282391) (lf 918844288233209928) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115624206496) (lf 8855392024062220468288) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925315) (lf 1071971069651173384) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 936849888703348774) (lf 3277077) (lf 3277077))) (node (node (lf 2885984269) (lf 7379535385880762466334) (lf 2885984269) (lf 2885984269)) (node (lf 7181279307) (lf 9127485448) (lf 7181279307) (lf 7181279307)) (node (lf 1117024664621449416) (lf 114358605021196) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391821) (lf 936856486444302384) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 114361557811256) (lf 1597573)) (node (lf 12819243175) (lf 8855337962174994251806) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323589) (lf 1004403881503293454) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 738678309348737038) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 1008922871206674472) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 1062950674377629752) (lf 729111) (lf 729111)) (node (lf 111830139851395719213236274) (lf 90170691387428) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1543675913) (lf 878307492936286266) (lf 1543675913) (lf 1543675913)) (node (lf 69823350956063) (lf 7822320309438543102010) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 6272631650169745866760) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846315707) (lf 7010528450110397169700) (lf 16846315707) (lf 16846315707))) (node (node (lf 1466531) (lf 1144026466477916236) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 855771899526365196) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 8707655929791062081578) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 1062953972912341052) (lf 4630618117)) (node (lf 1071961176731369638) (lf 9150593953745941037086) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12322848423038629232654) (lf 122607358967856) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438291535) (lf 8707628892800135020558) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080497671) (lf 1008895937332641822) (lf 2080497671) (lf 2080497671)) (node (lf 9076626847213796245654) (lf 8855274924974350483510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 14966833214) (lf 1728663) (lf 1728663)) (node (lf 16712114389) (lf 11409817642) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269907) (lf 1080966176089964602) (lf 1269907) (lf 1269907)) (node (lf 12819325111) (lf 8855392020763685584954) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 936842190108573704) (lf 1040479) (lf 1040479)) (node (lf 115457101795695841518534718) (lf 101166076067876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 9371954907919625748556) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 6789149493632830849036) (lf 16040911015) (lf 16040911015)) (node (lf 3178809) (lf 8707718980185845383210) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 13960200254) (lf 1006706695)) (node (lf 16107700401) (lf 900822184887795752) (lf 16107700401) (lf 16107700401)) (node (lf 132506252353743) (lf 14161313828) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 13959806990) (lf 16040943823) (lf 16040943823))) (node (node (lf 149534520999944) (lf 113262784528424) (lf 149534520999944) (lf 149534520999944)) (node (lf 136902151184567) (lf 9150485880549023481910) (lf 136902151184567) (lf 136902151184567)) (node (lf 729161) (lf 6493884492663606050824) (lf 729161) (lf 729161)) (node (lf 16577880247) (lf 12349341752) (lf 16577880247) (lf 16577880247))) (node (node (lf 990879889287708812) (lf 954868685058244672) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11806208975238779568176) (lf 7600977398250670227520) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976446263456) (lf 101164197019656) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999369) (lf 1144001175226744862) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 9372026976508780085344) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 9002803818478277361676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 8560118009296671146032) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73733) (lf 3391869) (lf 134156257230956) (lf 73733)) (node (lf 12013838485) (lf 918844280247222312) (lf 12013838485) (lf 12013838485)) (node (lf 1728659) (lf 14966669354) (lf 1728659) (lf 1728659)) (node (lf 132507192107217) (lf 101165002326036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220741) (lf 900827140072210486) (lf 1220741) (lf 1220741)) (node (lf 855786745484361882) (lf 8855446061760190873654) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 614427) (lf 8707502788712033533960) (lf 614427) (lf 614427)) (node (lf 136904835801273) (lf 15570567272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104918) (lf 927851487487967304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 565315) (lf 9150593972437638709312) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 127552476479496) (lf 1597603) (lf 1597603)) (node (lf 3424537) (lf 855775192826740774) (lf 3424537) (lf 3424537))) (node (node (lf 7315218445) (lf 8264979101420431556638) (lf 7315218445) (lf 7315218445)) (node (lf 13758980235) (lf 950349690724188172) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 9395732492) (lf 7449960523) (lf 7449960523)) (node (lf 3539277) (lf 1044949474571255856) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 8707746009480191049784) (lf 1597575)) (node (lf 16040583345) (lf 7822338308443889827870) (lf 16040583345) (lf 16040583345)) (node (lf 130305886822541) (lf 1062972117136277518) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 855771899660582926) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 878304192522305566) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1080987063388209192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 116011630624828) (lf 778263) (lf 778263)) (node (lf 9224480056519836713138) (lf 1062939682751217700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261038683465875464) (lf 900827140340645946) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 69823216672799) (lf 9371846811632964010042) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 8560027915313891016712) (lf 794717) (lf 794717)) (node (lf 7852630077) (lf 93469494558756) (lf 7852630077) (lf 7852630077))) (node (node (lf 125355399856260) (lf 1080977173353726030) (lf 125355399856260) (lf 125355399856260)) (node (lf 7822338331541218279556) (lf 9371954905720602493000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 10738565132) (lf 15369543845) (lf 15369543845)) (node (lf 3195179) (lf 97867943788586) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 13153894460) (lf 9463472261)) (node (lf 1450033) (lf 9372062969021915398174) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 129756533358700) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538450182222) (lf 8707691943194918322190) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113810124955787) (lf 1116999920575774750) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543159) (lf 7527136373262611120182) (lf 4362543159) (lf 4362543159)) (node (lf 1630359) (lf 1062977069569114216) (lf 1630359) (lf 1630359)) (node (lf 8121147507) (lf 855780696961564720) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671579275) (lf 1144016568389681187) (lf 10671579275) (lf 10671579275)) (node (lf 17114325179) (lf 9150593969139103825978) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 6789194527430081380360) (lf 2089183) (lf 2089183)) (node (lf 1148555359906676926) (lf 1044925280483246116) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31338833174537) (lf 1144046255204073539) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 9371900865823608832078) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6789167508031340363788) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1062963872678117418) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3342709) (lf 13960249412) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 1008908577555300392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353737) (lf 122606687060006) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718415) (lf 130851414065166) (lf 17114718415) (lf 17114718415))) (node (node (lf 149536802701320) (lf 131954482479144) (lf 149536802701320) (lf 149536802701320)) (node (lf 34638710399027) (lf 8855355989767643299894) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885013) (lf 936825697433911304) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 129753110380604) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120957017686156) (lf 1008911876090257472) (lf 120957017686156) (lf 120957017686156)) (node (lf 1441187618913452080) (lf 9150503900445091135552) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 1062924286098374664) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 6789194543922755797030) (lf 3293455) (lf 3293455))) (node (node (lf 12550758539) (lf 7527091324072197799966) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1004393985495842824) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 828739301277106188) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375433) (lf 882802288551755824) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4899282953) (lf 3506557) (lf 4899282953) (lf 4899282953)) (node (lf 16443187365) (lf 1117002666804314152) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632900) (lf 1004410480854859824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 1062930883168141332) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 9372026953419035902006) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 738678308946083848) (lf 1810643) (lf 1810643)) (node (lf 9187586568371679461560) (lf 16375873652) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12953329823) (lf 1008916278633300040) (lf 12953329823) (lf 12953329823)) (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 720654015100207116) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 1044949473900167206) (lf 3359007) (lf 3359007))) (node (node (lf 4094042125) (lf 7379562407478526738462) (lf 4094042125) (lf 4094042125)) (node (lf 1679437) (lf 950357387305697292) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 936856484028383244) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 9003056039848619868208) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 8707908139066776682552) (lf 1335443)) (node (lf 16040419495) (lf 7822347315643144585246) (lf 16040419495) (lf 16040419495)) (node (lf 8707800064226900869260) (lf 1004399483859370004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957302051020) (lf 738668408241160206) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 7453250302387237781643) (lf 900809546275553310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 1144046255204073512) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 129757338239036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679253) (lf 1044926383753330726) (lf 7852679253) (lf 7852679253))) (node (node (lf 1261056277933637640) (lf 927843788759089210) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115691405471) (lf 8855355991966666555450) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (node (lf 1711434936395464764) (lf 8560081973902582349860) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 10847144912192639614982) (lf 1080980471888609364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 7822347340931912024140) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 738667308729532428) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 101166478721066) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3244399) (lf 1703996) (lf 10000375941)) (node (lf 532529) (lf 918834384642424872) (lf 532529) (lf 532529)) (node (lf 8781650092566125297806) (lf 950352990869733412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 1062927584633257998) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892706439) (lf 100060054863912) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 8855301946572114755638) (lf 8120639543) (lf 8120639543)) (node (lf 6510288981) (lf 1071986467847127148) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 1098975076840013872) (lf 8523800691) (lf 8523800691))) (node (node (lf 10805797013) (lf 900825483422728227) (lf 10805797013) (lf 10805797013)) (node (lf 140200551833759) (lf 9372062984415078187066) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 8707655911099364409352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 11006345252) (lf 3195139) (lf 3195139))) (node (node (lf 26940786647049) (lf 837756396002148382) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123534404) (lf 9372026966613175435342) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642313) (lf 8560054939110678544396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 9003074050948594499626) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 15570960488) (lf 10134610055)) (node (lf 12550824083) (lf 900825483422728232) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898670280) (lf 1004403883382341674) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 10738630676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 139651063988264) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 8265069186607118663734) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454554312) (lf 6051171642093026263048) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 13872496543863466164312) (lf 1062953976402378814) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288670369) (lf 8855365002464456196160) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990887) (lf 104462731952136) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8707655927592038826022) (lf 3490065) (lf 3490065))) (node (node (lf 4094042155) (lf 8855256897381701435422) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443769480) (lf 116007604027400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621465828) (lf 8707691942095406694412) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490121) (lf 1098975073886765104) (lf 3490121) (lf 3490121)))) (node (node (node (lf 109960357789828) (lf 3408255) (lf 109960357789828) (lf 109960357789828)) (node (lf 134152768077988) (lf 1008918473160097832) (lf 134152768077988) (lf 134152768077988)) (node (lf 134704470204565) (lf 1062972119417978928) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 13959856148) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 450583) (lf 1080963973643788342) (lf 450583) (lf 450583)) (node (lf 499771) (lf 7600923351756606799930) (lf 499771) (lf 499771)) (node (lf 2056415) (lf 87970057519112) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 747687702123823140) (lf 1040507) (lf 1040507))) (node (node (lf 123158188531870) (lf 1117002671837872200) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926090784102505085681668) (lf 9150503904843137646664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 9003074048749571244070) (lf 3490079) (lf 3490079))) (node (node (lf 7315365925) (lf 8265006123018195828766) (lf 7315365925) (lf 7315365925)) (node (lf 12249124504285601153092) (lf 1062965519932293132) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943787) (lf 1062963870664851468) (lf 16040943787) (lf 16040943787)) (node (lf 3424597) (lf 130853695766576) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1138821) (lf 3424599) (lf 104465550524466) (lf 1138821)) (node (lf 12819243179) (lf 7600959365160463040542) (lf 12819243179) (lf 12819243179)) (node (lf 114912724082829) (lf 1004392886386851854) (lf 114912724082829) (lf 114912724082829)) (node (lf 893035) (lf 129751768203276) (lf 893035) (lf 893035))) (node (node (lf 1006739467) (lf 107215269134371) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 1080977167783411752) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 116010422599730) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 765702107344224292) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282224791) (lf 1144014371850010678) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956091) (lf 9371810782835944980538) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 1062937482117349384) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 6494019616045590200356) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351843) (lf 1008918479804039244) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 9150512912042392404040) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 792721504743063564) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7010555475006696325162) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 134152767569976) (lf 2483101701)) (node (lf 16040386703) (lf 8855392005370522796062) (lf 16040386703) (lf 16040386703)) (node (lf 61028197556295) (lf 122606687879206) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856897103) (lf 765690006005432334) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112159649513604) (lf 927848736225869854) (lf 112159649513604) (lf 112159649513604)) (node (lf 7010591510958326464662) (lf 7600896327959819272246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 1826876) (lf 1777815) (lf 1777815)) (node (lf 16712114419) (lf 1044928582776586282) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959676955) (lf 1008908582051905594) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 9150512904345811009594) (lf 12953575583) (lf 12953575583)) (node (lf 1810637) (lf 91268592222216) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902398014) (lf 936849888569131044) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26940786663461) (lf 1080987068958376032) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 9150539935839179931724) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 9002749775282748817420) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 1062942977796046890) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3408241) (lf 15838576700) (lf 13221798021)) (node (lf 7583703081) (lf 1116992771199516712) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595533) (lf 1044957720103157796) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 107761669537806) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288457225) (lf 107215269134376) (lf 3288457225) (lf 3288457225)) (node (lf 11511308769138242404392) (lf 7822320307239519846454) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120967257) (lf 16376291444) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 855785095008075832) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832377997) (lf 927847087293972544) (lf 14832377997) (lf 14832377997)) (node (lf 35738356260913) (lf 8855337980866691924032) (lf 35738356260913) (lf 35738356260913)) (node (lf 8302034753247350751392) (lf 7231952413996934955016) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293443) (lf 13959987236) (lf 3293443) (lf 3293443))) (node (node (lf 31339370061833) (lf 1008893184392364062) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035271) (lf 9150666041026793046100) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 936845488911941644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195205) (lf 97868346441776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 130857453863016) (lf 7305658333200028598407)) (node (lf 12416606373) (lf 1080969471201902632) (lf 12416606373) (lf 12416606373)) (node (lf 1745107) (lf 1062972119015325738) (lf 1745107) (lf 1745107)) (node (lf 1657386792662138928) (lf 792714902304587796) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1243039678052057092) (lf 900819985864507427) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001528610987) (lf 8855392018564662329398) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 7010402333927667777544) (lf 1007699) (lf 1007699)) (node (lf 136905775456441) (lf 129756332032108) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014166282383) (lf 927851479636181027) (lf 105014166282383) (lf 105014166282383)) (node (lf 869299194036617376) (lf 9150539929242110165056) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 13959757832) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 8560118003799113007142) (lf 3293461) (lf 3293461))) (node (node (lf 7315218469) (lf 7527109338470707314718) (lf 7315218469) (lf 7315218469)) (node (lf 99740291179273090748661770) (lf 14966390792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 1044912086343712780) (lf 7449976939) (lf 7449976939)) (node (lf 3440973) (lf 8560172052492199690288) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1044936275599523896) (lf 1138823)) (node (lf 11879637135) (lf 9150485867354883948574) (lf 11879637135) (lf 11879637135)) (node (lf 114912724033677) (lf 116008006680590) (lf 114912724033677) (lf 114912724033677)) (node (lf 893029) (lf 792721504877281294) (lf 893029) (lf 893029))) (node (node (lf 10403029131) (lf 878301993499017246) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 1080980466318344232) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 1062965522885083192) (lf 680007) (lf 680007)) (node (lf 16846332147) (lf 855774099891798052) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825393685) (lf 900822184887795747) (lf 3825393685) (lf 3825393685)) (node (lf 34638576148511) (lf 8265042167208377647162) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 6493992579054663139336) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 936842191987621924) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 9371900862525073948744) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 114359947853836) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 9002803834970951778346) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 1098982770468175932) (lf 2483200005)) (node (lf 1071953479747289230) (lf 9371954882630858309662) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920488879339945998) (lf 122607895838776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110621361578709332567834702) (lf 936845489046159374) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5301854223) (lf 1008913529518686238) (lf 5301854223) (lf 5301854223)) (node (lf 9076653869361651826838) (lf 9150422830154240180278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 1062965523690389572) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 801737501433020464) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 1080971125435793466) (lf 1269899) (lf 1269899)) (node (lf 105015911309471) (lf 9150539925943575281722) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 8560054936911655288840) (lf 778271) (lf 778271)) (node (lf 140204578824383) (lf 855774093315112996) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 31339370061863) (lf 1117024659922944112) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 9150666036628746534988) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 8707610877302113878028) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 104465013653546) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 129755123646526) (lf 2617319431)) (node (lf 1466419) (lf 918836583665713192) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 14966620196) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452495) (lf 8707908115977032499214) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225005487863463944) (lf 116561319460904) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16711688377) (lf 9371846809433940754486) (lf 16711688377) (lf 16711688377)) (node (lf 991321) (lf 6789032397843495747592) (lf 991321) (lf 991321)) (node (lf 17114783975) (lf 104464342564924) (lf 17114783975) (lf 17114783975))) (node (node (lf 120957017735316) (lf 954870336271843392) (lf 120957017735316) (lf 120957017735316)) (node (lf 1441187619047702584) (lf 7822338327135587500096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 855758700152324104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 6863008537417445982238) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 9372063005305799114848) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 96766418878476) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211591) (lf 8707691961886615994416) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 3416479) (lf 134156391448686) (lf 4899020805)) (node (lf 16443138213) (lf 927851479636181032) (lf 16443138213) (lf 16443138213)) (node (lf 1744981) (lf 116010288382000) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 855765297222090772) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295408773) (lf 918841538581725238) (lf 14295408773) (lf 14295408773)) (node (lf 1126004372998078634) (lf 9150593966940080570422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007643) (lf 9002650693891923230728) (lf 1007643) (lf 1007643)) (node (lf 1121531563521933528) (lf 1071986464424575084) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843104910) (lf 954873083104755784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 129751499767816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473689) (lf 1044926379994873894) (lf 3473689) (lf 3473689))) (node (node (lf 4094042149) (lf 8855274911780210950174) (lf 4094042149) (lf 4094042149)) (node (lf 15772278987) (lf 1004392886252634124) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 936853185493450764) (lf 7449960491) (lf 7449960491)) (node (lf 3359055) (lf 1062963873080770608) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 107764488110136) (lf 1204363)) (node (lf 16040468623) (lf 8855355976573503766558) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629901) (lf 1071979316391034894) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 1062937482520002574) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624270987) (lf 864780749256523806) (lf 13624270987) (lf 13624270987)) (node (lf 93696104703966975552176150) (lf 1117015860944044072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 127557509644348) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 11007164452) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275651919880) (lf 918836589504331834) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 11732696719620923932726) (lf 7600977394952135344186) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6241820749) (lf 8707601867903835865096) (lf 6241820749) (lf 6241820749)) (node (lf 7852499005) (lf 792723698397610020) (lf 7852499005) (lf 7852499005))) (node (node (lf 1368103) (lf 1117005970372755534) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9150666034429723279432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 6272631652368769122316) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244331) (lf 828755793951522858) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 127557308317756) (lf 10000343173)) (node (lf 4362477609) (lf 837769590141796392) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 129757338665068) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 882783596854083598) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892706443) (lf 1144021518340046878) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 7600923349557583544374) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 1062977070374420584) (lf 2023575) (lf 2023575)) (node (lf 8523817079) (lf 882802294725836848) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660251) (lf 1144016570873266234) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 9371954898024021098554) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 792708305234821128) (lf 1826975) (lf 1826975)) (node (lf 1148553160883421374) (lf 1062939679261163556) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 57728185999399) (lf 1144046259834699888) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 8855446074954330406990) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 765688906493804556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 13960036394) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 8781713136357328388164) (lf 10134560903)) (node (lf 12550856883) (lf 1080966172666970152) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 1044957720237375526) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9372026984762366017742) (lf 134149948997646) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422724115) (lf 136347495235619) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 9150503894947532996662) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272265) (lf 9002641686692668473352) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 134151156957244) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 9371864829330008408128) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876163) (lf 9127297032) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 792724797909237798) (lf 3375377) (lf 3375377))) (node (node (lf 15772115115) (lf 7600878300367170224158) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 1004396184519131144) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 7231952416195958210572) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408201) (lf 114361020940336) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899282953) (lf 3539325) (lf 4899282953) (lf 4899282953)) (node (lf 16443187349) (lf 1144024264971190312) (lf 16443187349) (lf 16443187349)) (node (lf 102762089264516544363790356) (lf 116012436815920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 9932603412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 188435) (lf 1008913531129298998) (lf 188435) (lf 188435)) (node (lf 9224227823600260169882) (lf 9372062982216054931510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 765699906710355976) (lf 1810635) (lf 1810635)) (node (lf 1121531562716496056) (lf 6272640672762163413028) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813471) (lf 1008916274136809539) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 7822338331533634011208) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 6051171644292049518604) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 1062963872409681958) (lf 3408159) (lf 3408159))) (node (node (lf 7315365937) (lf 7527136360068471586846) (lf 7315365937) (lf 7315365937)) (node (lf 59928551710789) (lf 950360685840629772) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 8707745985290935238668) (lf 15906726059) (lf 15906726059)) (node (lf 3539279) (lf 127555160834096) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 127555697705016) (lf 1597587)) (node (lf 12819193999) (lf 8265069173412979130398) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132620) (lf 116008409333780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307833233612) (lf 8707601871202370748430) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155085) (lf 900827138461597726) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 1144050653250650152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 134154579509308) (lf 1777875) (lf 1777875)) (node (lf 8121131109) (lf 11141382182) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261056277933621256) (lf 927843783054745658) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140200686117051) (lf 9371864826031473524794) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 6789149491433807593480) (lf 15101305037) (lf 15101305037)) (node (lf 1711434935858593852) (lf 8707655926492527198244) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 12282290311) (lf 1117009268907638868) (lf 12282290311) (lf 12282290311)) (node (lf 5302198343) (lf 8855365009061525962828) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 7010501415318493364236) (lf 7047274535) (lf 7047274535)) (node (lf 3227955) (lf 855777391849996330) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 1062977062656868412) (lf 11074117765)) (node (lf 7583834161) (lf 927841584031383592) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 950356289404665892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 9529950222) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13892837519) (lf 107214597963816) (lf 13892837519) (lf 13892837519)) (node (lf 4362543145) (lf 9150449851752004452406) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 1099008065611399276) (lf 5973385289) (lf 5973385289)) (node (lf 8523800679) (lf 11812470832) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797005) (lf 900825489529700416) (lf 10805797005) (lf 10805797005)) (node (lf 17114325151) (lf 7527172407557188288576) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 96766150443016) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227907) (lf 8707718976887310499876) (lf 3227907) (lf 3227907))) (node (node (lf 57727649128485) (lf 864777994169024542) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101460469257547055112) (lf 9372062995410194464846) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642281) (lf 8707628891700623392780) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 129753781469226) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 15839395948) (lf 11208351879)) (node (lf 16308986035) (lf 918839882200645672) (lf 16308986035) (lf 16308986035)) (node (lf 1080987069898653896) (lf 122606955495466) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 738671706776043540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 837769590141796387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 8855364996966898057270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 6124958618387998687240) (lf 761931) (lf 761931)) (node (lf 13872496543863466164280) (lf 12751994942) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 1116999922857476160) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 869299194036617376) (lf 9150512907644345892928) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 9002803832771928522790) (lf 3522833) (lf 3522833))) (node (node (lf 3288686605) (lf 9150404802561591132190) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443753096) (lf 122604673794056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461640) (lf 101164465455116) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244363) (lf 11811651632) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 134152768077972) (lf 1080976068271767592) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406084) (lf 1098994319367241776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 127553281785876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 1080971125167358006) (lf 3691241495) (lf 3691241495)) (node (lf 532541) (lf 7822284280641524072506) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 855771899257929736) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 936839992964333604) (lf 1007731) (lf 1007731))) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9371864833728054919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 129753513033766) (lf 3522847) (lf 3522847))) (node (node (lf 7315169293) (lf 8855301933377975222302) (lf 7315169293) (lf 7315169293)) (node (lf 12249052438445024641036) (lf 1098994316951322636) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846250155) (lf 13959790604) (lf 16846250155) (lf 16846250155)) (node (lf 3473749) (lf 134152230699056) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 129754318340146) (lf 1204357)) (node (lf 11879669903) (lf 7822320294045380313118) (lf 11879669903) (lf 11879669903)) (node (lf 112713566560397) (lf 1004393985898496014) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 134149814779916) (lf 7584194637) (lf 7584194637))) (node (node (lf 2885787659) (lf 113262784528419) (lf 2885787659) (lf 2885787659)) (node (lf 34638441930803) (lf 1117005965339246632) (lf 34638441930803) (lf 34638441930803)) (node (lf 729159) (lf 1062965522482430002) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 792723705108496420) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282159239) (lf 1144021519950659638) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 7527172404258653405242) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 10738532360) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 6789167521225479897124) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368227) (lf 1080976073842098252) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 9371873840927309676616) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 828750301762093068) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 936845490925207594) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 882809985133166652) (lf 4630585349)) (node (lf 16040583311) (lf 9371900839435329765406) (lf 16040583311) (lf 16040583311)) (node (lf 61028197556239) (lf 122606956314666) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 936842190511226894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171471) (lf 954852741804097566) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 7822257256844736544822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 1062965523287736382) (lf 1728711) (lf 1728711)) (node (lf 16443662549) (lf 1062942981286101034) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959644171) (lf 1008913531397734458) (lf 3959644171) (lf 3959644171)) (node (lf 17114341567) (lf 9371873833230728282170) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 6789167505832317108232) (lf 794719) (lf 794719)) (node (lf 14093884496544365527102) (lf 8560118002699601379364) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31338833174565) (lf 1117015865977405536) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 9371900864724097204300) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 90169349013516) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1098971775351881770) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 15972810812) (lf 7231862348606289805445)) (node (lf 7583834161) (lf 1144014369366392872) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573321) (lf 1062965521542905892) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 1062963870799069198) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288440841) (lf 109964249595944) (lf 3288440841) (lf 3288440841)) (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 794713) (lf 720652915320127496) (lf 794713) (lf 794713)) (node (lf 16712130743) (lf 1044936279357980728) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832279693) (lf 927847081589628992) (lf 14832279693) (lf 14832279693)) (node (lf 35738356228145) (lf 9150485886046581620800) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976714764448) (lf 8560117987306438590472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3318163) (lf 8707908128071660404772) (lf 3318163) (lf 3318163))) (node (node (lf 57728186064937) (lf 1080950779504033822) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455614601) (lf 9372026969911710318676) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 8560081960708442816524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260741) (lf 828759092486406192) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3219847) (lf 134155988795496) (lf 1122313)) (node (lf 12416606357) (lf 1116998268757737512) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 1071979318270083114) (lf 1728707) (lf 1728707)) (node (lf 1657386792527921200) (lf 8560081965106489327636) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1220755) (lf 900819991971561526) (lf 1220755) (lf 1220755)) (node (lf 102816351084699) (lf 9150539923744552026166) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 936826796945555464) (lf 679963) (lf 679963)) (node (lf 136905641238745) (lf 1704096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014031999119) (lf 927851485340483656) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115221553312) (lf 9371900858127027437632) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 8707691956389057855526) (lf 3375385) (lf 3375385))) (node (node (lf 4093992973) (lf 7600896314765679738910) (lf 4093992973) (lf 4093992973)) (node (lf 13893214411) (lf 1004380791624548364) (lf 13893214411) (lf 13893214411)) (node (lf 7315742795) (lf 1062926485121630220) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 8707746005082144538672) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1062950674377441336) (lf 1204359)) (node (lf 16040468647) (lf 9371846796239801221150) (lf 16040468647) (lf 16040468647)) (node (lf 121510062301325) (lf 122605076447246) (lf 121510062301325) (lf 121510062301325)) (node (lf 893005) (lf 828750301896310798) (lf 893005) (lf 893005))) (node (node (lf 11476770955) (lf 837756396002107422) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 1117009263874179112) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 974931) (lf 14161477688) (lf 974931) (lf 974931)) (node (lf 16443662515) (lf 114360216453156) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 900822190994817082) (lf 3825393673) (lf 3825393673)) (node (lf 69823216705591) (lf 8855337977568157040698) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 6789140484234552836104) (lf 6510321749) (lf 6510321749)) (node (lf 1144052310303654074) (lf 8560054952304818077732) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10773348921001831055364) (lf 954876383787122766) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 8855446071655795523656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1044923083876270092) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 96768432144426) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 12751192124) (lf 4630683653)) (node (lf 1071961176731336846) (lf 9150666011339979096094) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12322920488879339913230) (lf 14161281084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13503584177088541573222) (lf 96766553096206) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9961593097067773902854) (lf 1080953531370700830) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 14161576004) (lf 1826967) (lf 1826967)) (node (lf 1117027414004498644) (lf 828759099197292592) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1532059) (lf 1116994973108994106) (lf 1532059) (lf 1532059)) (node (lf 140200551866551) (lf 9371900854828492554298) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 8707628889501600137224) (lf 1843423) (lf 1843423)) (node (lf 1148555360443678942) (lf 882795691481989156) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 26940786663433) (lf 1117024662070427760) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 9372026965513663807564) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 91268860657676) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 936856486041649194) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3359091) (lf 134153170223166) (lf 2617368583)) (node (lf 11289668611578869858322) (lf 927843783054671912) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178579145) (lf 1004396186532397094) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 9003056021156922195982) (lf 17114718439) (lf 17114718439))) (node (node (lf 149536802717708) (lf 123158389325864) (lf 149536802717708) (lf 149536802717708)) (node (lf 136352328261814) (lf 7822338321638029361206) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272277) (lf 630578718649188360) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 13959954492) (lf 17114783927) (lf 17114783927))) (node (node (lf 120957017735308) (lf 1008911876090232867) (lf 120957017735308) (lf 120957017735308)) (node (lf 1441187619047702576) (lf 8265060184905422045248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 114358336585736) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 8560054953404329705510) (lf 3514795) (lf 3514795))) (node (node (lf 7181131819) (lf 7084369466302363254814) (lf 7181131819) (lf 7181131819)) (node (lf 128107132035209) (lf 9372063014101892137072) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 801717703512834060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293511) (lf 9002839867066505691184) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335881) (lf 3441021) (lf 335881) (lf 335881)) (node (lf 16443138197) (lf 954873077803057192) (lf 16443138197) (lf 16443138197)) (node (lf 64327403610181) (lf 122607358148656) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 882786895388966932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1745045) (lf 927848737836482614) (lf 1745045) (lf 1745045)) (node (lf 1126004372998078618) (lf 9371954895824997842998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608356753915930) (lf 78074452492296) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933496) (lf 1099008062188847212) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843072142) (lf 954873085252239432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 614467) (lf 9150666030031676768320) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 1098969576328626214) (lf 3490073) (lf 3490073))) (node (node (lf 3288637453) (lf 9150422816960100646942) (lf 3288637453) (lf 3288637453)) (node (lf 13893197963) (lf 950350790235832332) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 8707718963693170966540) (lf 16040960235) (lf 16040960235)) (node (lf 3408207) (lf 13960085552) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1062963873617641528) (lf 1335435)) (node (lf 12819194023) (lf 9150503881753393463326) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132676) (lf 14966439950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957302051044) (lf 10738581518) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476885643) (lf 878307491057238046) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 1144037459110920232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 127558314950716) (lf 581655) (lf 581655)) (node (lf 8121131123) (lf 792724804620124198) (lf 8121131123) (lf 8121131123))) (node (node (lf 1261056277933637652) (lf 918841538850160698) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691405495) (lf 7822338323837052616762) (lf 106115691405495) (lf 106115691405495)) (node (lf 761941) (lf 90169080578056) (lf 761941) (lf 761941)) (node (lf 1711434936395595868) (lf 7010555471708161441828) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10846928731713944436742) (lf 1144027568137027662) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8412670170696942895236) (lf 9372026963314640552008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 936849888971784234) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3162479) (lf 129756331606076) (lf 11074084997)) (node (lf 401449) (lf 864791188308672552) (lf 401449) (lf 401449)) (node (lf 8781650092566125297862) (lf 1826976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 114358739238926) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671480967) (lf 100059182333987) (lf 10671480967) (lf 10671480967)) (node (lf 3825655849) (lf 7822284278442500816950) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002143725928598) (lf 1099005866588143720) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147495) (lf 1044931881311469616) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1144016568389754938) (lf 12550627475) (lf 12550627475)) (node (lf 12819292319) (lf 9150666026733141884986) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 936845488643506184) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1071946878650122276) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727112241161) (lf 1144050657881211000) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 9371954909019137376334) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 7010528436916257636364) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408193) (lf 8707908131370195288106) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 129755526299716) (lf 11208302727)) (node (lf 12282388627) (lf 1116994970222805032) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118984) (lf 1062965521677123622) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974385) (lf 792721505279934484) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 136352529055784) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399003) (lf 9371864823832450269238) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711950553) (lf 76974940848136) (lf 16711950553) (lf 16711950553)) (node (lf 66528440295481) (lf 1310780) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960965571011592206) (lf 1080969471201902627) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691389089) (lf 7822347334334842257472) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876131) (lf 936853185225015304) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 936845490656772134) (lf 3408145) (lf 3408145))) (node (node (lf 1053944578863022218) (lf 7822239229252087496734) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560226109437932765320) (lf 950356287525617672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803273) (lf 936849886958518284) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424585) (lf 1044931877553012784) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9195012228) (lf 3359103) (lf 9195012228) (lf 9195012228)) (node (lf 16443023509) (lf 927853678659469352) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 122609506582576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856689) (lf 8707745989688981749780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 253975) (lf 1080963973643681827) (lf 253975) (lf 253975)) (node (lf 4362575931) (lf 7379562422871689527354) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 792721504474628104) (lf 2056413) (lf 2056413)) (node (lf 1121530463204868280) (lf 6494001601647080685604) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 123708011454623) (lf 1008916280780783688) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8265060189303468556360) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 639588116927201292) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 13960003622) (lf 3440927) (lf 3440927))) (node (node (lf 7315267597) (lf 7600923336363444011038) (lf 7315267597) (lf 7315267597)) (node (lf 42336231399437) (lf 116007872462860) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846282987) (lf 107761535320076) (lf 16846282987) (lf 16846282987)) (node (lf 3375445) (lf 9003074054247129382960) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 9003074058645175894072) (lf 7158066364012550996100)) (node (lf 16040583339) (lf 8855364983772758523934) (lf 16040583339) (lf 16040583339)) (node (lf 8707854107422429315212) (lf 1062965520469164052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957302001868) (lf 90169483231246) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 630797) (lf 918823944785068062) (lf 630797) (lf 630797)) (node (lf 105015777091735) (lf 7084387493895012302902) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827033) (lf 679996) (lf 1827033) (lf 1827033)) (node (lf 8121131093) (lf 792727003643379754) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 7822347331036307374138) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 747672308961034248) (lf 1843421) (lf 1843421)) (node (lf 1711431637323710524) (lf 9002803831672416895012) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15503646887) (lf 1144030866671910996) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 9371873843126332932172) (lf 6912860231) (lf 6912860231)) (node (lf 7449927751) (lf 936838891842076684) (lf 7449927751) (lf 7449927751)) (node (lf 3277107) (lf 882798990016872490) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3309935) (lf 15570108476) (lf 13221601413)) (node (lf 925745) (lf 954863182198259752) (lf 925745) (lf 925745)) (node (lf 8781650092016033906830) (lf 1004399484933111844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 936853185627668494) (lf 16175194343) (lf 16175194343))) (node (node (lf 927828394254614662) (lf 102265520603176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023593) (lf 9371810780636921724982) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 15839420524) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 1062947379332612146) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 900827140743299136) (lf 10403094669) (lf 10403094669)) (node (lf 9371810785588751548574) (lf 7600959383852160712768) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 193520556818520) (lf 97865662087176) (lf 193520556818520) (lf 193520556818520)) (node (lf 3252619) (lf 107763145932836) (lf 3252619) (lf 3252619))) (node (node (lf 31338833158153) (lf 900806791724859422) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527523827993837576) (lf 8855446078252865290324) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129453998121) (lf 93467883945996) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 134151828045866) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 15973613678) (lf 13355835527)) (node (lf 102816619585683) (lf 927847081589604392) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 122609506533418) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 936839991890591764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 837769597188259894) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9150512902146787754038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 6272532570977943535624) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 114362363936836) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624272048) (lf 9371873836529263165504) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 107761266884616) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 96768163708966) (lf 3178773) (lf 3178773))) (node (node (lf 7315267627) (lf 9371765731446508404766) (lf 7315267627) (lf 7315267627)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 855760899175579660) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342667) (lf 8707718983484380266544) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13422895238) (lf 3473791) (lf 13422895238) (lf 13422895238)) (node (lf 1098979476094877844) (lf 1117004865827602472) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8117540287063797563540) (lf 1099000916437008432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587504) (lf 129752305074196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671546515) (lf 1116992771199516707) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 882793497022201864) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 8560036937906308562980) (lf 1007723) (lf 1007723))) (node (node (lf 319523) (lf 927853686511222860) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7822347338732888768584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 666609714691473420) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 134151559610406) (lf 3178789) (lf 3178789))) (node (node (lf 7315365901) (lf 9150449838557864919070) (lf 7315365901) (lf 7315365901)) (node (lf 12249124496039062568972) (lf 14161117196) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15772246187) (lf 8707908114877520871436) (lf 15772246187) (lf 15772246187)) (node (lf 3490133) (lf 1062947375842558002) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p38563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b28a1c3072286460286bc46521ad4766276914ea3af1a5436f51d58a5e114c26a8542a2871dcc17c9142a3571bec8d591d48f7f1f043df51d58ece454408b51d390fe1fce42587f2a3a301c408d519b8a5a0c4c8cd51cf8a4e1ae4381830f239b1c948ac853ca0ff14d419a907ea39713242dd86e0a37f14bc0ba91be84c342c413051c984aa09f28e3c31706b947160949160a29b11a4285426186560bbc17882612299470e2d485dca38301c46b251bf820a0cdc83b51bd88e204528ddc495078146e636386f0a36f1bec8a751b58a3a11442a151b3892e04528d8c071022946b629a91aca3371bec8cd90748a77130c29d51af895a12d48d6c31b20fd46ae43c887722a546a604880f7104205643bec7c10ef91e9e42e87a6a34f045c8d2c819234721743b551a18c0e41aa8cfc6c50d8215b28cec51f2309466e841914e81d303a400f5115a22a05628ccc86d10d61c728cbc7b50f7a21e440f8773103a0564270853ca28b0c248a29152a223444443b51958a6a0cc483f51938c8210da8c8c533065205ac2848730a31f14cc1949076a2c7458c3b9518d8e0e1c142b6518b88d21c14349515d8b0217723bdc77b22ba0d3a8c4c5330e120cd439b518788ca1484240518588ca12028c1c38308f9460607e913c9d8b160430b43499d8a0d24759517f88ca11f28bec81f103945ee8438116a2f303dc89e40818a660cf4321873480ff01fc0018080a23f174488f48538b4a160442951778b6645d615886f4a2e71924327856ca2e301c41de516f8d4a1aa42b6516d8c861cba8b5c25505d545a638082f90e35459e12a82eea2cb18d431d856ca25714ac895516390f220528b0c535064204140b5512b8a7a205443c877310ee44aa897c4c108be44ba8afd079069a20748aec81f0f7944c626c85d70de91fe689887f8a27714bc26b913aa2b71bec83c914f22b320548abc87910ed4556363810504aa0b2415451538a561afc1848724a2a3037c0a6514f8a561afc1898724a29b07542b6514b865a041483f5149833e0aba89dc1792275451e392914590ee450e43c87b5069945061d283daa27f21b4435513d8a5a0c0c0928158a277147c2a351398ff21f5643687d48ff721743fd513788be12ec23b90ab20f144d629586fb221e1c94899c86b226321b443d512f88ee045c896c7f910da1da2895c15909321c92894c3330e61449e38486c3224b14cc18e8730a247169439751218e3614f4852d0a510d5447e36185330b9615b438386350e5d447612a82a8a23702b40685119903e1dea88bc81d103e218288ac34d22271dcc888c8790f69443e37d871a8c3f14bc30f510d89a2148c23f510b8a420e0c23f45af8582133408d45ad8b5e16b425b51098e12441e367873080c7061c2d78062a20b2184881c81f0edd44062c085daa1ff062487f418f82fa063a87fc08f03ad43f604b850aa1f717c487c45418942128c2a047c990261f223bfc7870efd43e620484150a1543de203850a8ecb023c3b250f586d611c41bf50af89a212da429c6690bb9018e03181a28e97010c85746f78e96214a377c6ef09461bda09cc5ef0c2d04de09c8137003d1ce639c8000a1e704dc177425182fe0a24128473b8e760002878c58d0c2d43be2fe850aa1db1e7c30e439986e2104c1cc438186d615f423883808ee3046c3a8c7510ee1017e02f84b690a30dc41cc47c780c612da3c5c7c7107a21423c3c8650f0d1cfe39f878a905b15343a5882c8f3f17c42f9850a8f27219c3c9424f81aa093a3a1c7430f3d43ae09782eea1d31644873c185007a064a872c371008a164c1ca50e38ac2185a870c371008a164c1cb47658bea075a3a3c7470ec9437e2fa8616a1bb1e243cdc8670f35108625282ac8837108427a841aa1b742b40a850d989a2435e2918480a1ab061402285930325434e2ff809903ad209e39f88270a99187e28d84cf0a89186e30d85510c3d43460c0804f0331433e3aa90cd90f21dca865ca2f015a2ee2825d03b0686412a836d06d20cd408e83286d920454326026859d0331431e54c869f151941b6835865920d9431609690c38132142a860c68f0b061aba04ac0950a151d3e42d885d0f71150629785410e5e141421b45e38bc626fc50685bd14151d3642f88610e9a1d3c3ec876f0782125c08c50bf90961f6285ec26702a5178e2f189c90b76271a2f1c5bf0b8228ba2f0c5e30a9e178285dc1b1034a344a85cc52f09ae151a85bc52f08860f9c21c50b5825205a2859c531213142c6386870b0ad90f768408171026704cc00f43d787ba12841eb50af86e211ec2c783988bf30dc4206859301de0e622fbc5f90bee142a856c12b025a007a855c817215321b43fc50a78266026a852c86d102d428e1f083fca1430fbc21f509f86622c32249c49909261c9284ec531074a0f9c2208438a13714bc2239099874a10f284bc3a50a5e111c21c50958e121cca849c52f089a14742a1509187ce105a847c5330d9e1c2439b908d84420bc2845cd1b1a6606d469c50898236421e3b988790ecd421639290838ef6207c44042ed8bfe142a175c2ed0a120baa840c0ff026205c283fc13502d541f626682bb0dbd41ee1839074a0f3149c25d850f0a7941de094816aa0eb03f40ac50738a220ff2838c527098e14fa837c5110a73149c048c4c70a71023604680910a15) (ReplayFast.packedGroup 6 0xdf61b5837c86ff0dac1bf437b86d60dea215c529085511de22f847688e7117c23947258a561c920afc52d02bd055e296815682bb14b40ae47278a561c9a391c52b0e451cae295872a886314a4218442f8a5210ba214c529085110b6294842c900f207c40347d1903e1f423adc81f0eb51f6e40f87da8e7b215439e480990ce202239dc8670e751f1643387c48ec3219c3b0478190ce1e023f3c84b0fcd1d6642587588fbb21743ee480590ba216a3efc86d0fbd1f8e43687e28f3321b43cc468b90f21a2a3e7c87910091ebe43c87ae8f671ecc3e747498f661d22409c7b3108120463d988348f971ecc3e543a390260e8a3a9c8130ea51eb641e87ac8ec720f43b1480d90ca203239cc8650e71203e43288368d17213c345454d90521532406c8230a99202e415854c901320942a644ef902213ba403c80f09dd201640584ee8fbf2034277449b9012126a3eec80509351f46403849a87cb1f741f247cf8fbe0f921d1c7cf07451f363e683a28e931f441d140018e9200023a0c74100011cf639e8000a5371ad490ac703024a485229dc5270a754a6607e81598a5a05628c1c4d10a42460a394c52b0e5141f635c907ca0f714b483d51238a66448a84cc4492131463e0b9918ea21b11948864381805e0e0285ac535216942562999094a14314c4850439186e20e421cbc371072d1a4e234869281bb11ac06e4193830a064a0d1c1870345152629785488a8f14bc2a345458a5e15122a1c52f0a851216232848488ff119423f448388ca120a1f8c37507e10e4e1b88392872b0dc41ca44398a6210e22a5c52f0a950ec61b983b083af06240eb443b8a6210ea21bc531086d10f6298843c887f14c421f47378a661cda397c5330e5d1cce299873284c7062c131416f8a6a05ba83bc53520ed05a629a816882d714d40b5416d8a6a05b2398c5330e611cd62998734a4db1354936520d865a48328e2c1732389462e364918a8ecb06243b250d38312434a849c4d52125420629a9080a3ff1ad48ff52978e0e1c1431d911f22de1bba94ac09d01a54a4e0949291820a4a3e19b81718a6a05c21dfc5b3077d1206269852308ca03bc240528d8c0e3b22945c3a7096d4a26303905ca50f055c275842a89031aac240528581f64a0e26380918a4e046c8d280908ee3131c3b89078a5030f9c20e47718ee2208293fc5d70dd949f68ee86dea4f700cc03b52798b061abc2ad85daa4ef03ec14b51238d9a448a23ec5c108f949d629883a5096d49ce0db8efaa4e3019c1bb83d498fb11c463e526f8b660f4a936c52f0a3a11342a2526b848a1992933c8730fd3207c3f451b58fda21ca894c52f23691f561ce90a3077a1f543f1481d8b0e17723ecc6c30edf14cc38491288ed7149c048881d1032207c42e88610ed6491a23ec46500ea133416192670932125408d876d0ede212c40f87d910c20efc37183770d2a11f2934c84b092a1f641e05247899a0b0c03a85c1248d14f6293853ca43b03dc90e526788ca133416185c124ca1b8424b885f10c2212c40f87d90ede0efc089837701be11fa932c4cd058601d42e092638236441437052618a3a110c20b525f8a5a03dc0ac525da346046a888d11106a1496e06f91848faf21743eb5259a34a044a92bc4cb023549563b5885d0f720d32923d247023542663229098a3db14ac38191ec90ef21e429588770e49492e2998643249545b6299916c8f3b21543ce52538bae19f2928c7030a560c3c35f8724a25744ac24584892109493e15c924d8d721b82883c5350676441a925c33d0e65492608e87d2a13314d405e909888eb117c23a51eb8a5a47aa923c4990dc1211e333885b10ba211a922c18504f5490e37a85a7096d490636186f0a4730de41dd522384f648e413e477386161ad415f852d01ee133491187728e8b00044098744a35314b48d4523f81ee045a91ec06f023541d6296831320e948ee0e58d16a47301040c95193874a464a3ffd0bf0ed91fb640f87fe8f83034c3aec7c10eb9047643c87ec822704742458112a46f045c91ad1a30f71460e2329182a217119488552338b8213240399231873a0f02917c821245b1efc1a9484990962122915c4a5096a1bc2914cedd068a3b5a913c7b506a1422e7ac81cb2115489603383daa44721e43da88570ece0d4437081c90235488622490b2a43f03ec14a81b70235487638086b5242944562969114a3fb1b7c435d1fd10d5486e18180f7069a444c89e52198ca6426a90bd13f0f6d423e1978135211e483290ac311210b14ac8425201899a4802909d1e50dbd451e2959146a423037c08a520f81d6007a074c0f101d1483629a8105026a05c2905c5bb078144262999108a4130f9c285520785060a6c1405205814605428e6c5270a261bec8e647738ee621dc0ac84ed0e49480e1638360a403045c8ffd1050dbd47f64368858a3f70954153c2eb04060a9615284b5054d47e68dd86daa10b42140ac51f789ee13e417751f588be1a7c23b514b8a6a452a8f9c2f9069944261979108a3e3037c8f7c12f029947b635a8305228d47ae0ac911306a147a6888834ea3cf196438b51e5a152216289ac6b52269448629384c50a26448286cc46521b1478e22f837908e5478601980a48f4b21e43d251df90b21b7a324c649230147768ab8856a3b70e74401c8791006126a8c0c6c90d9a)) (q (ReplayFast.packedGroup 6 0x864175543f8c0e1002406c80d0f8550f62fa90f0a8771b1c165911d04aa1bcc13e827b0082161c0c954398896191434254378d9e5092a1ad329085d50ce37d92fea863190c399542f89ea150a91ec2c3247950b68ec8814a857015c93d542986ea142aa13c5910d5d50963218734a8470c74a10c6432129507e90f911720f1507603980d0a8370b2c12493d0a8330b2ca095417859a0d7aa0ac2cd28270924a08c31906bd503e35486eea81b190421b54078596501aa05c69f25d5502619386530e69501e363924106461bd439887350d5250162d2918ca80701c42dd92fca803074c0ce801ea7cf4f9c00f53ff858e0a9a9fec64f2319447625284a3062e44729fdc7a90f4e44649fcc87d20e944ae09283110e0644aa9fbc6b50dbd4fd688b907ca7e70c9c39853f180de0b0c94142a7862e0954153835ea7df202c3e4837ca7db00149f353eb8e120bba9f4c06f27c20b0c430910302354f9e29280a121b54f960828171044a0ab29f1c6fb0d6a1c5c36d86590e454f8616185bd0dc54f7e04e8150a6eb02b49ba842ca7bb032c0ab809d023e05429edc1d505e14f6605680caa7af02b40ab53d58a4a142a9e9c323231a1cc29b2c12526c943ee1f485250832105c09e90faa7a30c7c1af53cf80de219a9e6c06f0a26219a323c64d0c8e15b29e5c3b1096d4f261bc9056a67303f499c53c790d21c5a9e2c0ad25b14b1e23992c708054f0e28a90a3258e11ca9e0c7e911014efe38087ce8fa31f4443053bda36e4eee35f87dd10f94df69be8156a7730eb405d90b6a76f065c7b153b58b1e0e429d9c77d10c54ec68be853ca75f1c2439b53ada6c605429d5c3a5086d4ea62748400a68b181c9a283faa74f45f429c53a587c21f3a9d1c6c10d254e862ca939f807e0e4a9cec58f072d4e6e056815aa58b143c25d837925894e661cb858b08394e5e0b89395816202dc00f524f8b82493a9c9c0a7272311141f392cca71f1494856814ca6670e749995091888a42429c6c6c30de94e2e8b1853ca7131b0c3975387885e031433253858d7e4aea9c1c3e7087d4e062c98850a18309e48608282a6ff1fcc40d537d892e10aa9bdc30d024a4a629bcc62726ef10bc216849726eb13ac0ab5373874a11629b8d157023a4dbe37d86270e461254217536d8bde18629b5c33b02d54da69098476a6cf188439153658622497a9b1c03f07294d86239935fa36a1c5a9aec0f7015a04549add1a325d94d6604580a4a6af04b405253558a3e053a9a9c4b502d54d46229851f09aa15129a7c129269b041419b816aa6970e74056934b25d9487690e8476a6971f5c1e053498fae0ef28d9c3c3078211c48d9534788024d162748716a68709d40a65341822211da974c4cb0d2a12141bb83c325d20ef299fc505083d4cf601c8078a6771b3c19d8736a3af475c8c25339824a4a9a99bc05300f14c8637d86b526414cd607b9333815a2102998c33d265f1c24398532d90fa03ec3ee532b8e621cbc17f862102ba10b4994c7f30ef14c9e26880ef22154c9624c86dea6474c7c1ec53218c4e1c8a98fc4b10de94c762d983d8a637105c01f8396a63344b4089531787d215b298ac6cb04b21a4a989c4e90e4549be1bb926ea62313b4392530f83a60bc2986c08d01494c2e3b391d9a19a455c83ad1d920e94c2636783390e61215626788548c6f0fb431b8436a60f023c17553058fe610b2981c6fb26031ad439152ffa29e477483e52fda5ba441492652fb826a05c297cc03500f14bde2768716a5eb00cc20c52f38ab61aba978c65308754bbe1e19139a27211ca12bc10104ad4b7e05092dea5db1ddc3f88840a5d74b74882907ca5a30c4c968914ea5d3125c973c6d902354b9601980a5001a01e2971c6030cc54b8635a8724a51f029c947525b8d2a496a926c2bb24994b7e1f58418a5bb03ec15d811aa5b71ad48e652d9873a10aa96bc039072547e62dd91f8a5ab162430b52d387d2142a427c107109d4b46440911902b94b3e26b8542a59b191421d52cb8a1e1a7c855d079215611ca964d0cd02ad45668ac853ca58f1f9c3fe52c588ea42a440b853ca58703bc357520b873a482a960c0ff003d4afe17f92bd8d6a4aee37d8724a573181c33152b7894a42d212bc25701b94ad62c78394a5671d3437052b1a3ca11ca957c3e7086d4ab605392ab873a10ba8efc4c10d3e145c23b912f215212648ef52a989ae152a953c703061a42121dbc6b90982117c34f851720fa215c42c880321520edc23952a587c210aa951c4eb08554a86287869f253f14f48558476a53b03fc06e5287890a439414152858e8a202a90ed12d0229109e21387cea26f201489b921d06ee1a54242475f8e721d7a90fc69f20f9473e08d91a3239d48762dd86e2a39f206429f519782ae464e86688150a7d44de3eb88050b760eec24a86e0a1930f8421450bb84aa0a9243cc09d07f921b61d283d290cf0adc9424865806a00e423f485d80b212da42dc5890b161bb425883d290ab146c2a1484f8202007a425c2b7243d21062949286907b149c8cb474d89961d321eec53507b920de092921c906b143c89b482b898a473a2fcc03d0bf120a62249192904b17c430b4823835e42ea127c183049d207e0db90c882b714b40ad419782fe065a29fc5270a7d094e0c18252833305fc0cc419b82fe066a0e8c18103a1) (q (ReplayFast.packedGroup 6 0xc3c4f05587809a55caac2c30d16090a6629885350531560e32e95818b32171aabfc04f2ae555f602b801e944314c429985352afa288418789d4aafb14c42998311061a2b82abdc5310a662c9c1898aa4aaf329244dd830b14b155de0278198aaeb169429885330bde19a432a55738b420662ab8c08b017d55be027859d033155b616382acaad709c40a8429981160a62ab3c5390a7e1374ab3556985fe0bc2ab3c4870855559603393d8aac71bd437885cb22dd55860568a3caabf0664aaec5c72ab720443c8429980a602fa148c0fd06264fec14c428f852212641475559837a070c699555789b201f21b2c58d0c39059e0b3816106c918f631e83ab086d555629083e7088a184c1c68416816702cc85352c7897a4b1aaa9c5810b121bb2aa8c4c30a7d458e24384970a7a458c0ac537f8c4e55443918489092a14f49bf8428aaa321fc44087f322fa10a4243853caa9f370c78a81fd1fb109463448250aa9b16f42dd8a709a2755347938eff0366344aaa6d54d034e06fc690554d9a8e06a47b24ef79092206a68dcd1b037a06c40e48d089a373bdc0e181ab1a355526aa4954d1fb93bde77b8d0caa9b3c840fc8dccaa973c7c0fc8dcaaa93552479d81ef1bd555260f681f31b4d54b6a968f131b7e07e47d4552daa5a079c0f08da6aa5b54b479d5547aa8e3cc40f18de2aa8f079c0f08d9eaa8b3e846dc81f91e19550e141954181b2098aa94d5412a5236d40f28d9aaa5307aca9455419bce3cd40f18fa4aa7f54fc0f381f91e2154fe6de81e11b4554f681f8fb903c23d226dbd53d1b6e3eac0f38dee9b6f07a40ff8db6aa7b40ac7ce81eb1bbd54ee4d385bb12ed54e62088458aa6f16cc009800b06e2234c46b807707b216ec4634f179e2e54dc79e81f51e5954de0f681f120553c5e78b8fdf03f63f42a9ac0372a6716340c94fad85b23eb2a98c75d104154be2218542aa5b37ac0f18fa8aa57360c0f08d80aa5307f47845527830a0624789552585b63aaa77bc1b71ded548e28d84cf0a8d548609a82eb040e05b2a70c17329c1547e262853caa3b10b4a8dc4dd0a7954662518080aa2f1ccc39a86cd231954562529513864a41daa88c5110a7902e605c80b3003d543e03394ccaa1b131c038853f234a4b72a85c041008a11faa3ac52322fd51b607e86b9098a0c4ca3a942da85a14f23afc12f02a1008e011925f02ba139c091812100961f74072836d0ebd496e40291a324b5442e268918322161a5406f946caa1305fc0c18294aa0f521440b55058a4647baa80c7790fe61ddc2969500aa0713342dd807102361ffc1e15501815a0e743ee84e3085553fe8d1839d29fb02b497654fb899a045aa7cc4cd280553de097814ea4b7133492d907ca9eb13a4214525ba4b6045a9e0c3e10c4e10049e08722a8db1ae4a3654f381be53b2a78c4f709f20bc28ebc6b9099a4dec092877722f6201406f91d6a9df1bec36f91dd0e4553b632187350e66128c36684f708fe46142c7918ca9d7116ca738458a9d34204a74817107ba141c1d68438a9d312cc081843907de007aa73c4d1221553961948362a9c700ec01f847ea9c304a40a750ef83ae434c8774133a98205bc0b681030265537e8c0873482a7148c83b94c102521294081816d029611fc045803f003d05260a484f902a55376380871a8c931cc43248732a9b71c5c04f93a8a9b3100420183e3101a0dfa892c7092249535e0c785c729ab20443c254d3825214940a654d18a0a105aa67c13502d9533625284b307b1532e1108170a993458c29c529f8d7e473294ec50f253d04c6098929ca98f0c6c0b654c581fe46b2a61c6df10d61c7aa60c0ff20ed52fe094814c886b10d422c54bd87c210b2a5dc6952401413e189904ea973141439952c182064b02a5bc31906c54646a5a8547094612948c854b589f213dc194935329670ca439854b180664cda8edc52923b5484e34f9212a8d71474a3554af8b763baaa56c6070e021c72a55c4cd00e24b72a54c0bd02d9484e9098472a94f50d40af54a58c42528e1938734a58f14541bc92c6a9430c9c1b1549f824a0c348bdc0fd22f64a629aec39d26b9527635c9470a937183c38e5499894a151aa48d4911669524ea49949b29323e0c0fc8db0a93707640f781ed1b6952660f081e31b85524ea498f151b2e079c7825493a92636540f98f08a92f07640f881ed1f4952560f081e51fb1524e0ee81db1b3552461868a2ca91f03dc8bd925ea91b01c4941535d80e24d72a45c50f08ed52262609487899a131c5e054858fc61002a41c1e103da3e3aa2bd4570a79469e8d3906ea90303ec08b547f8d6a51c2a3ec37908e951ee8da910ea4fb1bec93e8724a22f1b7c88b853ca8f31ad435c8aeea6d31a7c9b4547788961522a3ac4e109be4212a39c0ad1c7951c625f946f8d3e145c9b4546d81f64802a35c4510a9151a64168784a8cf13542a34e0da0fa47749284d739ae633640638e0ca8cb0e9422483daa8c70c1c07e883d0699518609793eaa8bf4fd429e40ed871603b4886545d862e516e12a91f6a8b30b2c3639130a8af21dc40a5455858601bc08954538d3e1b7aa28c4d90bae0f4a94bc6c30e624a5c39a544fa27e1dd2a26c00500f1512e16591b8a89344fc38d54478f960002a22c3f70f9d510e049801ea88302f421f432186420b1c9068255054a) (ReplayFast.packedGroup 6 0x1474a9740b387de02ca88ec2c722394b7e29292dea737135c920536b820a4daa414c533105130162678c04a32305dc8c8537f8e060c14970536d8c4e53d4393535f8ef6056a930c53b103647f64248666a3af1b34364918d22ca1cca857c465215d418635a91fd221d3ece14182790d1e1aba61fc403187e41e27acc3710a463c6e077847e86931c0c9bf434586920d0c1a28eae9dff403c6e983f9201137d67d98fed03b640da68dc4c709822662661c5190e2e13a4200809d0291330626994749973183c30489869957176461890609937181c34f906a992f21ec648d13f0e2d31ee1b8837524c131be267851b22fd31ae34f906698cf0de43078df498cb1c3c2854c61897a13244ce4c5f8d3e302262dc00b0aaa064a62cc509029930c6a9d89a49047346c61888231dfe06ec6904c53aa8e5512627c3110e4a12640ac4c4d80de4a0a624c18d2a5207eca9f42e385c6142a622cbd506c5310e188939a987f1f9c40d4c3786ea0dcca064c358016004c03b4c319a3634e478d81a91eb130b61b8837328a1309e2698c258a4611fa611c4d308fd305e08282ac982b25041bc894c982726344be8379133d303e16094fa98174db430a85f10e5d302628b935f08ed21b6224886c980f09b41754c058a3611fa23dc47b072d1c7e11f8c028e331c6426f871e980718243314c01898a4a825fcc30d0576475a5f6c4df09da46a25f4c77d11061c9a5f3c397082d2f762c4828297ab0c643b24bd38532320a5e8c26705dd2c860018a33801a0292510cc6f144207b40fd8c7a944330fc0fa8c48873300fc2c58398943b18fc31c856c93ab299c278c69f14c10a6614c959705320814ac58c271862079c2784299853232aa278cc2703d207845ee4299ab5614cc4ea853109e22d7c29a8a010532562c5e844f1853228cc4ea82ff2b5613f427d853509e22874ac689cf05de288429a852f02f62fa2510c2672b9528764ea82ff095a14bc2578535055a0abc13395be89e3275417f95ab095a14bc25784f1093e0c4450e9595055a0abc57f82b12af209941338269230a03dc57e877100ce2f4a50ec31305fe14c427e84fb2b1a2ad41788207015a305a4eac29905fe2c8450e8a332ada275418883132af62f441ad8be717f1275617f8a332ada0924298853518d608244ea4a1d9642287414c8a211467080c6354a2184920bfcab68a3314422f441ad8c01049214cc1038c5f18b6313c1458a47036606d45ea95a518c12f46ace8207184d2886298853314422c9a519c2ff2ada14cc29a89cb1462277c5e882cd146616f4262806f25f92c8617f84fd09f614cc29a959505e2080c5f68b2113be2f441ad8c44964313f427d82ff05e2080c1039595164230065e88bf897db13f427d82ff05e2080c10382092b2a09245f6831316422fe62988c1718b23244ab081b3034e06d465c4bed8a6214d44eacbf917da27525fcc53517da330c4ed4bed96422f425f4cc2d051630925e8cc9105163162590c35b186d2876124829905fe14c427e84fb0a5e14d4590959505e20824103820317a22fa45148cc314392fa6298852f06262bac56d8627015a30525e8c5310a6614bc29a8a2d176e2bbc0568c070516302c1ad8c0296430bfc29885330a5e14d45908a2d29222edc57780ad2ada08341018c089643092417f85310a5e14d459089eb14522874187862713b255b4107820318cd2c8612482ff0a6214bc188831316622c845548627015a55b4107820d18290a6665282990492079c0f48bd097cf0c4c12482ff042a0834ab6957b19862aaa5eecc2317d256ec61a4bd18a6214bc6588cc12a72300214cc4fd09f60bfc0e682f1095a12bcac6957917ce0ab41578265180a08c45e88bdd18860a640f18bf897a307840f481e718922fb4ad3829917a130160e695c118a6310c62681ab2aea325a5f3d5ab09fa13ec17f81cd05e208345f38c0505aa3292602c5310a6a27840568afa97cf303c0f081e903ce301460995bb17cd317613582ee98ab062c0c482f285231afc1484c4d989a31740f28c9a989b07840fd8c64903f05fc40f4bdd97ba310c0d48c52988b13f427d84f1029a099c61cd5ad05dd2f7e6268cc103f632925e9cc59189a06a45f24bd197a630e462281b717a12f4e62a8bd303562f7a62ac1a903863152ae5c52f0a6a56fe0bd95beab93015c03b4c83990631340f68ca4ab8f05ec0a64cb9989a2f94ad88cb8ab8b06240eb8563003d31be64d8c6f03e2310aae1c141050557060f08c4cab7f13f4278814cab7b16440c955bb807a54caadcc08f03ae00f42a88192ab5756ac61b55b78b0e439aadac68904a556ce092925eab63161cad7c037032556b610282f2a9ab1714a6a818eab570d04ac555a98ab21862ad3c67704955696298852f079e116aad1c3e10df64dfa0d0c55d0342007aad0c5a9034556760568c02ab1b14cc29a958d2b3a5624acfd58514015676ac685330a6a273c55f959b86222a7aaccc0570345498e07b9262ab2f0d6461b556d895a12bcab6559589fa13ec8b353398d7e4ce23bfc77f2afd330e3138cc2ab27130c5a055918a2644aaac6c5352b1a563e1858309060a2732ac6c5330a6a5634557830313bd5636299853506020c1c4f8558b8a5e14d40bd55798a6614d4abc85330a6a562c4de831114d1562e299853506060c144e555898626)))) (q (q (ReplayFast.packedGroup 6 0x471457586b9057658448e28aeb0d720aec28a84cd134626940b9812907e605340a484f70d3e484c83e837710b244fcb0d8bcb2c0f1becb03561b82e604a4194918f298205b425284b3096a040c0458737003e10d4b0d561fabea587cb1080df098a0aec07d91a6ac4347140778ae4ac3f57d4b008695238a4364572869521b2144436a93cf218d5876094907702da022ca9c561b80660f52b0cc8f911fa007a9b9c3d926e60f5a9fec6fb098a144429e881720e744fcb03495789a2496a153c2a713fa2da48378819234620144ab86950d3e2d8c07790d709a24ff24abd06f1032468c402907316e2255c9fecb45248e2992839c4c50d6a1b7c1618a6492af14448378819102a43344ab8abb12b625643679109160241ccad98b6305fe03bc88687350e620e249fe4957a346201407b84c50a4e255c35c82bb08c2507c83e942d26f648fc0118b630d2a2dc458080df05fe435cb0bc4a3265d42ae57288d1159126861bc90528f831f0441043f5a27e42a428c84bf0d3e11cc1fa913891a30de485542a7854e23444ed8a29058e133428c83f30a7a206440291a3138e0b0c266923d00de126408986df01be1a5434f8a250a4657fa468ca290a3203ec15d84cd0daa14f4a0f8819144a2014291868b24b613442f142a791a2268416380f72c2e2f2c35a9215054e2cc2b0bd10916620494367832301ee0fcc549923d0ece43340ab80a7015a2ed4b0ac6532c271cdc282960f887610fc1d2845c93432bac15d86b901ee13344d0852d2c1e2f2c18986fb236e453c97f887d11021a7c8d1911900461182b08c0df01de51c45df560f95d60aec35c80f72c22583c598937b061a1ddc40291a30f4e1a2c2308297036e2a4ab08c0df01de477c5df560f95d604bc18e870905e20fccb0784650a46430c0a88709025e119429985230a1617fc1f880a529c6194c25193aeac1f13345df940b00de2a4ab06d1572579430e299870921860bc2b05c07125d158263078718abef0bec7694cc38c1e330a468c8d1098a146429e8817103242a48d195f701be03bc8fa923f05862a32b02c69529b541ce28c84c50a7a117c926869f20e557de16383f32c0a57dab03c60f0e2d581629195ff2c071a54b0055ffabfe4612b00c519098a57f629e95fba9b6205a839c817227e20542968519024a1c043e783f587ea1c5a468c519098a14f440c91a311a2037c0778c0115ca0aec91f48d18a32131429e88192346201440b87e3102a455c86695fd056257ec35c91b726f61b7c34f93cf151a2a6c52a88d111a641caafec5192bee148c262853d103220141f980f72bfa0aec83e925b0d2a57fe2689286abfb131429e8819234657ee07b95f9a47a290a839c5330a4611941f9812f0e120c74a30815105e2142c12e809d011e0f7c2ff83f120e60ddc242847f0d5a128c323c647275d57de28c84c50a7a20648d195f501ee48f454655f58a32131429e95f3902e57c634f94dba27e1f8c28c860f29b557be8728484abdb061413c55eb813a08dc06955e981ee037c08893dc987f11c461f55e7a47e469429c55958d3e5652af2c23d06a1578e07b9214ab1f0c1c1818aae93bf563c4ef89f0abc3485c38c55dfa42e0d3a8a0c4d5088e4502aeec3e1015a055caedd3290855576634a869f2a8a2942aebc2f9295a485c1a9517b860e03dc16092eb20fa215c43190cd0f7e45eaaeac0f705820c2cae692bd10fa22048d191190b5e03140ae55d3861644542769146a2f705740628350a29f03ec08b917b0ece13b48ab914eaba30bdc90d55cf824a0c0c8f553a98a320bf41a987b70fc644fc26f871c908b210c42291570fc61c9426fc4df2751573635a830b06a247ac3da84ed10ed52161f080ad02ae033c27094850ead4b8697084ed24bd5706182911126fd421e18180f72b66421c2d7509b865642ea78dc51f099e3c6a84bc60b212e426c1ef86210802570495c5263899a498a9afc12506060bdc9af55cb813e182c20186672b831fa442655bf8db6400e43587169fff3c749658f8a9f231ae435a8abe9c5738ec70e81e11c550b667c88fab20060b648154f919ffe3e941698f909fff0b6c16a8ffeab5b3e6436c8fbaab530dcc23384b6a56312fc9585101a2021604ad455a79fea19d47fc502d840a080c15650158aa215642ef4fd38316061c1554e659fa63f6c2388e649cdb39b48138471205939ae8128e6b08e240524efc30313bd5696095818b04c6159c856513988be14543ef43bba2720eea36ec6dd09121b8aacec6452755565e35a86270e52474ca5e55958a2a12fc2dd837925634ac437153bf824a4efa62fc4bf18bd562e14182790d1e098aac4c0b521412236445888d003d55ee19894cea93305b40b784f9293155e6291812f2aeb03bc0a650b38c8a42caab6c51906f2484aaacc1d30149551628f9544a36b46d4239554789421512aa2c4cf01de4612a9dc51528f954e608180d7003d277e180830513bd53be35a94eea95b1464a56523d899a48f2975c4cd25d54f8626693e0a5fb133497e52d181fa4b4242dc58110b506860c381a0aa5f0c24ac45495806a01daa48c1c12ab14b762fa8364a5970764a4a524d89764b2a345c4cd2499118626692dc87cb1184345436f86de0f923d9c36f0f651d261b687488f9b0db43e643a386da0e8a23dc58f08f5514637d915287df) (q (ReplayFast.packedGroup 6 0x1ae41f99655062646dc37d887d25fe468c3d386950d3e0a4c12682812cae596629195efa1b257bab2bd23d1515595607e8a97099a1ae4037926525d6502c5c9869521b22f0ab29d1f723dd593e2c486aea7f31ddc9fc564d9f523e3c0f68f12ac930c9c8175133ac92593459a91b70df64bfc43e86950d3e2014594868b21b244cab26c327124a249c26694ed1652502c0378a52ac93593499c9648ac9b0c9c18682fb205d592618680fd0576133428c86b907e6183c17d93fd298621a434a869f0f4a2f0c149852321b2121412690e5050158961ab8ed68713275c15383f307122764b1b89eb0a321c04b1282ff064659245165625858e589451689eb0a3213341f982fb013e09241ae964d2c9d5946291850aac9f41846e986950d3e0514aff8a22ac4b5894b26c2c31389592e28c83112c93592495e51bba27e5902899cb0d0b82294a892c3112c950e264eb82a70712449416391bb2c4a44cc41b8b9300e201fc6a5513387e658dc16391bb2c4a03dc5868b35226647fe35a9264a3770b0c8998837058658c454b513387e658dc5295125958e03dc26680712c72046c3b690bf148217048dd926490531464899438993ae0a9c1f9838910521a5434f90d915c60b1cb1b9625165220dc5e14829a24a20a416396250a3203dcb2691ff247a1da489f93fca3ff133459a91ff24795936163962514a620dc54b562586461b3cb12873520220824336961f9f3607a481048298a3203dc266852d1552049441b870115de20a4520923d0ece1d443e78863091e1b7a414c3df07c220a456d512581ee13341f99637148248f43a888630dbe1ac48929478a4431bec839c6df135341cc42c438993ae0a9cb0f96392c6242cc26890d9221a0e247ac86a7058658c407b8a53024a20dc4d4964310d243340ab80a7015a2edc50e9220ac8714649fe50b3858603dc2968a53024a20dc3808bc307ea1dd40ab80a7015a42cc5db563985862902b0fc2c313ae0fccb1b8a40a8bf562421e92878176007a4abc52312ad275e4eb82a728be4a1c837881923461184a86806f137d44ce89993fc87fb1f8c1fe55058a461212943d63920de2064402907d0d162054866937b0a221314a1692872a1a2c4a943c6950d3e04bc2d983f32c3e148c94384852a0a05449b1835b0b161a1c33f864508a958e68378819100a41f434f906f1032201483e8695057603f426291a3023648fc35c88150f4a54248668511285a149c011961f05fe435c2519424a8bf275c153963928bd58f618e9094a8bf1314288945f01f6144434a869f21b24fc44e15639898a1444837942d1032201483e869521b21a7cb0fc4c5057620648d1923f08c21ae407e88150f4a5424866937b0a4e008c17f961f284258f2b0fc819234658e2b06c0711541580eb068868a167112485956018fda11ca8ebc3a70b6146ce8eb942493af0a9cb0191b313ae587cb00562586460d7ab00c523098a14444e880710a7a205c40c87d723465802b01c2a713ae46ccb01961f898a144429e881707e6148c1639605250d10862518420ac07148c26285110a7a205c40c87d72346587c89596252c062a82b12c6b5098a144429e88170fc620548ab852307e604bca828151013a58949b1960509094c1e98380a4ac4b0fcc3569287090a0d6c1bb858b0b0a0ff433f84e926cd587e26285110a7a20648d187d7102e148cb0f84c50a2214f440c91a30a460fcc26280f7247a589494386ad117222f419391d7144d5896158811b00e228e2b0fcacd2c0701c4b0055f5838e072c06853fd8e02590212bc12b04ad46ce4eb960321b1289e193942493af57d48d989d7098a144429e8817227e0fccb1b89e92c62590c51351b3ac4a57d49fe961f2c6246cc507561f898a1444b0f89d0abeb5894afa964f2c9a14448958b0b0ed62942b26c51107e658dcb26564f898a144429e881923465934b18963aac9b2b143b58a3eac7f44fcb0351b380e246cab12d63f2c49592e95e86fb2c9344ccb20564785f64482ad6d5ad1f6d59161918360ac7f57d41f996372c621444262853d102e44fcb1f8a2713d2590e381964185f6526ab1fc511098a14f440c91a32c7644ac07b963da47a2942b1dc0f72c7348f45485637858e0c5cb19563580de034ab19c12f04aa47dc175827902a258460479610ac630c8ca1b562fa0763ed40f4905cac0f1a7cb0353fd8d3e4ff2b16c24906c558a61938360ac4f48f451f56258a22131429e88170fc657d4afed5fd2c43183c04f8400abfb0f7c1f08ad92b3b1124ace50ab863a0d7a153c2a721562da4afe8b4500e246cc5b180ef0a222d14262853d1032468c3eb881700e246cc5b185232c034ba4a6d51b3898a144429e881923461f5c468837923660ef436c8497250557f615390ab16d21444262853d102e42a4afe80df01de47d45b155fd854e42ac5b484c52c022d8c86c86952bf9586e1419611807a0292b00c2a721561a7cb008b68abfb1444afe50aba38a586c8558aeb171e133415d9621238a2bac35c9610ac43471457586b902e604a4ab69625177d42aeb109627215603bcb145621ac4e42acb10562b8d6a2bcab13d0ab2c4e05cc094814d0a4658a6a868b8aac4f05cc8e2812915ca5896291814cac3f1a7c46850aba38a507c23684c50a221a7c855561bac3e586c5df962381de148c0b994beac37) (ReplayFast.packedGroup 6 0x1a7c683913380e201bc5375125868205541c4817924023bca661c0ef068205541c4817901be0fcc661861b224a0d84191831d2266183c15d9020a24b037c1a08155071203bc66184cd02f244948fd869f238e2f1c5729637229d47ee06f80ef19860d040aa838902f244948e396372865471e18b91fb238d449628c93d30d3e2cac8928bc6a4030d040aa838902f209d4b149200a26744cc3808aaaa40303bc13780eb0d2a037ca229200ac6f0aec572947915e550ceb159471178e50cc5725201868205541c4851f02f20fcc9e9812f029e42cc17582f3062e1be4b15920122654f4e28c860f27a6317c5e38b2b0622325a899d13315c9511613a8cc3868205541c48179277d1a36346870e991702b4215464da026322ca228dda84d30fcc66182690c9a181c30d81791de1586e0298076992f1bec64b53f38c0e3bba326c26902f2147c8f7864d2c360ac40a6811f0a120b1cb1b854709464fcab1bccc32cba599ab0dd63704d2147c0bc814d025a05241f9961aacbb1a7c5958837178d58de13481790a3e47bc3268cc307e61b5434a949f029a047c2849637058e5974b34566d8d721ad4523566b8aa2158435756698562147c0bc96670a8e128ca5083550e61599e266852d27a658ac36f885907ea2b9497f8bc6ac571ae4b15563784d205e4326814921d258dab2ec6071de158e638086fb14b158de28f81790daa053409591ef1f6609e42a98263063e57be0bc8360a5fb15440eb42698c9a330c1a0815507e622ac30382692bde4bf430d906aabdf09a41a081551156181c3268cc307e6186c83590210d3e0b0c5454269acba0d040aa88ab0c0e19342668cc307e61b5434a949f2c6e0ac41ab835b058e09a48229279209a3fe4af7946120c616f432e94ef152d58de36a864d07e6330ca4f834102aa22ac30390212c7258dc95356398daa0fcca4f8607208a408417d9638accb067415652fd8d3e2a2c16385bd00de4bf45715661806642cab2fc58f007e2142a4fd49f2c9d4d5e2de90628c9b4d5c326565581ee4f5a9abc4cf02f2148c1f98149029a538c9ab554d8a32100c9338716a7a71c0437d8b388c9b148c661834102aa0fcc45586070c9a186c822954d23de0d6c7fc93d32c0707b47a5554d86820554455860707e6330c326861b208a1b547788357209a0b1caf790d92a9a178483155ef8d2a09a4b2a9006a7a7148c13995ee8c9b0d040aa88ab0c0e148c66183f32bfe1a54356861b204219349ff92a68c9b181c81090450a320fccb01904d2cc20bec49389252cbe1b3c82e93d30e6a193422c56638d9e1cd2b30c2c3152e0c44529560385fe580c191965f0e021c5c43490cd2b65597e15d8aa8a78f1c045e193c6ac07597c27681250e2e580c59a565facbe21a438b87010df62cd2b2fd0cd24bd59761f9834102aa22ac3038cc32cb7186c7784c97992e4af2b2ac2d31552294c03792eaac730b0c52955fd8a66434c047850b0e0e075a323c3f12302191aa76c5890b161212a4fc5530ac21852953c2bb2c71330e1a081550cae0e240bc9351277e527c266807f02f2147c0a685090a8e128c9f9817902920fcc28f814d025a029401e80032a460b1c158812b023e47bc9a886d519861a5414082630aa6156c2ef81a3254e092441152a78d3e03f435c95d9254e2a42661c6b90dbe21643f1913f1985527e1a081550cae0e240bc851f23de4efc1a081550cae0e240bc935100fe0b1c76b8d0705f658329dfc24906cd2f0e29693be935312fc2648b8887130e2445589a901be03bc600906f1032468c5e182c313852f0e089806f138526a64d482bb0d72037ca3880ef144526a64ec80df1786442451686fb13511d362e0874c9787037c4f58701135303bc8998a2291570e2445589a901be03f483782bb234a53ea4d4c8ab07120a9c07e86b901be0aeca3889a901de53ec8d193f928462f0a8a7c313229d480615d80fd240126a635c80df057651c426680ef293e2ca2455c2a7071226a44555401a0061b7a859c08f014926a64d480f7098a037c83788192346045440b90a90fc614448fa90b301de01c4afe8ac4a16741bc40b90a9098a144406f91f51032468c91f82c305620c5c07780e701d6095417582a513af062446694009353131406f906f1032468c91f82c3102e42a428891f5135203bc51f49a9a0de205c85484c50a22037c8fa80f71032468c91f82c313524a6c0778a50935341bc40b90a9098a144406f91f51032468c91f82c301de58c454848ab87120a9c455942307120a9c07580e701de22ac26680df0a3226a44eb947915c6095418b82eb21660a92a3cc6fb2267183c62f50b383122664a0049d793ae0b0c54b48ab81be03bc455963115c6477c193824905620d7a455c0ef0a3203dc26680df11562ca434f91df243a42cc0388b0c915722ac28c80f7099a44cc18890b317862e4c34f8071243922ae28c84cd115620dc38081250a5a2f0c1fa87752b6544ce41b89d7a3be2f0a4d4c2b1058e51e49b48ae291572cd459492bd0ff247d21c4c2a713ae0e2489988ab1352508c51649a98df603ec35c89a90d2a1a7c51190d9138a499450449a98a3226a483e48ab93d6133445688ab2caa28b44e2806f064e53b4a058a22acab494443e88050d1641f434a869f138a288c2e090d9141144ce1c489d7054e44cca1182bb01fa))) (q (ReplayFast.packedGroup 6 0x111c57d560189aa146407b8125253657fc8cc8b5ea36b1464266960115fa2c1457b869f2c0e0de48da56018a3203dc266929b2c862d9c5a488730d3e0de4b00554daa8a3c6c356954cabff14b4b1b554d8d2a133c28f954d013e57fc8ea94c316022bec11f80ad29b61d5c067554d8e02183c1bb86952a99592e30787a72a9b027caa6563787c202b4aee8157091a1f7c3ba55ff899e0fcc95a936315ee21940388cd6ab971e9c3078c5f16ce592c57e54c38a3e4662964c51f099e466622385429923146407b84cd015a324424a94010dbe13b49648856992302b41f085192bba10ac2768c910fdd437626680710b76046c88286dc91e71b3c19c8734900f076479d47a78df61c0458246c98d720ad436f4253858220148d187a70d1641f460785af05260a5c34480d504a6437440f41cf899a073c1609199100e0bfc181830b060e2aa457788f311ea04bc384876f0a320bc425186b10d921b340ea82fd0c1e530c2b6869f15c6550e07782dea33346640e782c1100f03dc4035199a332073a9fec4f72a85466628c830b05fe0b041349199025e095488482ef05fa1be4307871d10ea2a5c3df91bb846a0d4a8ccc51906060bfc16095ff05fa1b3c30787310df21c7443a87bf06a608d45295073850616247d949538d3e1c6a403c51905fa201a4a7c7b709da4662403c34d2c6e44520e7c269039e0b0c53147a98a0e05420e7c0f704d20fcc4038ab90d72073c57f89530f522db437d928d20e64bfa3d4c12f15721ae44aa89510e120ccc3b7946105e2128c25886c90d9a09340ea856d0526253c3d480df220653ea839c24d2375254e13488071572073c57f812f12aa254417f831316da1c24a30876f05e2097425184b10d9a07542b6894f01be03bc8ef8b60929f2ae435c8519099a1b5416f8b612816484cab6806706ee2d0c1ec8587059e430216fc6ad21ad073e35c851904d2254c4a780f7099a0494380830d05f6183c9fe94c310d221bc34a869f0d3a1a5c86687a50f5e20145b0815f052e0b7c34580ef0b3a073c86c882d16861e442e090d0900f09a428c84cd07e6201c12a910916da1ad437d907323771a5434f8b6101de5964140480784d2146457f8701100e56cc8dd8774900f09a457f883716da1c04092851901ee133430793fd10d221cc43790cd220620140ab81170236029c06f880707be0f845ac8653087e01c41d28b42900f1fa41348aff024a14b4403845f091e572c36f85230d2a12141bb83faac6f1edc276860f233158a63a2878e80470b0407b84cd0a5a1ad418586fb0e4a4b8443e888110ae1d9c88c86df0b5e045c34f8022875f0ebc2d852e1a19a455c9705617825a142aaffd5ff15fe0c2c59a55ff86060c445b64c5989ee3162ae5cb6106062ca2aa1c50902a1528616095d0a93f16b40d14c658ace158c1ba8c64a88b15542ae85d887eb14b4092870107e950ce2dd8379047e572a9c0c04527014f4e335872ea42b03dc90a8a50a75b01c4683535782f25282988c07f1a0d4ace01d90b2a51b4fec1898292a3fb1b7c42b90cd22ae4c4492f51e5aa8609ea892c5510aa61c3a80dc523090a4364a7693aca0273cac7cd81e12021325e07790d894df148c07795fe8f07133c8ce92b51809193609f850a880717d40eb43ff87fe1374201438987120c441868aee87132cd41898aa884d309a432691250f0605e428f8a6f07121d3618e96170a8d0e26809851f02f229bc097814f00761a7c1c480df07e6099c163930705620bfc2a394670972325c3a6501382f229bc34f838927a6471c9468ee185860aec51f474d95222ba45c685bd0d1601d43a64a6f8a3e05e434f83890c0e195c36a93d31dc20b1c2a39467097217849ab8a6e9dc3181c7708179058657dcaec4ee182f23b22537ca6f280628fa64bc6b5257a21f440291cb0dc216f45374783a24a193434f82690712181c54585bd01ee595c3b6824523f91d2e33388490ed9193613491250c9a1d2c0bc83890c0e4aca3a5c51f02f20e24303865701be14641f986d50e96527c93c80eb04de09dc13a8ee10f0604bc0a7809d260e0bfc18b8c9723ca406c2dd85bd2cda404a770d46706c2408483183230b7616f415d8a388f07181c06f8ee11d263ba42dd85bd0f0658e462f52b3a7a63bba8f2c51923c94a9e32b861aa3cb2f4425f91f518be1ff427487e70801407e25f91f497a30aec574464da24a09a41c4860701be1464326813b25661be438091e5203e0d5c5e8501f8a32037c30392b30e02479437d86f90276195c1f99433288a4a9c30d901ea54f44249535445952e0b0c812543384de0bbc1ac94108c9b09a41c486070c9a3bbc13493d38712195c1f9861aa3cb13345948a5323ea47949f052b398be1c5c545886f100a4f82900c12f0e120bc2326d12504d20e2430386570a320fcc36a949f24f209d490083270a3209a41c486070daa0fcc8928657293e49e413a920104de59ac3a580df0a5a518495981250e020b6462f871721fe2a2c43482c30c994ace52985bd0586406a900c36120c60bfc2de8c97152d404e8098f2928e21e0a892c0ef04d1330e26491f88f0700c42bf837f0f921e0c0c7438981be0d040aa86d5071205e428f80ef19860ac490084cd224a1a7c86382c715ca1ae4a338b8b0b8201d49595201868205541c4817926a203bc03f912523f7) (q (ReplayFast.packedGroup 6 0x1d5c28a80f70a5a1b8c7c8876909aa03dc296869f0df61f4497f845315751da626a8b7108a61a7c3e846e389aa147c3ab8515025e0fcc3718769088e114c5ad869f18bd1da635a845f01ee133429687d10d2a20b406f94fb0ece1da43a888032152218c1cd847524de1b82416c255025e0544140874b807a1d2a3e8c45f099a1f42371c4d50a3e145407b84cd16e2114c34f91df01be054404e92210ed21db43a890a90eb2218c23986e306ee16cc43683d72aca2d7a3e8c82d0dbe0e6c3e8475789aa04bc07b8b6316ce114c35a86fb244a2adc9fc92d10eae02b45ab52258a3203dc266852d04aa0cac17785052b3a027c3078b5707c257fc20084e70fc21f94401880523460e6c370811b0b6648928fec3f7004603dc26695450d2a47f47c886df10c22014881926927f248f451b526981ee13347c886df10c2440c910d23d14d147f6097851f01de0544076910587e609543a5c32b260d0fde011812f07e645ec9109109220a0fdc15d8ab70e962ac21fbd1050046488488483f3025e45ec266851f07ee2d0455886b922831454303869f26d21b7ca0080df10b205443f1809d09bd0fde07b83f7099a500c55b5105804604bc910910907e645ec07b84cd0a3e49a415d914115762adc1bc91fd0a2a1a7c88252698a3e13341f98023025e45ec910910924d203dc93891410d3e1ae436f94db10b149c628a812f099a147c938809d02a2037ca3e912d29f549c626692710d7255b2938c379157647f434f93c2a4d303dc5b18b4100e2150408d94ff16ad498e3aa80cea44348841618a5b004604bc28f83f322f64884161926301be054404e8a610d3e183c963526381ee13349318a610a2a51f440087512361488601183f3025e45ec266851924d21a7c9388b490d6a4882938c69f0a3213341bc956d08e612543fe90bf22e149a607b8b4116ce1ad49328a60a2f703bc8bd5263969251e45a051fd8a82442455a517b8a3e45ea8dac39d266945ee0a88783899e538c3c15141a2122ac284bc6b52ba5324631394bd0fea1fcc3be887f02ae13b498048478b1616041e9482d899a1b7c42c88612152440c239927102351d5e266880523461b8408d85b300ce45023a5c51528650fde1bc950287eb0b0407b917a80470fd416080f72ba220b4011875707ee211c34f8b2b048e181caec923d0b7a1d2a423c2c12ba246d43038c91048616f442393e087ef1d5c16095d101ee425c22383f70d3e2cac32982472756141486e8aa722f71ae4183825322cb1ee41a843f78582111cae8917b0ca64eac28290dd154e0fdc55550dd8d9e0ce439b50978eae0b04ae880f7099a425c5858b0f0d3e459284bc519058201c42d787690eda42a442490970d3e2cac30382470b76199a84bc4cd21ba478c59547578582574428c80f70a3e47542a087570d3e2c2c58f8071015a0e749ad85ae8eaf45ec3ab8aa1128f1b3c19c94248eaf03dc26680710b5e1d9c3b490cd023a42a499991e3163d008e41680230582574428f8b2f0d3e251c59c86072b2a2c4c26a87570a85251e34f82c12ba2251c84b5105873a11cc3fd94fc928f0b048ef80df0d3e574449c89350a3203dc266844b23fa2c4c26a83a522f62abc3228257128e498c43683d50b66019c37191050b5d498e1bb8039256216cc8a051fd8d3e146407b84cd06f211cc400875100e216ba011c2c12ba2008c4a1869f1241250e16084cd0d6a0c2c8fe482d8582574407b84cd2a8a3c6c26786950d5a1a9c41689432986498c30393e9192332445275263899e551434a8f1b0d5a1a9c4a194c30a3e47548dac2c12ba2317c59149438d2a45ec16080f706e257441f992b5000600140048039128646d48b988f2a433181c64851b5954243745555165a7d2292a4a1d5d10a3e05542a080bf12862a94b0680ad19dd250e8b288f2905b551434a84cf0582574428f95d5128620b428f82c12ba2551478d84cf2baa1a548bd8aaf128603b40778257126a0dc435386ad08a628744a39097964e317e3078c90928f0e94a2f4943962611f452c482d967221543038757888e324459344f1813e50fa1fac0f70a3e55348da84f123aa0fd457e8b010eae2bec3f6c607013e57c411f877529091d5eaa6851f236a13c41fa8afd23aa2c041fbc519013e57c411f90970eae029c06743f58a3e475428c80f7099a049438095ff24c6117c34f83f50eea1d5c0ab80a7015202ac416921916b6181c62f93c70e2e044443987ed08e60fdca1b482d87ea1da442c869f08be146407b84cd23be046c36e86df01c2038c03385b30d6e1acc8a08b5b1286251c30385b700024f1c1f1882ca4c703dc28c8701024a57fc5ab92630eea44fcb215263824a03dc0ab80a7243113c628c80f7099a147c2788afd15ee1a7c038837908e64bbc3fb85bb219a047458093330a822bea3edd26324d21db22a0c641089651dc2a0854289e34f6416184f10fb550de11f80d28fb7027c161964310d24334ad982ff26f621bc40288730fda1d6c3ed860f0e02146426694372b7e317c239811106f2034c11f8b44ab7f2d045b18cc380e2330aa1bca6108e60de4a1b8ab0a7b303dcb2188732206133408d923d00e2296a8dad1b50f4e03dcb008b050d6a2bf434f845f09aa1464266852d0c1e592cae59607013e5004adf8377022221a443985b310061d6c1cd93d907a6) (ReplayFast.packedGroup 6 0x188c18a8c9712415b3e64b8b1ea3f301c48fc52e387ce1104b60841d0c424b8ab5ed5e90229591e30493068f635af4b2387b10ca65b041f383272d9e029cb6556cf8a26131429f80f7102e44fc40a90cd02ae13b441384c50a7e03dc40c91a3247a1f5c292869f264f292cb648a508f63131429f8819234603dc91e83410e422054866811d102e44fc40285130f62293a413c6090e2d1ec607b80ad266a4ccc9ba815702ba0db424a83a1073e188c27681230242479c34f86970d3a0c54490932712190c5641392850f6201ac2308314ac8f0c9c262853f102a433409280f702ae029cb2383e72d9b194cb65c43f09621cd2b64c0ef2c15591e262853f102a433409280f702ae02b440c91a3247a14dcb23845b00fe47045365647898a14fc40a90cd024a03dc0ab80ad1032468c91e9646ad8f188438f56478e02591c34a869f23062a0ab62c0ef0909479e8f386daad7f194cb6056bd898a14fc40c91a32d7e131429f8815219a4decb5e88192346201432996c12d8a2b249238a42ad8b194cb5756c380e60f02b60c3e708824eaab5ec4c50a7e20648d196bd2d7f03dc91e8a54ad7b131429f81251032468c40a90cd01ee48f40ab80ad15095aee092937b2caa2b72b5cc3330c915ade03880d0aa371de486687f3102a546c21556b58a6218f48a6447b8a0a107422785090a0a11ec0a856b38a2214f440a90cd023a5ab2910d55524415ac622283e70c7a14c41d28637229a184c1c29090a29b15b4858914cad5f1b3c1918734ad5b0f84b55c0ad26f94b3605392ccad5314941c194e702821062b53c8150a715a8ea0684b12d455a96056951d82ae1de486687f3102a5472b51c641294550361f3844528195a86077875ea6932b4ca368bae9ee70b0c15d8a3a84bf097c06e4f41a69214ea6b0cd611e8206a47b952618b764982b4fc50702954c3e09b930f003d45261959148ad3b4604aa3569b825e3152ac2d3d92b0a2afab4cc1e51d415a5e012857b031d11ee20f804308f5204e409879094f7073c53d53b1a7621ef2b4acd071d2a06a474e569381fa0c1c0ae56918f02063ab47c18b030e0abaac7c30b2b1d5a360d79586ad170d0c1a38eb0ad13029c84e5687868a3b32b42c18b03120baab41d109159d5a060f08eaaacff029c978567d89ee1cc2b3dc39d077959e60e98230acef162c2c4917e8feb1fd43be8156aceb162c30b56738576073c5595671861a46a2b37c5590c2d1fb628984c502aa22ac303853d0fda205a3fcd2bd0ff2407ab36c5650c2d59a607b908902ad599e17d871cacbb15b43539314a353144c8d4565b8d6a445ab2ccaa3283e2c5aaf3c5132bcd514e25f9452a68b14649a2556d899255b2927c4c9249d4e669cc8418acaf145cb25c69f22d158de1999094aaeb148caba5609898a14fc1609601a45a2082aefc2fd2bb708ec1a955d98c0e596aae9c2fd1dad572e58b8b1f18be2c2aadfc247069d566e0928c42ab2b0bf48a0522d85fa08ec9165565a46a0d4a9afc247015a4d7aaa6c61f1e3603bc206814887e3147c8f7408d811a0fc23bdc0df28e105663bd81588a831504320844b09ea13dc21b84b10e5d43768b990dcaa8f45cc9d75479902a51e48425503898a14fa80fc517203d53fe253850aa9fb145c8b454fba9f62de42e08a7ca9f716f42dd8a6aa91f0b04a4754c38582486aa5ec2f90e02577c38d549b8a3a110caa392aea90b110c2a2438d871a31ba9a4d349103151f61f481d50c0151e6270853ca8bf144c88bc4c5222d50ce32190dca84348b44315403823a4dd2992c48b2649500632990dca7c3183c04f84df268d4f7e3298456a7b30c4cacd53c78a0e10da16fc2df23014f163218653176938be6e68d3d018238ba945c6d1251549c605683e124e14f0e056815ca75316f4153432f8d9e0cbc9d75369a27e4d1e28c82fd293509a628c9168839f09a401181cea60f08fc333474b813e1d2c278519989aa466295ac23b06a11fae3df87eaa5630bdc8f65271abb60572937c5bd0db9485e8b49217069949a62ff83f0a44b04bc9ef5221a162142a90cc7e32c4147f618592bca33b02b41f085190a5a0494181870102b657fc3ba84910fbd45ee3df914184760d3a882c621275d3e4605680ce9923147c8ea4c5f87c24f125b3c12f22f521b617e9044905b0ccca104769899e46721fbc69f15d1008e01182c107ed1d5e0388a748dc70bf4b0443f7813e183c11d93a880471d5c01183f70ed21b8a3f6c7e3227e4d1a3b4c51f23aa44243b4812f0e120fcc199861b05e2182c11f8ff9041242523e8c4d50a851da65b18abb0d3e41f4af888588eaf008c1fb86e30a3e03b41f9812f0e1214bc23280ef261a05423a5c0cf0eba1faa371c3f70dc61da416187570fa2135407b851f0a86111c3a58a5e8fa303dc28f8b6709aa150c22387ed16bd1d5e3b482bb0dc60fdc01180f70fa203b426a851f0a86111c07787570e962ad23e8c3f701da1da415d8023157e03bc3ab47698dc60fdc011812f01ee13348fe87690d6a135428f8543088e1d2c8a08b568ed347f437183f70a3e2d9c26a85430d3e111c90c8b5e8e9702b464846e387ee008c37182c3057628dc28f82c305620aec3b48a610fa2095409783f328f2037c0a8874b04f11f461618a688ed303b40778a370eaf04bc28f910502a11b8e1fb802323fa))))) (q (q (q (ReplayFast.packedGroup 6 0x436422e81cc8f9b131429f8819100a205c89f881522ae144c3e693e320fa536c56b417d8b6a0e8c14a84c50a4a144c29f8815102e20648ab913f100a1f5c0be96a101de539c41f93e320fa47e4566483f8d2a1214209840d039b40ec389905c82fb131429f8819100a205c89f881522ae144c09787cd27c641f4574817d039a182438b86f92ad22fb23e6c4c50a7e20648d1881522ae03dc34f923d0f3246dc51f47999032468cb1d46fd8822102421b45b5a7fe0e8e14a84c501ee14fc40a8819219a468c1d1923d0b6916de1bb93448747131429f88192346201440b913f102a455c14a851301ee0e8c91e86fd192e1a542db46fd898a14fc40a80f71032468c91e8805102e44fc8ab90cd0a26191c34f85b7a7c658e4540964114b116d62db946d26f629621dac0b5250d0e8e262853f1032468c3eb8805102a433414a80f70b6a48f41d1907d0b6d0e8e292869f074603bca7383b48b6b03dc262853f1032468c3eb8805102e44fc40a9157219a0a5428982c7247a0c7c1af82330f320a649f191f90dfa16d432394e714e916d6262853f10321f5c40291f910362124410875d2346205c85488150a26149436a845f08da47d492680e30b6a034c0889025191e40646ee966b080a04f4346850a8dfb03dc262853f1032468c91e8815219a03bc37e4799898a14fc40a80f71032468c91e87d7219a149434f864701de539cb058a4b106e29d22dbca3526ca291a2dac377219a03dc29283f30a5a02740a8811f0b36055c30180ad01560304333811b0b6a16dc36b837d10061f143e64761a0221d2681081fb1e55166e292859a8dfb037c41a864794a24d94548459b8a0e04f420f43b5ac160ed4550946d16250ed69b2937b15990e8e1d1946d26f62cba1d1caa726ca2ba21cfc513098a117c8fa924d100600bc2ba859b076a171c1be83158f8a20c2100c747101505f629284c50a7e206c4248817227e42a43cc851323ea493406f836b005e054404e8609047e1c5c33382010dfe1bf42de85b50b6e05f4a34818e852b131429f8819100a0e7c1a0853702aa0c5414a907d074622ac8848ad2874713141cf8709063a14fc40c8805052a1d2418a812f05e2518462a853304ba0e8c232852314de142c86186ad06ea17fc32343a3873e442426282950a7e2064402907d234603dc91e83a3147d1d2615886df0d621cc21d1c513098a14fc40b90a923ea117c14a8819100a1f5c8fc80f710421d7489f8815073e0c74390852d0e924ebc35886df0db6200c08885b52b9619748f380d10dfe02b40558633074620fa3a4c4c50a7e118e40d88492d8d0a5618a84c50a7e20648d180f7247a0d0429b815512420e7c18e9461049a0a5434a8315098a14fc40c91a301ee48f48848ad90a4629bc07782b121b244dc51c42958d3e03dc262853f1032468c40288150f4a4334296950d0d720aec3458461052a579c40f85b500d201ac3c487910ec2039423181211006055c056874895b31a7c262853f1032468c07b9626862b03dc262853f1032201440a811d219a0e7c0978709063a5184299852524220c54b09907d15b22b94232850b07ce2b749998ac9230609bca734ad98a4a04bc384831d28c23154299825d15b21194973850b0d5a0dd497b4ad9898a14fc40c88050fae47e483e80f7102e44fc40a811d219a144c18e8ac52c2a4ebcb6086b115b202b49ba815709da479ab0ac62126ea194c56c5613873e1c2418a84c50a7e20648d180f7247a14cc34a961325ce2a32b09d5cb0c4258f218ad2110a4a131429f8819234603dc91e8805102e42a4289839f025e1c2418e82f1039a0b4439083410d3e47d490f924d01be03841b58151013a290c262853f10362124410875d1032468c40b913f0f32144c304823f0cce080438b80cf0b6a16dc0be86ff17da1bf405580a90629572e262853f2a13206c424871ea9b302b49bb53278a465a8297bc3e92d394b9e292812f08ca5a8407790f709094846884839e8f63213c156439f81ee1ec41a084c50a6e055429f8819234648f41cf8921915629f21cfc921024a03dc262853f102a43340ab80a71032468c91e8513102e44fc40d88490fc646a418682ff0e020e7c3d8853724221c5c3038a3b0d9e5852908c0a7247a1a5434f92f70c0e4b9c3109613096210fc27a83df0a0e100404e80c124220542973c6072572198406292e684af039c12b52f79476325c53c49218a6e1ec497b834102aa248297bc0f7098a14fc40c91a3247a205c97b932729b62932993c0f7098a14fc40c91a3247a201440b87e3102a1e94289869f0d2e1a74993950d0d721a2c15d84610b6a542403580c1149a181c1ff836b29b14c9e34f8695146a0b1c5378a50a5ef03dc262853f1032468c91e88170fc62054866851302ae293427584f0873f1ec41cf84c50a7e205486688192346205c89f812501ee48f40ab80ad2c8629da64bc2c714dd0e7e1a0853702aa0e7c490c8ab16350e7e28984c50a7e20648d187d7100a205c89f8815023a0e7c49091f9160e2c2430392f72d65248607b923d0d3e572c2919326873f131429f88192346144c4028817227e205408e90cd0e420d041cf80ad162a536c34a869f2d9d0e7e07b815709da0e7c38b8607162a4cd49ba849523cd0e7e07b81570242048c0ae86950d3e1a5c34e96cf266a4dd41b683a1073e) (ReplayFast.packedGroup 6 0x41c41248319282e2054866811d22ae0dec3108645250d0dee12483192d0a1494937837b0a0a1114957863d06e642c430984170b0a1a021bdc31906f549be18c812f0a4a24041bdc81522ae04748668249282e5a14937837b250f4a1c07e907526ea2ef2943c11d219a536456f526fa4de455c86680fd20ea144c6268a9ca4df144c07b8c4d148923fe28984c728590dee40a853706f623fc25d948691ff20548ab90cd0a4a23fc83a82b71539240629883e7088a53fc95748ff90421d7440c91a3102a04748668af515be23fc4808ae70c5203dc99a862b015a0e84af48157022a20d4091812100d61a6c350928486f7455c08e90cd025e149407794e706f649bc07e9075177a4ccc5cc526f823a433456591b515bd49860f68f44a49b2fb407b84c50d6a4b84a3c522189660ab290ac0eb02a1484611d91b6a41f00f49ac51cf8ba6473a904c4a5055d0b7e2518f5905bd47d615882a8a3cf055429b817d02f5473e2e6856c8b6f1a542db51b7856a0c1c1a851418fc644fc9f051378c1e100204dc3eb0135442e2339428a187079c7c7502585fa1c6a73bc0f70582573a731c8211cbf1efcaca4e09857e49ba64bc4c525b5323ea138278981f107c20d83e708b52f468218fa703be3f6a574c513221d2b662cd8150949b067484d4a3b847e49824ebc18b2bd923a640b913f11cb144c3a048ab81ee303a3f6c50f08e51f2e235846904c51d8e40b913f0e831c043049666873f3154aa3438f85fa1824822429585ee45020cbc2fd224105f614a817d032e03dc94d85370682055432b88ab098a0e3c29f8819234648f4526438f8a6e0d040aa865711560e3c35a8741062e03dc29b834102aa22ac262852d058e58cc06f839f0586579a1cfc39f14f11d061c78317058e03bcb19438f81ee51b4262853f0fda20620cbc525052a1ad429b834102aa05f432b88ab098a0e3c09789d715b214fc37d91cd102a0bfc8ab96850e4618841bd852501de065cb50437b888a24841b992ae832f0274a7380f7098a14fc40c91a3247a1ad437d881522ae1c8c410875d219a11b4292929b28da065c262853f10421d7440c91a30fae205c89f851300e2582c069912103ea1c5a0cbc09d0a4a03dc47288e9158602b43148a3b02ae033c034806b02460484000873d0e8a1d043e587950f1e1d8c1bd81d1032e03945748411081a39dc0fa8e6e95d3398c72f82191c112b6607b86b5098a51b432b852d0a7e0e7c40c91a32c4d275e0be8295071e255c14a86b5098a14fc07b8819234648f4296817d0cae14dc1a0815511560e7c1c78317058e095c12a82eb054a20fc07589d694a3074c9074957858e03bc41f438f8a4a03dc94d946d0d6a14dc1a081550cae22ac262852d071e14fc1cf881510422a9c866811d0eba03bca738aa12c1a4ccc9ee939315490e3e07b86b50a6e0d040aa865711561314296853f073e20648d189570d6a1bec262853f102a455c391862101ee20648d1923d100a205c89f811d219a473417f8513253603bca738257058e14941248a51090a0a0c0c28371071d294634a87170db6180c2d98681088a292c9998a4e871f14948c38485094612941c782ad033a4f9a4abc0f7247a1ad490a439f898a14fc40c8805102e42a440a869f0db61b7c161839e9243119429883e7088a18f491049158a624822482c0ad09d3047486684ed09d24df241fc2550a4a1d7c13c827d014656f23ccd61f20211dc69c9815687ef0f9cace4295852a03dc29b834102aa05f432b88ab098a24541fb8ad72a1a0aeca0f853f16fa20fc5d343f7852a2454262853f102e42a449080f71032468c91e88210eba205408e90cd02fa1dc41fb94e70f32543453a47998a4a03dc566807126664f749c98ae087ef131429f8817215224841fb941f0f310fde09784c50a7e20843ae88192346201440b90a9102a433429280f7120a241c57483f7249a407c1bb8957022228ec5708a3f8a620f9c222863d2122184c308914c947702b49ee4957898a16d408d86dd159a019c2d9844f07ad248628984c501be03bcaf391f517a1245612b82c7052a03dc29b834102aa05f432b88ab063e2454a2e825521360bac0c3819d03a624844c6920f2c652486262853f1032468c91e88db003e028c075875e922b05f414a80f70a6e0d040aa8657115613143b8853f1032468c91e8a808ee305f414a80f7098a14fc40a8819219a468c91e877102ae049452c4771814e02b49c88a88852b0a5429b834102aa05f432b88ab0ee120fe4ab88188ee303dc2628643064e0924a12963d06be1ac41588771107e245c48a95e729e6596241fc4c50b6a14fc40c880523461b7c91e86950d3e29448c18a4a8ee303dc26281250ee214fc8d48819061a1fb68d1923d14751dc609280f7098a5a8c29f91a9102a206418690cd2346055c91e9560852b58c40bec537068205540be88ab052a1fb49a4877128da03dc262853f1032468cafc477181ee2bcca8682bb172e442c5e3877100de2a6a3f6c0f702fa0a54262853f1032468c3f68837247a4ffc52a47ed898a14fc40c91a301ee48f454d47cd87ce1104b5445b580e2473a1d1c0ad26f10736a73918301be52ea0bec3a3025e0a541a084c50a6e16d40be85130a7e205440b881922ae44fc40287cd0a465a84077809d039a4f8c83e87ed15ad073629b86952036)) (q (ReplayFast.packedGroup 6 0x205407b83f7161e24344888b0b0df60dbc39ec06f14950dbe22f8513098e03dc40d884910421d7440c91a3102e14941f9852d022a4a5407080e3015202ac39e83a1023e1f7c38f85eb06dd1dc629b845b26922c221fbc11d219a0e8c9998b0e82434b341d681550a6e05ec8668121120a049407b877126f6049407b95b302ae0bfc0568ae104920b2c1af4121a5ce0eb40348aa507ee41c422781550a6e05ec2eb811d219a03dc09091d9164e2a6c9ba4121898e20648d188172152048415882cb023601bc51a412189b2175c89886ef09621b1c34a83d302422a9a552c06902aa14dc0bd83ad154a1114627934980e24c7e03f8d649597128498f4aa58a4a2bd48ec90711596506c55252e789020eb2627cb1323b2313a8dac2cb27a1313ea0d8aa095eb04748668b13236a2c9a565c0f7023a43349999345149524160929157219a1c0c62743ad8a265a9c8f38acb0a2601a41d68af525ce4334482909d2d82029c3109349166e4b8ea848538920b479c29b94890a7e205c89f8513120a44ac3a08bce95972b2c966c81520e12b2e8f38069075a2bd497387cd219a2b2caa88817227e24149b288e5179d24168668acb166e4ca403f85e1120a295a57ac0ad20e22054866936d16764dc459b43ad80d214948f3937707ce11141d6959d0a2614dca44853d102a43349719329259a4a52565cb9926ca2c421d6d1e700d24ddc3e68acb02aa14dc0bd83ad15e94b8e9669348875b14c423285250a12319422282c704ae03bc4eb81510142028c00f83ad0c6e1a34387869104f92bd6aaa846507ce111431e8525122a04ec09e8419083a0dc430882c713ae5972565d2e3024a2bd486688152aa22b2c8cd8b9895eb4dec9b28af4a6ef01a429291e725ce41c440a90cd26da4d1452b536d815a4d2609280f702ad4ca60388b10a5cf2c94ac88bbca5c72ab447f8b3a8f5703f43d54f91815a3e4429f84e109ba121c0ad932919151fd624587f4a4bf138429c47f5815a1fd42164c0f86ee180c607523f8ca62a42912c0ad1f2214e417f88150e6e433408e91a58c424dda480c6411201398e18586fb1cc614fc24487251cbe220a8a6c15b02ba13b42494e638616398a7c8c5392546205241ec83d2b2938b63da95949b370c1caca46518ca210fa6bcc52502a2103423f4c558c261a1a54dc62104921a12420c0ad098614ec1ce88152a3604744204a9186664eba544c4ed28921eda51ec643271121de43b87b4947307dc6cd49058b7e35aa46cc5cf0de923568d2811491773cac1ad8f20916f0dd41b8841e907f1bec38e48279af2031c716472980e229ca2cfc2fd2b7d0b7e394849526d901a616f8068873f45f429f42df82aa14dc1a0817a82430ddc3f6406980d2131c07b81550a6e05ec18e9109025e1c24893852523ce50c416f853f102e206440d90a923462124289883f02a2037c91f8115073e209c23a859f06d60adc46a823f00e2048453992e3150d20fe289809d02aa14dc0bd84c70a7e20843ae8819234603dc884812f224e479c413859f098e03dc11f8f9107424f3c0678071150e029c84e8a728b3f20843ae88192346131c2cf8a44904f2bc454c836d80de0db21cfcae7279e2a3a16fc12f0e120c7417881d528c2097462a85250a66442c07782df25ce1ab41cf480ba2fa446429c84e124bd1eae35f90848e8b175c1eb464b898e579a2cfc06f0743149408a80df0c9605421bdd3a7110101a60aa853702f64ffc034406d80da038c08a406980d241c2090c4bb10421d7440b90a9102a047486680ad26ea210431286231f2203440ab83a1013a008409181210ebe1d1406f880b29150db615b811a80d30db426380f723ce14940aa853702f60dec41f8481059a20843ae8819234620548ab90cd06325a1403490750b3e16d403882b7022a2a6c06f875f0c970274a1b459f81ee20648d1812f0a4a167c08d9295056e029c544909d14e9167e033806f1512236c53a853107ce1364b6083a50882194432583db0baa4532034c4c723ce167c038851300d1167e07b88210eba20648d18525022a4a5406f80ab01521d7caf5859e80d3149407b84c70f5601a4b4488268f5720843ae881923462b743d58a3c904f20843ae8819234628e456487ab80de09144134069898e03dc40a90cd0a4a055c94a8957024604840358069117628e445b8a3d0e721cec84e96c108821eac3c48225058a4eda413c11501a6037c912459f8a4a046c08a82c501be1eac3af809d01a608fc47d88f715ca038c070873886db131c07b91e70a4a055429b817b06f620fc2408817227e205408e90cd015a24149a29375266a055c1b6859f074213840918121252a01ac9a48a9111b22a6c3a28623104e202e34d86a110154d26951811d219a0c4c1d18a42a52b03dc410875d1032468c40a90cd2d7a046a41fc815063220fc410875d1032468c07b84c700de046c08a82b101be0d7c3af823325294d160568815219a03dc4ab84e102ad20fe8ab90cd148a41d454e437b907e0dea97bc58f082d255e26380f710421d7440c91a3102a433403796bd189920fe0aa853702f60c5c097825505de1c2c17582c7054a095cb428249033a074ca0b883f12ae03ac00f85550d5e488a96dc6fb015a4b421bdc1550a6e05ec8f3837aa547047486680ad250f05740ad8497254549be07b815c86f7) (q (ReplayFast.packedGroup 6 0x1dfe3bf818ea6eb0034a264f2f9d7a385c0618d929cf3003400280769b2b54a4a9f81ff03d23652737c02d006239e272ece5d005a00c47374e5d9cba00bc79743d187a201fa9b9c00503254d9e2848170a6930acc54d534585665202999c5850bbd474626591d0a62301c49885329864a52a298cc105017a4c4e0948170a4c702b448e9262a60f4c643b14a8989c22a22946c6bf25193b0676e95251d813d7e0d481bb1ebd4bbe92f937308b94b9e6aa83b920654b8e1d383d8a59b006400580a4a52b005c00480a4a4bf136426b845ca4b700c43e2860b06f90fb61f6843ea43b197432f9068a3eb0f8430395070a71368ea9880ce989f313c6d151f3866a04d49979095096a532a8eec1412c39474e2ba881f06fa1f143c44c8f8afe5a4251cce8b03b23a82245cc8f14710f0624584970781423609a8709211a4622087c4cb092e043c1e051a5825255d28cbc5fd03ad1ebe29a812922150b7640a88210f5e1efc16e834d049a47d28b1c49910ed10b608e91570859453634f8942a1bb133416086de82d304a4a70935902d1427626b8f918a3e150a6d1ce871d12071c7484d97825205b2647cc8f1b2e07b40f78de69b2f323c6e481f92a9d323e0fd81fd03e2370a51ccc8f1472365c0ff954e947307d451c4c8f9e3a368c0f98f34989f313c0de81b91d8d313e75b81c11d5d310e2d693ca852f1afc14b484d823a4334b5544299086213408e917d0a7214fc26e84870851123629485112749109624684250fbd303e3678736885b10bc216849526252f0e3428683176716042ef47f582ea4d42218c91d102a497c3fa415b82ba056c24b849909d613b421891d30e552c8e28f81790a8d2c7e0ba907695eb00842b883f915c30ee41be4aa5861247a4a284a9b860247ca527c247245e14e251acc8f04f9289e34f912093bf4774a2849b3824a0c0c0ad4937861624da4d8d13d219a1ed414a49a9a31a43724abc5d50b9e463249bd157219a4532499cb050c4e2c0248ec11d219a536248cc24128391fd629c853f09ba1fd242dc0ad219a047495182ff234a1cd21c3d2a3102a3e421b7c0010a6e05540bd836f0d8650241c34841825e56923f6d58f13bd1f3e26c885a8f9b0c9ca1847b389761fb23b8c4c513511d8e25e953a8ccf0aec92d463386e654da2f3c4cd27d10ede07d83b688c712fca0543c3897a4bba1d6c4c124390e1e1d681550a6e05ec1b780010d860f0c034846309b20e1cad982ff01ee04940ab80ad0a2614e440b881b227e21242f382cb0dea16cc2ea835f05961b0c39a864f0e62083c152818b231a591c4c945e78a261d04b5d43878d860e1c2898539103621241938b230d865b1c39a4463878600041b786c302aa14dc0bd80f700d2118c0928157015a14dc22d85130a72205c89f93490bcd17aeb3a84188bcf144c3a08b8288c70e1c1938b230e6a0fde289862125c50f0e0aa853702f600041b783a18d86289a1c3c0f7015a055c0ae84e105fe14e439a88150c42500a1b7c4c701ee0dbc09283870742427405391968743479c000836f075a049426380f702aa4decad9815707420bfc05690cb15be144c367853d08c61cd21c3c36f0002479c1c383ad07ce049407b95b302ae0bfc05396cc870f049407b8537075a055c1d080ad070d0eb686692cc874304949bd8157015a251c56f438788b64d245c2436f898e000403491e70a260dbcb5f938b098e03dc59280ad02ba14f417f8815023a4dd431087350d9e2ab49e78a5686df03dc00081550a6e05ec03491e716224ca429d884110422c943ae83e72d462cdc1b7823f01a10dbe05383272d9904861888125015a310c8b1951a816b125439540ab86de41e2000c3ad024202d40009591024a03dc24080ab20e220548668157015a029c84e8bb306df143c3b140ab978e41e440a90cd02ae029c056909d177500061d68121016a120400080a9898e01b6474853e8003049407b84c72b2214fc40a90cd02ae02ac05488192346205c89f83f3178e2e5c4d889b30a1e01c4036811501c2000407b845f024a43340ab80a9015a1c045e187b30bce599a05ac121075a01a429283a1016a41c41b78b2f0a1e0f0c593909d014e0e1a1e1c0ad0a1e0e1e4ab8a5886df01a429287cd164e4d1452c40b591fe131c07b83c302aa14dc0bd80690a7e2054866915706de4274b6080a70c42055c27687230d62205486680f7213a029c0ae82ff02ae138422083a52d82131c26c8525252a255c03383d506e20e1c51a88bf059602d411287b086df01a4263853f102a0474866852507ee0e8c58f8919123a17ac37d836e8bd701bc52743f796464d1452a43c380d21f34a7380df098e03dc29f88151032433408e91a3022a01bc52a83a3149d0e8609080690a4a14b483888151032208440d91a30eba212497383a1126e24cc5978b3916262bd407b84c708be143c038842300da045406f80e1252a02a4055873b107208fc3048c0301a64c1c2cc8633013a1bfc2f58151023e1f3a1d0c069024241c4973881501ee0fdc3b88a9b0a4a131c0389295014e20541f390cd10362124410875d1032468c3eb8817227e455c37d8647077a03dc2638071022a01a429b83a108e20f0a323c39b092a4d9c21f43c38df6144c574871703fe07d406943a180e203dc2928b2b0c8e0e8412285bf027a0f0c60786669537) (ReplayFast.packedGroup 6 0xf724c5c3411316574c0ba932f1431262e5d5898b2a05120e86a8482931720648d1898b01be2b5a4c5c81923461f5c4028b5505822a045d3898b0a462df403891d125d24c92540c81923462d5440282c1150248f49b7c49928a52b5e5aa82c1022601bc540498b81de20644028b550a6e436488686950b1e41f486e8ad70d6212544c5928b82f6574a4c5c52309a2119440b913f102a04744c6898b0a6a04a40828337251649d40b88b9f014e10ac26e83df0a1642c48b48b1ca65f03dc1608a812bbe48d491e508589aa506a333c0fb0ccd0d2e91a834aa0a3358c1dc9050891f12442479084a6471df444187790fe602b49b7531189aa111ca1793aa892721ec3ba8703092644f2943c7ef0eea4a1a93ec4d9264546ee244811aa34f4be403c8033029545ee03880caa2cb4b0425b5141824a0be40ac43ff813e183c1ff511387c2588276fc6c328161bb26c6c2b51535313625f8c3f8d3e1ad493e4af3860e0c345804af1a7ea547a575c6c3265d2b96361933095bb52e4b654ad380f2359208ac24101a1043e97480df0226045436c810e95930ecc1bc8d8d273e3b7a55dcda30a712aae1bc967a94df0d2c8899178948741dc10890b493b701c406948fd81ee0b04ae648fb81de435a47bc0ef1af11eb616095de858b0b14521475ba11a365a26fd141102d0b161628abb05fa137a271d1a322c9137e1628abb0482137c55584e315d60af403783530f72468c08980df0eb62b94260811b07e203dc0ba89da8eb70b1455d8241057a092c24082cf1f8d138e1628abb048241c441087bf057a0d4a26fc2c515760be426f84e30606276c0ba8aeb0a26131c29e88210f7e290c35dc2bd2375138e26f82c515760be4271817515d6144c263853d22f62082271c4e313b5153607b82bd2111138e09282c515760be407b823b02b1137e16295d315750f8e3ad87bc858b054c4ed82c505fe0f8c57984df0efa220c2718aeb22764af457844dfa6ca137a271c2c505fe054c4ed91a9024a137e18c8aaa87c70c9c162c4df15a60b14575817924da4c4456442c582a6276c07b84c70a7e20648d182c52bf22bc2162c2c507c62bca26fc15313b655841628af3068214dc1538af107c71b0c39a865309bd0b160a989db189a05e4575836f15a641bc410875d187e1bec0a989db189a05e4575836f15a6144483788192346205c3f1881522ae0474866834101ee479c57888fd098e14b447d88f7289a5ab40ab8add014e186c307809f226e536c1ff83df09c60f8c34a857d0c8e200c53786bb0d7a2b94ad2854d08e21eb48d38e69022a0714162544d82a6276c626817915d60dbc569906f0a22205c3f184eb2c413136390815313b603dc6268aeb22762bc40e7962b15a649b45649265148531360a989db01ee131c289853f225620644108aab23461d746268ad30a4a563c8f74c4d8a6e054c4ed80f706820a9c57888fd06ba30fe1198a43013e58d247ec2b1189a555247cc5850dd9137e0a989db15ba02b407b913b224e4e4c5758aab0c42131c092951c82a723f447c832502a62b94a2e8aeb02e641dc26385130a7e205c3f1913f289a4b0407594d30292186c569809d0c1e396426f8c3f0e2d5136192817320ee03cc6cb945d011653840a485252b49054e0b98523289a054aad2caeb15a641bc40c91a3098e563e06f811500de290aa2ec12911f223f4192945caad304a418d945caac32bac89d81cf15e1555652182cb14c9553e26c83daaa8f062c0c382a495c315d4570553f826a1c2419a82f0aa7754ec77e81b71ac154ee0c681c31ac13ebe0cc955b0b89390e18580f724e1339e67383b91c8534ae7d783b91a5554e674f8eb103c23a1aa9bd1e7039d1cde19e80bd0e6e1414284843f096605c289ac5170d3e44d2a98c32306be083cb315259a4b214f287ed0d30bea43f40eb518388b2460c22d5145856a4512a94c18b03120bd2a92c12926d5546e5a889fd039e2dbaa84c23b046e08fc53254ff9b0a030467b45e3a9fe178aa83c5192c4153fe0e794faa9e706ac3bf54ed811a142aa6cc54f2cdd08b60c3818904594b2e208861aa2ab0cb48aa4f159e2a525c9658f829e2b3c5479a81df1e11532e8088f3b034e3dc2844c06f09824224ad954c7800e098aa5dd0490db240faa5ac1bf03663bea1e1c3790785529e1ce80ad294d19be337940aa95305dca63548b89921f5c8d192310dae4742a43c6270df64ae4421811d22ae432424a8722a8bb05dc28f945ca90b131c8e651dd8a3a52120b5c13502d6365c07591dd2a72053c04994f0a9030c6c0b98360a8f30e7c439546d864a58b2a34c32902e604a4a5a945d829a5136a70944981d64772a1bc4c32c864294a88543188964b3aa16d2d30ad950a60ba914aa84f1c0c9f3541d89ae506e28f81750a8d502e88f870527114ec628984c727624d22a04d1e72ba5500e0828b1ea7df0cc41775319866e4c629f4c0fb0576045a9f3c2b322894f7635a82c1228d4f468228f3b279707947d453b78c2615b27a0c4c3073a3d029d7c6a90b021bba246d511091a20529d3c36b27dd0d16b4383452d163b0a9d2c31903ad4e4e3618734a30b53b42429185082613449b143978b0a0e5a1e4c3c907211e2e23890f50f161a8a9c8ce952d023b5a9c5ced303c23a9a9bec1eb1d414de603181a300c212da9bbc1fb1d71)))) (q (q (ReplayFast.packedGroup 6 0x263c28b910f107e1a7c4ca869b09ae0dc400580130a3e18244c991d5225225ac03c897f00e20de46af46bd86e23c6c34d46a189f6252415e88ca8d3713ec4a4888706d2158c2b38991098e41ec4cb85130a7e1bec40a8817103220848ab913f100a1f5c3df945111de518c4c7924d114a59044ca86c722aa587448f870f09b20c1417c916912d64734393834d069e20fc350869b092a1af415e85e50cb620243d788310a4a171491c897eac830b0435a9452a49b41ec4cb84fb12922644263853f102a455ca2888ef06162414926891f132a0954164832b21360bac465963b84060bf415e82351f8d518e83d899709f625244c89463114a0c2c92684811329518e27d89492b5641ec4cb8991098e14fc40a915728a223bc41087bf020a518c3d68994a8c7134c36395a8a7bb0bdc9ee507ba8c613ec4a4907b132a0b044c884c706e2144c29f8817104244fc3df963b123e2a6c8b488ef0d2a1a7c984898f09ee5b12b1dc7092406148c4c7941f221223baa31d07b132a264427d89492812229283dc9912c822294b1d891f0e121b0c29984fb1292131c289853f102a205c86687e3025e442c2918525131e25fc88488ef2b7a0acc83d946309b213ac4b588d106f2591638983faac832644b1d8ae5123d58ee36184fb1292131cb1d88a50a7e4ec441088ef0eba0414b0e833b09b225ac98980a71232232ab1dc4fb1292049418191a8a663442499895bcac73263cb16d4530d3e2164b10d13f29f9480e29a81352215469634f85132cb513eeb1689912c42265427d91a52af258b44c89621132a13ec8d2812f2406037c0a4814d0a4a4b32901d621132a263cb168c0113214696b108995240623bc35c82bb2c7622940b991a5131e1decb1c563ba40623bc48f830d024a58b48d48990ac7358842b385550d5e480c00e8263001658d60c98280ac5b58844ca83711e36263c34f85670aaa1abc28f817900161574009946712d6232c2ef807d0b8201d46b45203a4062644163891f2c4226548e284fb114a03dc94d9645132d480e48f91c5114a480cb108995064620dc4cb56278a5e135cad456218902263c89d8991059a588448f9127132e589c452915b11de0c5c8e380692c66037c41a86952875589eb10891f2aab0b34a40538ba7165552b10c481131e44ec4c8850f09760b343809621114a47140b988ef2c4e265c35f830f28ad589e1948360ac4344ec4c881252c4259c44775621a2762644ac889970902263c28782cd06460d841b7897f20de205c89f83a10e82264ab0fc6c72c3b14d408295a889f705f40b988a4896f140427d84b6a463130c9184da39b4614f2b0ac3031671584e28e85428f8f03dc3e3560d8f3e3b122b9c57307723a82b05c4d70dd957e610e835eabdb14940a755eb818638f2a7ac4f5087d4e1e0208192a4934e1c9184cc78186331a215c39d06f20f84b3d924908554a7e263929ea44749149115235894a0c9458f510381f6440a129c2530f71489e1a891cba46a4742881c07109960acc271c4e302352186123830905be489a42fc39d0c4e53d498043c180e216ec8e5885f10c242fc88183c0a61f5a6c98755e98a16101498655cd8586352a455c0df1155480e0bc9202852f03f49fd8296a2e30de48b855018d561da216fd157023a189c16f53238616056e3139323015a056a8d5c0fb235547a637d82f9060a47a29e0c0bd2af54c8605382ff1b2d47a68f48726a60b4c841f086272782521c43f80c3260950d616391c6a6b70e7431380ad286a4f5a8d8d5010fba139c9eb4fc9899646c27b1c4cb26b93d5e053842a988702b41ce80f726b647423e3c4cb00e24d2a24dc45f093508b60088017017e08b21ddc7c718850bd625e8379073a0eea176c2ed05e9180627b86009dfb1b142e586f4837306e47e48f63034a3c920dcc1b91e3206b477e41b9834e06e47ab55cb83aa0bd2aa0d54104c60a0c003819295c3009c5704c558ba63152adec013003a0424ad4434b85660d2c8e855b5a96a347aa02c6c327265014398525780ea495a3eac3790fa956960218392ab1f131c9a9c0fb06d9248629089208f9b0ca43e680810a124d4aa5bc249296d05a609494e102d200ec0a643c38a2a0f0aaaec06f024a59a2983c0df26891a36038930684ff1a34387869104fd0e562068394854712dc151949eaab716740db85c72ab6434287bc03f21ee4c3239cc1810112012c39c5539901e18c2754c1b71d5143d6019961a9d5316741dc80270af2474c40f860b2ab93a1674281e91dad3a8601790f49d0b54e474286031b0643a475487131d41558602a8076aabf06ac2ce804f2abd3ebe2ce804f1f5d4df606a95b49b074df46c48d8303d23642aaace851d2607a474550d988e23b8a1cac03f072a4364428538ba71654e60fd9698991f323c418551f8b3a3ebaa8ed51d1d0a07e4750551d83ce078c74554b984e20522a2ec6770c35513633c861aa7eb3a940f38ed0a6fb4df475381e71da54df60ff937c947328e474fce9f27ea07cc0ee8ea0a7eb36240ed8d829d3f28e474f8d8503ce3ac2974c5610c3928e656b92e92a72076c51c532f876601e2974cad71d3e3a140f68ea095af56ec540ca8115ae3a9c0ed8ed295af07d40ef8ea095033a7c75c81e91d611f6e07b84cd058216ec03887db23a1094e35c825287830f048e843dda72a) (q (ReplayFast.packedGroup 6 0xca40844167816a1b0c29984d92b52126c3ef837306e2004c005807707aa11641ec85b309f6048431083270e6213dc07982d102ce0d244588889048a10a43324349898e0494b52416786e20dd42b1855d0026587c0d1816711a64f3416241678852199433082330c06059c20f90ff0451048605a86c30fbe01d416884fb0016159c00e801312aa048419494b3272614241a4826300ee23d42ae8013119e068c0378d251ab60a3469f449b89b20dc400583730bae55841ec442787421a821a4c2cb27c904863618533294a22b407b8125015a055c3bc88490fe6048416592ab12ee1364a2c86f5134a233c2d9926a824322b407b812511ea56f418684d9294e25da05ac7df09f6126c05a851322560d240908427114247141bd88ec884f0d243ef84fb093602d4289912b0ace0b442b1870f0e06002c00e8019002614943d7853906f6205c446913f084e516447288b0884f13ec29287af0a7220643eb88150026006405f837100160dd42338079113a01c491888d11a0e35942138be50a15109e08f84270cd6166a468c89d09f60dc42b1855d0caa22c422d862720a10d2609084fb016a01d43ef849b05a2158c2b389410e1e144c895897f112d048605a84fb0a2201d41a48539102a455c3ef849b098e048444b83f30016004c92888e32c3e136403b88c508aa01bc6b24349816a13ec3ef849b0a220f841a488d1098e14e409088151162455c9288153a38a054a468c2cd07e613ec05a87df0936002c00988d10dde01dc2eb8455131d26460398d64931f144426381211aca2644038889c91a313ec05a851107e61f7c24d87030d2a1aac2478455131e23444c8c1731dcd263e09288c891a31444454889d0e57131c468442589f6158c2ae86570c4e195422c905e816b1f7c395807512aa0b3427d849b016a05cc1928360816b1f7c03a895509f6002c00c8013017e22b4056959b084a23d405a89a528b201e434d8976816b02b438180b48e57145c2408998893726ac16885630ace12044cf9079102a4334387849b131a14943d7936d1169126e83c88170fc6143c88944258d7e03dc18881250e0614a49b287750efa220c39584250902346c24d899892ff14943d7496b8d86528a4a4cc491b29247e0d1823086f70dec92844278a522f8c67784271add23be10987308fbf01d43ef913b283a225a3efc4fb0fbe049438088cb8a32232607b95fe8fbf055403a84fb0016006400980ad017e232489d909300f21f7a464d13b12811f7e49f869b80e233ba05ac77d11061de43f98627062202d421744938e1e147c3d742f5860a0bd2247c37106e613642eb8c3507b10e7e85f967a85bb114c616407580ea0b7434d830505f21c049f388cb091e0e7c15e8493024a46a44674493873e0af4444439f860a0be438095d1069a451c45687bd09120e7a247c46705a201d429784fb0a3e319408f82dd0d360be438085290016004c46483e10a32123c444807700de3552247c3050926123c3ef48c980ea13ec16e88c90d35232e005801d0032004c465888d0d62578a464c6bd01e623bc45095d1057a2322477c8ef1233135c89448ef91de22c4313824723d123be18289b08d3722d4ae882bd11b50b762b3807505a2158c38782f909f61ebc286851f0a46149468d82dd1356267c4c693b10a7e241c410961f0eba136434d897d1826457c96281111e810b7627d80750ace0b442b1870f0f5e148c28f852505f21c041b8830505ba26644c293e711ea587c26c897706f20cdc81342dd860a159c16885630e1e1ebc291851f1a36149417c87010a7e4ec48e688170d62125489f82dd2c8623b216ec105102a0474094833705ba05c42758f5690e303ec9dd92508d3704a417f8301120e0414b0f817109b2029c4be891911b50bd638186270e4d01d634d807509f6006400980bf05f251ca03ac6c30d36232c27d8075115a135c3618481059222a49cd86f50a2e1a542d994fd10e2212447788b1226244a444e82f5114123be123866506721884b3140758d86232c26385130a7e205c89f91690d2a0b2491586c311960dc428984c70a7e205c89f91690d2a330445482c91032468c299800b002656a426c889d1112555c15e80751a8a11c408948cb8016007400c80130212589c465888d276222b2465c2f90606049490d91a9056623d2350c45b1ac91a6e2b18555110e185c350941d09f61a6c361833d110e232c439917d11de41e447a48ef89821b0c27d81052c3a4c4c26c80a708b614fc4528977130a01c421548cb8a2e0be4380871d0e8232e416288a52c3a136422d48a586e20dd42928416910f1b0c04046a189f61a6c159941d2762145c3618a9b0f6e44fc3a0808113491a6ea0e869b1332346c36193b10a7e23c440a81052c3a441c19d811d09b21424b31896f02e21884956469b89a63d6227dc6a1132e1a6c44389950a5e135c3619331123e589c07984fb12920dc4a0d88a52b7a44f43ba913f1e360b244c792410d2a53f2443c6a1132e1a6c27d894906e20b0446588a5110e247c0ba952511de1ae478d9638910f1a844cb88870d35232e27d894905821a844cb869b2ba2247c443c709107f14bc28f812f22151af636396268d431a6c27d89490d421af44c7883f10d221bc43a9157100a1efca28964111de265436384d72c3a229418592b4907f13ec4a482fd0d7a) (ReplayFast.packedGroup 6 0x326c4544629824e219c38d842f024203d403a85670aaa26944568247020a1eb416084d12b8226644d5833b0d5e4c4cb31869f042a3ff2093c71b085e03d427d8127015a26cc86687b526be3634162412790ce1c6c217812101ea002c00e80190026049c162888d11ea05d4936824711da0b04aeb412790ce1c6c217812101ea0dc435c82b5024e22c44d2817524da261c78d85190c52266a093c0f5024210bc4338301056a1ae4af287b9100a468c32e90850e3a514c25c81268cbb0dc41b988ad09aa1a2c32e84608e371c6c433c0f52c1210ba3fac4c50fbf580429f471b8242199438d87ad09a2266407a842f0582145cb25922d10e9153609087ad09a2266407a88ad0a9a233a3d6c0f5085e0b0427d801900264ac44d585330d9e5874ad488ad02f602fc18180ad1c1e0a7c709471b885e048407a871b0cca23d416087ac8c5318a4b2547ad899a1c7635c83711b1a1ee440286c928a61a543b889988e3710bc07a84c50e3a14fc40b913f0e020be4289964b0e361a54248477189a251d238ecd8d0f7a45f4a81469989ee50ca332c37100160dcc00984d508a603e232ec067263918a64359452885f01d407a842f134e0484330899d20f220843df82f92bb60af446b442f81ea01d409084fb0cc2267428b842f10d221d486687bf22f222cc0ba934f2692240a217c51f05f21c041b883750e3a180c2178699089a105a217c1750fea49b44d794ad13110d26456815f839e2612090c15f00ea048407a83490c5210bc2b3855502be01d407a812106921abca22865d186231ac4cc465d80ea03d4090815f069218a43b8806c8c5326bc4d2899b20f21a7cb108816869301d41a48979135e2694289876b11a50d2603a8349085f269c4bd88e92aa10d2603a944506e2148c38082f901de121434a8349224230c21a4c2f7207d0a563f190a282bf14bc16884670a3e0a540af82f5825231920afc295024203d403a84fb02be22c44d789b526fe220488c959a82bf0a5407a807509f6057c4bd89b711660e7417a862710fe1fcc056842e82bf0a5407a84fb02be227445a937f0c4e21f443f87d70fe621241a4415f81ea048414a807509f618a4264815e8c5325f49bf888122324d9214ac0f500ea0a544bd84cd084e25bca50869f29fa227443781752a4a201436488ea852b048407a8075288a002c0098079052a05d49a7833d00e2340c67e8301058a16ec48142958016004c03c8075288a13ec2b38555084e3184357815f116622c445480710b761a7c6b4415fa2f21de43ac80f7024a0c0c03880ad294e421c9a580d10cba26ba090c0f500ea13ec00c801302be0a543148121017e1992391c0ad1ca919962b38555084e1abc630800b002601e41b88665116618ac03880f7015a1144673934a8ccb002c0098079294222a4038869f1ae118a628f84fb00ea0b442b18567084e1c3c3d786650d320be431446999312467445946658a3e0b44233852f18ca0dc41ba8451083204f4ae94629a98622d431488a88c570e744c480b5116518a61829134852b057c07a807512f60a54a50889c852b01d44bd8175269e23ac1808295067a3b7214ac51f0f5e1be44be82f72289057e07a815f12ee01d44bd82f90e020dc489086950d3e059c4b7415f82be50dc14a45b982ce22a2248c37102ce23c21b4c10526250a560af80f500ea0a54aa88817227e1c0417c851306d10a5607a815f09220bdc16885630032075c27d84c300ea14fc40c88210fae1efc14a85b904660d3c4a38301120648cc45e45b98c861574009822b128e068a14ac2ff0529124616882f70ac600640eb852506e2119c6528fa92076319476b813d0b3637ac33c81dd1fb912367d48fdd03be41121b4c71b0d2a0dc44c4869f1306059e077950482bf01d427d80f5134e057c3dc87d72466233a0afc7ad134d049e7ac899881f301dc1ea40f580ea257427d816712aa19944af815f0d6a1c0c26288c5110a0dc41b4800b06e6004c03b82c300de540c40a881922ae20143eb91a30e461b7c3709233247a044c31586290b6616e449f849101f203d46b283d9089e13444a0894d091a1a6407181272509199603a895d02ce255426284fb0fbe14d446283730a2614f440c88050fae48cc49f82c327e24f3c079849911c61b3c85794531299059e33288c500de01d44ae82c30026002c03b87df0aba15540b381752a4a256c2ed82cf0b7a351a332c6650fbf231403a895d09f6225c05686a1899a0b0caae466585a2124e2b18567092519862688f588937301413b8c6e884f133c7ac415f89f6256c03a895d12be1c0c3139301110245f40af950312a9057e4ad84fb00ea25744af86270e064c0443e87d710fe1fcc4248349127e220488c8427092e126c0928311015a057a24dc4fb00ea25744af86270e064c0443e87d710fe1fcc4248349127e421444b4427a19210bc4a080ad24da05d444b4349899216ec1ce924882cf002c009851f23aa24fc03c807102ce25042288d6482cf13ec28f91d5127e0e7405a889702435464a0d40b5824a03dcaee407580ea1f7c05a812102ce144c27d853910421d74005801300ee2314037886711c635944a3895b08b6091426c80d12c3e02b444b416782ce02d43ef800b002601e4213832980e201bc4634167816a1b0c29984d92b520ca416681668653007400996af0e6a))) (q (ReplayFast.packedGroup 6 0x3d41d1832909b21c74b0f862b098e13ec2b1855d0aaa14941bd87af02e6195437c853f102a455c30b87cd0c1241a4822862705fa257a3e6c2c5136a454c4ad462b86521c7429287af074615542b186171dae3bc474281f505ca0ba4a908ebc8653004c00c80bf09f6002c31580790f9a2094056832919b120969d6889c8f9b002c009807907460dec29b806902f622740389415116a13ec2b1855d0caa116c45886271ac518ae1d1837b09f61c743158069116a22c4313842906f601a445a877d8c4e1c7a315c56307460dec38e8013003202fc27d800b0aaa18ac05686171c2a38440fd81931c1518ae45a88b10c4e10a438f43a380da13ec1b8837508ce15543be892d0f5a244c83888151032433408e91a30f9a224c056843101ee0e8c31593d71272242c08f84e10a661494123850b15760274412841e8f9b1364b0f88e12b1e23023d6c5370766116c1d9800b002601c4569477d80da13ec005846700261c7448985250efa242c03c80710f5a14d409481730f9a31923d6c06d09f6006400980bf112602b41b78cd88efb1c74489823b0efa41c440a811d219a0e7499a87ad0252224a3d6c4c326ba224c40c882123461d747e493452d6e03cc94788e08efb1c744898525073a0dc423380df0b72248c83c8815219a0474ad59335112604a44438c648e3b113c616462b8c42189c4b589388b731484611437b8e1214cc1ba8467025e4f52093c09d264d03d607a806d126213ec097812706f6029c05694a911650dee0368931024e0c6407a883f0e1226dc0bc812f286a240c00c801306f602fc83b854d894a506a1bdd4a911660c4c709412781ea01b449884fb12ba20fc38489b7084e2674260851f025e049c4598175237e240c15991aa824f02b407b830b022b05748668e2c81eb01b449889a701ea22cc09a8115014e483448183312af605c425a85130a7220548ab817312ba1dbca2889b6822b03d4459806d1262269c289853910421d7408a895d026a05cc8b08903279e235a08ac8d700de045207ac4fb00da24c400c801302aa02fc4d380ad02aa03d40bd8e1681eb10c407a89b7015a189c4d782490016004c46b807700de08dc67040f5825e14cc384910b0a1a149429c898900eb205c1f0921880db01b407a8075024e269c28985b90a9a22cc8e2817312061f341bd89b68a9b16e40368075024e269c07a81250a2644ac8d489b7061a15322dcc06d00ea049c4d380a9135d049e07a817900da01d427d800b0032004c09385b924da25ec3159191116601e405f8071015a3362315c4fb00ea01b409389af01ea05e42dc926d12f6147c29782d10ac6159c23389b70e1e31943d7811f116603dc9ad45b980ea01b407a8427133a05e428f85630aaa262430a89af0c0e0dc4a3393c912f5049e07a81790a3e01b403a84fb024e4754a35862b12f51536b18890289bb1a7c4cc406d81ea01d416884fb00da13742a6817928d64b3428f81790ace155421386af0cca13342ae80130e3a0d9c0a482710bbe0b1c85e81a30b711c7628f81790a92002c2b180190aaa19e40eb819312911b7607b90888b73002c00980790502208c06f935d118d15362dc806d01ea137441b89ab0a9a055427d8019002602fc05683271c8116e603686dd09f5137603684fb0b72137436e89a489bb13ec26e806d0dbb540c40a90cd26d913762dc84dd0b7a233a26ec06d09f64db42dc84cd00da01d41b885670aaa1ddc40287d709ba1a5435792c3221a47e44bb44dd8ef21fcc3bb87d7100a1dd485481cf130a1494266815509f60064009871b0db61b7424a80bf015a47e47248e4f191625dc1e7918309ba33b49a089988e370dc434f96c51331197605f80ad1c2d18ce31985bb0b82234a319c9790b7a231a2dcc0f500ea109c2b385550d5e01f42dc46298d3e267a2edc69f133501f621381790a3e002c009946700fa47ea2dcc0f502f20bec76a454d861a58c447a435d9d0a3852036c35d00da03d403a82fb0b7222b40bc946b0a9a22822dcc70106e2448434a869f0b7115361b8800b0ace15540098665084e227403c88a90d5e0de4038869f1ab913be06f80ef180222a21aec06d01ea049c124817329ca05cc8e281290a6a0b442338c650e02143429184cd064a0d7415884ef0a9a23d44cc830f187d15362a6830f234a23c22a6c6b528ad13be48389ab283e267a217cfa11f0e07b478642f582e651b2093c0f5024348d4a0d406d81ea0b44233806d0a5e147c090919105e9048603a80f500da109c2b38555116222a4357869f02422274a2285bb20cd04860bc871c80db048445688b1098a01b2090c0750aaa15742ed80f5024e0b648c7812106820dc4005801300ee533422d88a5085e32e482c442fa9f64ea431942d98ac6155430b412781ea4714168801d0ace098c0b981290a6a158c233855518ca149430a81271b2e0d8c1038cb905b1049e19280f4824303d40b9951481eb219c38d842f024203d427d81270c520554181854d015a26cc3be888326fe0494181852906e20dcc26a935f136a1b3c266908701ee523c03380df07aa3014226899b130e117c28a83e109de1be49954629824e1c6c217812100ea18a432e934f0e3b49b445088b10ac6159c2aa84270d5e1854454869f27e5197609086290e3610bc03a81752126228445885630ace155421386af0c2a) (q (ReplayFast.packedGroup 6 0x1d403685b90a260b0426283710a7a496440c80df100a468c88685af26de248a0cbc90b0582244caa8881923461f5c402839d098a01c42da83bd02264c9423889230a46043a093c07505ba065c277895f0d6a1bec2898135098a3d6425284d1127e14eca2b882105fe1d740b880a7024e45ea277c19705ba01d47ac852309a213bc35a84c50a7e2064402852306e2437434a96c489df13144be853f058216d4038881909321f5c8d1810f28bd065e0cb960900e9065e03a81970d6a159c36a85550d5e2534287869f1802445ca0f80df05624724471419789de01d416e895f0c52480c37c819700e913be16e852509de01d426286bd2a22205c89f850d0df6581c9a3894c8d7b01d4292894113061bec34f819689df257c4c68075098a544440b913f0c521b8a216c32d22cd0ca634f896e85bb47cca9f411591da507c4c140f380ea03cc0368893003a002c0098019115a045444686d5065210b427782dc885b159c2aa86af1eb255e488e817a8653144c262853d102a455c12a910923ee4afc45a42dd8daa0dc42b3848504aa47bc51a82c702f5045628984c50a7a20644028371243e41f4454869502cd03d612a82c7146903ce21380f3112e01d4036889311521a7c28b883f0df21c2445a86b50582514c42c913f204903ce036889300ea109c28f8179115247bc3a684bf01be22d43fc86b505fe51bc158836080eb03d403a913b01e60ca4036889300ea13ec07a8563022a1f342ae8655116a22c444b862705fa22c42b185550c2e1824820411585ba227448c88a106e2002c009807900e2357c1bc8b67115103ce07981150d7a10b43e6895e8d7b10b442d84fb01e602b40098329003202fc03a80f506e21af448c82dd127e3054722485b81e603d403a832909f60dc400c8013180a037c05f80ad0d7a0b747b1893e8d7b1c8427d85630aba256c32a86271ca510b607a913b00e9045607980f500ea01b489d890a81e703d403684fb085a03cc08a89390d7a251c49646bd8d8e02b4123885b0eaa03442dcc06f1181045607980f500ea10b419484fb0ac600642aa8013022a195c3e680bf015a16e44c686150c0e39422dcc00b002614742dc844d12fa1a6e03c869a8b730dc41ba85630aaa185c20b4115a21226d416e897d11b60af462140f3861601d407a842d0d7a03cc27d80ad022910b607a807500da13ec005801d0032004c21688e10b7258643e69323120d1f363ec80f48b7316e441689068b73246447682dd11d60e74721442d80ea0ca407a806d085a16e449c83070a5e119ca2888812232147c632811f253116e626b852f0d8656f2216c0f50fb203d403a84fb085a0acc18380fd015a310c0ae897d219a0b743da95e5136910b6a28888122320c1c07e93c309f501d603a806d124e10b44d5833300ea01b449380f5085a2bac4d5442d80ea0ca445684fb0b7210b44d2871d923a0db2216c075085a25540368927063203d403a842d12aa01b44938329115a13ec00c8013017e02b40058013283223d403b88cf062601bc67245b980ea10b44aa806d124e0ca407a84fb0032004c3108627134a0c642dc8249017e08ba216c075065201b449380f509f610b412a82c90656426c175963b119d10b645692db11e90ca61948075085a01b449380f515ca26ac37d915511ea18ae17e93e6885b507407a43a385662182194c0f5283a01d44aa817300ea01b449380f5224e26ac27d83290c4e0e8a194c31b026a05b4053912713560ca41d1d46d13490ca6216836c80eb0ca407a806d09f60064009862b017e0e8c38e80748f5b1b0c54840758f5a144c03a90708f5b245c3ec898c8e3b144c38e86fb0f5a41c496888170fc6444c48b8387061623b4a0c89408f5b158c2aa88a1259a1874307809f1af51c7605688a1085310a4966860f013e3812214c5630aaa1872212c8210eba032a1d1c3a30a6e11640098019017e13ec03685630aaa185438e84250d861c242148e470f5a22c44c3851124491eb63d6838708620bfc88247ad8c0e2282214c0ad114222c444b8a91048e188421492b8884b15542b186150a6e11640098019017e13ec21292891c9602b445843a38a6e11640098019017e13ec036871d224e1eb405688a111620e8c45a47ad8aaa158c30a8cb91c8d1c762aa85630c2a245c449892d015a181c723462b81ea0ca429b806d06e2002c1b980130c56116438e87ad1226136407c471d8aaa158c31586150a6e116438e8cb91dc91c760b9871d0c56144c27d894112b6027c8fa471d8c5614dc838881710361f8c89f884927c2261c21286c32d8e4622212c987084a2632315c62b09f6144c29c88170fc61c7488989408e3b13ec036862b0e3a144c5728539102a455440b87e322ae444c3e6486789b20f623e6c98d28a223b238ec917121641c440a881922ae1f5c8d1871d124612ec3e688e12c3e1364489807115551f36a28888712711c761b884d30a46587c61188e1098e4c1a315d5550a2601b48e288e1279e23022dcc55d002650640d143a38a22568a1b6c8430e3d0ca607a83710c560ca407785b886530ca41d1836d22aa13ec1ce83a3065214a4aa888210f7e0dec26395550e3a238caef82bd11791c7640c91a3102a03ec8e8871d0566117c4a6471d81f60acc40186bf12bd0db6263896f20f220648d1915511d603ec1b688c68c57) (ReplayFast.packedGroup 6 0x430c6e641dd83ba3ea40f98dbe95a710bc0ed8f1883b33e840ec8fd4900f593456988071fb92b4ea4181db1e412aae1b98375086e01b250ecf15143a2aac0ed81f51e212aae78e81e91e09287678a949703f63ffa4efc9df143a37040fa8dda943b07fc0f98fcc93bf3f1c6e981f7201d26de12d90f2936718fc2e686849363023c9d242a18a2a0a82458c64500da28720eec1dd03b637aa456c8ad136226cc0ee88b0936726c47d281f31b7926c60fa81f703be36d24d5ce851d91267e9ca813293333a1475349978d8e48ac15649958d8e0ab24c9c233018a209a4c7c54f25e51b3609782f08c9f193c3668a90930f110c2a4497f80e226fa420c2792b160534007884092df210c331496b8d861cc24afc51f0a91255612a819d05491cb6282872d087d1a4e12e86928987206440288172152130c3d983b90db51096212907892730af4491493789b21b0c93f4927820a0cdc9cb47cd86360d821bec3350f9900ae2bc802b06f9248e4918a370576299a491c2b30582291248bcb87015a283a485c7050e0e45cca6f4907a05e400416d8fa891eb23d468f4903824a59c247cd0a50e2d23d647a8f6c8bd717ac30d48f583863bea478c44307ce4c6c94048ed86624e5a1e4c585079123a61e592d691c717d430e48db91b632ca470cc1f197a11c465648db997a1b6464648d783ee3262469c713196d1e760d8956e8f2b1e543ce937c91a30ecc03f48cf83521dfa3bdc3b90ef5233628184f302a1231e4638c4703d230ea463c1fb03c2318a45ecc1d02222f6a45ac1a90c631684abf88130c6122c60ed8de6915b22b44588db103d2370a458c1ff03d63e0a456cdc91f16079c7ec48a990a22d52444c4652ca122167bf9067036e35c2150c4bd23c50a7e14f82a1096d21ae49b881490c32d0c5a391e713e5217e292939890b7414c82e83f91bf921464c58bb0907f20148d1924685c70b9417147f18a3e519a3e6c13527d50e461c893b511f11e2e28984c522b24c0a1bfc3b906fd1e0e38496b88ef7009c8e947718afe496a314c5170c511d2e26693e88e6f1464889472b8a224f3a391c5110e5516d600c85b48e371b0cb0546c98afa3a8235ec09924d11a6e61b806c8ccb31ec036447b89ee11ea32ec23f0e9518ce28c96068c5312fc90945b981fa4a322dac01727d916be36891488a77146c3c144fb86164f62249c19f05591246292852310a1065e79381b71df105f62be878a82bf057c0be908b038e0714690417d82be34747a981c91ec9057e0af817d035e06c46a3417d82be34cc0db8fca82bf06b40da81b31a7104566a581a91e5503e6255850a81e727e434f89fe80fb194c39b4075867a194c05e8adc80db03e403680f302aa01d436a84fb0ace00642aa801300fa04541bd8525017e057c4d580f70d6a02b40be8c4312ee0734357871b1ca905f616188ce82bf540c40c91a30a4a05f48f780df098a4a8436a85670aaa4b0caf393e90562471c248411580ea03cc249807d01e6057c03a407d80ea1b542b38555084e1abc0bc807d1de503e6079815500ea1b5427d856700321554009819701f2255421386af129a1a7c05f872281f3065c03680f300ea03e40e7898506f657544d540f9832e03cc03a81cf00da20fc38480f300ea13ec160837100160dcc0098c432baa26344be84d5089a03e2036c06d032e0454079807509f6249c48581cf122e0b048498c431225065e03a80f323ce065a08ac0f300ea01b408a8493124d045608a866501e6055403684fb0032004c05f8913015a002c009869a8a1b13545914115822a01b403a892701e6124e0be819781e6055427d80190026197208ac06d125a01d436a8b2302f213544899445295d03ce03a806d032e133408a892701e604a428f81750a1a242c160849326d6109c47089230d724544a37449380da065c07981150926249a233c46718c91436079806d022a065c493851f025214d4233919118c9065e08a80f300ea065c2868173238a46b447a84a50d720aec7ac89990ef604540cb807501e614340b991ad094a3d644cc91c511ea534c4c2853b13560aec28b86b928a658fc42c453b82e60c6c09a816d235e4232286c197022a03cc03a84cd12aa0b0428688f50d7214ec2d789990d3e514c42b885922ae44fca2889ab06f61b8c4c245af86e2148c24292030d2a1c2436489df135514ee47a86b912aa0b0406f94710a75143603a8115032e255416080f3020a0cb4906850d01be477c29dc0ef133114362868f59094609541758219055d143636a800b0ace155435782552c69065e079854d01e605d48ca80f2824f1fc443e885e822b03cc093807500da04540cb8913238a543447044ef8d7203ec401419782e6065a23fd17f04ee11fa190c26b04da12120cbd1ad094a3d6418d94cf22960454009800b00f214dc03a86d50aba15541908249041a177c0cb863308b6064c6b043218016004c03c86d50aba15540d185df032e064c4114197919a507c45e4115822a1a541b88771032e0c8408a831b00ea13141b8853f103220148d184ef11e21a2c230817320ee16cca8744ef8d3e01d208ac661238a01d408a88f10d720aeca2f411582e601d48e284c509f6143c83c929d102e037c3f194d30292045404e83e1226d065e03a806d0cc2248c8e2941f11c1049e079807500da13ec093890b032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd32370c6b9056a1b82476c0ad2789204e09a88ec833317b402685a10332204c3174db58b822e3a6d8c6d91fad1fce00287f2857f0fe4822424384860afa3f9c3eb27310afe15f94211c111a2e34584168ef31fcc3bc4da581f6094a3a7c34d0e9e437214bc313052d05f6017817c92731c34a3e4575868224e21bfc57506fd242e1b9890a80570fe401546938e161a4a2dac00d0b69323e31d86350c8201b42b6410f8992043a0b4c17302d12b262368ac8805b00b464744ef899a13ba6b9c5772abd331e6b994ff018a331a3f9c7f318f533be0618cee99db4b04676438d8d5a0e326cac25b026135bea9d8d649ad33f840618e409ac7189c6b74c7b87c24b62485c5550ace31ea1fac37306ea0fd2324c90b0c913586181815885db42c4176856c985b4ee409b8c2c94f3095484d832b030e29e26aec33f0fda40ba631c30918c5356e3df95be9a8f01fc6aa4d4580de1d5a69fc06f057a046a676c135066233b2699c6950dd9348634a91869a3b462c3654d1b8c824e22676d529272d339e858942c99cb1b148cf90b125a512668a3834d0932122491b4ce18d8e0b243794439887201b266cc2b3057a2902114c187031208a2660c79f0c2d10ae25e842a996f19146054c9ba33e558a645c309060a2aa263dc8b106ea51040364c5583fa362260bd339166125be20d841d070a4c5a478c51d11e10b7e31382df12dd302e22192ae974f081c7d44ba5a8f611da5d1c39d023a4a921a3d02f068e40425d0c24704822a625cdc51d08864a025bac2b32aca4d124cfd2291d7905be367833b182d01f619e807d298201b44cf407d867a01f405e84b502dd2c5e58b918883bb07747ee4b4d8e6a1ccc25a9366962f0cd425a92fa959f3a5c75b81b719ed2aee202840f0a151b2e329806d22e50f8e8c6938885173f1c7e8828b1ea90d4e15992552689032615e806f06a60f8c0644127824e1f5c266807124150aa636582a894f342c4ae5856c908b1ad430386fb0a324c12331c8450cc5294636195531815293eb0784589427141428382ee9307447416249819fba0d64817484b861a59223e6c4f70a0a10623b9c0c71d5d1d6e11f8aba8d1718449db454d8b0e164437943f5887e01b20bbc44f18a905ae0b58b1707ea1d6c5d3816b162e153450991c5159e0c3c35f8177290a2e822a6c16b162e1d6c5d381772b222e820b5c84b02ee2e843e68ba50a9a260c4c0877314260c6c8a594c5235a533c567950d16ea540c40c8805234605ac9ca868b08c205242d98067007e53323e6c7cd10972d340bb8ba10a9a31ec509914b159e1d6c5d38309253d1f36166854d0ee61f3450947738eb62e9c0bb8ba10ee623fc5674773a86a15360bb8ba1130626043b9854d169a05cc50991e714a11dce3ad8ba7159e1afc0bb8ba10ee6293c5a6817314260c4ca4247738ee60bf45a64773959e1dcc3ad8ba702ee23fc5d0477382e6284a3adc75b14261dcc5a68b9b162e05dc5d09127174a144c29c88192346201440a87a5098a0c74a309109049a2b3c35c868b109629e25cdcba3174a1d6c5098773169a0b340bb8ba10a2604944c18981235214e417f8817252e44fc5cd4ba382ee2e84289875b14261dcc5a69503102a205c866913f26f62b3cb188b9b8e822e8a1fac3f516991d6e3ad8b4d13062604a34475b97360cd4645918f02e612d43ad4c8b969a153617e8a4e82ef05dc2a68b4c97372c5c1fac2f9149d0f4628f81750a9105de1fa8ba307a2284c8c88ba702ee0c94a4c80a7017a2e6c635d37106db189c1b643f587a2284c0ba83d114264d445ba81290a3e506c2528071216a341c02991a687a329e46358ba307ea2d3489d8ba502f201bc2de8b231a0e0f447754c6b99162e6c1fa8b4d0a822e9c64d8b7518d603dc35a926514f1326e6458b9b0c8a4c42645c3f5169a322c2868b74991702b407b852d099601c41ce92ed19162e94a4591b099170fd489d8b4c98d744ec5d24c65848e48ba527c54d174231ac5d38c7b1426144c6458ba5110e2e8c6328a4e99171534b048ba08a9b31ec5098c6b174e0cf42a68b1e98f731ec3b9c3f51742131c8c983f5174250245d2917919150fd64c189810ee62e8c1fa8ba509ae31ac5d386c3213a19bc8ba8cb68ee731ac5d38773159e442458b830301ee442458b824722811dce64d8ba507eb1dcc1fa8ba299370acc64d8ba3196e2e849d88c8a996f15045cd8c4316ea114c84e4c9b856603f412395cf19171f6458b4773991620b43b98ba687eb091c47e8e77174e2c5c1fa96829917528458b47738ee629e263dcba718d731ac1208a7898d731ac17f830506120c2c58b8acf1426041497d80a7237e2e8483888210eba03440378a7898d71bec53c8c3f85fa565415e806f187d29465d2895586560b2412b89552c6629448b54c65857a29e2631d1530566444261fd1470f721264244925c98771cdc9339346986f30dc61d8f3303fe368261dc1fb03fa379261bcdff1e8e07e481e46d3835634721ddc3bb0b5a1b4a61ac1cf138d30b628e8914984705e4a354c13980a103442a4be5a4e634425f1c1ab1ec12ec66aa8f3b038640fa575cdeb208a2b960f58fa885e713e41794ad39ffa3d340dd8d70885f10bc56981ed03de37a2569d54b1fb510be79c8f1f03e636920ecc42f15a607840ec4ad395a63cc256ec1dd1fba) (ReplayFast.packedGroup 6 0x20ee2c593628c3318642fa88068dcb2e9c71e462f83fa3cea1e5c3f920760f2c81942f58dca4de2040c2f50a3e02044bf91d50c5e3f7441d88cb2b7629cc40348cb91963f72539c12f0a3e01fc6aa9559007605340bc823b1c1120ee8228fdd10761232317c62f13a719e481d478194e626fc53a88fd14b518be28f91d500fe355409790450f02274c7b8820b04060bac7d4862f21aa301c819849b209244cc23889d984d639d24e9c1a9036e06cc79d903f202256dcab547819aaa1e047d481e503d63cec6f595b721aa40fc973860f14d51e06101820704123dc471e90472afe1e243c0903b0cf640fc754903321aa5a5c79d497f9e1a3c72465cf271bd520ee0f881f71e7637ac01e95588fd740cc6aa8f711d5240fa1c4c1f11fb90c4e10493ca85eb0c4c04082f5065a48348e288cb0e7e081c8b542f59e0a0c4c04082f511960cc453d9099205e20b466c838906122b4456d87ab8df630ea1c4cbab176e577c3f58736862702047828edd105a0e247ee8319205e20ec9ff8312874300cc0a84313874229ec2eb903f0f5638f44e9831312fe29024e9ca9712ff01bc0de8d551e7600dcb0d47ab815a40ec2248bb706262b6a1d0c3a106261eaa41dc3891fba08dc4e2438984923b720b1c6410f59032619e8643169902d62389132810302d41c480b502c6020441d8337205e0bd4082812902e2232c05380c91fba090454b830514a50326119897f060a2c640648a5292ff2eac54b80c9813e032241dc081016a058c4bf8fdd047625fc7ee82f516da2bfc55c830f13a640bc41d8e3c93a7031476b817316da2bfc55c925110fa468c2308b6b09022d84260935314c525fe124897f042240bc4e988ca92ff092471e88cb13a6276466c902f2022082c7b8897f14f701fc6aa8a2d80de3d024bfc6d50cae0ecc2eb903f1ae63cec86a827304e209940bed033209239d4800868902f9232e5a78a6300de027c6aa8deb111739e48f0483b82ca3b5a040c163128e02d40b18081110e12d48c789d9110e2ae45b582bb107520e6973903e857f40cc15f8dea82c702d40b1838982ea3b5a0b1c839016a0e2403a816316d22cc45e58305205e0cdc5988bcb0e062da49f382c482c740ec03a83891942117498c88cb12fe497c76b89d3205e058c93a888b166a2aa41238aa491171ac444587030e4a356c441488b9756222cadf49d3991629ec59a497f871201d44659319145a0b044e9897f23da29ee1808aee945b2ccc5769427179925fe16089d323da25fc5d549d39b7a2aa24bfc34d1117222c3db48cba6322d3c57f8ab916da494443d888ba27e52b241cc45920750e260b98ed6869f06a47b840b59e220e2476e851f23aa02d41a7883911164274225807f1aaa01c40378d4514d629b44bf8a4a91173b7405a834f1072147c8ea888b11963ce45cc8b7b16222e144bfd5e3092a390a465c44b2075222e07b81cf0582425c42848398a3e475453d434f8a3e4754129c07f045a355205ac947016908b6037897e816b02d46ae8f831efd02d676e851f23aa195c39085410c8601b482380b509ae4e4c17f825314f60d3c116940b1dbe4e3433f86950562180caf0834c84a7190c9c982ff09ae150453d8253139a278c07d82b31115094e03686431072502c129938d13a6280c15880fb1117472c1a648399116226c11682332205094e28c940b1dbe4e3434a82b1242d02d676e85410a3e475441c80b51196094c5888aad164a0acc6214253839e2a8c183825291970494a61921b05661c0456a88cb15bd02d6516967316062d4c5a380b516b929ee03f8e091aa928b651681cf167a310c5a54a2d968e310c5ae48399946327c28f91d50a8220e44ecc57510770b3c808483993fe273c4fb8e4113e51cfe11d8fdc8c5f079479d434f85fe08cc108820504160d3c71e8fa91ee21ed402780890bda1684866862f107620e439f879303364dec0e8484b94f62a523d5cbab039e2f321d0cad1039e2bb205ac39d01690e261d08f110f56212c12491b51fba44ec1c48e111c1e3e2c89885d70d6240fc0e38a532bc62a5a425d13b13d628b4124884b20220d7c18f89d9056e2712425c2cb1c1e0c3c4ec47ab9e1a0e844258f65024a3b5c7ab8bcd06221c0c3d58f5290970e844f58a2d1456271416190111c220c3c16389d887433c441d0884a9f1701fc6aa81c51e8301c4538484b9e1a3c447c58f652c623d044258aec9e83073c7a04f8b938a092411b8fdc9f070cfcac2902e9ac304946b04f7f94020cfc4e7952f205d3d9658c81cf16653d5ea9b8bab106e2c627a9d02f063e2bb27a0cad1061a0aec7084f3980e2351a788cf111e393c9e03f80c71aa93c7e3078a149e3b092ca848fdc9e2b3c7c78e961516e12c7678a8b5506062c7278fc9fd14620c144f64f1d86160c445804f1586160c4457c4f119e0a3c360bc8ed69e0b186c72290449dbb05ec76b4ed58aa243fa753c55321c53a862fe870e9cef24144344e5595fa1a7c5814e539d0a3b4a727c3e921a64e945094e4983de3a2a62aced318aa3a2a723cdd31e4607f48074e458c12183c5d44e41a9560e7427787669c5b59dc6604e17835e3c0a709c55325d1124e36884929c234044707d625205d382e18987aa9c1301c40378a5a926724cc57d4dff86b63b5a6e0c6fb0e022cea6decb351916094e07d82c104a6)) (q (ReplayFast.packedGroup 6 0xdac1e28fa9030217b40408f710b42013407687892b0e06cc808827304ca4124800857d051903b60c0836b0f8a1cec1c080d5101e4122040c02d009656dc6f5820d01da38f2016c087009600ac79d802d1c7a081c1a3402d9e760f1c81f80811ee206ac2bb8087208e00ac0168deb00521dfa040cf3b010e00ac0408346878f3cec043802b068e0f1602580870cee17d476240ed818203b46aa43479f52078c0168dea810f411c025802b07e641142f28087068e3ea40c081eb03ca37ac79d95b721d256bc81f904921aa15bc2cc903306d60f14a1582a31ee10f16819836b208a411c81f904928563dc41e2804f21ea38f21a3d0450bca0fcc1a395b12b5e080c86a903f0ade16447b890330b32081c824817f06d638f402783c5054706d4808827104ca0a8c73a43c582fe19642cc85e52ae6547c3c4869710110d1e8228f3b0af607f46f58207040638f47b880ed207e06ac1a340ed81da40ea1a3c347079a40ca1a3c0310efd021e82390450bca00ac1f98d55068e0f147d4818103d637acadb903f0ae2166486a903325ce021c01393a7039643a4808904904ca1a2480043c59aaa4114025802b07e6080c7b883c7207e15c40db8087079a37ac1e286e4878f012cadb881d1bd50d1e6aa8f3b068e0f1c7b843cd881a40ea1e3d047035241140f28fa9004a15ec1e2877f1c790f16103804a868f411479d81e501023ea2043cd55010e40ca151d001051b0e04344880c81db0f3c03f40818406012e81d808101da54d402540ed809600ac2089548809740ec82282a31fba012c040802b01da411481f85711fba197c01b83f319423294207840d080a40cc1a3848d011e086c11085fb1ee238f410f81d703621e747d7812f0f1257a43e2870b05d20a34139827120920e0473a428da05e3dc4800828d030a404415294bb058a16444584347a08a40fc2b88fdd0cbe411c33f85e5062a3dc40d8848d068e09cc13890492a12121416690c6868f023c8238fdd1ee240fc0d88ca1194a40441a38e3d045e3ebc31882e30daa52ec21181d704ee59ac24d94ea868f3f7410e95f9068e299218ac0372b910a8e02595b101033f746aa8081207600ac20880c71bd502067ee9045010203b60fb8dea810341140408fdd091a40ec6aa802b081a03b48238221018a38f2076d0330af2355401583f32b6e40fc0e48087a5ce2b8418a80ec810300ac0259549005b104481d402b810200ac016888b20765134043418f9dee5442043c087007a3f74052808b015f38f40628d54810f40ec6aa8fdd1e7606ec0128537010e40fc2bb80af0766063c2bb81bb0f0a204406295831c7a0f1482340af9e7615dc6aa8fdd03761174335904710764b9cac1882f0f0e031440384351c79021e2c086750c3100b6015888b0059020e73c80a480f7558403d83c7079a0a8a025d0451fba07c479d402d805602046aa802d0c5e56dc81f8083036e072c87490d51ee24044824903304060994138836b004e08347d490011cea38f40c0808901aa15cc02594468107355429b9045010e0eccadb903f0ae200f485980a51f52022c71e804b0d923dc42ce955b21a2195c754878f0f2240cc3a988110b9240ec2c9803d0922029409680830a6e116421185f9015e479c0a646c9807a029400690b3208a56dc81f85711942329487490d503264124819854f0aa2154c0d1820b041e598c8b590470e1e03b49868831028e1f143648e74810f439481995b7207e15c401e90b31f5217a481d845d08aa195c33980870846411c41785992a7118be015802d007a42cc246438984ae007a016d0450056020479d802d071110d6b4682191ee100b679d8d55208a07947d4802d0352171a016d0451e7607947d48209208e15ec6aa8537086a0ecc81d90b3007600fc73a90330c5e40fc01680ec8c5f42cc01f903307660824823867b08b2108c2f28207040638f47b888b52afe1dc43c445c784063dc221ad0450af614dc81d90b308ba00ec01f8e75206600b404341dd807e42ca076c6592b01021e32b867b0ce640fc82383b92b0100ae0159033010e162c07695af03b90f2e6b98f7081db00ac81980ed008a021c2c5819281db232caa44087a08a00ac8198deb21aa18ba015cdeb03ba00ac0768fdc8057077401580872a6a4112043c1dd0056021c6f583cb20760f3c1e6903f03d656bc7d485912a86080c824816b1ee211c473a827120221bbc0da94bb14fd07760ee9548878b19ac21a41dd9bd618bc822944d207500ae6f5802b1fba5524076c1f703ba4112015c087005651341bb945d07ad00ae4658d551bd6021c1d980810a6e41142bc802b0f9220cc0f58fa904063dc481d80ed207e06dc2ce80c10b8e38f432c8221208d03b66f5904507f206142c3867b078a064c00580ed008208240b58e7508e2412422c9279040e173c1f6916e919735546f58f3b03c63ea440ec2070dcb030471e45c3841a38f2043c0870b861b940eec58d11c60772407c26d20011b9604395488c5b169440e45c39bd6021c7ee81f72089021e03f8deb1196021c4e99044810f195c0408537207619ec3399047010e108c22a4087a07e3554040897f0bca16642b8802107f20ee457a89610f861f249d3880f106618b42e385c30d6a144c0e58697222d021604380850dc9232e465808092ff40cc0fe90e51e75232e29b845d2075) (q (ReplayFast.packedGroup 6 0x33cc0e48e90834b06946ef8f5f1c2d33c66b88d5f08e233c20d2cddf1a2e06946924ddf9a7a3d7c79044c9815a13226dec4c108ed212e42589c49b7301bc0654d039c0a1c4c7034ad38d6a1bec34f900328a506ee55f81bd0376340a442cad30b0e22126d1ceeb06b63fd2241c6ab0506120c13e4d7f85fe46a26bbcf7314fd024626380f70121235626380f711aa14e2241c26b090526a624989a89ae707dc7ea419f86320b3485d916b033e086ca1d821903aa0fd48b742b98b7a0ae480e4d5d8ba216526adc2331b4534a60c592448553062c2ab81850ad21abc13d425984b20aa267ece011bba1b647034cf9a9764042190d0d5064133be6ff8fdc99d30fac727457d807a15f221cc43929d108f615d823c957b0af455e490b8ad6242a672c4a919c921068f7884092df22dc4b74cdd8d8a490a564c3f31591336e05e806d27291c3638693da99b3524c201848a9987029c9b88b248c8f02f43234caf9d0a3b6a652d15924a1328e8698ea10a1516ae2d58684844f08441138680829703ac292814a993f39a47f384711fed322e25d9592988b11c475a4c3b8a2630ea0a5c0a30295192632488f300d930eea3c94dc980f131c15987de89bf137c8374bff86760da20d6c1c7035a3a6a5dbce851de1043e03888050fae468c0874313811e0c4a087c10f19852eae16683232a8e501a426c60f1c05197611f809f015a0f84067865d0eaa138442648f38ca623ca4ecc0ad00de27625d3cf7d035235b2537c30314dd2e8e5d187e0974b181c9634b99a4ce10023eac4bd0fa92d366578cbf07f22ffa58fc5b30d2a0f0a588ccef19ad1ffe72d90d91de51b5e637876906ee037c36b967a8f6f1edcaef44c9873a132429680fd0d7246c49764649867219223f6cc4322ee1f1a1a5c0f7060e0d2a27dc7ed09f51b5e3ff81128a530e7429484cd01ee02b462187c725da1b5c8d84af5a67a4bd2577c059216d1ace28b86b295cb4db4867911a87133f4cabe838895c3182478f47b7a6d21eda56fc12915be004c8d34adf8252469c9ba80030022014c21148718a5621c256dc2bb05892af616182b715792afe67b8eb703863a1a4e7ceb31b16031c67e477399f21dcc6c344fb89f6567c55f494f88ca38b227dc4fb129d254e89f8952929f54bc4e7459f8cce1ee46c6423d8d7249da0acc609047a167c0ac84e1129d2b5607b8d6095a339dcb214875ac86499c39b47d58a2a1f5237fccf71d6a0ee475b46e38a561afc99694508d6f4d1c72f88748d6714640b544bf897e1a7c28b8ba48c1b0b04aef87b9234620143db913f2152133434f851723be514c4a993250e321b8c23980e30d6e1acc37f91d10c1a4e9a53dc51f02ea2c7c252854492a7145c4a94a738a3e05d495b854493b333a466e81ab19b525fe28b869f097e41824b0cdb90182389a47acc45100d0dfe2a7837e90bf485442f48efa75e467c898437f8ab21872013c02706fd232e4eb916e917b3e7c73084711f4d22d681a8d4f077240c242ec03907a5213e03f927b09b220ee02c83d288730dcc1ba8438906712cc2d8443388661af20f7cc4118da07bc5fb480d901a0522417cd7f1bc211c46f4481d82e605220f1cf331bca078c7d1480faa3a3622406c151025205ea040c0811fae3f1c0e58d349013015442e47c9ab5e56c43e2c5910ddd1e7636188ef27111e4e27b933e8f23107c527478f841e082c9c947879a52354c0f58cce8f0b47dca7b4313841208141894771917a3222189d63d06251d4e7ca900f03ca3c8a39dc73b2b6a3d8239dc73b035252d4791473b9a22069c6a0463182824e2a2f2c5e50c6240340d38f328dd701c453546198c3240f2372cd111aa6079469446318c621792364cf9d1e5a07948154631836a06ac79145e98bd223d20fece3b1aee07f470d462f83fa377a30ccf3303ca3e8a2f4c5e9035606dc68845f99c36079471245e99e6635440d48f6c8bcb3db477d81c11ec1172681b8f3103fa378a2e1c3b91ae5164e2ce85c48afb56dc0c982cd281d15e602781ab2a3d15ce0bd8e52886b14d48b24423a58242d21e7d2c102e102360a2808d00590f36a9183c7828214ea1e2c2e90d22098a1c4c84f05550e0660584a107dd067601e8045083d017e05f819d00bd0d1e84a8313a32e1cca17ac4a90a021cba151c23b12b50a360bc8148838b143403f419d80b602fa0c0c16502f503b664e8c9308e23072042c19d071102060408d51038a4032040c1c9038e350203dc5a90dd60bd2026c057006601ea025c3b308ad00b60a2813d0a1500ae0c490b1232d00860258021005a19b42f790f11e7600b4015804d068d00b6015804b00424114016903f010a02046f5408783fa37aa042c57107e608247d481810bd20c4c79d808521d24354824903306d6083c7b8859d054502161898f3b04123ea42f483f3010a35541078f710b3a435481990e92092083c7b882091f5243d41098e3d011243443c487930f8a07441c089d9120d02161078f7120760fcc206877b206500b68228021009600b46f5804b004202061048ae4809b012c1048020805b4114adb83131e75008601583f3010e00b4a9a8d55004240fc0268f710ef640cc205903a809b012c043802d2a6a3554add8deb0182170a010c04b010e00b4a9a8d550b1a411c01583f32b6e37ac0c990d5010a008402090331cea) (ReplayFast.packedGroup 6 0x185c2ec8c3100e2359a00cc0ab1eb2123c1ba8819100a0ca426283710016007400c801302ce1a5483e82d906f6223488e889286f70ca426280ab091e0dd41b881670d2a0b6440c837b107e479cabc88c086f702ac7ac84d1065213141b8889d23ce059cabc869505b2244a1bad5030653060405583711eb2148c21384b909a2269c4bd851301de059c34a832912ba14fc40b8821227e1d748b489310ebe55e404e817b13b6242c12389ae86530dc405581670d2a03bc0c08427134e3d6425c852300160064b1188b305b224c43af957900d2029216cc2fb187502ae055806d10161554005856305b202ac2b185550c2e199216cc615259a396a055c18100da0dd405582d906520dec4ae894d12821a7c391893f2b3a02ac1bd818112ba253434f83291282159c2aa86af0ac618548d0895a86f70ca416c837b1216137c0c08989281222821bdc5550652158c30a8cb910d9063e0c792b88653399c2b185550c2e0604055806d0aba15541fa837b114a11042ec842906520e3c4ae44298546418c7fa903f03d238b47dc43f5830202ac2b385550d5e41ac1518ffd1c5a3efc0f4904885b306042b385550d5e269c26e83f5134a0b64304906a85b30b641face6707e902ae05580cd0302269c26e85670aaa1abc03685630aba10a47338617114a1104655442981560fd60668181134e13742b385550d5e002c2b18019130a029430e809f1c050336304860f134a399c4c240ab8ac6155421486170016006405580cd014a316a066c5630aaa185c2b381810d5e01b41b8855d002622dc04e88a508821764066906b20ae418c1bd8329133a25ec23883b91cfe4be46b643298b760ca21bdc1810bb626ba066c1810c1226d44d7899b12f21ad43c585db20f2130c310881710420fd489f875d014e2ba40fa80cc8157158c2aa84290c2e0604036856b114a0dec22080ab0c1226bc4cd892d20f21c0417d8953102d02ae2898181015626bc4cd892d0bb641e438088f881570604412899d015624c2412c513098a14f440b913f11ca28ec489469b8db23fda2b5c4290ac6155430b80190016029472d44298ace1554036800b0ad60dcc00c8429281a1a6c64780a52c7a064c749442980da0dd4ace8e67109a002c2b180190aaa029430e842903020dc44ce8825131110a600c800b014a060463085130ace155435780130a7a205c89f842902d6263434f86fb0d6a2ba4261871703fe01e466a484d8ace06042aa86af0016158c00c897b0652399c052861d12c6027c4264825813e319a405c44b1c191c9e16382628dfb04a40ba9354891f04a4734806c869306041a489a683031c9c0c086fd1dbe123c40589768e4f3b7c77b806c83033b7c4858edf091e1bf40c0893f00e2144c29b800b002601e4036837102f6225c67f8d0111aa111406f8c27182906060c086fd0a6e002c0098edf091e01e4393890b02f620920c0c6fd03023b7c247897d0a6e202e005801300f221ac9d641818a2614dc00580131dbe123c03c86fd00da159c2b585551a36323c38483f52726029c17f81810a722054866926f10164eb444e89132a4a4ec4475486b921605ea405c90b112d1c9e263830b10162fb444087270c420fd4053886b0a7d3bde28f943097d31bec5f44edf8ac6155430b8ede9cb7064c72d48b78a4a22da76fc6fd001615540c982a31c9e158c2aa86171c5a3b767fc8fdd1d3707ec7904e938032336433c8e5a8dfb002c2aa81930df939a60b993288dfb39a474992cd0a4a1bf471685550ac6185c72746fd80da0dc41b990910cda1bf2749c37100160dd42b185550326396c30e86170a4a19e420c4e7785d209e2734ce690632505a734ce690016007400c8555002657140c98a1c9cd3158c2aa861d1cce185a62dcc5b1cb72524716848a954b0bf455242a3847e0a8a246ce5b091a3e3c0f48ff89ccf01b42228e0d8c8a2aaa371c4112c25168e354854d05050a3e195916a830700ec03e417f82fe060c1474123a982336c6cb40e390de595a070c69f1c19014637d84c108be0acc14b86e3229e466c96880510b46038407181232c5255da730c2f915a9261e28e898699db074c67648aba3fa250c43e8695234622ac3b4453b8c3e03bc78d8149081a14ea3dec7b50f7a04748be95669cbf07d40ef8fa31f4e1b647ca4e5b891a076c0fa8fbc8b2706d42c94e4fa7a2393c7a581e91e25393e0f081fb1f7938767bc81a91acd386632c905a9b03335c6d381c31c0135ee0f48e189aeb35ec6ba81ff1c3935ee0fd81f91af52eae5d581fb03f236425d5cd8103fe3a4a191c323175654c42104e419fca399c2388ff29c7738ec0f693769c773a1c0fa8e929b1307fc7fc4d859b0a36240f68d809c5f41740ff903a88ff435423f480f84125474a95880e9c5b082410383f4982f305c5144e27856e16e2712c06f2b99305e60b8bca8f63551c3d84e1b80de4c7a4c0c9811dad1ec604287b09afb0b0c992923c95b31a7c28b8525215244fc80f84730e2e037c1bb860315b12c467178b11018a031c6be4d259ed234940df8f029c2f5b0499b40d98506036413d4e11a25a3f2246cc6c509b22362707d4b1045d381e0d38d169bff3d2480e81bf1ad537960da8e96890f03dc95192710ece121c08d4de1a6164d4a52ccc4d14b1377e0778148957f3eb480241c9861a38420ddcabf0376)))) (q (q (ReplayFast.packedGroup 6 0xc9450f40e1857603844bb949c839b067c0bc851f061a151426a913b039a17640cf830d039a05e430f913b062e2f145d6809f159107360bc851f0a8a1354250913b06462f3c5ca81cd00e22cdc19291ef1772037c7b1432389aa128430f832317162e5c34f86fb106e4bfc4c18b0e864703dc038852906460c96a4d90b70442085403f8cf719f6076c67a430d833e0c340e781790a3e0c942178baf16f2186c41b844716362e748f794f7015a00ec9ac90b306b910be0bc844d08862e5c5c186fb106e02b458792d1286a0b12192c19f061a14a407b831708860c8e5dd86b524ca2a1218bc0f7039e05545d786b524ca1722186c15502f2147c89d8bcf061a2cdc8f794f701be00ec18b8b9500e23d8c5dc8443175a4b9430d860f1a090c5e2268447175a186c9ac90cb0c1e3852186c179039b0c4409282fb23360732165d513145d07364ce8ecc83930c5c8b5419f931207240a98a29058a067c5e481cd27fe2cc20e6c1c9058a262441b8bcb2d5e2a4c47686a0833f26240e4815314520b14165819f166207341918bca833f26240e482c51346067a0e6c98905f60c444c0823715250726549830d145207344c48237056e0c9429281c9166210bca7b41c985f60722217c237056e0c942928463085e404415b806f03fe07e46a58f2b2a6a4082217c1cd13120d6c67782fb16620b343af9327179209c413a8bbf0d3e10ba231c989046e0734231835b1b99118e15b81cd1bb90c960e689891752186c722809f1bb636441ad8dc8861b07344c489a302e60c9409180eb103907364c489a3061a0c640e68173278246540918467094a12cc019803f08b22a4c1ea8e1a839b28a407e89a717922a4c4c48341054e2ea415d86b900de49942318b8f039a2efa4d3ca29061a2624893848117962efc9fc84c123464d4c549430d93120c341928327182d0c3659882fb134e28a4186902e934f26244d1812902e64ca42338bb510ea2ea24d2c3251015267618f82c493374eccb4941af835e046a4c6ccdb084525f607b897c93132da44c2c2fd004125f611d82f71ac125ee195966492f34b541414977a3e227b24b1d109058925767b58d4d204e40a4754902a8e4f04bc095872692b7095413d4957847e2a624aaca4105762a524a9d011022239d24a6cd551a62079c66b49418bc2424c880472980de1ca249fd00f0db240f2498c1e91f0924b62b5892d03d22f446d88fc6925b3e347c086d91f1119360a3864c924f40dc79881f11fa9248671d8ed31d1607c475849138bf615b2005c00b19d90c8e00583228f63002c3d843b580160ed205cc00b0171242e00589a88713002c1c448ef801623ba465c00b11950216005808491f3002ca8b402b801600aa21ac00b0869108e0058422879f002c1e743e380160f8a475c00b193523960058ce691bf002c53c468b80161a2a176c00b05d923160058c2c87bb002c1ee48c18016339245bc00b12a922ce005919e914b002c49348a180164e5a409c00b1025227600591b2912f002ca024893801655a2446c00b25811e0e00587828cdf002c337488180164c3a436c00b239d21ae0058956909b002c51f483f80165ac2414c00b2d69209600589209017002ca244137801604da099c00b02651ebe00592968ed7002c9c7472d801645ba074c00b01d1098600582608e47002c88f469b80164602332c00b21b5198600590ac8bb7002c858456d801615b200fc00b003d17665ca81cf16f1172661a8a7c8b7720a4928458583b656b22b5cff10d363f322b3c5572cd906fe6858ef503663c1a0d3c1fb037e35240d38d22837f06fc0d48f668ac7158c7a381e11f6d158e0fd81e91e1d15762ae81c117c5157677d81b51e4514c629885bf0b7a2e421b9c3730b91155682c8f75036a405a298cdb517910dce1b981fb03fe367a290cdff0a4207040e18d4a8a4348ec79544df8b0a01b2261cfcd09863fc226ecff11fae07fc6e344c3836a3d6a25cca23039e2f02257c37f176502560fd81ff1b31016e00584af0956016c09b8095003d123e25484ad21f1119e05080a3084d10a66388c7d1831109e00592c120ed0fd624f84ad0de1045669281150366381a1c7c53108b232c21bdc00b29b2185c2b285ef07c50dd60438f3b1b4e07fc7a5408786ea021c822437583f607e470243739e8607e46fd4371975631521a4c13119b50ca6632853e854724d446f818f8d9e061c0c5833b020a0aba0c1c7092d3506060a0817183120614a4940cd82ea1bf40c180ab8a3e05d4a5f406d89ee534200ec00b0312510a00cc1f91e1d004e8f29223298e064a005c00b121602ac7ac84d1084e007400c83290692144c009893f0ed62312009c0190156109c945400b8156109c00e80ab00da3d64055818106e2002c2ae8555002612e426880790bb2117482d90531aca2aac61883b90c42258c4bc8247031d01b600c8555003a158c30a80ab1282256c944866108b9007600c80ab00da109c00e817b017a02ac290806d0032109c00e817b0f5e04a47ac84a50a620dcc0b8872d0662119a00ec5550aba02ac0c08f5909a2399c2ec83710016004c03c84a5084e0064194801d216a3bac7718d0718620ee449f94091139007673380190ac6155430b82a31d7a081c5db4019803202ac0c0800b0ac615742aa80131eb2109c24780cd09a20d244bb8e6700f2) (q (ReplayFast.packedGroup 6 0x29b48ce8a4a883b28341858b7b0df61ada1a1c7f9097e0d0ca3f432581561bf401d81750a3e0684192854687a304a40ba9574864b12949ac90b4862f2af449141df98d2077c0ed81e918f1077e63681df19310aa66d2835084c30aa420b86130eca098412a85ae855310ec869422799c607a466f422380ca007a0dcc2fd1a8d068622889190a3a308c89484d500fe068426790e125be06e42508cb7094a128c20c80a32b7656dc0368223284a29ec3d8822705521b344db888100ca088433e42a9905213ec4ae422788a229ec89484a3284a133c26a81a121c2147420c95bb082e141c03695b70146308c113820f0cf9089e18b821b05e213ec1924223899e135487084510a3a1064add806d21ce154cadb80a325be061425284a1044e29cc15480650446082c18b42a9899e128c61189190ec6007c51a825704b645b419f41b9830a12942508681059e099420c80a32b7656dc00f808500ca089c2e441a1a252133c26a84a50946308c28e891908a20f4420e812f055206240e981a1059e1b7c1958a13055e217c05180848343114448c83d1083a0aa40e981892252128426a807f094a06e42d580eb01ce1d8c032821b040606845e145ab899e2464228907321821a1c104867c8373114448c8c2322520aa426a807f099e081c2d58e09037241ccaa4814112bd16ae894845112320aa410e82070442133c1a2868521820504aa442a988a2246461183d1083a44a426a807f099e1294250851d104e0aa42d59493025e05443f9885f0ec6141444982f08b57246489484cf184611441e8841d104e1474a3581410d1616aa449c20b04220192345d07321822874109867c8b571b3428290731f664bdc141441da2521354267851d08a2107405185ab1c9e43fc869855117cd16ae89484d500fe11446b2841d0142100c22881d9184644a426a8919094232dc41485ab00fe08cc33b8bb100e21e0220ed12909aa133c28e84510fe610742018c52883b107486989488b5744a426a84cf0946308c28e891908a2190c41689470e5e0b3c28285090e0a217c8f282a90146263c9ce868a8b5316a42d54419a1aa106c20c95330a0e4852438c2fd1c11218e6a481e91a4d1d4e3a988631e0e07ec7cc486383c207a4794483f85d23a82414c2fd05f62bec58189e10a522bda413c28f059d20964128c3d188e07d46204825904a07b40fd8c78904b32640f88c6c83cb231c6348c9903ca31022ecc50109fe17644698c94903b35546b887131ad91a4e396869286bb0d746b240bb81763fb21d0d2f9074201e23b1c0eb01ce007a340c257059d0116022844b0c8a07422aecd130aba1a040d381b703963be236fc255059d1a060d38d131a1e06d4684443b84aa284a0dcc1b908761d8c686443b83e207d468841b99a7634540f68d52817707ec78c40458c8a112c0c480930176087410c8207008a1a0428f881d23aa12bc21d81b9202a0b3c0eb801d04aa04bc50982810b0620a2257c51f02f251da21dc645040e011428f881d01761b7c8ea844b1aca02f410e80930a3e112c3408189202a075c09784af255e10ec42644af8dd6112c34085410a6e08b43ab84af1e2e0c2c0e78a66903b081ca1c476383f634d236fc51f01261b7c66c812f02a24c4497c46df8066385cb30469b8d3636140f98e488d37361475881f91d0d1a0648c86830d0a17d430fc5810c39007607380eb003910ee1d59332808b112c1038645012601142018682808b112c3228207061a02ec04981d50876011430e8645040e112c34145ed9bf607d46e2430d8b1a0c32022c189255e14745cd83e7094e0eac2c6841900560114462443b831200f4b0881370a3a209441f90e11099074621e843b094250ba044c5ed011207422fbc08b00ba007a2ecccb51966142a2e4c4a3241116ee2d289128a9b0bf435d44d396062bfc8f389e0897314741d983e70886470425c8af500f112e60298aee890714cc2fb938888cf1a6c5484463840e08146cb442f897205aa112c22526750d764c9882701823712192c32506ba3f7c0ed8faa86bb07d44984325a0563e740ef8fd08647075c09a83ce8637087c4564317aa66064c186c5870d010b2e33b86ee826309c41328130854f04a423395ec852f1534354827a823302ac08c86fc839b14940b994e10636119a0d7cb51054e2dba0a9c4d30905014607b86fb09820acc8ec829718c601443b381ae82330cc4405410b86f2145422f87d521461f843f291db0ff6042c3b140e1833e073489d80e1023226b45178bcf175a224c0a985bb166d0466070861b02f2147c08c8ae11462285416582bb058a0c34afb89ec861b47bca7b92b303910b2e28c817915a62894165957913d90b2e0bc8875143e4b2429d411981561bf494a89a481c305e489d926d01c22e54505815301560aec06f949d0a762e2a070c17924da01c4070844305960464518830d0586271a186c6b502f2147c1868a2528e225fc06f82fb23de27b2186c1792a9904662658071227647140a980ab0dfa58ac07d82bb01be103408c875110c6493c36f869518de431a165c4cb02f2147c89d89ad145e2f3c5dc889302a62b7c1ce8b3705f62f6443840e182f2147c89d8545094a0b2c28f817924da01c42a284a50942187c26595131462289435a845f0a2e1a7c07082c5223a27b417d94dd097e25fc434810d23b6) (ReplayFast.packedGroup 6 0xe244d2808303fe07ac6498c9d1912325463483f90db2080c53f81b518a1020e4c4827104ee09ac46b88db01063264449899d040631a246dc5872445224e4c48271191a09ac6438c57051212a425582ab04ee127437988db1966224c52249a5931209dc0418bfd17ee1c4c5fd48d78106262425788d717ee2fec0fa8bf091af269446b8c6c934b07cc0ff8c789347439c466499d83d2079c5fd49938a0613cc0a64989919a020e01e8389094e1274adb808307b126064c08241048a2d8a4c0ca61048e2a323f3cbf70e262ff21c4c50309e60e240a88981082243a46508cbf0e2633121c4c4ff09e612bc20f95b7093a2604227827109fe13cc257841f02820284135827713121f9c020846b094e12a425583d90de60e241b3898f862e3b2a3f3c7e7049526266348ca103d230ca4c0c4a7093a0f54ad883d291eb2a541b789c8893f186c124849e909723d40f745c1953a212c4e488ff1489127e2e0849f2a91170696e85c1093e2b7247acbf103da2faa393ccf919fa07e47958f4d0db23d22368cfd503f23c6224fc5c1093e0504add88f4893f1b443b2812f0bea2f5424f95bb06fe384c30d861d284616042c489810e4e0a040108b2109ce262434282c717a6068c11784331306142a4c4c4e700421914641808d1307312c0f68c8093031b445ea814506c525fe17d8a528e4f053439382808da356ec403449f8c36127ca098764893f56ec24f828302824e42256c6d1244216c224fc5890c3a127cb3585f10be617d4add846517a600b49c8449f8be217cc2fa861b12f6127c01695bb2721127e24f84ad17a656dc37a497b893a12a46508c690dea076c0f086772b7630f24bbc61d0a461e7a498c0a31261121e2438ed092d327041618a169263028400f4923986630840fd8c2e92333cf46f781f92055244e80781eb1ba524466918d1f03d23462486cedb03fe362a476c58d11a5237eaf694f7025a100a469c85f032523167518ecf03c23a3a460c80900ed224e64681b518ad22064408ec88ac3075c2a885610025220676181ff1b0d217e020803d02911fe67478ee503f63b3a111c4ab094e11ac11140658942129403247799d123b240fd8ec28e77402c80b81fb1e491b263bc86c88bf338ac2fc81fb0ff106fe3a9873b034e1ff40df81b303d23c023fecd0b03d234523fccd7b1c55178e892930c8b83092430d44af8b1a4e1a243d3f51d4a363c0f095bb1d210fb607681e911c104860bc85c1090e04842f1836116461fc44af84af0942115c1f687528a97152c2a484a32cf91cce3f893df12bd178e3fe835502421fc43fc87330412178a399c1210b82257c3f88457164612843fe83550ff2147cac480a500760534283843f040e178e36a85e10a6e178ca9e45c18ffa121c257809506b60dc20f1c7350e66128c27b8546812b0254723401983c600640f385c087db26c410f821d07d91ff609087fc890f048424387fd82f2186c49047f99b2e1bf4055803b26b1186640580aa8b8307846d04487890e12be090861a890f0ac40bc8361040a393a090c17902424efa0aec5630c3104863fc81792a464d440d08121095e257c0e2848704920574038881c82bb180c33a85c100e644cc375869f02b917061b182ff0562355417d94b7064e1ff411b85c11a711ff652c87fc890f05e4a9181c5095e04841589351034209241b182ff10be355417d94b7090d217e1b182ff045a44cc62694b7064e121c36e8a74890f278c5838a4b161201bc243483f8ffa4b1c53b852913811ff64e1852915051fe60bc95230a3e068413986d52cd61fe49a1827507e204b40eb824914391fe6709964e88ff133c28d847e812b02546ed81f91e511fce0f48e048fcf08141b047d58406157200cc0191b751ec62fa93a483fb35d40fe47ab802a001c05247798ef207a40f08f3c8ef33c2c0fd8faa8e9f3f746c48dcc8e4b33d40f08cf28daf19ec33a848a83a3147c8ea844b0c8a150c6b281d109424f1c1d046b78cc20532349ced71de207ec74a43a180a60e82345c6c30a3e135c967866f0de917de10392fa8b770534959814e87d30fa42b645af81ee0c2c1a891eb0f6a1ee42769157234646ec39245ab8ad21a4a0dcc0fd0371120e38384828217132c085400b8312002a295c6fb144d041e083897a89cf1a4441f44e5830e17da25fc1890b7510ee0c5868f0ad910ae26586d6883b0b043a7415985fa0562150c4ad118102160c38084846b0de43f087f72c8a0a82063c379046a031c0628ba321450e7e3fe839f0ffa1f9c3fb811d06f2145485180c118f50d062c685870cf90bce3bc926e846b10ac06187d4837306e427384e51c1506e629593bc82ff03dc18582bd046a0d448f587b50f7213b48ab91a30e4a122469f40518a3e05fc8ea86d500a201c40dc42538cf20dd20bfc25306160bcc37d81a10d6e05fa179d5d504a70c9428f91d505fa094a14bc4f705e505fe18586fb187e29fa0aec09f258d0146192851f0342107477b84d7259e014450187ab140901462408341025e01440ae86c7059209543788efd052e1a9446f415d81ee0c2c5608ac31c8602b424a815d21064aea028c30b0df64b4415993fb015a05fc4b4805116fd0d0618583410e4210ec19f902f05f22c2c5508911121a014221dc6c7059201fc37a867b097e10ec53544bf848211460378d3c8877))) (q (ReplayFast.packedGroup 6 0xdec1b190e703320d6c189938a86f7424c28e819900360dec24588ad08fe438420f826519d10dee28e819900360d541ad81e30a8e082425189490e6243543c943638a3a066400d836306aa0d6c189874d2716424c03f8273103a0994760807886c7154428e819902f21d3487f8a80833305e424f81a10a3a151c2a484a3082206642c683270e6a203c1b141398ace04e447c42f58412393a16dce4d1c7207a471442af99f207bc0f48fb883df1e640efd06b0db2418a0ccc61702721c1c397401b864e57ba004d13b0012006c12540098a3e005c00481990d4a1aa436541998332077c50e848b011e1b0c54891972711077e26b80170d86077c13986f483bf005c2c88009112e1ba40ef84d70a8642e40cc801b0d561a940f7856d224616942d388d90a0a4384157821d087e115cadb841e855f005c2c881990513439c45641ef8a661564383848307c6141c25f802d1159077e0cc801708d20bd40f78583097e077a0f7c0170d86135c37a827305ea066450e8501043e25aa0ccc4d70d86554c00d837a8307212c0f781f303f230f200bc183002e1c6c14484f70e1214242808199002e1c6c00d85332c1a01fc03c881c853f382440e41998306005c38d81990513006c4b5938910a618b410f8a1c833313dc28485010e36006c299960d03060b4427b85010a12066438d939b04e256dc9fe4199891657f450e4183a736006c3ce84f721720d6c125407980e21cf200bc71b001221ac3ce801b0e3617542e78009112e0f8c10f939b09ae424c5288a1d04ca3472004c01b09ae062c0c2818900f2424c528894900121fc40a08280801350740c4818509ae006c03c909314a22874119851f2276060c8cc8009112a24244a288c300de2b92004c4d7003601e48498189030a29444a487f10282275c37486ab002228740048077283a005c28f9199017e060c34a8233030e066444888bf13b2246a0ccc18903161acc17c8fa920020b6ca5e40798312061400d84d700f205c450e86e314a101e6a0e8233031206140c5801b0d86135c28f913b0306120485c807907de29444a4809d0282275c14082b10d2a194c39a82ff03320a24453889f174a22ba144c2891212252c36e88c2851303dc9134199921e24f444d82f914dd01e626b8009002201e40c1913b0d86066414f8289121e398444d429f9146398448d42898fda01c444882f91aa906664a288950fda24f200dc6c309ae150428f941b213a42e48ea81990022157c00d83b1051219cc33d93890e6a4e3425b829f02110a260c48185003600443618a1d03024f4c4eb84b7059204220ccc289213a0684361868b0cde45b438d87050e0e1aa41398275191e22749fe82af03320e2433c82110bf10e2630e867e8333427433786c322da1c6c354870703420e2430e8289213a19bc361913b22da1c1438d86a9191e2274345827527fa0abc139851f23aa01fc32b87210cfe05743c7819907222f920ccc07f07da3c2479b8d1103323bea1f6c07f072321c43fe43898512427433784d70d8645b4382871b0d52323c44e868b04ea4ff415787070e5a165c139851f23aa01fc0d084810722195c36a83890c3a19fc2b181fb03c21e3c2bb85791ea10e2672e861d0cae0574372857703865352157c2050eca19fa144c7092d361b0c3d6863b0c6a1cb42d587230e3503b630c86fc810717ec33f404f81ee0562013c08300fe013c144803d030a0504157802703d231a4101808f040e088a013c04f051205040768027191a2f840888c1e855f009c3b84289809e03b44c9826b133a32fc1578e84809f03b4232808321c2013c23284ff09e6107c5a6816a81db12bc2c689a2809f013cadd80ec833711a4232897b0d5d03b646684af009f013c135850309e60544232808321c2013c13680ed033607a41448c68855707542b64289811e080c01e8083030a081c03f82228337013c232808321c209ac13688e0809f0aac64384f307da140c64c88d718d205441018c57004e323413b8893051208241038cbb18221684027819b0f121e6c128820505a6329a155c3ed0556080c46b8c6885570e244c484a90956009c15584ff09e6119404190e107da107c28184a70e721f0c13b82890fce07fc6498bdb07f22b041dc88db0bb10e264c4802709fe13cc232808321c20fb420f82772b620e24389889293130fb446647c397ea07fc6444739990a07fc5f944a798a207fc5f743ed933a0abc63483ed197e07a425343ed804e0dae874827c855f00f40c28203011e43fc10385512b5e088a013c465010643844c4803d2b7643a40c9827104ca15444ce90ff18d20fb44c484f30a0609c40a6835b04ca00f44ce8501030a11ac25484ab004e13941088cdb055e1cc427d8ca8804f020c4c4827100fe00f40c9855104ca267487f8c692b6e56ec23290e106d632b460f8c87196630445f080d5004d0dae4c4803d03261544132899d21fe31a413890e92b6e119404190e103d203b46428c1d192a303406a8c93004e01fc5ed402786d600bc01387390f85267628185011871262628184f32ad5020e86a808291af267464c81eb17ed224e5fe81ff19791bce28184f3029d129e0a08c2e871312a424e86f3192632746448c9517ee31441fc86d9036a29fa041c98904d609dc13884a7093a236c1ec953511ae12744c4827104ee09ac46d84a90de6) (q (ReplayFast.packedGroup 6 0x42e00481a1146e29a452e86bf013e068452e8481213a3bdc530845314be042c52d413b85fa29a205ac01104923cec26b80090532435401390e72b5e064c0018007008240ec33c867b0a3e0c943af833f09f60424a4f895c802302d433d903b016a004433d813b1e8902d6124801101b202d409d82fd146e12041248a6114c641e440c91a3102a143c25d845f0a4e0bec52487d914d21afc07d92831006045c0338e090736037caa7886704a6113cb2f83948277064c02095af21ce036446982fd08324ff486a824914ba027c231826502f604a49f782fb149102d679d84810daa435487395af0326234c020841905da0994139817d07ae02d2008c4f31e760e64075813b0cee09d40088187031201dca968141090e0664392427582760e6427982752a5a0e6427981411d29099e13386f484eb19dc2fa88b307da01fc26c88ef04cf09d4376413b81b213cc72781891e560e64133827501d6036427985470bae12041cb85cb0cf604ec292806d082e4e8c1f4413b89e60e6407380eb049204ec00f8375011e393a09dc00d16420dc44a4817b0276081410383ce8a8f15642a383890cf91566075829900fe01dc26c8011075e09d449b86ed09521b0445988b10cfa113c44583711292050c09d81d519450ebe03f83af012a113c445439989e60e642a38f448713083c33883888a970bdc70445478cf219ec1f68e4e892319ec33c87d501f10e6603f85d709e63cec24082990492151c1cc84908a8f01fc227888b04a51246427880d06e6314c29288e2873301fc2eb84d9049200e42488077101a00441cc867d041218e446388b3101113fe1028207262513ce24080d90daa435487395af0326234c020841909e60bb4132827302fa1d1486a80b482fb19ec41c817c874f11c40b540b59aca40c473880b520710bb617683a7201513ce279841927fa435412482fd05f611ec17683a7013e264459e44f388324ff486a824905fa0bec231847b84ca05ec09493ef153e2bfc3958af888c70bb41d38dd6883343542928151083219e42cd4199836e3a0a07cc7530cf2402c79281e11f2d0366158829701b208142318e4e81b30ac423d82b101b2066426b80f9052e0dd494a87ab028204f4475870d2b15066615880f901b20a6414b824902f611ec0948887033213cc4a4820721024c4c25284ab09fe434cac581431946142c3528691244513fe0c4870d11d513ce158829701b203e4124817b08f6066409492950f560504141958b0d4a1c3445888b30e5a172c2798207040620cc98944f385620a5c7274199840a0cc44a487ab033111ee06c80f921ce56bc0c9804121aa0bb4124829708c608141018185113a11ec1d3824907f20814825447b8a3e0c943af92cf09f619ec4ae847b1c1233440ff8d5888f7014417b82b3155d118e0c98041000e001400190e7004e0a6412493fd09e628f4231851f064a3bdc26b875f259e042405f833f0ce6527c118446381b203e487395af0326010427990d505da0e9c14b962e87e313ec6db43af8cfa1bbc35288b0874f0924339867b08aa2b2c0bd880d017a53d2176c5d724f90a8627a860081f3234c07c426f921a3b3207cc29701f20dc20dfc919037e07fc0fd8d9c837f18bc79640f981b20a5c07c803b21664e2a07cc0d90f56562c14182790d1e55e435783f1052e4e2c94a88b1052e080c0ea856d1166172c2d883a7075611543fc40d9852e036407c90e70a4a028c0df813d027e21020dfc29701b213cc07c80a10146149487386a5053209241378887037e05044eb888d054211ac6ca8ca31c9d0a864eb88132b1506fe05080a329a6118c073898d0022061c93d81bf11720acc461426f81f20284051852521ce1a940d08299049205ec420938b124609bc073818904120814101801f113a328c17682a1075d03e614c84ff1292081c10281a1049211ec292880d04de0dc409d817b05de4c4c86980f889ff068412482770a4a203206cd2231a520a5c279854721ce13fc14180d90412080c047803b0ac2007c49c825d116615b41d7c5cb075d151e2798541052e106c86a83748a8319ec37744ffa1ce18c4141429784920a5c0c482030bea0c5c336867705964ebc253cacb116616c439642978cf219dc25384f315960a5caa787c92a590a5e33c909d05960924a9687c9095e09b4406829707f2253403c82f712a513ce1248316894f092418b82490cee0b2c35583991596129c33c884f096f553c1fc44a78532129c25b837f2b7619e42ba82cb275e1cb40cd85f10be600b446244b78cf219b433b86110c2615d445982cb15961cb42d8820b2095129e33c86770492155c0c285650ad2275c694861d094e104c961884f07ae0fe429082b31171129e0c2952c890705ec3bc447f81a61d6440d906e88d338246a543f980fe38246b243ed84063d2478181b71a2d0f8e87a82308713208c336820902ba0e240e181ab12210e261c483e3036e1ff468843e39dea07a41c843b1836a072c684439197ca070c0d58d1e87133c047a381b71a2907ae1c4839103d607fc7ca43919b6607a448943899f32376c0f3900e86f7002441443478ec60504032854683c7023c102834683330504ac5401b803606649ab835506b6078c1bd86730e650a36138828c86f7006c9ab835b06aa152a1b1cb210a3e05e435b43138a1a1ca20ccd3570036) (ReplayFast.packedGroup 6 0x7ec65f41fd8022160c0df41dd8d921b3427d41bf85ea19f204ac011049202540df81dd03fa147c96783170e76082e2c495c312bd07f60ee81bf012a0dcc14b900b1e4a07e46eb41dd8022161c2c8858d037e025412483410dde082416541bf812a09247c884d7059d02561248095059e0254225867b0ce619e40d08089002209240fe81bf04e2155c2a8854f0a3e06440ee8b212166089a0eec6650ebe00340eb81dc837f114c0d085950a3e12049cf95a5037e1d7c27d41fd8022155c2a8854f0e59025622584530cf619e40d080110aae15442a782490466025434a85910416081c101872d03fa0dd404e9661079a157418b8781107e352c30786ea83fb07f41768a45154a2a72176c07f0ab907f65338b5d13fe1574056966103f9025622584530cf619cc33c81a1011200441248541062e153c176820704060c8c04a90d500fe03e2191c17d2c221652176c1eb1642089eab8891e8417155c2a8854f0b221d4c396831681130814044820b0492084c00882270cf60b2c37785911c9d0b2e18b879884a70514af442278682393a105c0110b1a0a5c809408984920b3c165825304920b3c16584810342004435485d10426081433e845301124e844a440898596004412482cf0ba2084c33e845300fe1204354820521aa09c4044881d1c1244cc17e88bc811308140088249059e1aa42e882cb0422082c109867d08a601fc132833f04e24354168856f011207a4113881d0896114c12482db9c1201440388916844f38e471082271d5238d2044c6d5200e39fc835937d01121d0c16d8e2319d61e3440f40898d124df43d187430dee1e5c351808908e24152165c01104920b3c354833f05a2084c108820502f63a14165938b13323bb470a8eef04e209940448e590f2a3afa165c205002219e42c688c483bb0cfc1f841a9866604bc3868466834f045c0ae81fb1ada39447be90630b86415a0bec40d03b905763f59044822f3d2479f8f031a2e3aa47a5407b9e8a416c82f903b0aee07847378fb5040e080cb308e4b1eee35bc3bf40299bd654b479d8207040600a42bb8e3d29e63dc2008c24900220c5c167807a810f3e6c0f08f2a80f7006433c9018803301ec00c82070406021c04a90d52b5e03e608b80f91ec2403477f8d410ef6402208bcddb1c6603046a440f983fe33346d58dd91d52375206cd011016b40840ff8ddc80f719dc33d807b010f439c3b0407b9bae40840ff901080331d4c87381ea8023036414c8011010e02d407c810b022e006433b85d700fe01ea00cc1fb03c2063400c866d041e05740d58f50803307e40f082490032018c0be82750cf212da0bec07f02fa015c26c867910ba01da00cc39500fe0064445844f069619f200cc18d003206ac6d44117849206241048203022e19dc33c85f511660fe426c8390822f080c10481f903f6063412481170cfa09d403f844f111630dc0d58dac822f175c704807f1ad903e60c6901101f2062410482030352045c33e81a70bae01fa08bc1890cee17d425382ca81f3063407c40b5810e02d406c8249146e09245318513098e03ec29c948d2506205c40c8a5b00ce1f8c85491a309b2175ca32811714be037c39b8a5d089e539c1eb954f14c20ddc2588d330f65021e00880870331079636a86570cee19b4823903f0b3215dc1a585c51aaa20c401296908333066417e903a8333063436a86570cf219ec727820704060bf48228e3d207e3dc42bd8fae810f00440c6829901b2066433c867b010e1d4c0f28c4902ba042c0d581e103f609d40268f50810f066433d86790022063414c80d9031206a4085827500fe113c4458086835319ec33c83af0921066605a8011031a0a6406c819903f60bb41c483230cfa01ec1018ba680f707ec0f0818d0ea6231c697807b03523d42191c1e1049219dc191834e872b0e547a781a91a590e560e181ab1a310d3e7dc81c31a610c8e0fc818d0312081410382030bea3604047969502f60c8c051861c85db07ec0f0807f09b2175c176866d06960d3c0c482030bea22cc1c8c6ed23ae1cb21a7c18d2a590d2e4458413109d0bb633e82091f7909d60fd8275040638740e181ab1a4509d60fd81e1031a05740e18d2e8333004414c80d9021640420bec20328563122085c18d0cae3284085807f0766175c81f817d0356171ca96417da1ea50ac1e58e3c821706345d88d5500f60d3a05ac011016a0bf4085909d031a19e433d845300fe17a410186e503860572085c2fd001208cc84e8453064a01444e58a750696291a05ac2490216004412984d7031a02d40be8c490412080c0cc807f08a6494a0ccc391186e19ec84e417d834209247c8888b0cf6114c70486e51aa2080c1c840b589ae09240f081fb1922382403f8d2f1f22080c33d8d230356359a008c0d90492004426b80b502fa066464882ed030a439cad78e0904ea23ac66681ff03ce35242fa8d2685db09240cc8c9103420bb41ca81ff03ce382403f8d1511c6342a1cac2491922382403f8cc885db135c0d082491f222c8433c867b08a649ec70483ed0ff906660cc8c911c1201fc6884199a1aa56bc0cc8e091a8209d6139881d04a719e484e419988a61d120bec01101b20bf402880090342427477b83250cf2114c09d8b7d1432310c5cf413b813e183c79a90e71bcd02d60088009049202d408580510275))))) (q (q (q (ReplayFast.packedGroup 6 0x147c0fe80890cfa0d0484e95b70326177c41480410f5218f20fec44b0cf60c94124808903fa0dec00a41fd851e20a4164806c83d70514729419b82f639e4b0d8129067a0f3a04ac88b1b050226147819b002901f602a818504920c940f28089012a050403e41e5825222920cdc3332401025618b82cf03d5023605180a1010901560468249033605ec34981e5049202340cd817b012a07f4102876500aa04bca2d85ba80ab02540f281fd00aa080c33b8249011a066c0bd83f308263b8c7758d070ef63a7202ac765040a062433c966124f610542098055025e09820fec249011a066c0bd939080f3092470482f7051e01e20f2c249011a066c0bd8ed7012a004400a86432c6e078c9c586770cf2184c2c5888b0e4a0f5c0e8c54b00f1066e04a82490336004400a810b0aae190c0f1833d110e0c5c3a9880b17b9066e094810509fe393c29a8105066e092427f931303a202549a68145028243d410a820d128e19dc33c819b059207920cdc677050612b4152858903361e7c21d41e58562209c3408cdb007e0f5c1fc81e51a6235540f08d1683cb01e439482f723da2ec43ab41d1812a251c2b28569252a5a14b4784a91c9e1c3c87c4131834204c403789bd14ba008c533413183420144428806f1396008c54e408d826202540d08b2124f6147c192824923aa023433c844b2ae207442fc82db0dca1ff40fd81e11a5d0746046867b0cf2068404a851f23aa0f349cf8131164249ec1248203022e066470480510eae09d42f441999aaa07ec6b6408d8262005404a81a10a3e14bc12492cf0a92150c24e84a3094a02341028203011e011435e902d0b9200b436f9196811b393c04a81a10a3e150c24e8549028204f49678131002a14bc12486770f3e0664413861d224a16240469207012a068428f91d502622c8493d824907f201440e88d6f0ead066629780950342147c2a4813d0a8612743cf820b0c3904c604a82490c86251c0048011059e0c5c0f187530cf2082a04ac3750cf2025481d410b8492005444382ce81ff0324948801481b338046d381ab1b5d02567a281f91bf901b636384d70de9005600a832500d9021e167831701f100a632280bd0879009601b807f00ee114c26a883a802b009400880150cf200a43e7824905fa0fe2014c011002a16240148025011201b42a98249059e0c5c043809523c900560148025011201b41248a43002a0b3c18b8748812b08142fb40158022174403685570d5200542ca4029811201b401484ab0a6a00442a784a5096a4de408185570492195c1ba8e4f24f6023c103888d007e00ec0d385d10b0607f2014c4b5096612940128011049219e4423955300fe0b3c18b82fd08d10096044806d0a6a00442b785570a9e0924650802901b2129425a80ff02064de47b880250cda16242c59553012a059c16780eb20e5009679d83751c9e49ec10482071aaa411c71e8025119d00a6008855100520dd487f8e4e80533cec0088553049219dc33686790b1240fc82391e500520b3c08581e481b30cc497d820713a6393a00ac01506624bec10382eb1292096c021c03f1025005603681290a6a00442a98551224a005413180d900860a0200ac01508d6075c4a4814521ed036609480110aae154c13188a1050208140a08948812b04d41988cdb2cf20f3a044c1990492004403680890b0e1644094809504220584377855702620644450409580221644124806d0112161c04a820501b10256124801100da02242c38591012a036606c9312812b01b4124819902520044044858d004e14d41989125012a0644137825315d509be1098341002108c60608de2812b00440c880110b0e16442c685350462092409490d50a6a09bc20d884f07ae0252137c0270a82094c13884188463092400885910462150417e82fb08f62922118c0110b0e009c86a824903ba13643a283d3096223020eec07f012b02541fc41998492004403680890b0e164452180d9894a12d4376409585ee01e46b240898b1a155c167831701b21e64094803d040a081c04783ce80db092404a806d033101ee0f487131f7d01b6008807b0b22163404a80890aa209240bd806d0a8209c413281492ca60772036c24900221544044807b0b1a02540bd90d500da09bc0a484fb04d61e12036c1dd00da47bc292961129e101b6097826b028e3174175806d0b75077627d90ff195d06fe0da951e81174ff4875407b80f60254124808b02f60dc2045c0950492022c0ccc2cf02f6263a045c2490022025403d86792a5a080c3e7817b00fe022a03dc1bf0cf200442c58677011219b4309854f1642068c0ee83d7012a092403d817b01170924b4a8e951a0e0664704407b837e19e4008858b0cee19b43098b210aae08c4045876300f508c61248011037e184c2c480890cda153c59081a30aae08c4047876303fb0b3c14141ddacc20f8a0dfc0110cae07742c1858f037e0a5c72741dd812a022412481fd0d92077431884fb025e13dcae341fd802207f404a824905da00fc859852502f60b2a176c5950ba20b3a165c0110aa243fc097820903fa09242dd82cf0ba21654206867c83fb02540088551049207f4141803b0c6243fc85981410a4a0a6416584831aba0c5a165c12f04f6139c49190f683fb07f472780110b1e160c32b8297840e080c0d39661089e01fa113cca11896) (ReplayFast.packedGroup 6 0x552464186570c063fa4ad38c811e423fec2bf8031009a166469e81c305db0ee4a6b41ed83da345c0628e1e838318fc4d985a91c1d066e0cd81c085c7552420882ab9fde498481d4249930632820dbcd6d20c606dc7be422d9fde076c7da4213805a0ba408541e3822239cc0a08ed283c300dcacc854f032505a61099042827f0cccb428782815f02bc7ee41219896078465040bb80222a54032ca99046641c42898817103644fc42487411806295c310812f2c7a2a743be8a8727fe291447f8e69139100ae010802b003601948498d450a6e0684070851d013a05e45918549094a110ca89823f045a01c405d8a6c80cb14dc28f8b232276143425283130dd605a40e7822c805700ac24f817922760c4c0909611176d00ae00d853700ce06840708239005656ec37184d7062625042de8da30a4100ae591801b0a6e068407082392126147403384d7062617842de8ff520c607ec0f495271f7202840bc80a30406081c1a380650ed500564128a210029004e00986ee802b00b4490401387ea004cadb8283002a2874412808f005604fc0a3895b21dd00ae00995b7002a28742e585d1011e00ac41283f5050634a42b0827b04ba078c2b64013802a004c12482ab0d05004e12485d10cf61b5c4568193008209f41708012855719c418d4249849200541af41b38836216c81d816b1cd633c40d98daf03fe3df2124c5d106ea064c124804104f909262e88d290b96064c020824900260974155424981f222b20cbc021032e3ef40ff8dbe802704c400a827d0b0e004c8e182492a820b8c18f899685c703e4098419783ce1fca009c1310b0e136407c944b0de21b0400941918322344c0cb86d31a1d065e0e1819685b7041483b42cb85964194831865b1fe90b2e90e8ff90cb2197c7fd42a19cfe3a0432c8e7c852f155c2b28615011109d6271916306a109be047813d005a2aec9344083810622b2130c58921bd096e24f84110a3a1522098c1310e9d094e0f98e0084973fa40f98df68493154c2ad85dc842b184c44e40998aa24e9404b809905c6142c193912484273f6c0fb8de88423284c869420f83ea07fc665420b9f0e07a47ea41fd943a22b487395b70b2207ae49681eb1cbe161449f41eb97a207d40ed8fba83c717fc326407d8cc201f43b141dd983631fc2388c7283af2a5c2dc8a4083a308b40348a7083831d9417490f88337142427e850309f20b9c87e41919a2607041d8418d89ea1494527415d825e1494472413b8a4a5a7c20f4131826238140fa8dea826307dc0f99044801704d419889b700160bc2083c6c7020d042e04790d3232e00b207fc88d114103e6008824a8177189c9314089830a062450e4087924e02ec0fa81ed1e8501f605095ec80f31494902405b89ae46e200bc01701ae41fa02ac2bb2349005e384833520fe016c6cb40118492015486a80150cee19e42c6953500220f5c00b80790c3a17d414781dc80f3005402a8019895e56ec20c88ec802f274c00ac0790406015403e81a12c22005400c8017004b147c3af401784e2426a00ac05500f201f40d09611004a080c10390d50492004400a85910b0e005c043401980f20154101820500320a9413982c900fa251c0d09611004a0924a01851f011203e402891d5053d03e60d088a90262027c667401980fa251c03c805504060814136826b04ca500c4cb8019011301e403e804504923244414401980f2015403e81a12c22147c0a8812d03ae154486a849b040a06341248019011204ec0b54089905e39b404f8b1d12d101f603c8203040a0154124808900fa05ec07c810b054a09ac07f410b84e203fe4698ed5029103e612a90bb23ee025613891ee811301e4102820900aa06141248015011205ec04a80f927260b3a07cc7af062e220204ac0790412078a044c0550022161c2a8801500f2080c103820921aa09240858887162e0c5c87f81d71cf203e203ec10509fd01e612480790c860854109801500fa02241b48572811301f403c8643002a19c4339821300aa43540c2824922d6095c044841b03ba0f5c01b81e502f60252044c0790c86005402a825700fa0614124803d03ca05ec5db407d80f2190c00a86730426083c02a851f0a86108413285c8804b4354ad8802480f3015403c802704920a64044807d128e03fc2b981a10a3e475403f812b0f0e38240288d448257439c01e85e281ff01f412b807900aa06140f2803d15d501f603c824901fe01f40858317202103fe02a80110b0e164400a90d5126e1e3c03f815c80fb01f402a80110b0e164403c90d5049203fc8ea8025059e0c5c67c87291a8103fe03c82490ae501f603c81eb15d501e60fe807d054213e427b805521aa06141248bb7028a05ec92580ff002a08341088161016e095c1ee80370322253403c812b04e6099498a85c90ada21b4971412b84b2124c2b640c98592265203ec1fd00aa061412480890416004400a8191068201f4406812b029a05ec0cd80c90216221c9078317089e0744431412b80aa00442c88553002a0924284812b147a098c167827c80fb092402a80110322161c2c8827101ce1bbc03e831702f626aa105c1fd00aa061412482570416203407581e502f6360a105c257128e022414c805503fa009c0c2824921ce00f41a0912503ca4c340bd844f1d0a01fc03c8d0483fb324402a8249064a)) (q (ReplayFast.packedGroup 6 0x57a404240b5979a389c5764097863a4254900820906bd0196873855321aa16440b38001012a050407a817300c200640df8065046e009c6404065a1ce16440a0827d21aa059c0a28001025e05cc2a895b72b76054c4d884e706be082448a829904de0214032819e810b41b42de90231c32418a032c0850589018687385910aa2153cadb803d2b76000400c809521aa0d6c1ab8271058e099409791f705de0bac50984850e1242cc0b984170092019403480610882195416582c5145e0216a0f8a2480c3000404a835704ca56ec8fb90d5007a0bac859812f05de1c248738591058e09c4242804900fe0182032c0e1059608e432a8da3088214c2024c09502e6000447a809700d22a2c54b8a410d3e413a00cc01902d20004097809502e643540b381df024201241ad8271058e09940a882eb2b7600f487395b7216619fc0bb821b00fe008403288f5012e01a4516881c80cb06dc389888480c301bc40e404982d20004090801903660184008804880c3072485d81d3010901260908169000242ac00c81b30326163404a81df21aa059c0b9804900c201240b48001215600640d981930b1a43540b3809502e6050413e824d00ca23d4040809700d2075a04bc9b91386507c4e2408192aa01a415d89b880cb170485981fc80c3522486a875f13be02d46bb89550b825444af98ee0809304840b48001003206cc0c985870b1a153c04a81df02e60b4432b804900c2057c033888b00261d7c06f823700c90186acc81a301022c844ef8237012d01260908169000242ac00c81b30326163404a81df21aa04bc0b98185109a012405a823700c102d609781410f263172030c5870a9e5664040819521aa059c13e824d00c202d40dfca2b279a277205ac069179a0a4457640618a9e068c03085870b1a154c86a81fd0ad6086c05a830d1dc2113c21481dd09b60eea024c16921aa025400c81df030a06cc0c985870b1a154c2a7816702be01fc227896f028201240df82371cca3b847e341bf846e130c16180b58e263f3a024c169003204840d981930b1a161c0af8077009215bc86a81670cae079c11b84c30e263fcc05a81bf1f9d079e11b8e6505162b9a090c1690241077e00081450286004c045835704f900660b48001025e1644136827721ce064c00c8079093e04c204bc09709b906ce01e8041002609f20cbc35915b901ee03d81b682d305e404a4139915a4e941af4095812a04e44768d828273025409c828d025504e60b48001012a04e476b4169812a52e2095c361040a0d9a04ad0e70aa204acb0890ff1362149404a836082a7054c67c412b95ae06cc1b0812b0241054e0f7879902d207a2095cad703660d840a98299004e439c2c8803d2b760614015819706c6051c18c812a8367439c2c8803d2b7606141aa827104ca0bac000802b06c6065e849807f103905a636c82ae8273364c0ff81e71de204e4755415380360c74000414f8596038205acf7b1ede07d47ae406593be137405a814f03fe01920a7c57103ee3d540b482510db21e8c4088592816b41142b58fc31fee3f7c143871515da23544ee40659b9637243898dc280270994000826d00ca08cc009826b025e4c9ca4081510a4a127c9c0814f016a340c0ff8e7f20d6415c238842f02d60444107414fa09240cc73a82bf074d04e6a09943c82430c6400040978396065a009c26500ca099413680130002095437785870326000cad090d504d6054cad8825d030a04bc0a8814900f213d41ac849f29e2081c0ea8209149e15b442d88d91aca06cc37540138dde19dc0094065a822000200cc14906b2022a00ac1f12089000603280150b1a025ca9a8021093e56ec469801906b250f409c800112fe01bc4a640018a4a5384000894d05f601bc4dd4097802a019424f95bb095e16d42018adc80cb025c0328806812f00543b2954900cb005424f8525024217d43b284030406004404b8e79029e00841ad90df04c23b140c893af0e4e01944bf412197a6005424f81212a5a104c204841127220d641ad814121f600b40c689d7042a09fa0c6c41108262f4c0a090fb12f100561568e4f031a0054adb82f5028205141ad8359055a1e6417b826d0dde435419081df00f600820efd04503be3ef4826906b1cfe415c16a847116590bde0c6801505ea05041ad836a85eb2edc156c015031a43fc2a890e70d2643fc2a8820521ce080c14c835b0282042c13c84ab09520ab43e54015891a063486990ff2b7217f400a420fa0de027c3e04197841e34ea0c6c131032e082410390d306ea4354008818d05db38bc6fe419d8a4a06720c6c18d0f210aae15582ed1ae6378a176c1ff0bd90aae8228fed03e637ea140c57d032d07a60f48fbe83ef373c0fb8fc0849307d474d422f9fba57ac6f5421986b64e420f6c3eb2c2d070e05080a3131906961ac939082430484634409b825a026a099d4c1030e1394099416f82de562a0bec18b050102be0088a1c806355244038765025e00c464182e3093e598485981a5007e00ec057858920360a0417082e9055619ac1178433049200b44cf87ff14c102be40385f505c61872026c8070bea0b8c30f4031900e17d4171861f100e086410d954905c61a14b30817d015e0b8caa4880704361a14b3082190cae180c0f68fe92b4e3c847fd804d1a7a15fc01894910b320bb2026c8070436) (q (ReplayFast.packedGroup 6 0x9406c8b0d06fa0cd44b9897102520974386864f0ede02542b684a32a862e2206cc00101f613344ba89710d720ad417c962d0602363420e835317121ed43dc86950d3a1a5c06f85230f4a20148d1880d047a0a4c3708461230a01ac2ce80d5208a03943028200804b0ad43fa4017804a005c50388990129005e16080b50156037c00b80d9293a2e3402883a31715036606c91bf1589036605580df0686407c56687fb285221bcb2b8b12802f02ac06f86fd007605d428f952501b22b14473901f002e1fec0718aa081b302ac06f86fd007605d416084cd0a3e52744b68619002e0bfc58582f906a5009616084cd099e02d401280d910aa506c22b8a0f1416189ca7780ef1a4103661e88051141d009629780d9025e1c2444480ef025e146c0128c05029a101c1e340d987a2278c1e880ef0ed21a5426782f90a36167c4e889471416090c4df40bb8c1e411205ac001167e02d45c080bb170a0b0406c8b8701c22814055817501be5494561949d01de2dfa070c001167e02ec5c280b51702147c29789652942073c5848b73025e06845c182fd012a18245bf9045099e253a06cc00101762e1405a8b81167e0364502914d11562dfa06cc00101762cfc05a8b81170a02ac0ba80df2a460d0c5bf40bb800202d45c0851f12ce2cfc0048b8700a21bec5c180bb140a1bf405581750c32037c9548adf05fe115c20882fd0c1212640f18cfa8177000459f80b5170200245c3805100c22e0a05ac001167e41c441087bf0a9a29b204cc0f729924f5a04bcebb188a395a04ac2fd0c190216709858912ee593a041c52502a102060008a5f1ec626f203dc129079d01968d187b90a99018607b830b02b1016617f80ec8093131c07b883c807f0bf439f402b80020b3a013c28321aa399200dc0f723a1006656e801921aa09dca1e852502a2166c09d4019a9260984245401380620052000c0190002004c040400180360004a5b80130d26006c000812f093e57b49658ee68037006c28f81c5004e127c12d88de804f004c1ba802b004d006e00980190432201a00cc0130036393c02c8001282601841b080190282004c02c8065007e178486094e7221a0e2c859403f8026006c02c8001282200640308361040e080c0a08209031201248599661007e045c0d3860903320a84088902080c3004c00d8059000250441ac869280b3006c0098e4f02f204aa013c1991a2d006600c801b8026009c02c852f093e068428e807b003614dc070952d0342424ca6c915d00fe17d4130820904060184393838103222a743948d63150d01ee1af81832926026486f40598002016418c836080b3009c032801300b20004097849f0a4a0544041952d06b217d4875870b00f64b5413d407b8c264b0c13d40598002504c000805905c20d7c2fa802700263b1496a8727046605cc0328027093e004c10188f501b2532c0fc88bb1e0606d47a4405980f6009e009802727220164000801317a6019424f841502820a0c839858908ca04bca098cc080b305e412d4027893e004c5ea83610282009c29786e304f212740cd40278026020c00885f50312127c7628059004d020e1af880717aa5522040c35b002a0b8c24f40159dba020400a8f3a81030924b01405980020164000801305ca0694403404980020c640008027009201660098361028214040c68e771c9d009e00081cd06320004009812f06c20504024870d12f20004097801306be0bc410183610a4a2f7c1138abb21ee009c1eb927b00b20f4c2108065002602042f28f4503f61552040c0010176020439d40278002004c03f8115022e009c0cc407b802654b2032c001282201240008013063204bc386806500c20dd2032c06500f60124000831906c204bc3868061002605045e982831196236403f82271576359439d81111cf50196000804906320d84097807b05de1c3400980650282080c1049481028a095459087ab021201841c7822729da0a0c46586c519ba0eac37385b080f70124000831906c204bc0098065028239da032c70d1c9e01869d786168093504c000401986ea004e02480110032004c2be816900c1012602485870326006400982cd06be00143d895b70261012600c801300920194041941700f654cc00287b0810750f416686ef0b2209b40c98ce9033901960098049093e019403dc2cd01061bbc09c859126e5019624f80650092006400982cd21aa061403d853709ae1bbc37a8591116617ec00d814e80f74bbc155406580260b343e295ae809315f4009402780e2074200cc0950032127c2c684af032605e403c812f000100661408013812a05e400c8095004e004c0248061a87a004c000809521aa04c41ac8207041247dc509841f149e0bb2024c001032e0baa013c06121ce16442a995b7007a56ec0008019012a43540b9814102ce03d401380650092021403d81eb010242ca024c02721ce154c86a859102ce000404a814101ea0184adb803d2b760d6405d809702a601248594085951e255c3048c9e80f708fc3048fcc80cb271c0cf91e71531009e873855321aa16440b38001012a050407a854f2b6e00f4add8027111642cc5908021034601ea013c0190002018404a8145012e439c2c8814104fa09342a990d502ce03d409795b72b76019403480e1047202d40a982b90b7a139c5718e4102a600f401382990412) (ReplayFast.packedGroup 6 0x205c3f1881522ae206422f8525167a322c27a86fb0a4e455455886bf01f61f7439b86470169010e000803f002e131c29f88192346010cac78a5a808700040348129127a2ac412b804301d62292021c00104ae010c5a0803f00d204a449e880d00ea1a5434f8b4705920a0c01e88a480eb000404e803f002e01a4263807522aa0b6457b4075800200fc00b806b1692144c03484c70a7e205c0218b41215211dc40c8805168e325c9fb82ff02220da405384248087000401f801700d62d2403484c70a7e20644028817227e20548ab86fb0a2604a424080ef168e203464b86b52606027417f862100862ac41b480a7074201d434a93e30e2e1b6c5a286030b66356c33f40758002461414f4043800200fc03480ef101a12045a3801700d62d24263853f10322014289893d105641f43338af70d2a12946ca8043090901ae034807500d501f606192b880d7000401f806b08b60fe2035c06b007e144c00b406b800201a47048a5b007e005c0358b470a724f3c40c88211562468c3ae8bff28aa029c06f80cb00f350cc04e93fc80d7221c034c001007e05ec000803f002e01ac03c807d00d241c440b8b3d00fe058c5a395792be22d0203fc001007e005c0349071102e1f8c59e8737016901a6000803f002e01ac03c807d0a261c2409789f30a4a01a4af68901029a02d43848533070e489417f84a9091e0bbc55d826b0ff101f6000806b13e600fc00b8b4500fa000401f8017167a41bc40b87e30a2211745a2807913e6197404f84f1016a1d6c1ef967e80fb04bc03495ed0c123b9c2088ef080f300045a4806b025e27cc01f801700f21494034814d01be01fc000806b025e27cc01f801700d214940a680df029624f4240807d1682456c3258ab10562041a03fc001007e005c5a38c012af22d0203cc001169200fc03589f3002e2cf483788ff102e2ac489f8079168e2184abc8633168101e600080e300d700044f9803f002e2bdc0359591169101ae00089f315ee049401f801700d6190c03c8b4710c2540c40a90cd26f62ac4a1984f70a120534aba80df18022d0203cc03f002e35fc9c9406b800200fc00b8af701522d1201fc001019200245a4806b167a01e405a83e1007e27cc2408b410a2a1bec464812515ee01fc3f0950680ff000403580c900122d2401f89f3127a43348ab907501c101e6000806b167a00fc4f98079000201fc5a486fb00d62cf428c803f13e603dc77b8b450c0e036457b80e91562466c9fc91d925a213ac8d187e110d2120420083fb0e2e2d04060846f237903a6000806b01c724f445b40e1916e2ac206cc00100d62cf403f8b49007e2b444f940c9800201ac59e803f00f227ca03fc00100d62cf401f89f3001201e60118b4680d7000401f89f300d60f9c03c844325e2029c3298c0b096248fc57b8009168e1a8452d407980d60e040008b4900d6110c01f89f30a3e188403f8af700f242dc250854280ff4d941888be880f300045a486fb007e27cc05392d115620884147406b800202d40d08b45007e27cc03c8b4900122d1c38e86250c46188430480ad07e624ec49e807f01922bdc0d48a91065e0ccc2b7838d0d622ac4a308b41057641f4975824d0c52215c03584e907ca4e9a064c2fb26da513c38c407f80021a5434f9545168101e6000803f13e606845a280b50c4e24741b6403f800224f40ba86fd0c320bfc1928b45007e002426b8b4900f2477411f860905be02d203cc001064a2d1401f8175255224f437e8619167a181c1988af725960bec822403f80020c945a2893d0dfa186417f80ab007602740ba8b4701ce00fc5a486b500f22cf403f8a73216a108c22b84b3214208fc30586210cc501fe05380b92b2e02d203cc001127a070a01fc00102ea14ec5a08b470156037ca928ab105765272013c2fd06510096008803e802f00045a18017141201e45638307004e2e440128da5242101e60008b43004a2c3400b8a092212038a00bc00100f205540138b91168601d400b4079800205540138b91168601e45639319002d01e60008b9316860c240008b93004e2e440708b42804f00045a1802717261bec03c862b158d01e60008027004a2c345a180e322aa2822013c0250fb22c32012c001004a28245a182f9060601fc5c9817b2ba23b341598339158d00960008b430e0204a40aa807f172625cc06c825717fe009c5c88025058202e40758078804f00045a1807f172603645ff89730676041412b82f90252120416480c917121ebc12c819f048e2294485820d01d61aa401340d9958e000407d8b4305662a6c06c87b91722468c2408b89098234fc538407f80021c0c5a1830500fe4f745c8407f80022d0c18280e91412042403f8ac6821300045a187030c5503a6000897d168501fe0008b43066e01fc5168a71057a0b246a140e380022e4c0aa817b01ee08ec18582fd02b23ac4008819e81630954164832b051e293404581d30ec5005e00b80b12c122822058c017004a58244b88b9305821bec07082ff060a0c245868ac706d202c405b80e3012a2e22071c10512e604a4074825f114a01e603c87b716ed038600082c1099a4af4626887d11062e2407788050f7e148c40693f7069a4ac434a8713230a427c8264025802e009407080e301eb0be401040e3816a2ffc05391070e122c3416087bd2bbd0386b048ac6804b)))) (q (q (ReplayFast.packedGroup 6 0x5e1ed801685130f4c00b428787aa005a141c38b002d09fe220801684fb112400b42698706005a12dc5d7002d08562e6801682b30e1400b40f58ba6005a074c4d1002d03161d4801680d3136400b40438002010c8848043000200fc162830706660bf411d80f91fa1010e0008009007e010c162826d22860c1c59b8da5236e01a4975907d018a266a021c03f000200240218303166e24ac49480e9012a2caa074c4cf2a861922021c03f01ee00040048043166e0b0407480698d2a1a7caa28b2a808700fc17c94a117422b5201fc98502b100064c280690002130429b851f02b204840cc80f503ae010c1218de1058a00fc3f087372332071202dc2c900b601b2021c0f503ae01a429b8017000205640cc81210982090c6f082c5008600fc24a87d322e103d60cc806902b203dc090800101ea005c10a91ff027508562608de1058a005c07b806f0df6145c23684d70d8e0b24021803f092a1f4c3aa876710d2495c7e480df0b4608540e288f10c061c5c34a8471077e338210ac017015a57d49a540f5a12601a201fc1f9120a00fa02dcb1f00b501ae8cd91d9023e13ac3f0887902a1010e0fc95e3007f00fc0844001800204840ac812b0086042441b84810275010e000812b00d214dc24082150485000603580f5178e2a34000804281eb01a407b853701ea120478d954506ee1a5413f91790eea1ddc89f87d704d2424c00b80710996096c1de84952bc509a613e8269175903d603480f5042b03bc609932681eb085403480f50a3e120478d9545264e2d9c1bb8695013a46644a18bb921962eb494383e10a320ff210ac069025e12042678537179e21540e788f7131503d62678537061612045e782c1039e262c84983ef002e310c5dd406b944a12040348a31145e0b0495889ed025e1ad442a84cf0a3e03bc78d95452a864c9c6bc837726c61a5404e8a152332437428c8a1f052a2162034c98500d6067c263853f102a01a40ac8121027604ac97091e72af20852035c19f0a2601a483c8817215226140ac8121027606bc895901f23ce14948f8810880d3067c1418069146201ac07a89ec80d712045129079102a455ca28806a80d3067c141848100d2398c5e34069833e0a0c83c88210f7e01a46cd82c480d3067c141907910421efc03482152b290a0e090819f0a261204095815922b644ac162806902110a061d5865084ff2ce44a18b3684fb073c4c5929b1635097e28285070d7a0bc2080c10104bd09ee229801684f3113400b42779c7e37b40608d56841b08344f88023167509bea69810b8016042a136c2c505660aec09d422d845a00820a4c3d7002e052469b424b8042092c1dc826c84a73fd4129903e84db34f40f98cd684b72ce45e78a31210e0482124cdf319a637e41eb825a8417082c6fa4239888e005a118c4cb1c2211d20fdc01325ba04c206ec61b06e9023e17e82fb02e5002e094808f01462234198800b1142202c17480dc832703843e641718ec619920a4cfe307723faa096d43d15b9024e6a782311c6d017e1ec801680bb113c00b400f8292003c01a961b1e5d003e007814904e21a6a007c00f198e087474f400f8292003c45684af2925003e0a480eb198e05c4049801d084e003c135869a801f0d1400186f3198e0174007800d025a05c43c282a5139e1dcc0fd8227076a08e4361805f09b21ebc22d8248825b4d54097812d0292336442f84af03264bf4456426187ae22d400b425b8772005a074c2fd01d1096606f815084a303ac0198148849b0e9400b40e9a22a2a241a640e389aa005a057c7d1002d011602280e901c602ba000c0011301092600083f884870004a8d423d8002134a11cc001062d06be00081ae844f000427d42198002395210ac0011e2903ce00080f2841f0004499420d800222a2102c00115e5080600089d48047000401141fd80021e9a0fdc0012b1907e6000895883ef000453141f18002230a0f7c00112a103e600080f882f700040bd41eb80022d520f4c00114b9079e0008b4a83c700044fa41df80022d4a0eec0011565075e0008b5083a300045a741cd80022d720e4c00116ad07160008b5a837f00045af41b78002297a0dac00115f506ce00089f68353000455a41a780022d620d2c00115f9068e0008ab6833b00045b0419b80022d920ccc00114c9065e00089bc832b00045304191800229a20c6c0011605060e0008a4882f3000454f417780022be20b9c00115fd05a6000890882c700044ff415f800227ea0acc00113f9054e00089f8829f00044f0414b800228020a2c001067d04ee0008b6e827300045b5412b80022d8a090c00116e1045e0008b6c822b0004582410980022c02083c001157103a600894390b0e038c00880450511038e22580e30b02068430e863709423e42071c0112871038686a8011002503663968ce081930f5c00b40bb80020b044f040b5826a10b2058d4e7002d02a69d58016811b0cec16487ae80ff186c17e80ba80eb0c1c4b1404f860e013a00bc985002d01ae162806986565a1401f4043857a01bc2d7403f81620b2484d808d116d005e000806b169200fc00b80430a4614945a08b3d20f2205c89f80690c662d1a034c001007e005c0358b490086148c2928c8b0a2601a403a8af7194a2ac4000931908aa0fe203ac00100d200fc00b806b1692010c2918b4120f2) (q (ReplayFast.packedGroup 6 0xc057814f0252549403c80df0282300405c81a480f3009404c80d9000201e40c68025013203640008055000602bc0a78bff014e540c410875d1b72060a057c18d004a026406c800100aa000ca8188172152479c07880af0c42190421881b4815f02bc34c814c815f047c28491a905fe303a04cc0d1000606340bc80af029e073c0bb81a1000214b415d80fd01c609e404c40fd834253e400040d1831a03f40bc40998132042405881a4815f0aec35c80ab07a2037ca3881a480c3147c023c27b015d00960308001004a011a05cc52301de0542023c0610002063402380558a6e0c940d0814f039e05da023c18d022a1ad426681fd00c200040018513290a14fc17f8815102e206441091570fc644fc402875d2606188402a823d01fa05e408282572626029c02381a504323004a2987170db6044430185b30cfe08cc0684047814e04a429180ef02a202748bd81290a4603bc0a8809d02d203a40238c25021602e41bb8177214606d207ec4cd0a7e20644028513243e5434578812b0349015608a86b50006521417f80fd02520b6caba817900aa069207ec003099a14fc40c91a3029e03dc91e818280c3044c0308115031a043c001851f02ea053ca9b817701fa049c08c410f831a13342899071102a205c40c9157227e20149f186950432148c087812080c3044c03084cd0582046c092817b13e2147c10687db01f9046e030811b022504ae34a812082371ad416084cd048e0f0447e811b024b05d4013412181d223ea08dc17b0a3e038c2a182790472279442289e680c3044c6e08b3b048e318c556811b00c227ba08dc12902ea000c83888152632330c94841139dae0bf40c68115022605dc29281210006261c08d812703690486292818d099a045432b851320e23b9c3c58815102e20641079157227e20143eb91a304fe4f8cb6482188227195c1f995d881b3261406c40bb8176044a013c0270005046e07182790a89044e06f91df01de27a207ec0e304f2150a06cc0d9031a053c07b80fd0006073c0bb8109022614a408cc4b90369044e071810b0432179c0c1410b84d23092084c0df01de03dc0c684cd034a086428b901f075a1fdc03890cd021213b43048c08821303dcb2a8157036a029c12690b681fb063426680d9029e144c8f3853d102e42a407880fd029a13dc98440fd8a124c22078c0df203e03bc0d240d98d9e1c8414282a3067603b439a83f7000502de28b9360807300e414540998d3e117c35c907d25d618a442b8067076e0ddc277839b050d011ea7180f110ca542c1418046811f0684000407380e635aa03fc00104b601fa03dc12902f501962f785ea8087093421e803f8c8a000200dcc070007000c529400d80220002001c00d0036000c015809917fe029c0b9806f0482023c06c86ba8007003401f80b7000500360b9817b2ba5000e006800300362ccc0b982410132249403d8bff05fe010c554403f813200fc03b800701d60944019803727fa05ecac5816f044a2ffa01fc01b1c4a2cca00dc173057a01bc00d89eb01ee120459484c100ca046a00dc09902e601bc120801b15522ffc05380d901f9006e0948173057a01bc1208099110e00fc292854d0f721eec8d187590226006c069409982e62cd452982410df602646318aa881332cd437d817314a6090403782bd02fe27ac082809905fe4c4c05380d914a603f62a6817281b31eec3ac80d0813309d41a8848910ed01fe13e824d051101d62d983c304b501264a38000807f00fc03f8b1880870acc154403f898e0acc0138001930a000200dc09d04b100060008293021100060fc80010a6a006c196914b2852067c263803f0242010c09d81af0df6540c40b80b522d61404024812b02162b62024c53501de09bc993404380364554000403f8036423c000401b858a006c2408001283a067c09590791032468cac781988037000400d81d7035e05d4a0d80ab2a4609b407180df0d1a04aa00dc13b0036048416281f9000204640cf84c52a062064402826d27ee487ca868695025609a40b3401b85ba000601f80010036067c02180490276540c40a8819219a201403a82c50d724dec0848adb0ede04fca2984a32a8604aa03ac04300024424084807511e60712024c0010d86010c00d819f007e0124084809912060b1204cc00100861b0c024810900ea0714329803f024a006c0cf851303f250042828707098e03dc29c8815103243343eb8157014e10fc140819909420e6c12696c30b66036203ac03f024a006c0cf85130131012600d819f0086144c000803f0e1248fc91281c48087012401f800100ea010a024c03f0036067c0218303098e03dc8388819234634fc52a40438036067c024803e8037010c1218001001204ec14a82c5007e0a6407e8109040a147435c95b30eee20148d1801b01c62fe4a29812a81fb0a6428e81f90002002409d803f052a0b1407e87090666193c900946103aa26dc12e856d071a04ac34f8517225e037c3af89312772071426480e304f2056406282890b0e00ac86042998002002414c813a84870004004853704850a661618198852b0004021829322120422149c2fb004108d628c823483db12f41cf407f87e601fa0c7c52503d9031e28a80c6811b063c046409b8142026a148c72103f90a3e09a93ee851b262c0f5417d830a05f2145c3b30725) (ReplayFast.packedGroup 6 0x2f40074027801e02f4168803b003a06244058047091609ac0134047803a08240078049096600740c4810321421d8a008c04b00222c4201dc01d0312202c0078049020612cc05e803b008e2c44025c035265e09f421c4047809212cc007801d017a00ec0c4880b287a552201dc2092142100a013c22f00960b4c02a401d801e0124081804f101602cc3b1400f801e0044013803b0dfa116400e8049020604a4a4a8057008e05b4049827712c2050c16a80032d0a097c07590a702e1011e0b08ee6807700740a0880b0316011a007c01d004e012425581290a6a003c0a0803b1016051c09985650ad25a14a76822b052e190c387400f803a524c456858d004e012425581290a6a003c0a190ec803b0124081801d031203b440580270092040c031801108b237f472580c1292a3592031c1fb0c3604c2013c0490206041406b84ab0a6a009c0c582a702c21d8c0c783c50135017e0e98002804f0124081804f0042009c3b181d300b30bec00140559ad237c2025ce311f8a030c6e8402780aa009a024d077262603ac073804b01ce03ac83b814126260124989820700b24c4c4a4856719b501660c28cda80af11646b2405580aa2afa027c18b03125a140018907009e015616a82d31f25013e0c581892d0a000c55f890680970044024c18119b50116022800080672e6438b402f81c63e42015c03314664cba012c2cb0cfe0002011c6870001006e0f481a103ed001e00d80072b6e003a00fc2550005006e003804d1241001e11b8eb7000e2b3c74b81ab1d0e54d402480071d6e3a5c0d58e8704e63aec75887131d71001e024800704ca013c02580070092006c03181e121aa1bfc02f80690055006e1688e571d5a0354142824f0f42435413987471d6a025c01780e4800f012c0c38eb1009206ec02b800705360a74756804700460b4c00181d30d3600cc09b8101003d001e02b8c29185656642ad801b004a098c00380db0b5a555c0154025985230ac51c82e705d21a6c49090f906fd006eacc804f004a006c34d892103825362027cead1d62000c51c82d3042e3aca025c04904e206ec02b94948093013c0248eb71d5e072c0258cf68093313c02495bb001d013e02781ad1d8e06c474c404f9d6e3794757404b862a313a024c04903ea3b240e38ee880933b0c0e38ed0808f3b04013c2eb0005009610b8a3880473b6474681bd1d65006e17582030d36248420896608033096c0004003930a00640bb801b0006060c03780230032027c0bb4023846e11fa00dc023213a060c00d80450472000446885bf00e6008c00c802509020f22012c01b0472008c00c8177004a0de40134025830601bc00d823911a2357a00dc0230012045400c8177030606d400d827b00020914a43401b836a008c26b8019003605e4363804b064a1fb40a740198306006400181a10002091401184d70a5e149403780f9004a06d430484b907ce4774221824d086e42dc02390f5027a2f5c00b960d1a75011e22183e7034201945cd4019830601bc07c8237003200de4688d3c8033131c29f881b109220843ae8183046e03e40378023003605e403480370002591c06985b3013a00646704037804601a4263853f10421d740c1823701f201bc12d805d01c20a2406480c500ee034c01b86d0804b008c00481150c1205a411f82df18d60bfc05680ed029d006e012801b064a013a00dc01b0046053c02380090006060c28982b700de0242023c01b029e0a1408a8227008e23fc00140478036009428f81a1008a011c0bb81b5015a0bca00dc0250046006c159851f00a200241928045008e27c46218b26804b008c24080230092006c00480250002091c55289f1165e006c05580df0982015440087512689015628b84c10046006c00482b30156037c9a28b751b7a1d9c8d1871122ae1ee48a98351126a0162024c0250002008c0b4814f0092000c07680090dfa05d405582ff022a4aa406f938510f621fc85488490902039c0d281c30982145c23a817706f21c7c11c820e804b0094027c0030036012628993cf0305009e24081a4804b00040aa828500460024113804f022a47640ad87e1108606d40128239049a0a448cd92d109c213ac05390b7087a05dc310807d287d00960278155050a008c0048227022a056c0da91d90ece051407d84cb1f9206e481780df0736540414881a523364b4427580a7046a42dc0bb402380aa009c024807900aa012400d8027004a008c0d0804500c2132458a4049804e00940248055012a502400181cf03422a8a04ac04911ba009c02a8025000202640118aa30fb602bc0588095154d026602a8027004a5024001402780aa009416080270132006c35c83250342011403089e513ce55b403889e925d61a542154099804e01244e68055004a0b0426683250fbe000a013c02500aa0b042668049000202644e680af0156009a057c0550092009416080df23be03bc55340998002009402a801b048e026405d8001004a015400d824729f2038c04c888f0a3e02544f486670162435c61287e510de16dc4f2409985821bf40ba80ab013a037c3a5876d23461d643dc80cf26420d42012c04900aa00944978aad0036026406689ee813301540248aad00f201540248aad0566006c0228b251886018203cc04f00010126012804901b2009202ac025031a026406c800100aa))) (q (ReplayFast.packedGroup 6 0x67400586fb0022045a005c001130a00140e8860f000e1a5404f92c70982146438b80b710e60ddc3f4800b0e6e069a008c001130a00140e8860f000e1a5404f8481033a4b1c034801d00ce01d40f7888b0049001e003800101f2222c0084007800e00764c2800503ee08dc07c84508027261400281f7046e03e40378036800f001c006c8d1001a003e0388d3d000201c401081f503b6004c6b692dd1a610026000800d130a0014053929302f60022003c29300ee000400384c7130a144c29e88192346003c00cc1dd2b1e07a2007c007098e2614289853d102e44fc3f195072c861cdc1ef800f035200fc01a80a8801f131c4c285130a7a2054002800f02f6008c77391d9006a06fa007c04f0062025c00e400782420034002800f02f6001c4c2801904023bca007c12100320cdc007817d0a2600044c29319098e14f440b87e30052077c39b81cc805304a494880a7130a4c64263853d1032468c4028815023a149c01480390d3e30046be802b021a4c9201cc00103924a940b5402b930a117c40186b5032100a600089852632131c29e88170a4e125c9f8825703ca06440db819503d200a437d852b192e0f8401582d722710066034801919c100be05c80470ad900b601a80428057010400f8065005a01240454029807a03e40094027849a00a2012c6c30dda099c35286a927fa02449c440238046052c35f8163098a4734187804f003a0bfc04b40238002078c240815320f2205c3f183ff0e6e0ddc1bc800b03650076000800d0022004c01e8365014a017c2464009800e07a2002c023003a02b4004809b008a01840388d65000a392a00ec51f00124b3c04d898502c613342a180230a3e0024967809b01c6133c00e40238002002404d804500462844017807110aa359450d80391341008e28f8009259e011401181cd00a22ef481d82f900ed008e00080450a6e073c03081e700e20144843807705190026013807100460bf40044023804e23446aa40098002009c04d80450046078c0f3839d0996310c29487c70562077c2d9800903d601b40dc81dc8047009c28f809b008a14dc01181b3039e01c407b81cd001206fc01281c90a2a0de411880df00b601ac0d44025808a008c29b809b0366073c24081cc8047009400080270046317c04d800d00e212040a980c706f234f44748fe8804b026c013802318be132c28f8163003a133c23e819680471fbc3f18736803b00040f181530a2a0de40f680f308e5006e000802a8007000c0af4011800202cc56e40038002000c0e8400b80d201fa001c1cf0271000607c80250022000c01180110162000c0128001029254d400880128003004400081850025000600880b1000600940008261003a07cc17d801b004a000c005824880370044012823b046e0fcc00d804b032d0006012801100060002025c36f1dcd000e07c8003002308fc0128fee8007000c00680250022014c098805701321232008c00d004a02c402692df00f656ec56e400380aa00440018525011e004c02595bb02f601f2025c0130b0e02c4012848d082e014c25f804b043e084202ac0030019004602c8003004a003402980132b6208b4add8055004a0d7405a821d0146004404140598006009402e85a500b2022404084df00c50206001805d0102161c009408180ba016404480810096028a001c025047e03e463b8c75010e076410581850b0e024c04a8002810f03e401280ab010e0aaa055c5810155021e01280f92b6e021a024c165001d0006024800080eb01d4000401b8036000205cc0f5000102d60c9800080c30184000400382ba000a059c1fb0001002e0058002811b023400040b181c20002009c013000102be05a80028157195c86f40a3851e000a014c0290001022e0458002814343ac001405180a2000204dc3250001026616890fe812f1c3400140958cae5362049c6571d4d02466478000810322c4000407da9ee000a03dc2d1080501e631b800080ef0004416800280e755e40014065a41a000a031c5db00050176338800080b319a400040578c72000202ac1350005014e3418000809f04bc001404b84ba000a018c331000500b61968002800b014c9978005017d009607c8025026200b407c8025025a5522016c40b01f2009402e86130cea00c412995af0495009602780f90822009402e802c804b2344012402d800208fc3048ff8804b104401280f90029009609780a3014203e42088089080a009429a804b0662003c07f8123069211ac1098056804b0154adb841101f2439c2a78551004a015c05180a101f2104404484050442086c111802d00b219540d0817a80b3110c0bd4057882203e42464055ab6e103c097814d01be03e42068055088a017437f80070476020202ac001047e03e475e404f80b20082016c5330e1200b200ec0210292076c00e404b866204d411483ce80931a1ca9a8012808f08540004041a296000a01dcddf00f602e201ac27d0001007600e80c8804f09ec000401d9a563ec2008c129007605b40a1801d03120124081810501ae12ac29a83c5218a1d8a007c027000600740c48049096a12cc25584a5001e0104008400f804e000c00e8189009212d425984ab094a003c008c1d30869003e00e81890076202c01a8b110022003c02484b304124e0c06e4011807600740c4880b001e012408180108077) (q (ReplayFast.packedGroup 4 0x34016400b8002000c263853f102e001c34a800b0002000c263853f1032468c002800902f6001c34a8985106a037c62c80a1003e004400c400ba9b605aa004c0010006131c4c285130a7a205c00480070d2a536c0f440098002000c26389850a2614f440b88192346563c004800f03b90026000806f0006131c4c2800b0a2614f440b913f000e1a54046801103d62ba437d87170006131c289853d10421d7400481ff0195004600184c70a2614f440b800fac0a001a005c003001641e400386952bf6000c00590791032468c4028001000e1a544c2800f03bd002e0008003130a002c83888170fc600440e4873702d50046002800708ca00ec3568001025214d400380f9010a439c00a400b8002000c26380070d2a261400581df0a2614f440c88052346003e6be81e88017000c0038695130a00148378819100a002c01d819b20fa4c640d1400b8002001c4c2800b00ce01c40378035049a01e4007965f08f21a9c00b81f1005d003e4c2828701d20652005c09d000641bc410875d0196034c053800b0466003c016400b8006027483788210eba032c053801b0059000e0008985000a07440038695013e1464307800b0272000c0098011034e536c1f0887510b200cc83e86f9015e041a008c985000a002c0018035004d002e4c280050902) (ReplayFast.packedGroup 2 0x1000e001407c8ff8800300049538002800f08fc00140058c12000e00386950006131c16c800b000a00240bd80728017000400184c70a7e205c00480070d2a261400594db03c5002e00184c7000e1a5416c80010006131c29f8815219a261400582ff070e49bc053801103ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38563 : (runProg 6 (evenMask 217) (s38563,get4 s38563 0) p38563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h40 h62 h64 h76 h78 h84 h87 h90 h94 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38563 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R (R (R Z7704 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨(R u22 Z1118 22),Z5276,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R Z1967 u40 40),(R (R Z6100 u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2731,(R (R Z7030 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3885,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5396 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2204,(R (R Z6490 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2889,(R (R Z7291 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z554 107),Z4503,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1573,Z5713,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R (R Z6773 u16 16) u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7407,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4626,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6917 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,Z7568,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R (R Z7765 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u87 Z1190 87),Z5297,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1995,(R Z6234 u16 16),Z1995,Z1995⟩,⟨Z2787,(R Z7086 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z282 78),Z4224,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1393,Z5654,Z1393,Z1393⟩,⟨(R u107 Z2228 107),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2963 62),(R (R Z7323 u16 16) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4529,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,Z5733,Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z6801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R (R Z7433 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z981 87),Z4693,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1802 43),Z5823,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2588 49),Z6941,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3560,(R (R Z7599 u40 40) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7791 u94 94),(R u65 Z69 65)⟩,⟨(R u8 Z1218 8),(R Z5358 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2076,(R Z6314 u94 94),Z2076,Z2076⟩,⟨Z2821,(R (R Z7151 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z354 8),(R Z4272 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u12 Z1432 12),Z5672,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6700 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3028 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z708 78),Z4560,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1625,Z5755,Z1625,Z1625⟩,⟨Z2479,(R Z6839 u94 94),Z2479,Z2479⟩,⟨Z3323,(R Z7474 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z1004,(R Z5200 u84 84),Z1004,Z1004⟩,⟨(R Z1862 u40 40),Z5854,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2648,Z6972,Z2648,Z2648⟩,⟨Z3620,(R Z7634 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,Z7844,(R u65 Z128 65)⟩,⟨Z1293,(R Z5376 u84 84),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6432,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7218 u94 94),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z463 12),Z4472,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1503,Z5692,Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z6736,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R Z7379 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z755,Z4589,Z755,Z755⟩,⟨(R (R Z1674 u94 94) u128 128),Z5774,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6869 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,(R Z7522 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u22 Z1100 22),Z5258,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u45 Z1892 45),Z6014,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2679 u84 84),(R Z7002 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3671,(R (R Z7666 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R Z7734 u94 94),(R u65 Z22 65)⟩,⟨(R u87 Z1178 87),Z5280,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1979,Z6120,Z1979,Z1979⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7047 u40 40),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4192 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1362,(R Z5402 u84 84),Z1362,Z1362⟩,⟨(R u43 Z2213 43),(R Z6534 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R Z7297 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4514,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1579,Z5718,Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6779,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3147 109),(R Z7414 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4640,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,Z5802,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,Z7573,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R Z7771 u94 94),(R u1 Z41 1)⟩,⟨(R u87 Z1195 87),Z5303,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2017 u40 40),(R Z6246 u16 16),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2801,Z7102,Z2801,Z2801⟩⟩,⟨⟨(R u8 Z302 8),Z4232,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1409,Z5658,Z1409,Z1409⟩,⟨(R u107 Z2233 107),(R (R Z6626 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2987 90),(R Z7330 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4537,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1608,Z5738,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6809 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3236 u64 64),Z7449,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z992,Z4706,Z992,Z992⟩,⟨(R u107 Z1819 107),Z5828,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z6946,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3578,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R (R Z7796 u64 64) u94 94) u128 128),Z88⟩,⟨(R u87 Z1236 87),(R Z5363 u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2081,Z6336,Z2081,Z2081⟩,⟨(R u87 Z2828 87),(R Z7161 u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4284 u84 84),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1443 90),Z5676,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2250 43),Z6716,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R Z7358 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4564,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1636,Z5760,Z1636,Z1636⟩,⟨(R Z2485 u128 128),Z6844,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3327,(R (R Z7482 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z1008,(R Z5205 u84 84),Z1008,Z1008⟩,⟨Z1875,Z5863,Z1875,Z1875⟩,⟨Z2652,Z6978,Z2652,Z2652⟩,⟨Z3639,(R Z7646 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3873,(R (R Z7850 u64 64) u128 128),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u90 Z1337 90),(R Z5381 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,Z7234,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),Z4479,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1510,Z5697,Z1510,Z1510⟩,⟨(R u45 Z2309 45),Z6743,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,(R Z7388 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z772,Z4595,Z772,Z772⟩,⟨Z1678,Z5779,Z1678,Z1678⟩,⟨(R u113 Z2519 113),Z6876,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3433,(R (R Z7530 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u22 Z1104 22),Z5262,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u109 Z1924 109),(R Z6040 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R Z7007 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3677,(R (R Z7672 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u65 Z26 65)⟩,⟨(R u87 Z1182 87),Z5285,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1985,Z6154,Z1985,Z1985⟩,⟨Z2763,(R (R Z7059 u16 16) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z227 65),Z4210,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,(R Z5407 u84 84),Z1382,Z1382⟩,⟨(R u43 Z2218 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2937 113),(R Z7302 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4519,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1588,Z5722,Z1588,Z1588⟩,⟨(R u45 Z2331 45),(R Z6784 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 Z3165 62),Z7419,(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨(R u90 Z929 90),Z4656,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1778,Z5808,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z6928 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7584,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7776 u40 40) u94 94),(R u1 Z45 1)⟩,⟨(R u87 Z1200 87),Z5309,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2022,(R (R Z6260 u16 16) u94 94),Z2022,Z2022⟩,⟨(R Z2810 u23 23),(R (R Z7127 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z340 87),Z4240,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1413,Z5663,Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R (R (R Z6672 u40 40) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2999,(R (R Z7334 u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4544,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1612 87),Z5743,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3260 u128 128),(R (R Z7455 u40 40) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z996,Z4717,Z996,Z996⟩,⟨Z1833,Z5836,Z1833,Z1833⟩,⟨Z2626,Z6959,Z2626,Z2626⟩,⟨Z3609,(R Z7618 u40 40),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R Z7820 u40 40),(R u1 Z104 1)⟩,⟨(R Z1276 u26 26),(R Z5367 u84 84),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2089,(R Z6366 u94 94),Z2089,Z2089⟩,⟨(R u87 Z2832 87),(R (R Z7169 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4298 u84 84),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1466,Z5682,Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z6723,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R (R Z7365 u16 16) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4570,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5764,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6851 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z7497,Z3339,Z3339⟩⟩,⟨⟨(R Z1068 u23 23),Z5249,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1883,Z5972,Z1883,Z1883⟩,⟨Z2665,(R (R Z6991 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3651,(R Z7652 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3877,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u90 Z1347 90),(R Z5385 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,Z6466,Z2175,Z2175⟩,⟨Z2873,(R (R Z7259 u40 40) u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u90 Z505 90),Z4492,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1516 u94 94),Z5702,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z776,Z4601,Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5785,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R u22 Z1108 22),Z5267,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3683,Z7678,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R (R (R Z7758 u40 40) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u87 Z1186 87),Z5291,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1991,Z6186,Z1991,Z1991⟩,⟨(R Z2783 u86 86),Z7069,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z4217,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1386,(R Z5412 u84 84),Z1386,Z1386⟩,⟨(R u43 Z2224 43),(R Z6586 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,(R Z7310 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z589 12),Z4525,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u87 Z1600 87),Z5727,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6793,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7428 u40 40),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4676,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1782,Z5815,Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z6936,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3528,Z7593,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R (R Z7785 u40 40) u94 94),(R u65 Z65 65)⟩,⟨(R u22 Z1214 22),(R Z5354 u84 84),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,⟨(R u87 Z2817 87),(R Z7140 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z344,(R Z4266 u84 84),Z344,Z344⟩,⟨Z1422,Z5667,Z1422,Z1422⟩,⟨Z2242,(R (R Z6688 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u43 Z3009 43),(R Z7339 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4552,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1616 87),Z5749,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6824,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3317,(R Z7459 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1000,(R Z5196 u84 84),Z1000,Z1000⟩,⟨Z1853,Z5847,Z1853,Z1853⟩,⟨Z2643,(R Z6965 u40 40),Z2643,Z2643⟩,⟨Z3616,(R (R Z7626 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R Z7833 u40 40),(R u65 Z118 65)⟩,⟨(R u90 Z1284 90),(R Z5372 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2099 u72 72),(R (R Z6400 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2841,(R Z7184 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R Z4309 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z5687,Z1471,Z1471⟩,⟨(R u107 Z2276 107),(R Z6732 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,(R Z7372 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4574,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,Z5769,Z1659,Z1659⟩,⟨(R u113 Z2511 113),Z6859,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,Z7507,Z3395,Z3395⟩⟩,⟨⟨(R u22 Z1096 22),Z5253,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1887,(R Z5993 u94 94),Z1887,Z1887⟩,⟨Z2675,Z6996,Z2675,Z2675⟩,⟨Z3656,(R Z7656 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3881,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5391 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2195,Z6478,Z2195,Z2195⟩,⟨Z2882,(R (R Z7277 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4498,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u62 Z1523 62),Z5709,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2317 109),(R Z6769 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,Z7401,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z819 78),Z4608,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1742,Z5792,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z6895 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,Z7557,Z3464,Z3464⟩⟩,⟨⟨(R u22 Z1112 22),Z5271,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1962,(R Z6068 u94 94),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z7022 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,(R (R Z7684 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7708,(R u65 Z19 65)⟩,⟨(R u87 Z1175 87),Z5277,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1969 u40 40),(R Z6108 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2734,Z7032,Z2734,Z2734⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5397 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2205,(R (R Z6492 u64 64) u128 128),Z2205,Z2205⟩,⟨(R Z2890 u128 128),(R Z7293 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4504,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1575,Z5714,Z1575,Z1575⟩,⟨(R u109 Z2324 109),(R Z6774 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3121 45),(R (R Z7410 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4628,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,Z5798,Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R Z6919 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R Z7569 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R (R Z7767 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u87 Z1192 87),Z5298,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1996,(R Z6236 u16 16),Z1996,Z1996⟩,⟨Z2790,Z7091,Z2790,Z2790⟩⟩,⟨⟨(R u78 Z291 78),Z4226,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1395,Z5655,Z1395,Z1395⟩,⟨(R u107 Z2229 107),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2970 u26 26),(R (R Z7326 u16 16) u40 40),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z633 45),Z4532,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1605,Z5734,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6802,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3232 u64 64),(R Z7444 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4694,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1807,Z5824,Z1807,Z1807⟩,⟨(R u49 Z2591 49),Z6942,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3561,(R Z7600 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R Z7792 u94 94),(R u65 Z70 65)⟩,⟨Z1219,(R Z5359 u84 84),Z1219,Z1219⟩,⟨Z2077,(R Z6316 u94 94),Z2077,Z2077⟩,⟨(R u87 Z2822 87),(R Z7152 u40 40),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4274 u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1433 12),Z5673,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u43 Z2247 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),(R (R Z7353 u16 16) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z710 78),Z4561,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1626,Z5756,Z1626,Z1626⟩,⟨(R Z2482 u128 128),Z6840,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3324,(R Z7475 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z1005,(R Z5202 u84 84),Z1005,Z1005⟩,⟨(R Z1863 u40 40),Z5856,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2649,(R Z6973 u94 94),Z2649,Z2649⟩,⟨Z3632,Z7639,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R (R Z7845 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1306,(R Z5377 u84 84),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6434,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7221 u40 40),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z474 12),Z4476,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1506,Z5693,Z1506,Z1506⟩,⟨(R u45 Z2306 45),(R Z6739 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3078 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z756,Z4592,Z756,Z756⟩,⟨(R (R Z1675 u94 94) u128 128),Z5775,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6871 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R Z7525 u40 40),Z3417,Z3417⟩⟩,⟨⟨(R u22 Z1101 22),Z5259,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z1898 45),(R (R Z6025 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2680 u84 84),(R (R Z7003 u40 40) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3672,(R Z7667 u40 40),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R Z7735 u40 40) u94 94),(R u65 Z23 65)⟩,⟨(R u87 Z1179 87),Z5281,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1981,Z6132,Z1981,Z1981⟩,⟨(R u22 Z2750 22),(R Z7053 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1365,(R Z5403 u84 84),Z1365,Z1365⟩,⟨(R u43 Z2214 43),Z6553,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2916,(R (R Z7298 u16 16) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u12 Z567 12),Z4516,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1582,Z5719,Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6780,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3150 109),Z7415,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4646,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,Z5803,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z6924 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,Z7574,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R Z7772 u94 94),(R u1 Z42 1)⟩,⟨(R u87 Z1196 87),Z5304,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2018 u40 40),(R Z6248 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2804,Z7103,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z305 8),Z4234,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1410,Z5659,Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2988 90),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4538,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1609 87),Z5739,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6812 u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3237,(R (R Z7452 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z993,Z4708,Z993,Z993⟩,⟨(R u107 Z1827 107),Z5831,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z6949,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3581,Z7608,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R (R (R Z7807 u40 40) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z5364 u84 84),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2083,(R (R Z6346 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u87 Z2829 87),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4288 u84 84),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1446,Z5677,Z1446,Z1446⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6719,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z719 78),Z4566,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R Z1646 u16 16),Z5761,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2486 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3328,(R (R Z7485 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z1009,(R Z5207 u84 84),Z1009,Z1009⟩,⟨Z1876,Z5865,Z1876,Z1876⟩,⟨Z2659,Z6980,Z2659,Z2659⟩,⟨Z3641,Z7647,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3874,(R (R Z7851 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u90 Z1341 90),(R Z5382 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2869,(R (R Z7256 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4480,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1513 u94 94),Z5698,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2310 45),Z6744,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3098,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z773,Z4596,Z773,Z773⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5780,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3434,(R Z7531 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u22 Z1105 22),Z5263,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1925 109),Z6042,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2693 49),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3679,(R Z7673 u40 40),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7750,(R u65 Z27 65)⟩,⟨(R u87 Z1183 87),Z5286,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1988,Z6156,Z1988,Z1988⟩,⟨Z2772,(R Z7060 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z4212,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R Z5408 u84 84),Z1383,Z1383⟩,⟨(R u43 Z2221 43),(R Z6574 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2942,(R Z7303 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4520,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1591,Z5724,Z1591,Z1591⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6788,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 Z3176 62),(R (R Z7422 u64 64) u128 128),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4660,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1779,Z5810,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3519,(R (R Z7587 u64 64) u128 128),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R (R Z7781 u64 64) u94 94) u128 128),(R u65 Z62 65)⟩,⟨Z1201,Z5311,Z1201,Z1201⟩,⟨Z2026,(R Z6278 u16 16),Z2026,Z2026⟩,⟨(R Z2813 u23 23),Z7133,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z341,Z4244,Z341,Z341⟩,⟨(R u12 Z1419 12),Z5664,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2239 107),Z6674,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3002 43),(R Z7335 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4549,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1613 87),Z5744,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6819,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3261 u128 128),(R Z7456 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z997,Z4719,Z997,Z997⟩,⟨Z1837,Z5842,Z1837,Z1837⟩,⟨Z2628,Z6961,Z2628,Z2628⟩,⟨Z3613,(R Z7619 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3849,(R (R (R Z7822 u40 40) u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R Z1279 u26 26),(R Z5368 u84 84),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2092,(R Z6368 u94 94),Z2092,Z2092⟩,⟨(R u87 Z2833 87),(R (R Z7171 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4300 u84 84),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1467,Z5683,Z1467,Z1467⟩,⟨(R u107 Z2271 107),(R Z6725 u40 40),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,(R (R Z7366 u16 16) u94 94),Z3047,Z3047⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4571,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5765,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6852 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,Z7502,Z3388,Z3388⟩⟩,⟨⟨(R u87 Z1082 87),Z5250,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,Z5976,Z1884,Z1884⟩,⟨Z2666,(R Z6992 u94 94),Z2666,Z2666⟩,⟨Z3652,(R Z7653 u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3878,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1348 90),(R Z5387 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,Z6468,Z2176,Z2176⟩,⟨Z2876,(R Z7261 u94 94),Z2876,Z2876⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨(R Z1517 u94 94),Z5704,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2314 109),(R Z6764 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3102,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z806 78),Z4602,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6885 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7552 u40 40),Z3460,Z3460⟩⟩,⟨⟨(R u22 Z1109 22),Z5268,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7016 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3684,Z7680,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,Z7759,(R u65 Z31 65)⟩,⟨(R u87 Z1187 87),Z5292,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1992,Z6188,Z1992,Z1992⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7073 u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z244,Z4218,Z244,Z244⟩,⟨Z1388,(R Z5414 u84 84),Z1388,Z1388⟩,⟨(R u43 Z2225 43),(R Z6588 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u62 Z2952 62),(R Z7315 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4526,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1601,Z5728,Z1601,Z1601⟩,⟨(R u109 Z2356 109),Z6794,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7429,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4680,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1784,Z5817,Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R Z6937 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3555,(R (R Z7596 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),(R u65 Z66 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5355 u84 84),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2046,Z6298,Z2046,Z2046⟩,⟨Z2818,(R Z7141 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z345 87),(R Z4267 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u12 Z1423 12),Z5668,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u43 Z2243 43),Z6690,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3011 43),(R Z7341 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z698 78),Z4553,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1617,Z5751,Z1617,Z1617⟩,⟨(R (R Z2457 u16 16) u40 40),Z6825,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3319,(R (R (R Z7460 u64 64) u94 94) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1001,(R Z5197 u84 84),Z1001,Z1001⟩,⟨(R Z1858 u40 40),Z5849,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2645,Z6966,Z2645,Z2645⟩,⟨Z3617,Z7628,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R (R (R Z7836 u40 40) u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u90 Z1286 90),(R Z5373 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2100 u72 72),Z6412,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),(R Z4312 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1477,Z5688,Z1477,Z1477⟩,⟨(R Z2294 u76 76),Z6733,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3073 u64 64),(R Z7373 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1668,Z5770,Z1668,Z1668⟩,⟨(R u113 Z2512 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3397,Z7508,Z3397,Z3397⟩⟩,⟨⟨(R u22 Z1097 22),Z5254,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1888,(R Z5994 u94 94),Z1888,Z1888⟩,⟨(R Z2676 u84 84),Z6997,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3658,(R Z7658 u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3882,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5392 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2201,Z6480,Z2201,Z2201⟩,⟨Z2885,(R (R (R Z7282 u40 40) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4499,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5710,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u109 Z2320 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7402 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4612,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1753,Z5793,Z1753,Z1753⟩,⟨(R u49 Z2529 49),Z6897,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,Z7562,Z3465,Z3465⟩⟩,⟨⟨(R u22 Z1113 22),Z5272,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1964 u40 40),Z6086,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7023 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3710,(R (R Z7686 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z7711 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u87 Z1176 87),Z5278,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1973,Z6112,Z1973,Z1973⟩,⟨(R u62 (R u22 Z2743 22) 62),(R (R Z7033 u64 64) u128 128),(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3934,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R Z5399 u84 84),Z1360,Z1360⟩,⟨Z2206,(R Z6498 u94 94),Z2206,Z2206⟩,⟨(R Z2891 u128 128),(R Z7294 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4510,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1576,Z5716,Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z6775 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),Z7411,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4632,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,Z5799,Z1769,Z1769⟩,⟨(R u113 Z2551 113),(R Z6920 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7570,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R (R Z7768 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u87 Z1193 87),Z5299,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2008,(R Z6240 u16 16),Z2008,Z2008⟩,⟨Z2793,(R Z7098 u94 94),Z2793,Z2793⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4228,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1407,Z5656,Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2976 90),(R Z7327 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4534,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),Z5735,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3234 u64 64),(R Z7447 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z990,Z4696,Z990,Z990⟩,⟨(R u107 Z1815 107),Z5825,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),Z6944,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,(R Z7601 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R (R (R Z7793 u64 64) u94 94) u128 128),(R u65 Z71 65)⟩,⟨(R u8 Z1220 8),(R Z5360 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2078,Z6332,Z2078,Z2078⟩,⟨(R u87 Z2823 87),(R (R Z7157 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4276 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1435 u26 26),Z5674,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2248 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),(R Z7354 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 Z712 78),Z4562,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1627,Z5757,Z1627,Z1627⟩,⟨Z2483,Z6841,Z2483,Z2483⟩,⟨Z3325,(R (R (R Z7478 u40 40) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1006,(R Z5203 u84 84),Z1006,Z1006⟩,⟨Z1869,Z5857,Z1869,Z1869⟩,⟨Z2650,(R Z6976 u40 40),Z2650,Z2650⟩,⟨Z3633,(R (R Z7642 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R (R Z7847 u64 64) u128 128),Z139⟩,⟨(R u90 Z1335 90),(R Z5378 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6436,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7229 u94 94),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4477,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1507,Z5694,Z1507,Z1507⟩,⟨(R u45 Z2307 45),Z6740,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3087,(R (R Z7384 u16 16) u40 40),Z3087,Z3087⟩⟩,⟨⟨Z758,Z4593,Z758,Z758⟩,⟨(R Z1676 u128 128),Z5776,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2517 113),(R (R (R Z6873 u40 40) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3418,Z7526,Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1102 22),Z5260,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1913,(R (R Z6028 u64 64) u128 128),Z1913,Z1913⟩,⟨(R u49 Z2682 49),(R Z7004 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3674,Z7668,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7736 u94 94),(R u65 Z24 65)⟩,⟨(R u87 Z1180 87),Z5282,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1982,(R Z6134 u94 94),Z1982,Z1982⟩,⟨(R u62 (R u22 Z2752 22) 62),(R Z7056 u16 16),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u65 Z225 65),Z4208,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R Z5404 u84 84),Z1371,Z1371⟩,⟨(R u43 Z2216 43),Z6554,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2924 113),(R Z7299 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4517,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1584,Z5720,Z1584,Z1584⟩,⟨Z2329,Z6781,Z2329,Z2329⟩,⟨(R u109 Z3151 109),(R Z7417 u40 40),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z883,Z4648,Z883,Z883⟩,⟨Z1774,Z5806,Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R Z6926 u16 16) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,Z7576,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R Z7774 u94 94),(R u1 Z43 1)⟩,⟨(R u87 Z1197 87),Z5306,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2020 u40 40),(R Z6256 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2808,(R Z7112 u40 40),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z309 8),Z4236,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1411,Z5660,Z1411,Z1411⟩,⟨(R u107 Z2236 107),Z6638,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2992 90),(R Z7332 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4540,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1610,Z5740,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6813,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3252,(R Z7453 u94 94),Z3252,Z3252⟩⟩,⟨⟨Z994,Z4710,Z994,Z994⟩,⟨(R u107 Z1828 107),Z5832,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z6955,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3585,(R (R Z7611 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R (R Z7814 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1254,(R Z5365 u84 84),Z1254,Z1254⟩,⟨Z2086,(R (R Z6348 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2830,Z7163,Z2830,Z2830⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R Z4292 u84 84),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨(R u90 Z1452 90),Z5679,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6721,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3042 107),(R (R Z7362 u16 16) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4568,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5762,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6848 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R Z7488 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z1042,Z5247,Z1042,Z1042⟩,⟨Z1881,Z5867,Z1881,Z1881⟩,⟨Z2660,(R (R Z6981 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3644,Z7648,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3875,(R (R Z7852 u64 64) u128 128),(R u12 Z156 12)⟩,⟨(R u90 Z1342 90),(R Z5383 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2155,(R Z6458 u94 94),Z2155,Z2155⟩,⟨Z2870,(R Z7257 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z503 78),Z4484,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1514 u94 94),Z5699,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2311 45),Z6746,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3099 u128 128),(R Z7392 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z774,Z4598,Z774,Z774⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5782,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3436,(R Z7534 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u22 Z1106 22),Z5264,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u109 Z1930 109),Z6044,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),(R Z7010 u40 40),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3680,(R Z7674 u40 40),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R (R Z7753 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u87 Z1184 87),Z5288,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1989,Z6160,Z1989,Z1989⟩,⟨(R Z2781 u126 126),(R Z7064 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4214,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1384,(R Z5409 u84 84),Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z6582 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4522,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1594 u23 23),Z5725,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2334 45),Z6789,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 Z3177 62),(R Z7425 u94 94),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨Z936,Z4664,Z936,Z936⟩,⟨Z1780,Z5811,Z1780,Z1780⟩,⟨Z2574,Z6933,Z2574,Z2574⟩,⟨Z3521,(R Z7588 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R (R Z7782 u40 40) u94 94),(R u65 Z63 65)⟩,⟨(R u22 Z1212 22),(R Z5352 u84 84),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2032,(R Z6280 u16 16),Z2032,Z2032⟩,⟨Z2815,(R Z7138 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z342 87),Z4252,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1420,Z5665,Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z6676,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3005 43),(R Z7336 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4550,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1614,Z5746,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6820 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3262 u128 128),(R Z7457 u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z998,Z4720,Z998,Z998⟩,⟨Z1840,Z5843,Z1840,Z1840⟩,⟨Z2633,(R Z6962 u94 94),Z2633,Z2633⟩,⟨Z3614,(R (R (R Z7622 u40 40) u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,Z7827,(R u65 Z116 65)⟩,⟨(R u90 Z1281 90),(R Z5369 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2097 u72 72),Z6384,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2834,(R (R Z7172 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z414 1),(R Z4301 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,Z5684,Z1468,Z1468⟩,⟨(R u107 Z2273 107),Z6729,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3052,(R (R Z7368 u16 16) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨Z1656,Z5767,Z1656,Z1656⟩,⟨(R u113 Z2509 113),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3392,(R Z7503 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u87 Z1083 87),Z5251,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨Z2668,Z6994,Z2668,Z2668⟩,⟨Z3653,(R (R Z7654 u40 40) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3879,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u90 Z1349 90),(R Z5389 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,(R Z6470 u40 40),Z2177,Z2177⟩,⟨Z2878,(R (R (R Z7264 u64 64) u94 94) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4496,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1518,Z5706,Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R Z6766 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3103 u128 128),Z7398,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z807 78),Z4603,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5790,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z6886,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R Z7553 u40 40),Z3462,Z3462⟩⟩,⟨⟨(R u22 Z1110 22),Z5269,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1949,Z6062,Z1949,Z1949⟩,⟨(R u113 Z2714 113),Z7018,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3688,(R (R Z7681 u64 64) u128 128),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z7762 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u87 Z1188 87),Z5293,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1993,(R Z6198 u94 94),Z1993,Z1993⟩,⟨(R (R Z2785 u86 86) u126 126),Z7078,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z247,Z4220,Z247,Z247⟩,⟨Z1391,(R Z5416 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2226 107),(R Z6594 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2957 62),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4527,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1602,Z5731,Z1602,Z1602⟩,⟨(R u109 Z2357 109),Z6796,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7430,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4684,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1789 43),Z5819,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6938,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3557,(R Z7597 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7787 u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1216 22),(R Z5356 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2047,Z6302,Z2047,Z2047⟩,⟨Z2819,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u87 Z346 87),(R Z4268 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u12 Z1430 12),Z5669,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2244 43),Z6694,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3016 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z699 78),Z4554,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1618 87),Z5753,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩,⟨⟨Z1002,(R Z5198 u84 84),Z1002,Z1002⟩,⟨(R Z1859 u40 40),Z5851,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2646,Z6967,Z2646,Z2646⟩,⟨Z3618,(R (R Z7629 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R (R Z7839 u40 40) u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u90 Z1287 90),(R Z5374 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2101 u72 72),(R Z6416 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2847,(R Z7193 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z455,Z4469,Z455,Z455⟩,⟨Z1489,Z5689,Z1489,Z1489⟩,⟨(R u45 Z2299 45),Z6734,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3074 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4580,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1672 u94 94),Z5771,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2513 113),Z6867,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,Z7510,Z3399,Z3399⟩⟩,⟨⟨(R u22 Z1098 22),Z5255,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1889,(R Z5996 u94 94),Z1889,Z1889⟩,⟨(R Z2677 u84 84),(R (R Z7000 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3665,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3883,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5393 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2202,Z6486,Z2202,Z2202⟩,⟨(R Z2887 u128 128),(R (R Z7286 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4500,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5711,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 Z2321 109),(R Z6771 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7405 u40 40),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5795,Z1754,Z1754⟩,⟨(R u49 Z2530 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,(R (R Z7563 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u22 Z1114 22),Z5273,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1965 u40 40),Z6094,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2725 113),(R (R (R Z7026 u40 40) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3712,(R (R Z7687 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R (R Z7729 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u87 Z1177 87),Z5279,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1976,Z6116,Z1976,Z1976⟩,⟨(R u62 Z2748 62),(R (R Z7036 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3946,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1361,(R Z5400 u84 84),Z1361,Z1361⟩,⟨(R u43 Z2212 43),Z6518,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),(R Z7295 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4512,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,Z5717,Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),Z7413,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4636,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z5801,Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z6922 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R Z7572 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R Z7769 u94 94),(R u1 Z39 1)⟩,⟨(R u87 Z1194 87),Z5302,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2012,(R Z6244 u16 16),Z2012,Z2012⟩,⟨Z2795,(R Z7101 u40 40),Z2795,Z2795⟩⟩,⟨⟨Z300,Z4230,Z300,Z300⟩,⟨Z1408,Z5657,Z1408,Z1408⟩,⟨(R u107 Z2232 107),Z6614,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2982 90),(R Z7328 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z638 45),Z4536,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1607 87),Z5737,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6808,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3235 u64 64),Z7448,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z991,Z4700,Z991,Z991⟩,⟨(R u107 Z1818 107),Z5827,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R Z7603 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,Z3828,(R (R (R Z7795 u64 64) u94 94) u128 128),Z87⟩,⟨(R u8 Z1221 8),(R Z5362 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2080,Z6334,Z2080,Z2080⟩,⟨Z2827,(R Z7159 u40 40),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z365 8),(R Z4280 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1440 90),Z5675,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6715 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u107 Z3035 107),(R Z7357 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u78 Z715 78),Z4563,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1630,Z5758,Z1630,Z1630⟩,⟨(R Z2484 u128 128),Z6843,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3326,Z7479,Z3326,Z3326⟩⟩,⟨⟨Z1007,(R Z5204 u84 84),Z1007,Z1007⟩,⟨Z1870,Z5859,Z1870,Z1870⟩,⟨Z2651,Z6977,Z2651,Z2651⟩,⟨Z3637,(R Z7643 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z7848 u64 64) u128 128),Z141⟩,⟨(R u90 Z1336 90),(R Z5379 u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6440,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7233,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4478,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1509,Z5695,Z1509,Z1509⟩,⟨(R u45 Z2308 45),(R Z6742 u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3092,(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z767,Z4594,Z767,Z767⟩,⟨(R (R Z1677 u94 94) u128 128),Z5778,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2518 113),Z6874,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3432,Z7527,Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1103 22),Z5261,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u109 Z1918 109),Z6032,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2687 49),(R Z7005 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3675,Z7669,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7737 u94 94),(R u65 Z25 65)⟩,⟨(R u87 Z1181 87),Z5284,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1984,(R Z6136 u94 94),Z1984,Z1984⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7058 u16 16),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z4209,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1381,(R Z5405 u84 84),Z1381,Z1381⟩,⟨(R u43 Z2217 43),(R (R Z6566 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2928 113),(R (R Z7301 u16 16) u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4518,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1585,Z5721,Z1585,Z1585⟩,⟨(R u45 Z2330 45),Z6783,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3153 u126 126),Z7418,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z907 u26 26),Z4652,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1775,Z5807,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R Z6927 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R Z7577 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R (R Z7775 u64 64) u94 94) u128 128),(R u1 Z44 1)⟩,⟨(R u87 Z1199 87),Z5307,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2021 u40 40),(R (R Z6258 u16 16) u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2809 u23 23),(R (R Z7117 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z326 u23 23),Z4238,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1412,Z5662,Z1412,Z1412⟩,⟨(R u107 Z2237 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2993 u126 126),(R Z7333 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4542,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1611,Z5742,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6814,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3258 u128 128),(R Z7454 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z995,Z4712,Z995,Z995⟩,⟨(R u107 Z1830 107),Z5834,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R Z7612 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R (R Z7817 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z1275 u26 26),(R Z5366 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2087,Z6352,Z2087,Z2087⟩,⟨(R u87 Z2831 87),Z7165,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4296 u84 84),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5681,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u107 Z2269 107),(R Z6722 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4569,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5763,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6850 u40 40) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7496,Z3337,Z3337⟩⟩,⟨⟨(R u22 Z1051 22),Z5248,(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1882,Z5870,Z1882,Z1882⟩,⟨Z2662,(R Z6983 u94 94),Z2662,Z2662⟩,⟨Z3649,Z7650,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3876,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u90 Z1343 90),(R Z5384 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2169,(R Z6460 u94 94),Z2169,Z2169⟩,⟨Z2872,(R Z7258 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4488,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1515 u94 94),Z5701,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3100 u128 128),(R Z7393 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z775,Z4600,Z775,Z775⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5783,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R (R Z6882 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3437,(R Z7537 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u22 Z1107 22),Z5265,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1931 109),Z6046,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z7012,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3682,(R (R (R Z7677 u40 40) u64 64) u128 128),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7755 u40 40),(R u65 Z29 65)⟩,⟨(R u87 Z1185 87),Z5289,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1990,(R (R Z6168 u64 64) u128 128),Z1990,Z1990⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4216,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1385,(R Z5411 u84 84),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R Z6584 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2947 62),(R Z7308 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4524,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1599,Z5726,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6792 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7426,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4672,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1781,Z5813,Z1781,Z1781⟩,⟨Z2575,Z6934,Z2575,Z2575⟩,⟨Z3522,(R Z7591 u40 40),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R (R Z7783 u40 40) u94 94),(R u65 Z64 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5353 u84 84),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2043,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2043,Z2043⟩,⟨Z2816,(R (R Z7139 u40 40) u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u87 Z343 87),(R Z4265 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u12 Z1421 12),Z5666,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2241 107),Z6682,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3007 43),(R Z7338 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4551,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1615 87),Z5747,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z6823 u40 40),Z2435,Z2435⟩,⟨Z3263,(R Z7458 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z999,Z4728,Z999,Z999⟩,⟨Z1841,Z5846,Z1841,Z1841⟩,⟨Z2639,Z6963,Z2639,Z2639⟩,⟨Z3615,Z7623,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R (R Z7829 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u90 Z1283 90),(R Z5370 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2098 u72 72),Z6386,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2840,(R Z7176 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R Z4304 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1469,Z5686,Z1469,Z1469⟩,⟨(R u107 Z2274 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3061,(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z746 u16 16),Z4573,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1657,Z5768,Z1657,Z1657⟩,⟨(R u113 Z2510 113),(R Z6857 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3393,(R Z7506 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R Z1093 u86 86),Z5252,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1886,Z5982,Z1886,Z1886⟩,⟨Z2671,(R Z6995 u40 40),Z2671,Z2671⟩,⟨Z3654,(R Z7655 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3880,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1353 90),(R Z5390 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(R Z6472 u40 40),Z2178,Z2178⟩,⟨Z2879,Z7274,Z2879,Z2879⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4497,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u22 Z1521 22),Z5708,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2316 109),(R Z6767 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3104 u128 128),Z7399,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z813,Z4604,Z813,Z813⟩,⟨Z1731,Z5791,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R Z6892 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,(R (R (R Z7556 u40 40) u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u22 Z1111 22),Z5270,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1950,(R Z6066 u94 94),Z1950,Z1950⟩,⟨(R u113 Z2718 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3707,Z7683,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3763,Z7764,(R u65 Z34 65)⟩,⟨(R u87 Z1189 87),Z5294,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1994,Z6218,Z1994,Z1994⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z7081 u64 64) u128 128),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4222,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1392,Z5653,Z1392,Z1392⟩,⟨(R u107 Z2227 107),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 Z2958 62),(R Z7320 u16 16),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z618,Z4528,Z618,Z618⟩,⟨(R u87 Z1603 87),Z5732,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6797 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7432,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z4692,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1801 43),Z5822,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2587 49),(R Z6940 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3559,(R Z7598 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R (R (R Z7790 u64 64) u94 94) u128 128),(R u65 Z68 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5357 u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2048,Z6304,Z2048,Z2048⟩,⟨(R u87 Z2820 87),(R Z7146 u40 40),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4270 u84 84),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1431,Z5671,Z1431,Z1431⟩,⟨(R u43 Z2245 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),(R Z7349 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z702 78),Z4556,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1621,Z5754,Z1621,Z1621⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6838 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3322,(R (R Z7473 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1003,(R Z5199 u84 84),Z1003,Z1003⟩,⟨Z1861,Z5853,Z1861,Z1861⟩,⟨Z2647,(R (R Z6970 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3619,(R (R Z7632 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R (R (R Z7841 u40 40) u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1292,(R Z5375 u84 84),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6428 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R Z7209 u40 40),Z2853,Z2853⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨Z1490,Z5690,Z1490,Z1490⟩,⟨(R u45 Z2300 45),Z6735,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R (R Z7377 u16 16) u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,Z4588,Z750,Z750⟩,⟨(R (R Z1673 u94 94) u128 128),Z5773,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3412,(R (R Z7511 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u22 Z1099 22),Z5257,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1890,Z6012,Z1890,Z1890⟩,⟨(R Z2678 u84 84),(R Z7001 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3670,Z7663,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3884,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1357 90),(R Z5394 u84 84),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2203,Z6488,Z2203,Z2203⟩,⟨(R Z2888 u128 128),(R (R Z7289 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4501,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,Z5712,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z6772 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7406,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4624,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R Z6908 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R (R Z7566 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u22 Z1115 22),Z5274,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z1966 u40 40),(R (R Z6098 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2726 113),Z7027,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3713,(R Z7701 u94 94),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38563 ok38563)
