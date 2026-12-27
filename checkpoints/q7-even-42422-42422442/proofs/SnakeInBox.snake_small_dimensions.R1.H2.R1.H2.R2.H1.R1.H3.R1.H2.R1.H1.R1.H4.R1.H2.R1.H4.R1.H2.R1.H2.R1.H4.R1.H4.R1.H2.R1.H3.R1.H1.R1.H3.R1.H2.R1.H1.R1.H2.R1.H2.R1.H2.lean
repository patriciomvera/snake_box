import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28726 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384615) (lf 109962437656616) (lf 1384615) (lf 1384615)) (node (lf 13893197963) (lf 114358739402766) (lf 13893197963) (lf 13893197963)) (lf 16040943787)) (node (node (lf 92919001325701) (lf 900822190994817082) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315169293) (lf 8855355999663247949896) (lf 7315169293) (lf 7315169293)) (node (lf 14027448525) (lf 1071984265401319528) (lf 14027448525) (lf 14027448525)) (lf 132507057856689)) (node (node (lf 3422724115) (lf 92369177608216) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 950360688256548912) (lf 99517816152213) (lf 99517816152213)) (node (lf 761931) (lf 130853695766576) (lf 761931) (lf 761931)) (lf 17114816699)) (node (node (lf 7969822190145161576596) (lf 1144019866924613660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140750441873568) (lf 1153029265873731592) (lf 140750441873568) (lf 140750441873568)) (lf 7315726437) (lf 3293461))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 7822284277342989189172) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 1153014973027663892) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597)) (node (node (lf 13624254603) (lf 1080976073842098252) (lf 13624254603) (lf 13624254603)) (node (lf 130853696258214) (lf 131955086458956) (lf 130853696258214) (lf 130853696258214)) (node (lf 1728659) (lf 97867541135396) (lf 1728659) (lf 1728659)) (lf 16577880243)) (node (node (lf 83418980732527781374738436) (lf 7822320290746845429784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135252279705750) (lf 2097363) (lf 135252279705750) (lf 135252279705750)) (node (lf 2056347) (lf 101167015591986) (lf 2056347) (lf 2056347)) (lf 9445872513900345131228)) (node (node (lf 12550627467) (lf 17046683676) (lf 12550627467) (lf 12550627467)) (node (lf 125908377215173) (lf 1098966279404814348) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 105565599039546) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898083468) (lf 140747420975124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192090831)) (node (node (lf 13691363466) (lf 16107044931) (lf 13691363466) (lf 13691363466)) (node (lf 12953460905) (lf 138552693194836) (lf 12953460905) (lf 12953460905)) (node (lf 974937) (lf 8560081975002093977638) (lf 974937) (lf 974937)) (lf 134706483601589)) (node (node (lf 1677910035) (lf 138548666662936) (lf 1677910035) (lf 1677910035)) (node (lf 12416524441) (lf 8781289765007005958152) (lf 12416524441) (lf 12416524441)) (node (lf 778271) (lf 2097214) (lf 778271) (lf 778271)) (lf 140204578889967)) (node (node (lf 87971601793174) (lf 109961766567966) (lf 87971601793174) (lf 87971601793174)) (node (lf 15503843527) (lf 8707655913298387664908) (lf 15503843527) (lf 15503843527)) (lf 62129454243913) (lf 3359035))) (node (node (node (lf 2751537159) (lf 105564055535644) (lf 2751537159) (lf 2751537159)) (node (lf 8560118009301034123400) (lf 7600977398250670227520) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 936862535504150670) (lf 11946688562) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129856946225)) (node (node (lf 1006739465) (lf 900803493189877784) (lf 1006739465) (lf 1006739465)) (node (lf 8929061900174174208146) (lf 882782498349154316) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728663) (lf 107763548586026) (lf 1728663) (lf 1728663)) (lf 2089207)) (node (node (lf 31337759301641) (lf 864790088797028380) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126002723126591642) (lf 1153012773199069192) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1892581) (lf 17181818990) (lf 1892581) (lf 1892581)) (lf 3162371)) (node (node (lf 1466531) (lf 7822230227550390878248) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 8707800028486463782924) (lf 128106595131529) (lf 128106595131529)) (lf 128108474212521) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 113260972589096) (lf 15503532199) (lf 15503532199)) (node (lf 59928820162629) (lf 8781532962685419290638) (lf 59928820162629) (lf 59928820162629)) (lf 8389501035)) (node (node (lf 756688309476966532) (lf 13087752250) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1351139265060569100) (lf 9298086864632337252424) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16174948559) (lf 7674593222366639472676) (lf 16174948559) (lf 16174948559)) (lf 141303419314385)) (node (node (lf 12013756563) (lf 7600869289869380583448) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 1098994319367241776) (lf 134702591025317) (lf 134702591025317)) (node (lf 614427) (lf 8560172052492199690288) (lf 614427) (lf 614427)) (lf 2072701)) (node (node (lf 1269787) (lf 13690830876) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1153055654153191432) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 109963242962996) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960662733) (lf 8707655917696434176020) (lf 130306960662733) (lf 130306960662733)) (lf 1080994218402152652)) (node (node (lf 13624500363) (lf 13691805772) (lf 13624500363) (lf 13624500363)) (node (lf 130853293572238) (lf 9372081008709192351820) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762089264516544363790356) (lf 11006361636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329415253)) (node (node (lf 117110136283283) (lf 112160387203096) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 1062965524495695952) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 17181327410) (lf 6241820701) (lf 6241820701)) (lf 1139548161054703836)) (node (node (lf 1279072873654468628) (lf 92369580261406) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125907840311429) (lf 90169349013516) (lf 125907840311429) (lf 125907840311429)) (lf 7449927719) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289445) (lf 9371864826031473524794) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197556239) (lf 1153055654958497812) (lf 61028197556239) (lf 61028197556239)) (lf 140203907735759)) (node (node (lf 2080497675) (lf 16912449571) (lf 2080497675) (lf 2080497675)) (node (lf 131954281685160) (lf 139654083887216) (lf 131954281685160) (lf 131954281685160)) (node (lf 679959) (lf 1153022670817132582) (lf 679959) (lf 679959)) (lf 134705544077493)) (node (node (lf 2080563207) (lf 918821190502694940) (lf 2080563207) (lf 2080563207)) (node (lf 864792845361676440) (lf 10738532360) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564335777) (lf 17181474884) (lf 14564335777) (lf 14564335777)) (lf 140754603131118)) (node (node (lf 106113677910169) (lf 9298077834343338311710) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 101164465455116) (lf 1646665) (lf 1646665)) (lf 62129453998121) (lf 3375425))) (node (node (node (lf 1677795333) (lf 548892) (lf 1677795333) (lf 1677795333)) (node (lf 12550758539) (lf 9371864829330008408128) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1310782) (lf 1712209) (lf 1712209)) (lf 62129722695761)) (node (node (lf 5435940873) (lf 10200776728) (lf 5435940873) (lf 5435940873)) (node (lf 64325255864371) (lf 1062965519932293132) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108004269683425430) (lf 130853293113386) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8389615731)) (node (node (lf 10330573028832560988180) (lf 864793387331960860) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216705567) (lf 1153018270757289992) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 140751447654462) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 88255274414891845003001860) (lf 102265856147496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7969930299079227113608) (lf 1153051256375050252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 10738630676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792429645)) (node (node (lf 900812294652502148) (lf 1080971125838446656) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879637135) (lf 9298239987019668127816) (lf 11879637135) (lf 11879637135)) (node (lf 16174948553) (lf 93469494558756) (lf 16174948553) (lf 16174948553)) (lf 9445818464107210014896)) (node (node (lf 29139004465171) (lf 8855274908481676066840) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296319140) (lf 14161576004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810635) (lf 8707800048277673082928) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)) (node (node (lf 3959660571) (lf 13825064988) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 7674485122781442850828) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 9298086853637220974644) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793800333) (lf 9002839851673342902292) (lf 121509793800333) (lf 121509793800333)) (lf 1957999)) (node (node (lf 1946263557) (lf 13825065027) (lf 1946263557) (lf 1946263557)) (node (lf 7583703081) (lf 9371900865823608832078) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206597) (lf 129753378816036) (lf 134705007206597) (lf 134705007206597)) (lf 68727329169461)) (node (node (lf 117110136283269) (lf 113259898847256) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953443865) (lf 720652915320127496) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810645) (lf 129754720993336) (lf 1810645) (lf 1810645)) (lf 14093884496544902529118)) (node (node (lf 1302559) (lf 7822257243650597011486) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 91268860657676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (node (lf 100949364644900102929432590) (lf 1044925284241702948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040943823)) (node (node (lf 43432789794827) (lf 17046683683) (lf 43432789794827) (lf 43432789794827)) (node (lf 12550840499) (lf 14161084424) (lf 12550840499) (lf 12550840499)) (node (lf 974871) (lf 134151559610406) (lf 974871) (lf 974871)) (lf 1103514964915290292)) (node (node (lf 10268893319) (lf 1134993975837704220) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 6125057697579801018376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120960776274080) (lf 17181573200) (lf 120960776274080) (lf 120960776274080)) (lf 17249067249)) (node (node (lf 105563922088088) (lf 116558836432926) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729796874249) (lf 127552744914956) (lf 57729796874249) (lf 57729796874249)) (lf 13282128667113555558440) (lf 3506497))) (node (node (node (lf 2751668233) (lf 10603749406) (lf 2751668233) (lf 2751668233)) (node (lf 3288686605) (lf 116561118134336) (lf 3288686605) (lf 3288686605)) (node (lf 62127843434569) (lf 15839002732) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488510992432)) (node (node (lf 5436219405) (lf 8855148807692109463576) (lf 5436219405) (lf 5436219405)) (node (lf 31339638464533) (lf 14161133582) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973286937) (lf 1153055656434892842) (lf 5973286937) (lf 5973286937)) (lf 8523833451)) (node (node (lf 101715094462601) (lf 1135009369000722460) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 1153022668803866632) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 8707908152260916215888) (lf 1892515) (lf 1892515)) (lf 3375377)) (node (node (lf 810740302977712260) (lf 7822284270745919422504) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8560262142083443753096) (lf 1062937482520002574) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742795) (lf 3440975)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 102266661453876) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 1098966279941685268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873101)) (node (node (lf 2885804043) (lf 954873085252239432) (lf 2885804043) (lf 2885804043)) (node (lf 16040419495) (lf 113263388508236) (lf 16040419495) (lf 16040419495)) (node (lf 679955) (lf 7674638258362913259556) (lf 679955) (lf 679955)) (lf 7852679219)) (node (node (lf 46732801155093) (lf 7822284261949826400280) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416606375) (lf 15839420524) (lf 12416606375) (lf 12416606375)) (node (lf 2056403) (lf 8781695110963702595632) (lf 2056403) (lf 2056403)) (lf 139105067245805)) (node (node (lf 10671579283) (lf 14227767324) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 792721504743063564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 139650057355316) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 129752305074196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826572574799)) (node (node (lf 5167620109) (lf 14228676692) (lf 5167620109) (lf 5167620109)) (node (lf 4362477609) (lf 139651802185806) (lf 4362477609) (lf 4362477609)) (node (lf 9003002018649834406036) (lf 8560226089090658467876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 112434676543674628493180980)) (node (node (lf 7822230218758660702340) (lf 9371900836136794882072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622761) (lf 1152998479547695112) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 13153894462) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718)) (node (node (lf 10551960982613777367054) (lf 8855301933377975222302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 8707628891700623392780) (lf 6912860231) (lf 6912860231)) (lf 16577781927) (lf 3195187))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 7822320312737077985344) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405532717255) (lf 1062940782262845478) (lf 131405532717255) (lf 131405532717255)) (lf 9372026984762366017742)) (node (node (lf 10671480967) (lf 711652306021744664) (lf 10671480967) (lf 10671480967)) (node (lf 133603213615283) (lf 950356287794053132) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023641) (lf 8707655929791062081578) (lf 2023641) (lf 2023641)) (lf 8523800679)) (node (node (lf 10671546503) (lf 927833887449874460) (lf 10671546503) (lf 10671546503)) (node (lf 137451504287914) (lf 1153011673687425032) (lf 137451504287914) (lf 137451504287914)) (node (lf 843877) (lf 17181769832) (lf 843877) (lf 843877)) (lf 141304224686273)) (node (node (lf 417827) (lf 9298239963929923944478) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 17181016076) (lf 110514274869385) (lf 110514274869385)) (lf 132506789404841) (lf 3260741))) (node (node (node (lf 79791760605869319544422404) (lf 12080021539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7315218445) (lf 138551351017536) (lf 7315218445) (lf 7315218445)) (node (lf 5436448841) (lf 130852622024766) (lf 5436448841) (lf 5436448841)) (lf 132507192107241)) (node (node (lf 1225023082331226124) (lf 6641584554839210524696) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 11363716797751741415444) (lf 1728672) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777865) (lf 107763951239216) (lf 1777865) (lf 1777865)) (lf 16980599019)) (node (node (lf 101715631349897) (lf 927847081589604380) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197695649) (lf 129751499767816) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990851) (lf 1153052362060709992) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 1026919682161262724) (lf 9371810772940340330536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 93468018163726) (lf 13893214411) (lf 13893214411)) (lf 15906726091) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 8855355982071061905448) (lf 11342766215) (lf 11342766215)) (node (lf 8634004080183119200394) (lf 129751902421006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155)) (node (node (lf 110511187370117) (lf 12482723875) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351106279309082636) (lf 112163608428616) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 132505178595533) (lf 1071986464424575084) (lf 132505178595533) (lf 132505178595533)) (lf 141303419347153)) (node (node (lf 10134659219) (lf 7084360455804573614104) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 11811840048) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007709) (lf 134152230699056) (lf 1007709) (lf 1007709)) (lf 16846315707)) (node (node (lf 7969822186296669536392) (lf 954873077803057180) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750441808032) (lf 1153035862943596552) (lf 140750441808032) (lf 140750441808032)) (lf 7047258181) (lf 3211543))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 105565196386356) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886871693) (lf 96766955749396) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590605)) (node (node (lf 10403045515) (lf 13690830883) (lf 10403045515) (lf 10403045515)) (node (lf 1071953479747289230) (lf 9372026965513663807564) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1744981) (lf 101166076067876) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 83418980840614172431630340) (lf 8855337958876459368472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675349635222) (lf 950373883738456132) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020867216195738) (lf 11945885746) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 1153060609606975724)) (node (node (lf 837756402512576650) (lf 1144052852273938460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853765) (lf 140748226920460) (lf 117111478853765) (lf 117111478853765)) (lf 9003074085041038983332) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 9298023806540972556346) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 1153029266679037972) (lf 1695823) (lf 1695823)) (lf 16175194347)) (node (node (lf 112159649513604) (lf 16107724912) (lf 112159649513604) (lf 112159649513604)) (node (lf 16174686377) (lf 139652204838996) (lf 16174686377) (lf 16174686377)) (node (lf 729111) (lf 8707655927592038826022) (lf 729111) (lf 729111)) (lf 139104664461525)) (node (node (lf 2080579607) (lf 139648178307096) (lf 2080579607) (lf 2080579607)) (node (lf 106115288703145) (lf 81372987424776) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832771233) (lf 114362363281476) (lf 14832771233) (lf 14832771233)) (lf 1153061709118619886)) (node (node (lf 87971601793166) (lf 9298059819944828796958) (lf 87971601793166) (lf 87971601793166)) (node (lf 13893165191) (lf 8781442889593360089100) (lf 13893165191) (lf 13893165191)) (lf 62129454243881) (lf 3391803))) (node (node (node (lf 22541666164743) (lf 112161125400604) (lf 22541666164743) (lf 22541666164743)) (node (lf 8560118009301034107016) (lf 8855355995265201438784) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1071971074416656526) (lf 12349341752) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129856913489)) (node (node (lf 3288457229) (lf 918817891967795224) (lf 3288457229) (lf 3288457229)) (node (lf 1482805) (lf 950367282910494732) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 114360618450986) (lf 2023623) (lf 2023623)) (lf 2023655)) (node (node (lf 31337759285257) (lf 900818886352863260) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 93467615510536) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 17181868148) (lf 1925349) (lf 1925349)) (lf 3195139)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 1153035863212032012) (lf 119311039013001) (lf 119311039013001)) (lf 132506789159081) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1368199) (lf 8855392010868080934952) (lf 1368199) (lf 1368199)) (node (lf 44535388872717) (lf 8781587005880947834894) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930637)) (node (node (lf 900803497552822404) (lf 918839888039215168) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879669927) (lf 116561655005256) (lf 11879669927) (lf 11879669927)) (node (lf 14027432137) (lf 8560036937906308562980) (lf 14027432137) (lf 14027432137)) (lf 141303419314353)) (node (node (lf 7748434236364146507923) (lf 8855247886883911794712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 14161428530) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007643) (lf 8707746005082144538672) (lf 1007643) (lf 1007643)) (lf 1711436586065756268)) (node (node (lf 2080612379) (lf 1135019264605519900) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 720654015100207116) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 112162266251316) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301325) (lf 1153018271562596372) (lf 121510062301325) (lf 121510062301325)) (lf 1135039063399416012)) (node (node (lf 7453250302387237781643) (lf 1135019269370642508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8855392031758801862734) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 107763145932836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415221)) (node (node (lf 99516071190661) (lf 9298077831044803428376) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542185) (lf 1099008065611399276) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 12348538936) (lf 8389369933) (lf 8389369933)) (lf 1153060609204256988)) (node (node (lf 1279072873654468620) (lf 7822230222052832739358) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172896167502018) (lf 8707601870102859120652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 113262180548666) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465414) (lf 747687708834709540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114734831)) (node (node (lf 5301723147) (lf 16912769148) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 9372081028500401651824) (lf 1466419) (lf 1466419)) (node (lf 778263) (lf 107763280150566) (lf 778263) (lf 778263)) (lf 1135041812513980628)) (node (node (lf 10256524826167014998022) (lf 954849988058529820) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 1062937482117349384) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 127557308317776) (lf 17248755873) (lf 17248755873)) (lf 140204511772910)) (node (node (lf 10805829785) (lf 7822347315643144585246) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874309) (lf 9395748876) (lf 57729796874309) (lf 57729796874309)) (lf 13282160193960349040712) (lf 3408193))) (node (node (node (lf 2751537157) (lf 1597468) (lf 2751537157) (lf 2751537157)) (node (lf 15772115115) (lf 8855365002464456196160) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 13154648132) (lf 44535523156041) (lf 44535523156041)) (lf 62129722695729)) (node (node (lf 5436219407) (lf 6641539518842936737816) (lf 5436219407) (lf 5436219407)) (node (lf 29140480991253) (lf 1098994316951322636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 134151828045866) (lf 1777753) (lf 1777753)) (lf 8389615723)) (node (node (lf 10330573028832560988168) (lf 918836583665713180) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 97865662087176) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 140753461166142) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 99517145063557) (lf 9371783751342576058408) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560226109437932765320) (lf 1153052355886694412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1049465172316979368) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 9298239969427482083368) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827885064449117683724) (lf 1044923084413141012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389501029)) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 16040468647) (lf 138551887888456) (lf 16040468647) (lf 16040468647)) (node (lf 1080978823360118984) (lf 8707628904894762926116) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8892402629997261095088)) (node (node (lf 15944596496389) (lf 102264782405656) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 13959323728) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2056413) (lf 8781587024572645507120) (lf 2056413) (lf 2056413)) (lf 1711436585663037532)) (node (node (lf 2080595987) (lf 1135020364117164060) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 8781289767206029213708) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 116560312827956) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 9932619796) (lf 130305886822541) (lf 130305886822541)) (lf 69826572574827)) (node (node (lf 237581) (lf 13826023502) (lf 237581) (lf 237581)) (node (lf 532529) (lf 131955220676686) (lf 532529) (lf 532529)) (node (lf 134704470204565) (lf 130852890460196) (lf 134704470204565) (lf 134704470204565)) (lf 64328208916533)) (node (node (lf 810731505810817156) (lf 8855392002071987912728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405158271937314856) (lf 6493884492663606050824) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810637) (lf 134152767569976) (lf 1810637) (lf 1810637)) (lf 14093884496544902398014)) (node (node (lf 10551960965571011592206) (lf 102265185058846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 1153012773467504652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527) (lf 3244331))) (node (node (node (lf 11208302727) (lf 1597475) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 139650460008506) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644899552838074382) (lf 828753601639153702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718439)) (node (node (lf 43432789794823) (lf 17046986878) (lf 43432789794823) (lf 43432789794823)) (node (lf 12148170899) (lf 666609716234977292) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038938879508502) (lf 17181229094) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9298262528114529304756)) (node (node (lf 1253527) (lf 1144001175226662940) (lf 1253527) (lf 1253527)) (node (lf 102816351084699) (lf 6493992579054663139336) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752254075040) (lf 129757942218856) (lf 140752254075040) (lf 140752254075040)) (lf 141304358904001)) (node (node (lf 303139) (lf 9298113863140357341214) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 129751768203276) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13282160193960348811304) (lf 3547567))) (node (node (node (lf 4899151881) (lf 13087522846) (lf 4899151881) (lf 4899151881)) (node (lf 7315267627) (lf 9298113881832055013440) (lf 7315267627) (lf 7315267627)) (node (lf 5436465225) (lf 15973220462) (lf 5436465225) (lf 5436465225)) (lf 13577312605488510795824)) (node (node (lf 5436219401) (lf 86871619387416) (lf 5436219401) (lf 5436219401)) (node (lf 64325255864357) (lf 950356288330924052) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777877) (lf 101166881374256) (lf 1777877) (lf 1777877)) (lf 8523833403)) (node (node (lf 88520954912905) (lf 1144016568389681180) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 107761266884616) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990891) (lf 8781695128555888640080) (lf 1990891) (lf 1990891)) (lf 3408145)) (node (node (lf 1026919682362613922) (lf 8855301938875533361192) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1663051) (lf 1071944681774759950) (lf 1663051) (lf 1663051)) (lf 7449960491) (lf 3457359)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 7379562419573154644020) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 90169885884436) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639757)) (node (node (lf 9597722763) (lf 13423108168) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 9298086866831360507980) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 8560081973902582349860) (lf 1745107) (lf 1745107)) (lf 16577896691)) (node (node (lf 29139004465157) (lf 105563317338136) (lf 29139004465157) (lf 29139004465157)) (node (lf 16577405095) (lf 15973638254) (lf 16577405095) (lf 16577405095)) (node (lf 1728667) (lf 9003056039848619868208) (lf 1728667) (lf 1728667)) (lf 141304224719085)) (node (node (lf 10671579275) (lf 16107044892) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 10738565132) (lf 117111747322053) (lf 117111747322053)) (lf 15906676901) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 7527136375461634375738) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 130851816718356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438324303)) (node (node (lf 9463480452) (lf 1135023667417153620) (lf 9463480452) (lf 9463480452)) (node (lf 62126769446953) (lf 9372081009808703979598) (lf 62126769446953) (lf 62126769446953)) (node (lf 9002984002601856041108) (lf 1153049058962374692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936101521842143284)) (node (node (lf 954862087049461892) (lf 131951596797976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416622745) (lf 720654014831771656) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 13959299134) (lf 16980353229) (lf 16980353229)) (lf 141304358985975)) (node (node (lf 88521357615247) (lf 105563719991326) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 1153014972490792972) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 10939990040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 8855337980866691924032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113813078204559) (lf 11409817642) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 13892706439) (lf 756688302966538264) (lf 13892706439) (lf 13892706439)) (node (lf 12550824083) (lf 950360685840629772) (lf 12550824083) (lf 12550824083)) (node (lf 1777815) (lf 97867943788586) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 1302679) (lf 954855485616750620) (lf 1302679) (lf 1302679)) (node (lf 137451504287898) (lf 6494001586253917896712) (lf 137451504287898) (lf 137451504287898)) (node (lf 942181) (lf 130857722298476) (lf 942181) (lf 942181)) (lf 17249050817)) (node (node (lf 1351843) (lf 138549069316126) (lf 1351843) (lf 1351843)) (node (lf 114912455614601) (lf 140746884104204) (lf 114912455614601) (lf 114912455614601)) (lf 128108608430249) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 12080930868) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288637453) (lf 139650862661696) (lf 3288637453) (lf 3288637453)) (node (lf 7583965261) (lf 936856485370658884) (lf 7583965261) (lf 7583965261)) (lf 141303419363565)) (node (node (lf 1225023082331226120) (lf 7084306412609045069848) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 101716973740197) (lf 14161313828) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777817) (lf 114361021104176) (lf 1777817) (lf 1777817)) (lf 16980598971)) (node (node (lf 119309428072601) (lf 954868679756480540) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197630113) (lf 134149546344456) (lf 141300197630113) (lf 141300197630113)) (node (lf 1990819) (lf 1153055660595642472) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 1324080283297005574) (lf 7527172394363048755240) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15772262603) (lf 96766553096206) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3490133))))) (node (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 112161460944936) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 17181032462) (lf 1679437) (lf 1679437)) (lf 15772246187)) (node (node (lf 110512261111941) (lf 12483584058) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351139265060618276) (lf 8855365006862502707272) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14027448521) (lf 6494001601647080685604) (lf 14027448521) (lf 14027448521)) (lf 141303419347121)) (node (node (lf 10403094675) (lf 7379508360984463310872) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 14161412144) (lf 134702322573461) (lf 134702322573461)) (node (lf 761883) (lf 17181311024) (lf 761883) (lf 761883)) (lf 16846250171)) (node (node (lf 7969822190145161576584) (lf 13422362652) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1153027619828400288) (lf 1153049057083326472) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7047258149) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 9298023803242437673012) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 7674638249566820237332) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368016167116)) (node (node (lf 11476787339) (lf 13691543628) (lf 11476787339) (lf 11476787339)) (node (lf 130853696258190) (lf 138552156323916) (lf 130853696258190) (lf 130853696258190)) (node (lf 64327403610133) (lf 8560118002699601379364) (lf 64327403610133) (lf 64327403610133)) (lf 9224480056519836713138)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252279607446) (lf 1062965523690389572) (lf 135252279607446) (lf 135252279607446)) (node (lf 6241820749) (lf 129754318340146) (lf 6241820749) (lf 6241820749)) (lf 1153060609606975708)) (node (node (lf 1279038238836817932) (lf 7084306415907579953182) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 6272631652368769122316) (lf 125908377247941) (lf 125908377247941)) (lf 7449944167) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222821) (lf 109963645616186) (lf 101716705222821) (lf 101716705222821)) (node (lf 61028331806795) (lf 1153035863748902932) (lf 61028331806795) (lf 61028331806795)) (lf 132507192058063)) (node (node (lf 13691363460) (lf 1135039058432458864) (lf 13691363460) (lf 13691363460)) (node (lf 16174817457) (lf 9372081013107238862932) (lf 16174817457) (lf 16174817457)) (node (lf 680007) (lf 101166210285606) (lf 680007) (lf 680007)) (lf 139104664461493)) (node (node (lf 1677910023) (lf 756691601501437980) (lf 1677910023) (lf 1677910023)) (node (lf 106115288703129) (lf 7674512142180183867400) (lf 106115288703129) (lf 106115288703129)) (node (lf 17248788641) (lf 127556503011396) (lf 17248788641) (lf 17248788641)) (lf 140754603163894)) (node (node (lf 87971601760398) (lf 8855355976573503766558) (lf 87971601760398) (lf 87971601760398)) (node (lf 15503777927) (lf 1153018271025725452) (lf 15503777927) (lf 15503777927)) (lf 62129454227529) (lf 3506491))) (node (node (node (lf 40133852209159) (lf 286748) (lf 40133852209159) (lf 40133852209159)) (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 1044936279357980728) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129856913457)) (node (node (lf 5435940877) (lf 927825091356753944) (lf 5435940877) (lf 5435940877)) (node (lf 31339638579237) (lf 950373879980359692) (lf 31339638579237) (lf 31339638579237)) (node (lf 1630359) (lf 127554758180906) (lf 1630359) (lf 1630359)) (lf 2056315)) (node (node (lf 10330428896601853558792) (lf 918833285130780700) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 69823350956091) (lf 96766150443016) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 140750642249790) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 3557105701) (lf 9297969753449839362088) (lf 3557105701) (lf 3557105701)) (node (lf 128107132035209) (lf 1153049057351761932) (lf 128107132035209) (lf 128107132035209)) (lf 1080992019110461640) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 1892519) (lf 116559507521576) (lf 1892519) (lf 1892519)) (node (lf 59928820162573) (lf 8781695092272004923406) (lf 59928820162573) (lf 59928820162573)) (lf 8389533805)) (node (node (lf 900812293645844612) (lf 918841539252813888) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11879669903) (lf 9371900862525073948744) (lf 11879669903) (lf 11879669903)) (node (lf 132505178579145) (lf 1153012775078117412) (lf 132505178579145) (lf 132505178579145)) (lf 132506789224625)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 14161477688) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1153029268558086192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436586065756252)) (node (node (lf 1946378259) (lf 1144026463994478620) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 6493893502061884063756) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3391773))) (node (node (node (lf 2483200005) (lf 3178869) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 7822347327737772490804) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 97866467393556) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598604)) (node (node (lf 1155085) (lf 13825064995) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 116562057658446) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726246480931749908) (lf 114360215797796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727329300565)) (node (node (lf 117108257235077) (lf 7822347312344609701912) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 140753327775852) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 114361557975096) (lf 6241755165) (lf 6241755165)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 8855247890182446678046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 1153011673955860492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 116560715481146) (lf 128105521160357) (lf 128105521160357)) (node (lf 100948774286038799349235726) (lf 828752502127525924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194319)) (node (node (lf 5301723143) (lf 16912449603) (lf 5301723143) (lf 5301723143)) (node (lf 11289920815357093109794) (lf 139654889193596) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974919) (lf 114360350015526) (lf 974919) (lf 974919)) (lf 1135041812513980596)) (node (node (lf 10268893331) (lf 1080950779503951900) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 1071944681372106760) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248690337) (lf 129756331606096) (lf 17248690337) (lf 17248690337)) (lf 17249067261)) (node (node (lf 12953329823) (lf 113260301500446) (lf 12953329823) (lf 12953329823)) (node (lf 44535120437257) (lf 107761535320076) (lf 44535120437257) (lf 44535120437257)) (lf 13282160193960349040680) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 10603487262) (lf 22541666164741) (lf 22541666164741)) (node (lf 1053944578863022218) (lf 113262583201856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 13959954512) (lf 62127843434573) (lf 62127843434573)) (lf 62129722499121)) (node (node (lf 3288440841) (lf 7526983234382605828120) (lf 3288440841) (lf 3288440841)) (node (lf 64324987412517) (lf 140746884276236) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 17181261866) (lf 5973385289) (lf 5973385289)) (lf 8389615675)) (node (node (lf 10330573028832560971784) (lf 954865381221548060) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 101164197019656) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 1153035866970128452) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 125906229469349) (lf 7379562412976084877352) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262138234951729288) (lf 1153055654421626892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992019110232232) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1062937482922655764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501005)) (node (node (lf 2885787659) (lf 13087801408) (lf 2885787659) (lf 2885787659)) (node (lf 16040468623) (lf 139651399532616) (lf 16040468623) (lf 16040468623)) (node (lf 696403) (lf 6789194542823244169252) (lf 696403) (lf 696403)) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 7379562404179991855128) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 14161674320) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810587) (lf 1153035865627951152) (lf 1810587) (lf 1810587)) (lf 141304224768245)) (node (node (lf 2080595979) (lf 1144027563506122780) (lf 2080595979) (lf 2080595979)) (node (lf 97926681079912863791333380) (lf 1152999579327774732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241445) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 131953475846196) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 114359142055956) (lf 130306960629901) (lf 130306960629901)) (lf 69826572574823)) (node (node (lf 5167620109) (lf 14227767331) (lf 5167620109) (lf 5167620109)) (node (lf 7583834161) (lf 9298239990318203011150) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406084) (lf 134151425392676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13724936101522781798452)) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405154423310975000) (lf 76974940848136) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2072797) (lf 17181376568) (lf 2072797) (lf 2072797)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399830) (lf 9371783745845017919518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 6494019602851450667020) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3457325))) (node (node (node (lf 13355786375) (lf 837759151089598488) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 7527172407557188288576) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405666967751) (lf 11141382182) (lf 131405666967751) (lf 131405666967751)) (lf 16040911055)) (node (node (lf 10671480971) (lf 17046683715) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 950340894631034892) (lf 16308936883) (lf 16308936883)) (node (lf 1777875) (lf 8560226090190170095654) (lf 1777875) (lf 1777875)) (lf 1135041811574325428)) (node (node (lf 10671546515) (lf 810740295393411100) (lf 10671546515) (lf 10671546515)) (node (lf 138001260109995) (lf 90169080578056) (lf 138001260109995) (lf 138001260109995)) (node (lf 140752254009504) (lf 130857453863016) (lf 140752254009504) (lf 140752254009504)) (lf 17249067201)) (node (node (lf 319523) (lf 9371900839435329765406) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 130851279847436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13282160193960214593576) (lf 3178821))) (node (node (node (lf 4899282953) (lf 837761900606865448) (lf 4899282953) (lf 4899282953)) (node (lf 2885984269) (lf 131954281152576) (lf 2885984269) (lf 2885984269)) (node (lf 7583965263) (lf 16375873652) (lf 7583965263) (lf 7583965263)) (lf 13577312605488242360368)) (node (node (lf 1225005487863463944) (lf 9297870665461944008728) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 64325255864341) (lf 14161182740) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368585) (lf 8560118009296671146032) (lf 14564368585) (lf 14564368585)) (lf 17114833147)) (node (node (lf 101715631349909) (lf 900825483422728220) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288670369) (lf 114358336749576) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925315) (lf 8781713142954398154832) (lf 1925315) (lf 1925315)) (lf 3440913)) (node (node (lf 1026913085091496068) (lf 105564391079976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 90169483231246) (lf 5302231115) (lf 5302231115)) (lf 16040960235) (lf 3539279)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 31338833174537) (lf 7527136372163099492404) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082829) (lf 91269397528596) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091621)) (node (node (lf 10403029131) (lf 13423370312) (lf 10403029131) (lf 10403029131)) (node (lf 16040386703) (lf 116561923440716) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 8707655926492527198244) (lf 1728707) (lf 1728707)) (lf 16846332147)) (node (node (lf 46731190509573) (lf 9298023787849274884120) (lf 46731190509573) (lf 46731190509573)) (node (lf 101167016493206) (lf 16376291444) (lf 101167016493206) (lf 101167016493206)) (node (lf 2056395) (lf 1153049059767681072) (lf 2056395) (lf 2056395)) (lf 141304224653533)) (node (node (lf 12550660251) (lf 1135039055815114780) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 936836692819181580) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222823) (lf 7600923351756606799930) (lf 101716705222823) (lf 101716705222823)) (node (lf 8707854109071898132620) (lf 134150351650836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438291535)) (node (node (lf 112159649513604) (lf 16107044899) (lf 112159649513604) (lf 112159649513604)) (node (lf 7583703081) (lf 131955623329876) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 96768163708966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213)) (node (node (lf 954862087250813060) (lf 9298239960631389061144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953526441) (lf 6493893499862860808200) (lf 12953526441) (lf 12953526441)) (node (lf 778319) (lf 15838576702) (lf 778319) (lf 778319)) (lf 141304358985967)) (node (node (lf 88521357582479) (lf 9298023791147809767454) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 96766418878476) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3424565))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 109964048269376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405532684431) (lf 11812470832) (lf 131405532684431) (lf 131405532684431)) (lf 62129856946281)) (node (node (lf 13892837519) (lf 837753097467166744) (lf 13892837519) (lf 13892837519)) (node (lf 16308986035) (lf 9395920908) (lf 16308986035) (lf 16308986035)) (node (lf 1728711) (lf 101166478721066) (lf 1728711) (lf 1728711)) (lf 2023667)) (node (node (lf 1237127) (lf 1080956277062172700) (lf 1237127) (lf 1237127)) (node (lf 137451504222362) (lf 91268592222216) (lf 137451504222362) (lf 137451504222362)) (node (lf 942183) (lf 134156257230956) (lf 942183) (lf 942183)) (lf 17248952513)) (node (node (lf 1368227) (lf 139648580960286) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 8707745985290935238668) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388489) (lf 3342661))) (node (node (node (lf 110511187370119) (lf 12080144436) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315267621) (lf 9372081002112122585152) (lf 7315267621) (lf 7315267621)) (node (lf 7583965257) (lf 1071964474192019524) (lf 7583965257) (lf 7583965257)) (lf 141303419363505)) (node (node (lf 1225023082331209736) (lf 7379454317788934766616) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 101716973740181) (lf 14161330214) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564270233) (lf 127555160834096) (lf 14564270233) (lf 14564270233)) (lf 17114816755)) (node (node (lf 6789122479188201341064) (lf 1080969471201902620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115221553312) (lf 17180983304) (lf 106115221553312) (lf 106115221553312)) (node (lf 8929278100447367282850) (lf 1153055660864077932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 1324114368224616482) (lf 7822320299542938452008) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13758980235) (lf 7674638246268285353998) (lf 13758980235) (lf 13758980235)) (lf 16846282987) (lf 3539285))))) (node (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 9298077839840896450600) (lf 11342766215) (lf 11342766215)) (node (lf 42336231399437) (lf 140747018321934) (lf 42336231399437) (lf 42336231399437)) (lf 1941613)) (node (node (lf 110512261243017) (lf 12482797626) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351139265060618252) (lf 113263120072776) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 132505178595529) (lf 91270471270436) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 12013707411) (lf 7527082313574408159256) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 936845485086998576) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007691) (lf 140749300023344) (lf 1007691) (lf 1007691)) (lf 9372081034555501134010)) (node (node (lf 7969822190145161560200) (lf 1080976068271767580) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1597507) (lf 1153052355618258952) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 7822320306140008218676) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 8560081965106489327636) (lf 114912724033677) (lf 114912724033677)) (lf 1135039063399416036)) (node (node (lf 11476885643) (lf 13690830915) (lf 11476885643) (lf 11476885643)) (node (lf 130853696225422) (lf 139651667968076) (lf 130853696225422) (lf 130853696225422)) (node (lf 64327135043605) (lf 1153022670682914852) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 117108257235091) (lf 8855355973274968883224) (lf 117108257235091) (lf 117108257235091)) (node (lf 135251876954262) (lf 140751649931332) (lf 135251876954262) (lf 135251876954262)) (node (lf 8389369941) (lf 134152364916786) (lf 8389369941) (lf 8389369941)) (lf 1153060609606910172)) (node (node (lf 10478164980977407000588) (lf 7822176178857304195102) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 6493992581253686394892) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 112162668904506) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806735) (lf 9003074038853966594068) (lf 61028331806735) (lf 61028331806735)) (lf 16175194343)) (node (node (lf 1171471) (lf 1135039060579942512) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 138554572243056) (lf 132504104607913) (lf 132504104607913)) (node (lf 974931) (lf 8560118003799113007142) (lf 974931) (lf 974931)) (lf 139104664330421)) (node (node (lf 2080563219) (lf 864777994168942620) (lf 2080563219) (lf 2080563219)) (node (lf 101716973658265) (lf 1153002877594271752) (lf 101716973658265) (lf 101716973658265)) (node (lf 17248755921) (lf 129755526299716) (lf 17248755921) (lf 17248755921)) (lf 140754603163886)) (node (node (lf 87421510402190) (lf 112160789856286) (lf 87421510402190) (lf 87421510402190)) (node (lf 8486430125394151096454) (lf 97865930522636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454227497) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 1335324) (lf 40134925950983) (lf 40134925950983)) (node (lf 10994736881380117200906) (lf 9298077853035035983936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071970524325265550) (lf 1062950677867495480) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 62129856716849)) (node (node (lf 3288457225) (lf 954846689523630104) (lf 3288457225) (lf 3288457225)) (node (lf 31339638579221) (lf 1062926485121818636) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023575) (lf 129753781469226) (lf 2023575) (lf 2023575)) (lf 8523849851)) (node (node (lf 10330573011789929414664) (lf 12080021532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 8560081958509419560968) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 1071971067906097214) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 2751766533) (lf 7084387486198430908456) (lf 2751766533) (lf 2751766533)) (node (lf 8560262142083443769540) (lf 9003074034455920082956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992019110461608) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9298113868637915480104) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 792721505279934484) (lf 59928551661581) (lf 59928551661581)) (lf 7584194637)) (node (node (lf 900812294652502150) (lf 1080969474624847936) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040468651) (lf 131954818023496) (lf 16040468651) (lf 16040468651)) (node (lf 16174948557) (lf 6494019616045590200356) (lf 16174948557) (lf 16174948557)) (lf 141303419117745)) (node (node (lf 15944596496403) (lf 7822257240352062128152) (lf 15944596496403) (lf 15944596496403)) (node (lf 828761849185206420) (lf 1062965522885083192) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1810643) (lf 8560226095687728234544) (lf 1810643) (lf 1810643)) (lf 1711436586065690716)) (node (node (lf 1946378251) (lf 954876376337989660) (lf 1946378251) (lf 1946378251)) (node (lf 1663171) (lf 78074720927756) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 113261777895476) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629957) (lf 101165002326036) (lf 130306960629957) (lf 130306960629957)) (lf 1135039063399366860)) (node (node (lf 1946263563) (lf 13825761358) (lf 1946263563) (lf 1946263563)) (node (lf 401449) (lf 9298113889528636407886) (lf 401449) (lf 401449)) (node (lf 134704738771141) (lf 127554355527716) (lf 134704738771141) (lf 134704738771141)) (lf 68727329300533)) (node (node (lf 117110136316053) (lf 8855364980474223640600) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638497305) (lf 5239505895649074839560) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369885) (lf 127555697705016) (lf 8389369885) (lf 8389369885)) (lf 69827243663423)) (node (node (lf 1279072873654419468) (lf 98966650126366) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 6789149493632830849036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 131953878499386) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 11007164452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718443)) (node (node (lf 5301854223) (lf 16913031292) (lf 5301854223) (lf 5301854223)) (node (lf 11289920812058490978322) (lf 630578720192692232) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 581655) (lf 129753513033766) (lf 581655) (lf 581655)) (lf 1135041812513849524)) (node (node (lf 10671562903) (lf 10603446300) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 140748226887688) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752254075088) (lf 130855843250256) (lf 140752254075088) (lf 140752254075088)) (lf 141304359002305)) (node (node (lf 12953329817) (lf 8855392005370522796062) (lf 12953329817) (lf 12953329817)) (node (lf 57729259970569) (lf 114358605185036) (lf 57729259970569) (lf 57729259970569)) (lf 108807456308923179341512744) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 10940039198) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288686629) (lf 9298086860234290741312) (lf 3288686629) (lf 3288686629)) (node (lf 5436465229) (lf 15570567272) (lf 5436465229) (lf 5436465229)) (lf 62129454063665)) (node (node (lf 5435924489) (lf 7822131139562495524888) (lf 5435924489) (lf 5435924489)) (node (lf 64324987412501) (lf 140751649472524) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 1153029268155433002) (lf 5973385241) (lf 5973385241)) (lf 8523833459)) (node (node (lf 88520954929301) (lf 12482723868) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028280) (lf 8560117987306438590472) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 1153052359644790852) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 125906229436549) (lf 7527136365566029725736) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769480) (lf 10738581518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080992018976014504) (lf 3408207)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 1071944682177413140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104396091627)) (node (node (lf 5033271307) (lf 1135014321366990912) (lf 5033271307) (lf 5033271307)) (node (lf 11476983951) (lf 8855365009061525962828) (lf 11476983951) (lf 11476983951)) (node (lf 942163) (lf 96768029491236) (lf 942163) (lf 942163)) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 7600923333064909127704) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 15570985064) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728715) (lf 8707908134668730171440) (lf 1728715) (lf 1728715)) (lf 141304224768237)) (node (node (lf 3959676955) (lf 1080980466318344220) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 81373255860236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132676) (lf 127553281785876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856897103)) (node (node (lf 630797) (lf 14227767363) (lf 630797) (lf 630797)) (node (lf 925745) (lf 138552290541646) (lf 925745) (lf 925745)) (node (lf 8117540287063797563540) (lf 17181212708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13724904574675183108148)) (node (node (lf 954862087250813074) (lf 9298113859841822457880) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526453) (lf 7674476113383164837896) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1153049060304551992) (lf 14832804045) (lf 14832804045)) (lf 14093884494345342271550)) (node (node (lf 10551960982613777399822) (lf 7527136360068471586846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 93467883945996) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3162419))) (node (node (node (lf 10134610055) (lf 864780748853870616) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 7600959383852160712768) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 1044926383753330726) (lf 114912858267791) (lf 114912858267791)) (lf 17114718415)) (node (node (lf 13892706443) (lf 17047249022) (lf 13892706443) (lf 13892706443)) (node (lf 102816485367955) (lf 87970326142988) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777863) (lf 96768432144426) (lf 1777863) (lf 1777863)) (lf 2023543)) (node (node (lf 1237139) (lf 900812289282998300) (lf 1237139) (lf 1237139)) (node (lf 102816283967642) (lf 8560027915313891016712) (lf 102816283967642) (lf 102816283967642)) (node (lf 140751985574048) (lf 134155988795496) (lf 140751985574048) (lf 140751985574048)) (lf 17249050865)) (node (node (lf 352291) (lf 131951999451166) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 134149814779916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132506789404873) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 11275624488) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315218469) (lf 9298239982621621616704) (lf 7315218469) (lf 7315218469)) (node (lf 62127843418185) (lf 2097312) (lf 62127843418185) (lf 62127843418185)) (lf 13577312604388730732592)) (node (node (lf 1225023080049508360) (lf 9371657641756916432920) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 64324987297813) (lf 1062965520469164052) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 11811668016) (lf 14564368537) (lf 14564368537)) (lf 16980599027)) (node (node (lf 101715094446217) (lf 918839882200645660) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197695665) (lf 127552476479496) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 8781713156148537688168) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 8412526037914533249156) (lf 9298023796645367906344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214667) (lf 1153012773601722382) (lf 5302214667) (lf 5302214667)) (lf 16846266603) (lf 3391829)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 7600923348458071916596) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 93468420816916) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823949)) (node (node (lf 11476770955) (lf 1135017070347386952) (lf 11476770955) (lf 11476770955)) (node (lf 96768433111182) (lf 9298113888429124780108) (lf 96768433111182) (lf 96768433111182)) (node (lf 1990867) (lf 1153018272636338212) (lf 1990867) (lf 1990867)) (lf 16443662515)) (node (node (lf 46732801187861) (lf 7600959361861928157208) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252279705766) (lf 2097235) (lf 135252279705766) (lf 135252279705766)) (node (lf 1663131) (lf 8781713125362212110384) (lf 1663131) (lf 1663131)) (lf 139104664527069)) (node (node (lf 12550627475) (lf 16912449564) (lf 12550627475) (lf 12550627475)) (node (lf 112713432342661) (lf 1062937482385784844) (lf 112713432342661) (lf 112713432342661)) (lf 16443547813) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 8855301948771138011194) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 17181081620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503521126143666995278)) (node (node (lf 112159649513604) (lf 16107462768) (lf 112159649513604) (lf 112159649513604)) (node (lf 7583834161) (lf 9372026969911710318676) (lf 7583834161) (lf 7583834161)) (node (lf 778329) (lf 7674638259462424887334) (lf 778329) (lf 778329)) (lf 139104664576181)) (node (node (lf 1237015) (lf 9372026936926361485336) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 78074452492296) (lf 12953526425) (lf 12953526425)) (node (lf 1040479) (lf 16375513150) (lf 1040479) (lf 1040479)) (lf 141304358953199)) (node (node (lf 720663361889681550) (lf 7822320294045380313118) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13490512007) (lf 7674638245168773726220) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 3178809))) (node (node (node (lf 1677795335) (lf 13087473688) (lf 1677795335) (lf 1677795335)) (node (lf 8560118005452542083208) (lf 9298059838636526469184) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071971074416656582) (lf 1044931881311469616) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856946257)) (node (node (lf 927828394254614662) (lf 864774695634042904) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213598867) (lf 14161117196) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023635) (lf 11409014826) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 1253401) (lf 11274616860) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 8560036922513145774088) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 106994141370981130044981282) (lf 17181802604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564759124345024)) (node (node (lf 1400995) (lf 9372080983420424912926) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 1153029266142167052) (lf 114912455598217) (lf 114912455598217)) (lf 132506789388457) (lf 3375433))) (node (node (node (lf 110512261111943) (lf 13087703092) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315267597) (lf 7600977402648716738632) (lf 7315267597) (lf 7315267597)) (node (lf 114912858317001) (lf 1062977066146562152) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347177)) (node (node (lf 1204243) (lf 7822176175558769311768) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 14161362986) (lf 134702591025331) (lf 134702591025331)) (node (lf 778333) (lf 129754184122416) (lf 778333) (lf 778333)) (lf 17114816747)) (node (node (lf 7969714099905612644488) (lf 12885426204) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750441873584) (lf 140746615668744) (lf 140750441873584) (lf 140750441873584)) (node (lf 1876069) (lf 1153055660998295662) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 10847144904496058220550) (lf 8855337967672552390696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772278987) (lf 8707655914397899292686) (lf 15772278987) (lf 15772278987)) (lf 16040943819) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p28726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5960b684c302c93bbe3ab8ea69ddb072c7084eeb8a16140c0d44ee985de06a2773c1691dcb1e243e64e69893639a2771c0b508de03e22ddc49b0b753b8601f80ba904f20a44134edf8a7618843904e1985a2386225ac3a109693a662778e988973126c29c84b89dbb14ec3934edb85720dca76cc4871b45387e2a08e1e9c330cec70c4ed7893612e270ec36302860dbc70e8e2e9dab38c43e54ed38a5e04547448e5f02d136560ce8d951d9938d629f8e349da30a6418e4ecf826204a400f4ecd82b63b2e0ce81c69d9306447444ec789ca138c1904ec58a721ca2761c0b5034d3b063ac82c506fd3afe1fc85229d7b147c21f4ebb862e0c6418a4eb98eaa383275bc357063f0a2c18ec31d09ce0c7a75ac7931016210a3a7c6e10e9d3ace0a984f703011d3e3a78ea09d63144c28a835a9c37386c1b84eaf8a2a391a3c6c83d0f1a06a2756c6ed1c591f0e41e87c29d57193c754c6db0dbe15f2753c49109f2153a752c84d0fe720a43f94ea38a1206aa750c6f50e893a7e039816a9d3b1b1c29c87249d370afc1b94e99822e05a274bc0b5173d3a563ad8e909d271d34748c5350aa512e609784b89c7b36d471e4e8f893e148a71ec35b06ba0b7471e4e8d80e62dd2745c533091e153a744c11503513a1e03981669d0b16540f94e2783161b9c1b48e138352384c7134e0f9c1e013c0e24e0f9c8e383c0cc801e9d0718c41524dfb893637ea3d0c7d30f413a066318c7505e6313a73fc5210e491e2641987889cfb14d473dc6fb0e49387e70f81b49cf30d946344e1b9c36211a73bc1c10a421d1273ac6ff0dfa15f2739c015018539c624f86fd0d4939be2c785e89cdb1c043a54e6b893612e2734c39b0969399e2c786269ccb126c25a4e63832206a2730c1a91cbf38843c34e5d8316050c70a81b49b2336440b44091828638ba047c08f0006024272dc5350e491e5e3cb88491cb31f241b84e57816a2f6272acd29196e30fc17281751a69394e32786530af9394603983d49c9f045c712c4951c49393616883569c971bb43864e4985a20d6a713c53f1c4d391e0ad81c09c4f1e5c4238e269c5314bc7144e459092211a721c2d10641390637d8e3f8a7618843934e3d84d615f271dc15b1b0538a61b38e289c7308341934e378a0a1c3271ac733108e21243e4836e9c670eec1f74e31907a20ea717c54106c6065c0da483f907e1fe42554e2d8ff6202c421870c9c5720f43f047f990661fe23fbc7f7107a1e1a714c53f0dce385c41d883d0f32212c713c1b509a21cca712c4ab0ff220cc3c781a89c471a9c386479f90161e7a710c83d0f19387e1b78e1d8f2e386e42487c89c33054c37083209c2f1b9c3864e1583521e5c709c8490f1538460a78d829c1f066c0e045bb8a6e0e6c25b45b98b7616e42744e0d8e02382e37087449c1315cc2bb810905c1381e27283e89c0b167425986d49c0716442f34e018bf6027c13641fd8b5207f2062c0a70a4503060608005018937fe340858f0b6209042f3430583c20c126fec59d0d9936fe26b84d91b7d0c1608383051b8d37ee29884b883fb074c10981fc8843148c6c0842101851f6e40487da9bf31eac3d14df7884610d42914df5877a0fba6f9c1071be300ec0994def8b5a15f26f6c3bf003d37ae1c484a7072d37a627a84e89bcf163c2f34de58bea189a6f1c1a1033e007a3b0c761000137860ea85a903f9377e10082609bbb067c1ad47638ec60002418c59b0c4d0ece1c584330765107e217841f0a451ede41a87b68ed3147421e472b8ed220c2391c7230a261caa6edc38b076520be3ec881d105d203e0ed880e8f5720d43d5481383b601142d081f68edb16ac2f3445d8abe1db44094059871a016422e85b5078d37662fb85f90a45375e0ae83249bab1a143134dd38f6e20d43df4dd1871601142d083ae9b9f0e2c02285a1076137360ea81fc8f03048c3b4c7690f01372e2fd86289b931eb43dcc8370f71110626d832488771104288843a9b8f1a7c1704dc583b601142d081f49b871814054826c901f167c34f82e1000e07e23b2c765101e157a317c53109e61542315c62b0ac618ba6bec8490f2d2a5e2cc8720950b275c0678ab295031a7c18186d094ff2a5c53f8a8108de2a1253fc47b08ea29fa54bc47d08f211cc54b4d7b9afa35ea6bfc90d00e628a21f8c04b07e135f66be865d1afd370634f85910d9536fe2a585490e86147422f45ef938226a42e489d68bdb17bc2b085ec9b7b126c27984e89b77086c1088b569b7312041fc84609b6f027c05d4db58e0a1c0c2be4db39b16071c2ffc19b003d0fc62d381fe87d70fc426b83ea8bfb17fc2fe85229b6313f40c145d589fa06122e9c83d0fed15662ea85590ba536be29484a9034e36b63fc88330f1d36ae1fa84109b53100423344cb89a2132c3994da787760fe423f84609b4b12146d1c3bb08c936861dd848508c1367e38087469b3b122c6cdc5330a9d366637d87289b2f0fe421b4d958dc21c043a5829b06b9364e38086a305c136463cb88490f09363e2a081970de606dc3998d8d8f3e202c427435983220d3a0c3c6050a4505f60c384db02f90d5e1ac852106ad362e0aa8199038d36262c885e49b0f186c311857c9b0b0afc23d80b501f1360e0ce81c090ff21fc43d857c89ff198c32f8d52897f125425f84ff0955360604e80a10a45) (q (ReplayFast.packedGroup 6 0x35f43f68fe59fca06ca807c3c301b636e27a7c0031e9d403677186610829402e2c88d89201315b436650078c162fa2802c69d0d99400e04d80baa003080412f4fff82a606127fec3bb08bd3cd604383411e693da67108e311ed13fee28384149ff30fd43c143ad807e0eb27fbc4e703013fd601f859d07613fce06781b69fe30ec42cc843c9fdf071c7f6c0d501b2007a7b7c48307f23dba6cbc4831b2d17c62f887829fd7080c02d4fe985ba1a926edc5a11bb537061878dc1062d3f9e0a781849fcb133c2264fe38c723f86228844f099e14240d94fdf87d20e447864fdd9c8a1fb437386390e6213342284fdb8bea18a27ecc05304b53f5e27184669fab14743944fd3819e20127e8c3691e493f3e01f83ae878b0f146de4fcd87f23f2e326845e9f93050c06781670fe31e243f84fc789ce07027e2c52702321ac42554fc38722043425b4fc1899e05aa7dfc51d087d3ef610486e30b793eee01c808a9f731b843a54fb7818e071a7dac4151f671fa43c84fb1809e022a7d7c08b1f5b003c0994fab889e3ea63f9879c9f4f3c742914fa5885a02fa7d1c3391ea93e8601c803308753e7e28e843d086e00fc1d84f9d81363b827cdc50908213e6601d80ba8fef1fdc0b24f9787f615f27cac6dd05aa1a927c9c5070e613e46134835c9f1f360405f4f138e9a3c4a41bc4f3106d3e361ff864108bd3dee7bd8d6c9f1700d40454f89802a04ca7c3c033087120a62b686ca8fe31e6c3f888289f0b1f9c41186729f0700340454f1f8d4e3c7a7c0c3b508a13dfe1fe84389efb0edc2264f7b80720eb27bcc04f1092022a7bbc5970c4d3dd61fd85229ee7026c061483382ba20ca7a1ce6907363d0a7b8c143031606ca7b7c64d08c53db60aa801e9ed71b9c3994f699dd61c327b3c60b0ce53d962ce83ae8dab0fe422f46cf8daa15943674f6387ea11327b0c50908993d7e3b388009ebb1d347064f5b8b260eba7acc52f1c953d5e10082a69eab08041924dd7840e375a7a9cec707d11df63b0877c9e9318041364f07808a16840fc4e8987ea112a72ec30104760c8a727c2d10639389e7328e6b02620eba712c043075d383e1f98607087936ee100831c9b5f106c2914d8f87760f9a424c035007212da41ec15d00aa13a241bc5310a9d20d6303870e9067055c00f48298a7a3d2240fc32d1e0d20762948e249037056c70748118a5e389a406c5411cb9202e2948e4e901312546d748078a5e3a22402c3691b1d0fc610c8dba859f08841f841b78a8206da0fdc1d503f507660ec82ce859b0764166426783ae099a1cac38907290e5e1c4839687330e241cc444d8a7a1132255c495095512b624a84ac8e6714fc39941b38a8206ca0dcc54103711cd629f87348e6314fc39847398a7e1ce2229c53d08a5114629e8450889714f4225444f8a7a113a0f4c1d303d11ffe40587fe89a7202c269477990161de23c9c80b0f251d8e41b87628faf20dc3eb47a5906e1e923f4c8290fd11ed641487b48eef20a43bb47bd90661ef23b5c83d0ed51f9e41e87e68f0721243c147c190921f023e3c7c7103d200e3e3881a8fbb1f1c3ee476f90121dba3bfc81d0efd157e41a855e8ec320d43b0455f901a157a400c8110abd1436403850c8fff20142864783900214323b5c8030a19134e3ff84d282971e0c0a540018ed600027a8c5a703ff07540ff41b58a8206d279bc01505c139a627a85371cd11cde29f8736896b14e425a4f17890e3c5a540c59f1501371e0f08dc6901f0c0c4074d9383c2364a0fcc1db03f107de0ed81f687570e2c1d543b187160ec2352c49f0d49042e250810a83e7076c0f941f583b607d20f8c1db03e112f624d84bc896f126c25b44bb893612ea201c38f08050eb61c583ac875f0e2c1d743c7871a0f1a136c1df04d90b860f082e09ce313e479b46db8db639c2700c1df1c01370e0ef8dc29b3b13e46ce4f4f800a037a7a6c15b038d3d2e1de84e89e9306cc284844c8273003c09c4f4787f210f27a2c03301113d0e38d843a896b126c36184b49e830eec2744f3f85ea0bdc6514f3d8f861e6279dc15b06413ce605683910c0e10ea41fc6b1107d3cde299848b0aa13cd60a98db09e5714bc73148258d623caa3f1c675104a1f8a799c8430fd7202c3f5483f892a14bc41f4e2b876e36ac1ea8e2b0fcd3cc6373852f0e1920fe386811f107d3cbe38087449e5b1d447064f2b8a5e3892730ce6102c93ca61fc8f278a66120421b483b907a20ec3864eb3867604bc7594f258a82050c0da4f238a52045c7314e8583b63a12790c78902d53c7e0868e6a9e3b1be437b857c9e37145429087289e3320cc3f144a9892a045c7318dad09511f4e31882a08f2b1f4c3ca4eef8a6a3bba78bc64d1e1d3c5629a87570aa5211e424853f108e1cca789c6f51c1512e627b84b89e231fb43ef4f0f81ba368a786c49509513c2e29a8f0989f6072c2a94f07822a3b9c1b94f0383a2154a62fcf0318bd3c1671087ca9e0701d467a817916cd3c061db83d69dff1fb43b84ec38a5a3b0a412c83310493bf60ed83109df7047c0d44ef586223bd41894e25823e38923b3c00110121d9a25cc6c7097105a60a181689df30b441884ef7846a2d6277ac04103e917560a985d49de7054c2744ef19c421dca3fdc80b0ff51dee3e9877a8fdb21243f64e498df639220b6c0330175) (ReplayFast.packedGroup 6 0xc5c187869f0d9520fe412850b107d459e0ce86fb0a76148a8b2cd3b06da34b2793cd311aba0bcc65848a1914222ac30788c69c5b1ac471648a18c2a18344504345868a0df26b9c38b071e3c9a6b8c4f30a623992660c3930c2a2f72645c38b0af2159c27b84b71cca04bc3664b5f9ae2343c3308d7296a3091c0fa43f196a233041f88c8b044a2d7a87fd0ff19c5458e0cb916186d21ccc8afc4d10369457600580190175456e1638384a2b31bec3935157893a0e34779c6e11de53fce1b48ff2827b0e2c1c7813ca2ab0e2c1c7853b0c4210fa660cb5116ce326c10a8cc0a2a7092477a5151849244d28a7c15b0649453613b828119ba2f248a5c09f04d9452618e82070412378c6da835a9ecf11ec7b34d8f890e363a8a3c531096d451625983b0901713bc4054713856e4512385c70b0a061c4a8a2c60d0ce5450e27d8e92876700fc2cc83b28c87191c321857ca2830804191513f86020d6a89ec1e103be0d7a167c1d5059d44ee0298088a273077c1368575003d44de01e90eea26b1654899c03d03e93c960cb8f24849f16541279131806e07d2897c56b0c5144b62d8912b8cfe379a894c3e50119449e18083228ab7156c0ec4df99bf244924fcc36913f1448e0259122859b0d341665125809a448a0fdc04d03f527ae1b389eaa24716a40ff51218136037a88fc33920653d460268f50a23b07fc88dc5cf2233200c3d8511789f6154a88ac2f11969444e27d81cf0301444606e8ecc9ee700cc7b946458c8a0f0422f510f8a6e0fe4241861f074a10da7d3c53b1f4d44361f0859300720ec2814c46f2051442e08280a3003d44265de8c97050233fa663c5fb0b3618a25b7c03d01852d5e5b78ca5191608745ab4b6f96de084c1148b5e96df2dbc10a8cc6990b002400b80ba96b716642ce872296a32d6c113821b04662d425adcc85045a085c5ad5107a20e3412642cc8516a5441e65b827b17b144162cf83090da1440e6728caf04de33f2880c53b0c461c9a873d0e7196d43fe6568275179d437e87f90df176e09dc5d450df84f2437a87fcbd3196209d467350fd84f2353287dc59b0e4543e60028015026940961a19024a1ef085c10d8c96a1eb006400580c299bf34f466f8279179543ce0b98088a1e300dc877c59b03e943b61a68ceca1d702d407e50e98902153a873cbd904ea33b2872c1cf1d29438e2cf81f292d702cc05b896aa1c332b45e7827b19f5437e1408c90a1bb00f40f850db816625ba86cc1a502c603f286bcd811f312a5e29c86c3152e399240ec191103932161108c84a1ab091c0f850d3802a04ea868cd81215a02ea867c59b03e5433601d813a835f14c42798552834b069428281aea19703045d150c9807e3dca3eec7dd072d431e0608bd8a18b010425e50c38082011425b50c18ad200242bd81330d9a39aa225c507089542fe34f90bd8b2e1b3285dc4f30a6242de73290b71cd542e67358e65020e42de0218132a16b144c28a835c880308142de41599b1605640e38db30a3e0f0c230415989ca05642308401003d42ce232846321631394857c51f038d16ee27a85baa15b00ec01f84b68bff05540e281c302b217fa755cea90e911d1e3a28eab0e8d42ae28e8436a15306740e14edf8c4210dc28e8edea14f15cc368506798c230441758c4e9c7f1d6471f4f3d9e7a0d3a0aac19902aa0702058c0b120cd42961fa844ea147045461f4ea39d461052850c657155d427e37d835aa13b14743a34fc7822a30427b6c1591ed939de3aa8fc70aa6136426d8e769f8f14542898fc70e8941de2999076a137062c79250978c16425a84cc0b50a5a06aa84bc6ed0e1d155e27c84910aad42562b986288fff1ffc4214fc9876e3f22716ce2d09553ab627785270d623ab47e250938c2a1c3a846d08d212a424c66b509584de09ec5db509384ea2ef2846cc97211a3242848c26f04fa339a847c27719fd42361388ba8a0c341842f2856d0da104e60018138a1170104844c59f03f136460a18d911e49421e37b87269f9301cc7e445ad8b5e16b427450858b3e1b42830c59120c1420e6b18d2905da32da83cd07918e942062cd81f8a0ff0e4c786507d8a4e14ac54e5079a0f2318283dc4890aa941e61768c4ea0ef123c2aa507589f2154a839c1910a5e06aa2eac08706821752838c19103553e7e7778535091e18847cf8e3ea0df1e4c3e2413d8a76188421b4137827a001c09b506d81ba369a835c33d20493ade19b8eb6a0d31e0c3c54ddf8582377a833c0b5015e0e543eec7dd0001419601e80baa0c7029400f50618b1e1c8a82fc0dd08cd417622e805f0001416e19b8ecd05a20c7414b8356a0b31b9c41f50578bf620c282ac4890c9a1a5a829c6e1208941467d48450a09f14442a7504d8906118a825c0531e8941261c78522a08f0cf4163837ea08b192c3a4504380ea03ea820c6b11c9540fe32b8748a07b139c0e3503b8402375c18e82db003d390e26d84d91c8540e60ce8e48a06f166c81ac03d03f140ce100825aa06301fc042801e8bc3176c2f0857ca05f17d42be4eb785a23adc1bf502d8bc20e741f3502b85a21c041ad5029819e03da813c0cf03654096160837e9fa3065c7e850238fda1132810cfdd018e071280fc18b036940761e384e8a0371b3c6b15019823e30fa80bc0cf1ef9405636790138d62047c61e50118f16))) (q (q (ReplayFast.packedGroup 6 0x6c09952a384ee316a949d29306dd4a86083929f808204ea94ec7ab03fd1c866c48720a28b010c8a24ed18dc20ce41688ed084c3098412c85df03f11f1e3e387b093d70d8c4f5529b86c60d9c4b95299808207c28c1cf951b0e1ca2092c12523050e8e27e812d07454a5e082810725094a560f081dd064d4a4e3e58e211dd54a4614a8fb8a51f1b1c6fd4ea19d261364750528d8d4e37ea945c6bd1fd1086610c9122925f0574497528983c2077c1ab4ec58d8e3b12943c2d106294a163708e6d064e0a641b05283876e11ac1ea52818b32165c732527f807604d23fac7f50f4206ca768ced106ad49f62cc86269da33b44736527b8a5e185493cd0991d6a1c3a93bc56b0c4d49d62bb86269c5b149c716527386724952938c04f003d49be05a926d86e23c140d5526b816a0e4c4045269804a07a28c1c19f23053fc67f88438a4cf14040d55265810204ac0be455f8abe20b2931c1970f89498613583568f0304043c0525f857e0dc23ddc533091e15423c0c7810f753fce0cb8ff2a4bb0acc1b8525b816606aa8c7c2bf019e463a6dfc60d0e151e5e85680bc87470e8c42490ad2186011a3a1c797036919266df864909121444289845f09c61d0a92cc60b0a5e02d423d81ab1ff71e443ca87e9108a3fea92bce531f71495610086e106493ece1fa8fb3082145c6299848122e21b52929c2bf019e45b2928c4810aa1493e27d8550a183006c860524d874a35c2802c6cf0a3a144c80283a50b2e10da8f4c64b1f7146460679190925f1b848f4491f88ea11f448f4923924611cc497524b8cae3ee26fec4b71bfa39aa924ceb50355491e4138840a48b08041a45011819e0fd480881aaa48714b405a82bf03563c141b9524185760dca7dac0b51f6a426291fc68b07d51ff63bd87fca4270fd49094f4b8dc63d2a915c0cf07ea48aa91ec3bb093e1b74274523b8dc239b21d5c599075548e60a983410305424e2959092a46f14ac72552358d8a1afc2be523389a206e2918c757091220da917c20104b948b627c84850a9d48ae0dc8fa9242548a63709044a44f0d74302c605080548962378daaa44736d42915221819e0fd42958541032e0d8c37681b7098a1e64264876aa42711bc2264417a426105a80bc47907ea405a6fdc4f31bf5487e27c83bb090a0fa26f6c38d1bd9487637d835d04d618a290dc77101f1486619c82011c9d375e19c8dd6a42f13cc8568f64a42b18c47fe51a38b7e01748d34da9877636a2822c751208941ee23d80b70c1e10526dfc7510c92122483d8dbf0a9d13162a083f5019e11bc8d181b3098a1dac3cc4b31966e2ce42a68b30a4270e443538d709c5b0464716521184de32da2f2c58f0bc946e629591b8a2d30c5c2cb9168a41f1b1435f8e52a41b1d9c3d7520b87ea1fb43c18e89898a3a22904c5690af61b32804c5612011481e6518d2105d630ba902c5670af21b32901c5670ade179a900c5670ade17928ffc5ad0bc947f60a98324a3f70c9418e86dd05c147e603a88fe9bb701146ed51f796b60eaa8fac5630ad6179a8f9c60f0ced47c61f285eca3df010484051ed8ac6159438351eb820e0b8284ac5690aee18a27b2c4f31bf63d948a34f5b8aca425220cc5fb04d9104e209850108310f761ee8f5aa3d3082c193438585820e128f3c33d23cb0b041be51e38cae39b28f0c4d909b60c828efc69d0e0d47762b185730d99476e0278088a3b31d547054b4b9696319a8ebc5630ae61b2a8eac59f22652d2e60a81631695474e370820123a30c74192815705c1473e0a19026a39b1b843a451cb84020a7a8e4c69f235d471e2cb8599097947161628384a38719ec15051c18d4e0b2c18951bf8dea1c9a3e9c2010fa537a61dd8de8a37b02941534da99b52119406d801e9fb33f6413151bb84020a826d1c4871b4546e63769092888313642204fd99fb2022a8dbc75320a546d630a80b7082945ee243917aa36708fc8d8c053011946be2cf86cc8bfb148c2fe8657080546b680286cd05ba0d6a853c563214d46ae0ed830e9bbf0cf46ef4f5589b2136c7aa51a9909205fa8d3c4f9090a38ca8d2cc690a9a34ea8d1c3f5019e06cc7d4844ca327464c63151a19daa0dca8cfc2b306e546761b38e1f0a1638d27fdcffb0e1d46568ca8c709ff7140c7fd519b8dc60f046de519998ba465e682854d19f546566af854d1a99464e696854d1a6946460cb918f86c645b2750c74d1d4134f669e8ce7069a34928c6c38d093a13a28c5c60f0ce5379e6f3858f225d4626149874aa30f09341ee8046a30b0a2c192518385ae05360a6810a9fef13647fb4feb82a2016a1dfc3bf1fd546060f081dd064545fe67c8d0322fb129c6114d39986634e42538d3ea2f719347fe51798dc245de0a983411ea936a606b8da89b4719346d1517589f212142a8517382b607128b8c4d70aa145be31c846d0ce541fe292907ea12f14ac84b4f9f8eae3e7a879c03521e5445617a9114a11f09bc8474e29831638a28a2c59d2289412e11f904aa1d314cc8744b6f813e2dba86ac03721a9390e19b8e429f8b13bc7e2516b829e45aa8a3c4f3228d439627d90e49cef073473b508b861a422a25ac4f50969458e37d8e9c8db70b6436d5113867e054c88947c5869e1f143e1879f1096458a8b6c797036d452616881ed03d645228b5c1c91b0537a624d8de8a2d3) (ReplayFast.packedGroup 6 0x13940e3433585d20cd277cd0d11df11be6727935106ad03166e185fb018a09b21d7c6c70a721d6c94788371ae21c8c39281310b32109437c83af1d4e18a29b9c6cf18e94dc650c92f7a5ee29428c8ca2f232228629b7c49f05c14db615982af056e27ca9b5c9af26d3276c35889d0a6cf1ac450a5365865626ba647c279191d49de2b09276a3af475c7bb536394f229c43588a22878f0f6c02a83c6a4d3162c9345091958e28d43588abc8bfb1cf42fe4e1f99e633ec0bc80ef16c935561b3818b0dce38d42688e1e89ff355427f8d4b0cba35326aacd4f1aaa19a46ad508fa6c642448478cd6a6c7325c658827319214d860388b48a6bf315410e8b48a6bb08a410e8c86a6b710b40604f3f9e7e30ba690cd2105d20bcc6504d2199460bb46904f3f9e7e34ca9acc2491d094d5e3208ffc9df714a477d4dd388ea3f8219ac3351ba607629aad2c30ba1070e0e681c29d4714bc05a8bfd10861e4c3f58ea2863f0ddc18f4dc1810204ac0f58dc0a4a314cc92852d38a5e4b4a9a9c37918b94d46145837ca69f18545e945578eba155a9a6c33706fd41de3ae90768f8b1bcc0cb83690f891df6297877ca6971bb41ac4f759eea15f29a4c0dd25af120496b5345839613ec9a29302a68f0e746da5345a63a07029a1c32b24814d066af8cb7267f09dc676503da07a1d2a974c4e10942145c0e38437087a00fc7f64f9f891e18843ab85350e4e1c8c7cf851d25d11cde1b387371cb14cf604f9064a677187c2be51f98a623f3e4248f6489eb471c25e8e6b086613d47e749fd982231d417a8c628d77162435d482f905e01c44fe482fa3f2248235dc4a71bd620bc35d46b7894e37ac41786b6a67331a41a68c5a9bf337e40f441bf817602740df5337801a00140465335989e31741088c549a4f349c60d8cb505de3282693cd27185a0bb461e4d2785ee0bac6935333801a00140445331805e1f62350c69b0d420c52997c0331b6d076634c81d8a65b162c17b802d03d13dce2c281e89ad7084c0f44d67a1923dcc1f44c799ace31e42a68d6aa657056c7dc8521038d4ca61b3880c9d3f13c474f407d89fa37b400f807d07d1486e0678fe124354c9e0e791168fef1fdc83f52b58fda35f40c592b49f6714b46fd8d71021a0e447d981a48e571a042f646b98202129c34c81230e561ae23ecc1230fb20e62992ccb7187e0bac694532396fa0f3c6a453218b221b3298fc6392621388e7118dfaa63b06140c0804f006a442a7fbc57900160b8409d8ff7064146a627b812d235116062c085a707a219a42e7531b8b060b3c978c3950fae1eb2767cecf1bf5442688492f087af130c26783d6a37b46f4136416189e2133c0b083d69daf13dc76b53198c0609b298bcd27196a0b9469953158dce0d9c0c5874306e2134442353139c320742988c7ed1c8a113a987c52f1c4238c4795930b1c954c363c588391e563d64985c10d25194c2619b8380a60f17ec2fb835ca2134c1c884827b17a54c1e140827d17794bc665892f122114c162dc901ca5671bd429a874d0e491df608a880c82431df4090500d8fda35f49594f939dfe3b8a39cc10502651336246839f086e10e433f803307d5113e228844f099a3e4a229c58f0bd506e60dc81b7099e1344284850b08a63a9439c47e787ea11bc067852d016a062c0d987f50f321e743f3877720194c0e0a781cb03894c061e78394a5ff047c5cb52fd83161d0a641c63919054b063aa83809d2f030474b5149832e0d8c0db4fe18fda35f49604e1d8572410a1dfc0cf1afa1fb43a486311fc101fe03f83be833f0cb470e414d833e05327f4c6dd1fd141fe276907ea1a3076c8a4506189364342805d061201539761268e5c9c5711ac715527da4fa10e297dc2b701f53f5e7eb8748a5f3133439c5161832e39146be86f322c14bde3588a4ca5eb033c60047f5819e1fd422752f386560dca344c6890cfe10ea41dc83b0f95211e42387c88e6f35f472287350e6e142c8af46d38b3e1b4a978c27f175136fe3588dbe93fb01cc4fe52ef8bf6189a976c6a71b7d4bae1c7838b087d2ff6373870e97232e440768bfc9c7f1bec71f480180e628022afc55f0d691ab635486ad10014ba62ce84369ec31fb46be80cf037206dc2678f60a5cf1aa43568f5e8bbb139419245d78bba175a972c4db064d37066e08262a3070ca419045d78bae15f2362d1830d7e15f43629182a093127482452e3856603e296ed2dd003d4b866ae8ceb04e6340a96fc1530682450296ec07b24714b6e24f86d0829b0b6c0a652d98416393a8d5c1e123554b5e1fc84629fab10ec21e84b31fa91f663bf87d8a5ab1bb4969c60d0e1d3fae1018fea89070fe4241843ca5a301740c152cf8bc60f9a826c3f92099443e24d83f9090619148874fe58fda35f428585071fc94b361d384b6a5970fe48bd52c987f2120c3228d970c3e18647474fe3819e3f8a963c37b04c54b162e7839525871f5c40b52c1819e3f828f9c2b723e54afe30692bd856e19da95dc657256d4ae603a83d6a56f0fe423f8ffca4471914747510fa21e488a1ddc48307f219141dd8f8d1d1e187c1ce8d969d1f15f46da8e8ea56b0fd4959c0cf1fc94ac61ce8436a55f1c9c392861d0da14ab62eb83eaa31346241925265868e4992955c5ad0bcd3e466f18f91003d4aa608b84aaa54f02b40d252a58012)) (q (ReplayFast.packedGroup 6 0xfd4235852d016a426480886f30f1621cc56b87ed0f06482c0e5844d092e12645738ae10c7a18ec045885f0196161c82e8acea81b181c967819111520fd4235940b8a5a3ed2967c38b00160e3c00c92cea81301d45ba540781120fa2a02d147211635c2a01c5350dea1d347858d90a62f056c93952cf8a66123c05d8438a39f0e2c1c684f909224b3a228c0cf0de611d422851c5832e473a690cd21262d07260e491c49717033c5c55401832e149426252f98d4e392a262c143098911463d088510f3a1fcc31c836925f2114297ec2b525f92b5e29e840507ea14b484c80b5017a1e2c56b8782a7ff0d949fec6f30c721cd2920c33124814fee37d90489c5b13bc716413d891e04f29fcc4fb22ad41260ce9048991714c464553f781662e6a9dcd3b9189d46360ad918ca7eb146427453f384020b229f8c9dd154e205455c53ef819e1dc477153ed8a7239929f5c5350a9d49a61799268a7d30fd43c192838f164262788c3b707260fd49418f11089920260c884f1072602d408b8808a7cf1f049a553e5902641e287dc30921f607d277acefd1de94f8e29d8ebea6131d6498453e18c62031c96b53df822a42726f6c3ef07d60e7c6f653dd81ba3dba9edc7571d153dee23c83931ef62dd23fbc0730fed4f6616d835a9f2b1afc7ca53d78de6498a2afd2a91e1a16242af53d58de6386a9e9c14323394f4628f84368c931d4432453cf8dba0b741904fff867e3ffa9e6c54d177d462637091889ca30e4c72853c988ea4f22814c46f20514f2e06782bf0fce133c60453c986ce06e23ffc7ff212d113e74d8329255506e631c844f019e06e29e3c60b08f63a8a9e2c65727354f0e06e90a89c37386c39a4e73807639cc09a53c185920acc5cc46f985a20cdc37c53bf82861f9a828c3b70c72033c82890268fef0cb43fb53bd865a04640b4530183164c047614e8789e23a1a606c3b718191fc60678473076e050c3f88e9ea76714cc9934b8b816a2e2a7b2d0c321111ff608b807320fe1ff48754c5780124a947b24187830e0d82255c5270955312e62b822b1895454e8a983109f5f00d47d752a3810e0faa88cc027223112ae27684aaa53b4d745ae511b80b2071a715c3931c551fde08c87f6a21f14dc8874deb858a0e0a6c8c019003a068c8244d798ada17aa47ed0cf21c61c8a416c1cd1c75206687190c503e1205629690108fb7062c0a18ed28fb3062c6c847b783a206ba33cc58f0cf2189a2e5c5830796198c1ca92c30b9505c69518171189d0f7621383dc884300fc21047618f66099a2c0c5a7043e35e20b8c17118b609cc30393ad18d631742d08dc516a2083c1248237169231bc62a85a700961aec6368581253a205235dc42701810c6e18d84e88d7316942e793b3102901260eb809900921d8235bc4a70b0e040435c86150fb11ad627b8e648abb058c11a88fc859b088416642cf8066400a0b8cc5b04e64a8c6278c5d02e2083c1238249046e2d246378c55059b169c1e780270b0e4c6c167860f223505c630392a3189e4eb401e8c5b03e244d48ea8c6f059a05c460845598d1e0b220b8cc7505c605c401785871bd61aec35b87db0c1a157440c85ca859b475463a803d226a31bc0f882e3060e0c046318c61059a05c61e483cf02e22d22166c69904e631742c387b70ab2183435a82cd105915662ac85cb043e169462a829318e51ede34c8815059b1edc1668c689bd700bc6f553bb8a6e43120b8d3370175014602881710111447610b85a7009a44726bcc04d1af14eb69d68b9aa7734a8c6384b51806e2d429dbcc5b04ea313a9dac2491bcd4ece3d582cea76302dc05988e2a75f02cc05b8988a75b31c413c8c5aa75703049d4cc5d173609c462d53a7a5861562933c0cf031602cc15980f90ee21dcc8068e2124cd4c161059304a74b46946a043d78f9a3c643c483d71d3d4e8e7f68db2a74304bc6fd444f8f4221443ce87f3019e18e4227539f89f212148278ffc8997212c3cc86f3099638ba9cec4c102d54176034905ca54f043495350c5808a43129cdce470a423ee2406c529022e0d8c406539980e611cc07b4e5986ce458472c5397832e1d0a9cac3b708e611429c9c6f30e6946d61fa91b49dd7062c3a1837109a21f243e58e451c423bac3994f958dee3e52786c1171e194e46799870e882f1e443ca87e9108a1c3c3858507082d4e3e84c850b21254aa629492a8a71b0454196938d034a1e3c71087890f9605940798372a71b03c4077909d86e63b9677281649faf42747eb5029816a4ad43b89028a3cb0d0c8f240af815e1d843ea8398a71700cc0459389801a02f29c3c10d03494e16299848108714e0e2948117034d4e063ad8554a6ff3bc40d2537d839a3a529bdc52d016a48929bcceb51e613856297836703164c546aa8e2918f6038c17a8e15036d0cd60a3833498f7062c1b381ab0f1635f4722901f09a23daa5cec3c9072611e45ce83ad18f54dde75a81aca5a30dcc07d832925a14d1632b92d6a023062c05a846f20214c0695a878a854708ec1514edb86623b6a3bcc7790fa1432621390c8a557053c9a2522b8b2a4aaa0eec1e103ba0c7288cc58326013e4e0ce870106b935e60ff91190b9930361b38143245530261fa8f9308992d066068c09079e2d026b7cb871af20f3c6b753758a6e0e6c21b535181ba1d2c28e852108ce) (ReplayFast.packedGroup 6 0x190a12dc25b02f20972640c10d25a131f62968c7d0a12141c93c4c7d8a5a02d420a8fb50fd2142c420870e98f30d8c9cb4c438316496a61dc20d0649302e1328e8297e71c0c7f44be180820c1c0f84b8b8a6e4b32108cb8b0422326410d8cb88423085c1088d0e9717335465f82271911004e0ef8155171644e400980d90bfd2f0e5b88215194d2e4e26c92e49717077c0028019014a17fa5a9c1f303e2158c002826c969f11bc8da4b4d89fa020c0bf4b4182b647ea59dcd8309ce39b259bc65726a12cc632b80dd1fae4d4439d903c95af1b9c93d4ad388e63f22467c5350aaa4fac27d81d0916702cc07c430ba28e0c2c6b848999cca0c3425b485f86020c0c25e47ff8716002c00e8133240a12ea312c33b1c9d15e602e80f6837311d40dc456f831606da2a1c0b717c1125e5f5837b17851146410916e870f08c41158b5283931fa442090928387045c622413d8b923c02065c0cb111222cc09e886b038622540e488c308ea0e1c22888a9279638ec4394451870e22cc0658889027a217c0058019002639c444e808b00e638ec43980df16750e1e0e188951166032c444813d0392230c15f84750716002c1c78575093a15bc00981d1070e459c29990490e02125c46b86590ebe227404592010c7235ba1c3c13d0386074444a88b3019622240e488c3057e11d4435800b0aea00642b388a9017a02d41c384f908a2150c2a693fb119e189480344518716002c1c68013177e0fa41f3825501110e1e43588a9016a002c00c80bd116604f40e488c308ea217c009889d0116124c56b41c990be21ac005801900264b3c3ff88a9017a227404580b508de01cc59841c3802600640e180df019620b444441c39166032c4448387027a217c43581c310e6050c0c581b30f3a1fcc22888c303921f9c46b88a90eaa36746cf889d0c624e52228d2cf0ffe22a480b889c83931cb4435818b027a217c0a188b30aea15bc461865908ea1f9c31c9051181607244544387818e033c43981c3833a070a09ec8b3027a21cc06780130032037c2ba849d071a15bc27d8387113211443dd857917e5114627d88990f761144461489990d6002c00c8b8b11510e1e09e8873116621ac1c3845111864b3c40a88a888a313ec24e838d0c723bcc46b4387827a21cc0e7889509f622cc009801901be032c4448575093a0e342b7838708a215e6779865888a321ac0c580cf1e5a4b3c46b88a906ce0fd42378fab036d0e1e43580cf001600641c392cf115202f405a8b92870f033c1c588c3057e11d49e58dd3181622a43b8848b01f62274900805d16810726245889c827b032c7768888819722cc09e88c301962cdc0e488730e9e235c31c85750ade1964872937d039a13e4900889d0716002c0098c7d19020f3c0458b4c83930d2c59b80cb027a230c45990e5070e217c46b84511fa104f659b80cb11660724872885f236e235c3798fd10f3a1fcc4298eef027a226445441c981962cdc3ac88730392032c59b874f11ae1bcc459853d001615d42bc801d0ade159c42f886b03220734984813310fe04548ae915511520fd42968ec301721e2c56987829677033c59d4b37919e032c459886b169e230c3ae8c7910be2cdc75392cf113a30ec454880911712cde42f875d10d60e2c005801d0a6214cc45c81351152045c59b8c4310e60e4c0e68557113931e6065875d10d622cc005801900264c9c0e785150a66391c454887301be2e2e05e8b8a987706bc61d81cd10e52cde08b8b369877233c1c58c8b228e217c0868b37966e3caa5a7cb4f10d6233c1c58ae6969f21ac005801d11722d3c42f8135022e196c06588b30aea15bc61f875511ae196431c8c3a969f22cc467886b032214bc45c84950b0e22a40658533069615d42bc81cf09f64c9c2a8875508d2235c38386391b22053c8108b4590421c4a59bc78b1afa4712573d1471ae22b8608686a7159d0e1e29a8e77070d2b5e0398b36893314e41c5800b003a126425b43bf8dc20efa0e4c33f03912266a009017113120d63ae91168fff0e2c005838d002613e48e78491280d125e27c838b071a122c1f383e92406095467d40cb9166225406587ff117220d442f849510d614a424b8ae11185125e43581910016006477792cf119e22a424b86ed03962b5a570c86b03222b840e5918f10e52b8643581910016006473888a9017a02d42c38ad71746233c379874d11ad20d606584f9116622543ff88b9106a3bbc461886b1e4620343c588731c8a463437093ff11ad20d644a80cb11661ffc45c88cf10d6149c37684950a7a0e2c1c781911e461e2c3ca8783108a0fd44548533091620d421b47ff8716451c6b8810d0d4e1ffc467886b159f14bc7958795108a392a3ffc8530696322ca018eef11ae230c31dc2bf0de60d9431c8e1a89331ffc73240cb81962254459849911864fe431d48538716002c00e88528c7722742388f130c75214e8a38d710fff1b1c099463b90d6217c44e800b003a004c46786e10c7604d445c880d022e21cc8c6808b00e62d142a38549169d18ee279930f231a1e6404888728b0f1bb429e83f50ffd126606588c30aea032c2b78659112a22cc44e88d708e20d9431c8c78819722cc44e80cb10d5125e45488cf244221ca1c3c6f51b21032e91492cf281a002c00c80bd03220edc29e838b070e004c42988a911ae)))) (q (q (q (ReplayFast.packedGroup 6 0x25ba1b6c521053a391c630819f0dea1c0409b88d90d9e0db246cc96d1f8e23bc1b1890e86db1ac461e811f023223741b188d8853b48a41b6815b0a42071c14e8c2f1ac61cf42a6854b02b6067c37a870106d61bf437f85210a3a144c598921724aa364c8f580071bfa0afc78f825309fe400c9054f1f8d9e340c67d86b108ea2ab26b1c36d185e056c29081c7239a0a5415a8d04985f0db46178c610dea0dac37e85131e3e34cc36790911ac53c7e0ad86fd0e0247ac9014c2f86da056c630819f0dea1c0437e86e50a26152c78f91eb185d3c7e6fe86cf127642447168c3d022a265a617c36b24050db6630836b03a10a7663086e1033e1bd438086fd053a128c358813706d60d24367836c853b318478f8d93000e30bc38086fd23d646846c591db0dc20dac8f9832d069247445b6829d05224734679854d01e645928d0c6fd0dea1c0428991a09e3f30bc37a870106d61bf428992171e3e4686699896d92da0d8c4a54c2f98c21c0437e91a106c649c437e86f50e02144c61781151a66243a617c36b0e020d24489832d185d468637e8701244249a48d09271a3d63c7e63086e10dea1c0437e86ff0a2604dc279813706d60d241908157216e1a9c78f924586560cb448051a186d6318492291a0a4d33184380836b0dfa485c8f591f3248b0cb41a48c2ea44331840868115234247ce290815b038e318437086f50e020dac37e85130692474414e91cd0a9637f449a51a18dfa1bd428988ef1a6713cc6fe4c618dc2067c37a87010dfa1b942898c61235e47cc910914d0d9e30f41b68329068246844cc852f0e1a34cc50651a1823e072c4a74d33857246821b6cc3d23a23cfc699832b06da340c11b8a0d023e257a910c7010dfa1b848d786f50a2645340e59368a3e71c0437e86e118c246bc37a851306c6453497b83630e021bf43708c61235e1bd4289914d0d9e30f48f9811f12dd47ce3808a4ca35f054c8f581750641318637a87010dfa144c630917913d20cac63191f318ea1b3c36691af0b2245346278c6f02ee08b45a451f38d4e4bdc27b914d1cca47ac9f24c618a42391c37a87010dfa144c1b18c6123d64534367936918e9453627b8dfc98c30d8c2908e4702a61b8437a86fd0a260c846308326a0f314bc0c893771eb131861a0907918ea1b348d78597189e31c413e8c60a0f31a9c9b4907909ee204c7324f1f9a661b348d785971946453469841c1829e072c0e0483b90763a6a5dcc52f0dca144c7108e3103523c7c386419f97721bd40cf91f313b548368f5832698c3318462e828b267147ce37a870106c629420cfc7010dea29448f98bb9244231a40cf86fd0dea144c8bc920d1a5605d40bd8c33023e2b02910c6f513b5067e0cf894082f705ec900c1751bf92ee6900836b1772485e0ad81cb24052ee629086f52402056c0e380d90dc2364c0038bb9064a495414881cb01124834679919301e62db2906c32b14293fa614690de977348041b581cb06921b8490083191b26001c38086fd23d6148459880cb02b6071c06c80d5252a0dac28e8513241a2ee46c980070e021bf48f586f50a260a8472980bb1fd242342798f651cd53fa605d908d0b363fa45d5520d8dc2411437f86f50a3a144c14a828d048a473405d854d21be482e93e862aa40b1f2c1b852038dc20c849228326a403148472351f98f821f228f9c6f5133d457e250936ea0330d9c594d15f1ed52c8e09b9018881b10345918b28a39f1d7c1bc8e70a36b103c588518782f2023a200c401230d3726026920c880337241388aff09ba137c8e791b5080245ba8dad16f0b3607d401b91b4880310047a851cf849e46d60768ad0a1e343c4568516f84fe2c627a8c1df093e12742fd859b0af9086e10d8f509b93461c8b7830905f609c457f81df0c0246d4171829b05322c2c58e8af5162e2bc457e810104363d446e481d8a36b127c24e85ab0b2a15f28b7c27122de2bfa8c3c27b15f545be26f84e105320c928aec5f50b2e1c6c313440d881610328aac4df09c20c8a88ac49b09424a7a82ec585042e169c2e7502f8b5640ba828c2151bf13ed61e78fb4a05f127c24e858f205d412611589e2a00f126c2508035200d41062708324a07b00cc24e84a1013649c2803c17302693fae24d84a124fd335e57a816315a1324e26a85229773032c0ef801f0942042c291835526311f1e2d491250c7f1f1c31f4bab99fe2ef413c8cd6974b2e9413d827f04e2324a5d2cba5175609bc5dc4ba584e609f45d24fe98d9e4b8415993629647103c5914b258662278a206c40d164938ce27e80871c653f8e0c5916c88b7137422d85229e7f3cfc88a8c1b05e630f252dc47914b537be36e8dee9fab041c09a48b3856e22ca1cbc3cf072d3e2e0b993891f153f2638087469f6b009c98d4b4f8a562d3a7d5c52f17f92b4e2788ad29e1b1d646f54ec380f63faa752c4ef1e193a0e27991f8873316341cc4cb9845249a233cc5f50cf11c0e27792a887ff0ffc9ab469b8d364c82302c703197101fe0ae807e815302a43024d739ae6032a362c53b0d89392e081929681630e240584e398a723f526c8c4751fc535be380928499ab14f4905425784ae461a65fc47b23e5248e48f89228a4f149c8204cb98dba4a2a64cc6e31c7132262989216873300c41cc45d78e623a949ca448d8bae12343498437073a) (ReplayFast.packedGroup 6 0x242c3aa8d3309e620dc2348ae70f7a12cc48387f51cd243a408186e10b7115c637e86ff0ad215c443f8455254a076c0f086fd0dea144c370929509b637f43678d2691b3064429792491eb1209679f91eb1a411ffe047882f16f91fd627990b68f0335048768d288e7b46dc0ab473b80063eb22dcc4f31a664c14906445582ae144c22a420984120c9222bc11f022a24621d2c0051f1105be0a99305064d055e36681d90e22055c0b7845714461cec37e86ff0dea1c0428c85130ea213ec44a889314ea054c2dc8795108a149c7ac909714e21a9c532914d249a47ac1d245b983223cac77d810d229a29c222bc45702de1cec36681d90e2206440ab86fd0dfe1bd428c85130ea21e0448d8895112629d4403878f0f2a1fe44228fc51eb2425c53886a714ca34cc85c90b7249a040c1d2445782ae288a1d2c57d0b720c9a0bdc73d1a4105be37a86cd03b21c440ab851320a60e9427d8f09222e153c22b848b09021f6c28986f50dfa45340b787010a321b840bd47dba6c6406a22bc52f0a321f6c53189b9202229ac22b8ef28fb711a43ed44578cae115c7eb47db832229943dec52f2132182c05a8ffa874b055c51186f50d9a0764388819102ae148428987810aa60e9459881d08efb01cc87543a58a261bd40ab81d90d9a1c440c887810a9e11a42a986e50efa074448d8115100e1e3c3fc8fc514da29c41d291cc8efb246c0c8852f100e1e2c5328a6d0a7a06441fa877c8f0313ac2798825123204dc08a82f88efb2c7c3c1417ba60a45340bd91eb06451c460ab870114821c0450c81d90d9a144c22a87010a3a244c08a8e771366062c0a188070f161e3c6be87890366031c0678e871496368452246cd8d9a1c442898755264e23a23a0c10d1ca91cf60ba8d268e23259c3668e7703b21c443728e2d13311c4636687550dfa1bd438085131a6620dc086846912de253c0cb86e1239a18c4388903f13211c460a187f515a60fd44c28d9d13111b360ab897e8b6b04644bd41d98dea07644cf44558eaa4c9a1b6c5930b2239920ecc36d03b21d548e6436d82ae1bd453c41d986da1d0439e81d902ae1bf437a87010a26115448e9117235e4534539811f05f1115628986f506da1cf4993894086db1bd4380836d14a10e963a086310dfa1bd428e85190a2637f42da9281074a10fc05690ad034a04cc3c581031b161fb427480c71f010db60af87410e7a076437e86f50a261c4427988371a6616d42b0928106da115487483a50f79115608a87410dea1b342968ec90f1e1e2455b848508aa4fd409f8e8715251b3632b8a9a86db144c38884f302be1bd437e8d330b6a4a042b0873d06da1d0431881d902ae1b9422186cd1c0a1e043de8a671cee1df23dec4f30a3a14642898d9d087e42b4099800f020640723bec77d13911e060c8852d19aa1e2c764477d828606447f087f50f16140476446cd8ac2146428990b71cca003c08183a1203916d628986f521821ffc3a086fd0d9a39d485b85b502064fd2388c6f503b20db4388815f026e04540ab82f91cee064408a873d0c621bd4372877d152636742428781155e274c9808a9e8f0314a477d8ab7154a33543c5477d93b6064408a814315a63a1c3c38e211df64282388c15f026e045461a436d8e7a1bd428984690c960db42a784f908ea11cc54842f98d9e0be21b6c64b0e7a11a40ec811502be055c37a8513106e153c09b86cf09ae13ac27c82f908d2064408a86f50a3a39dc1b68461018e1c444ec847d13851c460a181b30f321e6c7108789034a03bc0b3436d956a11f454442f9a6c630f214ec6e1207d076637a8a3682af1bd40ab8a370e02055c37a836b0dfa148428986e103b2391c0ad829d05f224345989203208a28bc8f58a351a6611d45198117187e153461a42f98a42070214ec15712cd07660ab896705f20a7437081570a3a26bc0ec87990ade031c63480cf145e195c231854d0e9107662978e210dca06443e1835120e638c437282790e1d00a608080290f02076217cc70102ae286214ec70102ae28641b189ae833f072c4e8415782ae067c37a829d09461ac43de429d85f20a7449a819f02ae0db41b787cb05f21c0414e88e9261e244a14ec701033e055c14e836d06de35043e48d7d0a421c444b78f25129e2cc48d28751132211d44cd471186de1f2c710836b0dfa1c04297877d022a3b244d98c3323d6485a1b6c2f90e021bf4194832b065a474c48042f9853a055c0cf86f50e021bf4372851305f234ac195836d22f2257a1b6cd2b0dea0db438887bd8d9e34fa388c6fd0dea1c0428c851309ee45348f58ec71de50db637e86f50e02144c17a82e906da29348a686e1235d0db6795906f26950be6194817506de45343e487cb149a26643e08e211c6206441a7852f1dd23d6214ecc6902af148414e8e4711b2318446e92a5021a148414e8e470dc2067c380836b0dfa1bfc297815706c6062c4878889100e0cb43ed81430f1638846318e6109e235f43e5834900ba29140d990450bc2469c74d8a8482af067c29787010dfa23748f5810d06da148414e8e4718c21b841b586e50a2623cc1968c63069226cc795878f0f2a08043de8845064e136c0ab90b702661a9c01d82f90e2225b61408b9a91bb148414e8e4718c21c0460888dd022a23cc487c36312252376290829d1c8e23664a7870106c6)) (q (ReplayFast.packedGroup 6 0x1d3c56149b1831606444d84e3f9c7e390e0078a9d016a1d748634e3f801e2a745608a4d144f0e8455e49e18c1611ec63e49ab900e28ca4a5c51d0a3e0d6a49bce311c424e3a415c5110a3a1c923bac33d22b50b1e23992f4801f1dd473882c7105613ec889833f1ffe00d437c813b001e0b6c6dd808c905726643ba82c7126a1be409b8fc714651dd60e689d1039e0b1c3ba848f0eba36746cd8e3f1582266449a8a8b0a5e062c05981430356390c3c78a330f120454743477b811e2df23bac1cf126e0b1c3ad81cd1d6e1dec3ba8abc8ef704dc4a59011214626aa3bac9990a660b1c49b875b0df61c9c75b81cf0c0e367449a81370eea428c5134775828602cc15b807308fa03f43ba877b0f1220ac74392bd022a172483589e0926f266455e81cd13a20b1c560818b126e1b9c80c49379d722b0a163ca4d126e0b1c27d81cf0f762af2163c937058e41dc55e42c7933224dc0e68abd0eba3a2c26b8d9d091e0b1a7e6c4731aa100a6379836922c21cd43c588391096213c3e1879f1fa200a2163c0b3058e2f64801809b00063f3406f42c79aa2301407580e91a0a2df4163808ea0a701cc5be906b011d407696992470e2524de299893709f6073c2a8846913320adc05981cf09f63f068898fff021a0174562c1a51de203f240dc33f03ba206a49bc999158a3f0449b8c769f8326645628e711f82274480dc36918d13f06059815b126a2a2c0398b9b037e2d22562c99903223f04561874f23b21b9480c8ac0926f06443aa875b126e40645624fc1856e3f041b481cd13a1175e31c85d69f833f046a050198a5e4b4c75a925aa0230734477494b839a252a7fdd1f9069d3f5e0aa8fed03893f1605982b324d936ce0c8925a80ff01fc6d949378de61bb45624029805224da7e0c37b19ed09661a381eb04b13eb630c933a84b3020412c4fab8df60b4464c835704d61b127cdc46701953cae1bd8c229d3f496c28592d2921f4d4c68243d7816606920a2c74f127102be74d87cf0eee1f343c482bf00e60f5c74f816501fa243c2e28141028a044c0574ee9a13636366c68b309037072c27d8fff103600d4889402983224d2c2978f591e5641cc77480289e430ae4198807106e238d43e684d109823c820e4c1c9169d0f5e03983d706e53e2629a9380940f183c5034dd19ba222627c0c36927f93da6278807702793cf62b49209137105fe27d81cb029e05fa75fc5331d7d3cde8a38427106d237e0f081db1a4d16d610b8cc488af115c2da88de99db2f646af827919d93c969228b25921a2c9451140c38186433278fccb51a0609ec5eb4ec99a0609bc6754e559caa32b26bcc5651af13aae89b8343206d39d626b84d90b792ede6828bb719d939ae32182a09cab338c1378cfa9c4b313c62d826f18b9381667692111a0937761c6838f08be032a16bc2d71bb9364e04f8e011ac74c6439346a18df60b6435f86a10d4934fe0188d2b8b1a37e229cc5390dee1af43924d2983ca26a2321c64d0196190a691cd0317ae09c46754bb784e22f625d5cbab176e348c1388bd29a47339c5dbc27f04e62eda061c015000e030a5d2c009003604ea2ffc09f227111de7f685fe882711dc1c98412837f00cc16781be953f2e9454f4cf58a723c1c7b293ec991f14e425e4bb582a6060c26c8320974f080412c932f19e92a7e54f8ba70502323a5d3cba704ee2ed267ac259059e0a7a66cc6f71e6e4c6266ac6f3032e0da479e8fd09953005400380ba994b45843c54c65800a434a629c173006a04ca580c27f1601314601b81f0989b0da44a74c4b855603cc0738b909053158441446df8612438a2f3c5950bcd194e32986df1cd9305e60b8c4b18a5305e60b8c650426314260bc217043e313260acc63169208d46374c13982a305c32e8c129937210c3c981a483ef01048f5856503ed31866958ca918c20bcc1788d3f060a30ca630cd2b19520b946914c2f8df63e425e0cbc1045208bc64d4bc199ea08946524b318a5e4c545988c7b0f3238c413f8faa9663062c80c4ae788f6182c22a45f18dd617c43874aaf8bc638ca54fcba5193a336413a8bc08fd702d43c987eb1f3642624e9c15b1fdd270e2978f68937335c47128dfa923b047c77d8dad20fd243e2788f190f123f041ea474b8e9619f43a2473d8b362d44212873c91bb0b8c09d473d9b9e371412483ee8e2309d457d46ff8ac244ba37ec53b08791b3629a91748bd3165412485e88ae3165412485e6896714ec21c44558a12142c9c884148743064492c41d98d9239aa081c1570eaa0a740ab87550ae21cf422a86cd03b21c440c8852f019616e4081810d026e20dc0d48795108a4be46b8924d0742124a081c4b302ae39dc3aa81030e7a115436681d90e22064429786fd0dea144c69986e10e9218c437f909126d624d45568115035221fe6e9878a8dff144c69986cf126a045462444b382ae1d54081873d08aa1b340ec871103221b8481f86b11cee1d543a486311df6202c49d878b1262374c479410388aa24340ec86cd0e22055c22a81030966045c51945b98dfa1bfc7298eaa896724340c887551cee26bc0a18f2b0f1635f437081b3207e033c517410382ae1c4436681d902061bf437a85130eaa39dc69989af021a3cac3c58d7d0dc2471481f8a2e8207055c39e84550d9a076438881910dfa1bd438085190a26) (ReplayFast.packedGroup 6 0x35bc3e581890f192af63c387891c421f340d4837303160ad44eb4a8d82b63c4c6ca8a8d158e29447918e210f960afc1b983290662495450a42fd82b61b844e782fd064d2a360ad92731b2a2a3419889e914222ac60c88aab8dda4062546c11715160dcc3e587cd1c421e24791816500e227a2545c2bf05722842068ce211c620342519c53309023d1a3a5c6e10e021d2a516c9db101a2942513c36b26da3172042c08504b928362948efb0352275608b890c939f1b848a749cba78a055406584768857304463584a718e9107620e842b0a45172e2d285ca937f195c0658e52934f11a46cd49359d6a1c2a47fcf051df50586743847d02c11f66973870c8f3711c47b444eb86623a620b5c07308e603ea087c029245223fc014800f134e24d44e88ac30316050c1b3901f0f321e84710885116622b0429a87571dde3c0c54584d909b613ac0b58e41021d05ae56189d106ce293466a82cb02d60ca41989141141905ae4e88143203e1e6c3c487d902d6045403b8a33141a0ce48a049a7934e2b0a4d8c32d27bd269e4d3893511fe38ec76680c7005202cc1598779141a0b0c90c8a33271a465a3bcc33100e20dcc3bc80f4934f24d447f8029149a0d944d387571dde2a2c0398b7f011e0b0c1598d06934f23fc526819115821a462978fc485771a4c2a6869080532af401484fb001e29c415d89d1033e3bb45268191134e2b0c3798365057e386c1b886390f962ab47109251021d269e0078029057627447768a4d033e13ec7498ac1074224cc54e42bb94e20aec5618367057e4f244d38aac857729c478991791582283415d89bf149a0e841b189b1153926fe8bc8a0d1c3248ec51986310cae4d0c3758aac9363062c7f19253018e4d1455649a783161cdc1b8916d0c621f2c06389a693571d346cf920f1cf9269e71092d7021d24e6981929118b924ce29980590aa122de1b3926c916b062c1b1926c908f1cdc9f0916c8e5b4d0c375cdd30f911ba61fc92b70ca2195491e857d1b0e4ac22a4d1771c661b742f0402980522af2087d099153900a649a88ff0052043c52686e9207228cc19685488dd323fc014810f149a3d7456189d102860d9c97e410f8dd227447898ac30de60d940878329066228340ad8201064a497c36b8846821f0d94379836f0f9239149ff8735155a18c406e92d7021e2a72374c0911afa1f241b1925e8a930afc76680c72072444474d80b30f961f3c7108777034a03e408a8475145913166078c2b0a9a3092089c0dd215e3682087c191248501fe6c3815b0a6a39c4245902d1e3a15f41fd8523086e06ec1cf807e81a314bc74f40af9e5e13646cd4029801e0344396875f14e22b0455e8935116e22d40148a4d278e2a746ce8a8b08fa02bc196833114664864506402995821b9c55e8365005227449e382bf153a386c318863926922ab2014c52f262a00a48b0866110722ff2068c54911fe2b0c5608abd126a03446ca89d081a348ec318818b0cae2ab423a8fe101a21312069c47d015d0346297818b116a22dc90c8a0d056a183419883730f921f2c3e78d7d1c4238c44138f7103524b4c33880d101a6043c08986e90dd6171c2e18f5e91ff003c5384549949a15245138ac08a932934560800f03222a7437688ff14e22af449a8ac313a214cc370805912660afc0ad86e1166e2ab429e85491d360ca41989255141924ce55e8475166e2ab22a4c15b0a5e1f243e58e211c6206ac38780ad0c0e10f41f9851d0a3e1e0c7dc81c7052a2c1a02cc15b0dc2122c2a48e472736071428d852100b2382c2a384e88a93056c370848b0a9a152470591cd0a42446c9fa492d9daa3a6a47fc00f14e22af449a836302864bf2477ce0f0e1d003e00789988fff073c960400f9c86003c872893888db3e5409292d904d630bc2be9235025607bc943415182a20612228d0171f523fca20ac78b20e505166529072801f266449a8415028a1d740078a9d016a11447779047018220bc0478b3488a3003c0a2875d08a219349cf8443153a02d42368f2d0ffe2a32228c145001e2a742368f2d08a21ffe0078a9d13a22b043f3c18b15ad11464ea8815156105160a28415905a11b20a2c415127223bc499800f153a11b43ad8535028a41ac47f82bd08f61bec39386070ffe48b449692b508a1105649c875b20d614d40078a9d082a273c505807120522aac916877a882b11b43ad906b001e2a7405a86fb0a6a1c9c303874f0a5a11ec3ff922d0fce27544e589a707ea18e415e8f8508291ffe3ad906b0ffd1f9e0a187e7155924e65608abd001e278454e445f9296117a262c78b135511b671f846d0eb607340078a9d016a432a236ce3f136229343ad800f153a11b477784c511de248423c8815125a1d3c244893906d235a2262c00f153a11b405a8eef0eb6131474489bf157e272a744c4c508da003c54e80b51dde1d6c3a78a8d170745849414a8d953a2ac45468abf891211e40398be327162e0a262c46d001e2a74777875b102a414c4df446d8a6a1d6c0078a9d0a5a1314477893308da24b491680b50e9e24e41b48bdb271641ac4178b7e88db15041fa846d0e9e24e437986391f02212c426876b0fe63a22262c4c50a6a1d6c75c8aad245a1d6c4e88369151601cc835808f16fd13160078a9d0a5a13143a78abe898b1bcc26289d0957f27549df8abe9d73))) (q (q (ReplayFast.packedGroup 6 0x45c40681430baa06a45298a390f1e48643c484eb142d04f604b88d311ae14a409e811f030213ec0e586b314a6398c71087950f962114227852709511ace776818089532b3478a8ac8830304f408f82e3012e23442518943026e13bc41f8acd271a02c456487571dde311454a848f0fee2a9a058c32d09de047c29482bf1d364f7c40f87cb00e6017c0a08e210ba606943818ea50d6602c209ec0970a52128c24a881d14a60644254894309f6072c09e8ac90f763c545538acd213202d4376878b0a7a2ae42448b9d1e2e2a5209ec0970952250c0e584fb029e207452981911472234c46b8529089e1f2c3e68e211e32398c84c810d154e05fc0c0853324a239c402e83470aa22ae454a8a1708d213b409e44a9812e207452981910a52125408b84ef1e4612a4405878b0f2a0e4435388451c7e3904553926b152a3bbc78b8acd15721bb429ec53d1ff139069ee848f0a662ae429e8e41159a1d5c76f4e418dda1c3c3c1860707e610da71fc097103a294c791815b0f221fa42778117032214a45648e3f154e49ac54a811315720fd483d4e3f812e20745298f231c421f2c5648e9b0652056c08b8285142e080419286e309c6137c26c8a391b760b5415f8795108a1e443bb852909de12a41c888d311ae14cc71f807f1b0e2a54039847d01f62b147db80ad1d7938fe56492d51599207604b8a39012e3bb44a181172432285c159867685d31bcc1b2811f0a52398c3c587c106b238843e58e450e660dbc26082e9103938ce51a8c25145d386e1b283671365383e0c581911365382e1068e6a8893112407c4d9f84ee2fa26b7c11f0d623cc4421879307ad35a6039832d1cc1335623c807521d530ce1b28c32990345f467c4c65865a0dca617c18b06ce3f123c6c1910de60d943c64c2588ea22cc31c93110ee1303e31c93d498170e4c6a4493986420c94169820b274524b639a83510556302a420c3671dd50e7621d843d073a3e5a144c4810da9055e1988156850b0cc40388ee51d35034615f860d016603449698157203221fc3b988231082047c3da8289257e08ac142487f8166326c9694677866201c484e4285816619dc459828501f921e63e5925e8bab062c277887e82af24b4969409782ae025c08191e882af025c43c85d503163bec71087cb0f16040c0ab887d1f7117567898879023e025c2ea810302ae128c3678c0f039631d484882bf1271303e9b589db159e26ca43cc0970baa055c27d8529092a28640c888790ea219245068a2f145614f41fa9099102a1e2c4d787831e161bb451b4879812e17540ab8879135e2cc651a82bf0206492c8c84879946a286427d81cb228628dc1d08933145517567968f5d10f217540c58efb1c421f2c3c58157247621f631891790cae21f45088a8b25e521f69a18dd314111756251809710f2047c0ab8eed09f6040c437936b13b6275c4e1883f057e1f2c41184ed268627044d480871c1a48ec2ea8f350c6215346328e4b1ece04ec86689c7008610ec33c8dec90f33cb47ae8097146a0afc0ab8eed135e062c43e887909f614a451b8153247645e432b863113c628bc03580cf08ea374c0d487c90ee23202583caa12686281255fc3b708d61fb47b14aab9c420f5a516c0b526fe36121d4c3a9086d025e78980968fb3292c40a8a46812f055c19d8529012e1f6451686e102a645e4190904505962a2c5468363116a0dc405a87c927ce2a92546c9db138e0e844eb47d9812e055c29483c783220f1c31bc3631f890f1e19d84fb141a064451689db1556275a0a3c53309f6398c838810d015a0f1c0c1409782ae386419d8a2d0dc229444d9818b208a293c04b9259148d025e0ab8e190dc20cec51689b3208a293c8bc89e90572062c44188870a521d843c8877700d6292c1fc84810cae4adc2318a45018e11f470e406b8f16150424a8795108a17c43c887771afa033c6e9902708ea403407d8fe50c6e05240a380f9012e01ac3ec4761867638645168760878f10f424083c6945b13ec8ab81530dc246049554a0d8ea23a2a3c6cffb06e11d8662189b28ce303045cd45c78a7a4fa22e1c60f0c1a2a9215ac9370f950a16294850b031a1c3c42188410f261ed40d282870512047402487a31ee505a623e847513824aec4e641678d7e1b6a0abc15702ce244c78989410dda1b84822893b032240620b3c15709463d744a08167026e4054486416782ae3654479818b0a823d744a0923b0c623cb449d834b10b22174294921912020ad4621860d092a1e2c3c88e210f2a1ed441387cb108a19c41b9870b0be2171c11585c30d520a141448765012a1d820abc16702d2128c08b813702ae1e343c787f90e0613bc7898a2d26d620fc4068a1882af0dac0ab86e102b63c4c70586cf0ea2304457a8c3d0a9615348488c3508fa11d49c68a291e8228ba0b4c1671e5a48ec7ae86311b2a283432b8168941b13bc51b89db031621fe9de8e5f1df505a6277883f146a26bc517818b10fe28320b3d229151a059c0b48f131459059e546852902d21e343c5878f1afa1e243fc8ea507222afc08b84ef028620347b88167019e01740398a4b243e291255fc78d0a521e5442289d725aa26ca0b4ca8d24760b4490c865702d20cc450889a914122af623a92668f1b045c2948f230352062c4d94169822e13bc2948abd02d23a644eb813f1d36) (ReplayFast.packedGroup 6 0x1b3c03581370c6e30f4619937080c3025c7768001135e047c27d806105661bec25183d701661e447108777104e1f2c1b98329065626a410091771b761b8c36e82db0102275c3ab82c31d1603045e2408182a613ec0408f352472270402e847d01f9020632d886f10e613ec29a90cd02760104040804304be06142df8cbf138e361c21d854d09161c8204bc0010c6e0184159806b06d60f5c05987911c421ddc3e5837306523c947aa80cd1d9a025c06380f908d24fac3ab8a35065a24ea066c9af065a23ca04bc65b0166444476680c701f23094719938d12610186000806b00c23bb44d78d6f13b501861598001012e128c1b581370c6e033451b88c912820cb4058938d27be0184262807105862852066c06b0002175476680c7222218dc251813705661b3c8098c23016638cc48682c30ef2278a030c6cf0ebe4244624400180d600041b3818b0a523f12000c00100d614a41dc806100ff13ec0a781cb0676391c8b981dd01ba032c98e400180c23bb4439886f06760b440a98c9908da0184776833b05a2054c19086dd0dae326490c82b313524b64763886f10e604941a584fb13b600040868bb500ba01fc06889c7091e3eb47d08de30199034603586e70166072449b89cd0ee6122432680f5018e1192066c48f0a663eb47d0801f011a09a41fe8361268e10da03fc06b13b61b9c05982b310e2025c1b5875f13ae0b245e280d1134e0302000c06b0dce02cc438886d0a7e14a424a887f034a275c3c587911c421e5472287770f6a1f2c422873106e62ff438690930c12184c35489c709d6273431e876508ba1ecc0008783088a1122000c7a90166063c0c682670506079c65c8001019a03d2030c0610a5230bc035406180d6018408e807f11e6244c0ad83651a821d5c8d2893b08ea11f44988113124901fe08b807f02970f5c782925c80ff018408e806b1c360d947ca811705c60f5c159878b0f1e1e447108f190f121fe43f487cb06e60cc44f4807f149e1d5c1618d0480ff056c1948201064a1b8c36b84e309be136472288891106221c44284ef022e1c2429484950296123428386f10dde41ec2af8a4700fe29142e08160891b391429f87310f0618c431c83f320be292a0a5c1890a16071c39880dd0c72292a08ec06100d614a408e814b1225047603082e3023a13bc035852914a2232446681910de60d94791880b0f161e3c3e08e450ff20d441a787330e6a17cc34c86d90abd0ee670d8e0f1f89055e1b28d40823b045c0358529023a04f40a5c19106ca3f1209ed0db056619dc4f482c3067236ec6118bbd06022e9a08ec36b00d61b9c04b875f1a820d9443f8a4e80c301841b5903903a231dc90c87570592289a030c06b027a018447989db0dce055c244848f139a07244e34061827a018490c82d11d9a444415980c7023a01ac373814b12620724494414b8566045c359867708d2124450287fd1401018609e92191d9a0acc0638061023b250405987791429018676680c702b60b4464c9219056614cc24793dd259e067403586b310b6216442e893112021b9403083730652393c79d8291052e1b741b08fad0a3a1c14246406181661b9c29f8529092a1f2c3e787d11c4238c43bb925b034a2ff438680f5031e063408e86130c12129435480610ec63d7c0a586d90772134a372c901124a023c23994088d670acc29481170cee282405981a50f1e1e4471087f90eee1f2c752816b01ea0dcc1c88a0100ba0ca427c8f52827b01ac35988f313b604f44eb46b3812e0dac3af86b324320acc06082c901662f12359c09706d61d7c6ce836b24323b3415985ed0592023c06a8d1d16d202cc5e2900320ca00ec64f8c2b045a045c4804637823e27522eac9af13b623cc3738e2c8ba70d9c634454986764aaa293d27b138d12a68fb8c0a850f4c5490c82ad120106ce1a781818e660dbc16586d72305055e08b806b0a5248644d482ad06620dcc3e58e210ba638c449b81a51d4a2ff479c89c6827b1b9c90c8157135101ae04b813d13ba062c0c0894309f601ac51c8efb0f1635f41438ac909522a9c40a891d15722a543268eef03663b62254c18b1df61e54422878f0ff21e2c6be811f0a5214cc7458757159a20fc35884c30e1612b481386070722365c55c4287812e04f44ee818b00d628e477d8e210f96047c0c0894311a6235c9a18a17050e2a9c40a891d145a2ae454a80c7090a15243288da4850f14cc04b813d13ba062c0358a391df638843e58e9b065206044a181532686285c100832509c61e5442287910eee13ec46988d71b7e2b34143846908ea11f455c86e915290a1e04b88b324ce031c6dc8ab883672b34063883f098606ca035c097027a27740c5852900d618dc529406b812e04f44ee81811286062c294806b05a20cec0a992191d8e285c159925b01661e443ca87770f6a21142548aa7102a335455c8a9522f6147c1438eef15990a1e30a9093050e1b941328360895314a40c5925b0f221ddc3c787f90f1635f405984fb012e123c2758ab9019e499c07a847300ba2a546d8810d095113ae32682888953033c81380f5098601747ef406b812e04f44ee8181128613ec0c588d311ae14a41b58ac9057e0b4419d81532432326450b925b00d611b62368e4c80d72b240c588d511a214a4566875f24b201ac55390e9157106060c580970a52)) (q (ReplayFast.packedGroup 6 0x31c2368eff273106061fa80b50a5a14fc84c878b0f221fa49bd8391096e0e943cb8aed17b62fac3978782829314c4279893114962a1c1b2807317b62dfc8568f8b1911046e08d850b032229440e48a4a823714b484c878b1c8a046c5288ab70de60d94263853c82371e544228e210f961e443f4878b1c8a1f0405a852d02b61b9c79886a71ae20e449128a4b06ca06049a5411181ba193424490b281930a1c1a585c10c26062c34c8f13097216e445388a315422a9c51582bf06ce4f24420873706e21d0c8b68a99021a044408d86310c6618d43e487cd0986133c2688149018e03248a38da51c8a3c64399839115061bbc23e83d30b8a3d7a2dcc4b91e26062c84c87911c421f2c2ea8ac911ae234c51c85b92686285a34cc6a9247645e470c86310cae1e3c34c8aa114562a643758b068d531aa45528335154d1aa60c5852d016a1aa45638acd057e22da354c52d066a0584564461386d6074431784690b820d2c14386131e2648ec32b878f0d32499c54c46998a5e20540b08ab28c270a1c1a585c106d607440d7875f0e121aa430985d3154d184e15f818b0a6213cc29680b50b1649b41b38721128517061a582870a6213cc4e389d70a5a162c0b080cd02a60ca44e380b510de21cc29884f313b612e44d7832b135216e43c881a5021a17040c145b9a2ee138c37d8527057e02d423d84f30eee361407e80c700ba3b0c91c812d1f21162e05a847b0a5a3a6c3e587d11c4216e21a5c2870696184c789858b22f22a2c34c8aa514a214b405a88b48d3314bc3858a4f02c2291a2c5c36b03a218bc234858b154a24a43828a468b17383c84c878b1afa1a642c589408d331ef43a34613850e0d2c70786130d322b22309ce0f1c36184c523856f1541184e2968b830c26293a34cca53154e0afc05a83630a5a49b2309c2bf24dd0d2e70789c71366275c29680b5151a0afc789926d1c362772143d229050e0d2c3ab923101824ebc5ed836727e10d2e143922906962a9456685d58a5a30ba1a5c287031648a42978335154e426405a8615082d0cd6297818b06ce38a437386a71bf604347094287850e48a419a84f3138e02d41a589db0eae12e415980c119ea26bc5e28bad058634a21a5c0b50a5a48a44ee853109e60d2c4e6846f1f661a9c79888430f2616e63f58fc303490d2e43788730a4e14c4326848906960e8c6d44527824e05321a5d22913ba270423c86151d450a1e1a5836b03a218bc244869924520cd43c793f10a62355471487650d4e0a1c269434b86d6074431784890d3248a44e389dd13b616e44e643358696149c1a58e0f066a1ecc777923109724fc43098e0f1c3645849eb8b830f9228ac54c8a8306de0b9c2ea47b3954a2944566909906c63884265433582be1e745298aa706c61c2c98786ed261a02d415c87990f961f0446c8e2f06de0cd41a7479d8a6238a43538dfb1dae04344088e151431149e0a98e0f138e26cc4ee852d016a386c379907124da1e2c15c87c11c8a26a41a7873306820b2c36b914086970dac34c87b703a21d4431784890696149c3c7caa5102a2ada1a5ce0f138e26cc4ed89dd139a386c1fa834a8d532b1c78986a915911d962979329261638a23a3ca4f0e0a24ea390c32d066228e490c8a16819b23cc0669219066226a2293c52713ba250c3828a528a4f383c70d86e70e424c3c26585268e43386c4d98ee912250d2e373853f0a5e4c3c986884b06961e0a386c639170d0f0e38084f3093649440e88ef308ba0f0a385c363261e4812382d30f0f320242378cd7d26190f0e75f83c31bc5018629780608dcb14bc7108e31270e388a359c32d022a3a6c3e587cd1c421e240d28165015a01cc54a8d9d09163d0a355c5350a9e109439146a986d61a6455089d7127614b4994810d251e19da34cc7570f6d19de49d8115146918de4988115145d184e3ec89b28bab3fcc0678473076e1e643ce8e210fe6398c280844c8b83021c7e745b98dce072215ac2b5233d11b61fa846c8b17294404889da8adf0afc72c455f871a0e3c7cd45078b721d1a277c9d7248226a2269c36b06523c946dd8f552171131e263873287b314c48a3818310920f64046420797e6061e64c818682bb05741038322830f36d40c3857c898b0e9481d884900824002260c54d1a95129606784750a5e0cac9a1883b1fca1f22246d00f1bc63afa236c46b1ef911760968b8a88931b6c222c9bf1cd90f5e3538fb287730d94987887886c30afc632434b898e3daa174c47d1d190a0e0b2850920461e12133c19d227a3fba0c2cdb51ee9058605a8ae724b104763558f5e81eb4a4c068ce3506de13442608ee681631184065402398e62d2463a8c55189e2fbc5cd80230b16414204bc5bb15c239a2040cdd90c4d01ae276846b1e210006294806b185e0002030c36718f64c540718d8d0add0006035806101a2020429a809709f6072c78a855100020ba44428889149e391c227818911fd0006000806b0a52286451a819106ca0afc9ea926d0c7202d451784811455025e000806b094604dc31b809705d2244c44180b1271a293c7778757148a31143fb848f148d025e0008637094604dc035890d14323c8c1b28e2118821f2c3ab925f1469020603080d1012e0202068c00100d626bc17489b2812f000425186cf00d6072c63a8e7926e1020603080010946) (ReplayFast.packedGroup 6 0x2702037c6e1249a2fcc222406589e20454373853f0a5e201c7308ed30f161e54032806f099213440a08e45108a14342f887311e620fdc31e86af023901a602f84f31c1e01a478993db0152293c4d98a53057e4f2470d8847149502a602f84f300d24f6c7898e0f0a6203240a984b901520d8c09f816511ae234c15f925306e245b455c87c90f961f3c06383f909021ba48cd87c11c42209c6dc92d7152a138c318847d0cea19cc2e48607142e0d0496f81470596140c1ac41659e2615bc09fc363159228d437984cb22c2498c72c8e210f920b2c545836f25be0b9c36b81a501c62012054c05f00d23c4c064815309e64f6c298887310de27744eb80a9057e386c24086e927aa0dc43c689c10c621f3c165847d25ae0a243bb80c709c6387496f89a8819313cc9ed8e0f06d60744317925108d202a41b180c90ade061a064d267156502a64ee89d7139a386c15f8c0e80d3383c03480a90192054c09f8a4f1366292c528879d019e11d42978a5322f227a40b28e210ec206a4598810d251a12920b2c2bf09e61f2c3b9934325a204bc598413f815201a47078165019202a4034805f0a5e4c3c3e5813f22f20634545870a831b45e44eb89a9078e4d9474d413fa61e212c707813f0f3a0d8c5648187a4a62ae209fc9dd13ae4ffc4e640c9815201a40658e0f00be0dac0e881af1ce21d7c0648a4f1366244c5258a51148a0afc067813f0ee605aa064c0a900d2383c064816593b62b1c8c78ab681930dac05481d1035e1d7c3708e0f261e4c3437687990f961f0406483632032275a09fc52f110a14c42798e211772201c0d48a19021a37ec0ec86c124ad046e10086e1064e49cc089d0b90d3e0c146fe40c986de0d3c19482cb064236ec09f8e2f09de23ca054c069245202a44ee8a53159a2ae498780cf0f324522054c36b00be13cc3dd81d10192386c1b5805f09e61eec0e880691c1e1bcc089834f05961a444ed8ab71cb23f4c15c86d70151044e3e187c109964c344ed406980be13cc1b590e924a2403c034875f0cae07447dc828902a645e4081833b025e0f62034c05f24523dbc063806913ba294c56686f1229101a602f8e1b00d103264d9879d14a102a696f8a1480d313cc7b783f9090243a429891a500d22f2c856900280d302b4078843d0d0a33da02fc0c90a62126c0349111033a017c37d852301520d7202fc49b0a6201a4064819d1d9a035408984f30f2e031c88880cb1dda017c1b5875f0a9e11a472b88a515422a9c54c8aa51252061c7ee8a2b0f920d82089ce0d0bfa48ea034c05f02363c4c0348113148e2a84553863b1531044e064805f02363c4c03480cb02b614c40b281cb23523f5c442811311a5059602f811b00d202d4789853109e605940898a4f1226292c2c5847b065a3ecc3638a1882cb02d429884f315922ae44a1858b08f63ecc19686c71471044e05a852d20e21e2c72287c103220d94379926d06a21cd41558a8b04ca1f4a034c11b1e26017c064815b09e603740899303038e12640c48165114a2a84541892900d20afc03989b11455059605a852d21321e2c3c887c11c8a1ddc0c78165149e244c0c68a44831f2b2454a8943031b0afc23d877c82cb0d94379892d24d901a606e917302b6044c9478069026215340ac411b80be03240ad81650196046c3709295031a291c5508aa5261e0afc3e58373089e0ca44949255066228120c6c15b0dc236f41da9295019614c4279836b0a5a02d40c68a51158e2adc83882bf0b1611ec7d987911c42302419487770f96031c4e792550642285422790eb265608341498f251c060c0c11a8bc0831b02d42968161149e2acc46c846f07ad046e0b2805f0192063c08d8ac9031a294a0b2c05f0192056c29884f301ba071c0c4819b0f2e05240b2818f948e2a8455383b9154905961b5875f016a2f6c0b28365159206361d08acc82cb293c92c8a5082931b8459b40698a6213cc363928f1c4e04c40948569152e14844e9405f819206cc08881491d9a035402f84f30a621e5c0ce849b0eae40e437d8cf50a464ebc0548403175a2eec30b8d9e80bf03240d981490222032c914805f114a24a45538aa5030e1b9c515832d275e467c37287ca80bf03240d981490222032c91480b5050e017c51c8943159a0cb415a405f8222032c05a828700be250451b832d022a069471087cb233d017e2798111019602d41438ecd018e38ec0ad849b0dce1b943c387ef0ee62b5c284818d031e017c23792131dc63a8c8528fb3076a0aac303863109d21a6c15d405f816a14b40008931115a22c431b8a2f034a0cb49c68791082e05943f4861100d201cc02f87dd08210a1e76680c72432061c159885b0ef221da0c3cecd01b203540ce815b0a62126c1688ecf0d821b240c341b38222032c0ad853109e6072c981862f02aa3acc8d48f1509223cf47f64149819248a4088853109e605245298aa712862ae40c8852d016a11bc84c8fb30f221e5435387e9108a48dc9bd8acd07223bbc36384b7152a28e40868d68829303240ad853109e605244948a4706ca060455287571dde2a0c0398b7f011e4e2c42482c317b63ec468380e3180d06061b286f303224c3c98687cb10961f040d941498192056c088853109e602d408d87571dde3c542a7846902923ecc35e86c30d8e315c3218181031206440e38913148a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a404b93db09321b1c734928f021a04a46b88391019203ec08dc365274903ee02f806900de019427980a9012e4f6c24c86c71cd24a3c08681291ae203d47ca815b1592234c4a18a95057e0a147eb89d300e6285c28f8ac50d563e8c056854d0dc6361c37e40c982b622144898a4f148a4e8c23e807309e2403c52583b707aa2aac3f0409789e6017c034806f00ca02a40ad849b019204442478e8b259e025c07d818106ca232c55b91a508e62a4c2dd8e691e9604a43608fad13a6147c9ba40fb80d2017c064848f022213cc0378065015201f4525811b148a11cc07d411b80fa017c034806f1226032403285bb021a04f207dc913148a01cc5ba808f0116013c1618201001a0a7c7a48f56812f017c064848f00d20444037806501ea01f429884f314a62b3455c930f0fc2025c54a847312862a5403983b709e22dd41ea8f01011e0e442df82c31132447a064c07d00d2056c07d80c9149e060456340c980be01a4037807d01f613cc1b5806501ea1d7c874815b057e03240c08365181e2ada064c4f300be0dac07a875f21d214c42a7846914a2292c37380c881f7017c034806f00ca03d403e8ac914a62ac456640f589e602a40ad849b0dc205248c6929512720c2c1cd9305064e0bf417f8dfa815304c45c5407d80be01a403780652222032c059828680df056c2798eed0396117498187bb1ce249440aa8933018e032c7f68885117e234c94a88af11361bcc36b85d680cb01a402f84f300ca01bc78993db01f602a403e8a19146a0d9415f93d50c6218e49a48a2e815324ec48982bf06ca4f543188639269224c203ec4f327b60cb408a80f500fa0d9415f8e9b13621f2c0398e21148a367424580a881f713cc9ed8ac912861acc51c406f80ca01a40ad805f09e601bc9148e8b01f6046c0c08365146e25049c691a48237017c247815b09e60dac50c8913271a0cb408a8d2d186a0d24100811b073639a42f183e7060a138c193411b922629147d78e8c81f7294c5668943147206442978115065a398456780730d4e39a454a406f80ca0dac034815b00be14c4279806f0ebe02cc5ec80d3a15a3cdc654813280fb2b241b28a4e80df0dac081811b1e4a0d24545918919e50196034815b00be14c4279849b06d644440ce80cb00ca459c37d860507f633d489e806f0d8615f410686e30b5a326419282db06520d244e988491716097408682ab06e62aac3e5406580d244440658ecd033a056c02f853109e64304032848f00de40148d6835d06da4a0414d828d0d2501be29884f30936493485c820680cb0dac02f80691b2a444420280010ebe36740328ab3115a22c44988a2f150e0cb4069406589e614c41b5805f00d236543af854f08d2367476680c700de22f44608ac9158e24ec51a8677151e0cb403983b705060192037c4f30a62153c234805f1b3a0dac0348d951d9a031c20282bf00de18e498887c90ee2208474d80fb0cea0ca42698f2500ba16fc6dd91c9200101be00088d111aa250c54a872101a501a602f84f300d201bc03e84b9251e392424c813103424a244198faa80fb01a403786fb00be14c4279849b023a1174097807d21d24a24246838b1ae61c6c732407d8a4e017c065813f0df64a2403e413f831613cc02f93db1e2604fc5598ab9150e0afc1b3847d10820dc43a1916d021a1f243e684c3099e13448a38e451e320e4439983d50a060384936413f957a2a3c2399266825f13cc02f811d08ba01a4293806f0df6126c439886f00fa123409789cc80fb14c424d8d9d07360e8c2458f431b0201f2097c06f09e601a437d8531025e41849fb412f938201bc02f84f327b6275c08e847500d20acc4d7886f10e61bec298836b20c202cc09789a90bda17bc164832b18bd04be30286fb0a6245dc3718d870e4e15345e7411d80be13cc037806906d607447389251023a3c4c2e98943152a2ae439087f0823b26bc47989c1056601cc4d840a98b764a9c7a1406f80d2017c279836b00de1eec0e880a9025e0b4490c833b0b762e2c96c808d176902a61b5805f09e601bc3dd81d1245214c4054811d031604fc5668a1506ce0ae48b680c7019e3dbc55b413f8a5e0cd451c8a1705720cac1b987cb1c42310a08ec9db13ba26bc37389a905720cac1b987cb01661b92054d17705860d0410086dd229a04b40b9826080df017c279836b015201bc3af90e9023a0cd456393c9156d0476279853106d61d7c2a7846900be43a49338ab880df01a429884f306d61c0403793132432418405993c080df01a491d86570c621b84054805f0a6213cc08e815322f24a5403786a7027e04340a08ac7156e28dc3968a148283195c318818b0a5e270c0d487cb0f1621f451a8dd3145d04fe24d85bb229a1a7c0b7411d80d248ec32b86310ca602a402f853109e60dac0e890c11ce201bc3538d89028204744a08ab70fe22a4a08ec11d027e3a6a0a0c36b06523c9429884f3218248ec32b80cb0dc236ec26282dd1a6504fe3e487cb1ba618dc4e1411d927619dc5598ad3151d02a602f853109e60dac4ed89d701521d7c4ee854f21d21b9c23480cd939a032631c901c8153017c03489db015214bc437887309e6126c1b5923b078601bc0b48631139a1a9c70c91791de626bc4d483b526860cac3e4883b0fda112a054c87110da1014000836b03a223cc0668e7101a6) (q (ReplayFast.packedGroup 6 0x13cc29a8001026611ec23e84751116223453089ef14aa054c8cd8de9096a0e8c79a86dd024e099a099c49b000222444478a63095a296c40a81530c0a149c25a83a31e9604cc5354283816603040d881d1173505d60d88335000211620a6c00114e103d603480f503620c8400083c5144613ec01485350316000408f8efb094a02cc2278893112a1e2c0a986fb1afa1fb46c88a6d09021ba452e847d162a2f3c86b8c3481eb000451181b100d20c841e284f301660534748862f1736109c07a834e829b02cc03784f3029a32a41a784c50dee1bec79b82e10e81053614184f317b22ea42a6814d0e3637ec5eb817505e62f220a6c16f21be442437e8e3903be0b241fe8dc3029a4b72163c47505950a1665882e51a4901f608390cc80d3000403e806926c61b3c269406980fa03040598bd90ebe0f14000806f00d22ea42a68bcf050a289450e8147025d0a1600081e5050a299c4fb881508f229bc5578a5e850b062c00086e724f6299203ec00100fa1d7c3ed83c509f6366c037816f196e02cc5ec842d0176357c04f933e80fb000403e93630d9e00040598bd71952433461e8185144a047c5394185a6f204ba03ed2cf091e0f1427d87bb1d1614cc000849b00de05bc142834f200602ec04e809f0142401400b8dfb1ae249347348433211e19f423182c702f61a8c8f581850dc601f2163ca1f058e286a142c0b300022b745d48bcf050a0bb451281e513ed0bb61768a6f08e6297c2f1839b25450bb624183f90d0a19fc33d908d04b60a5c2314285831614fc29786e7025e1e2c3ca8783108a23ba0dfc1bf0c1a183c53341bf94ee1854531417f800226ec00e83c502fe0a1427484c709f63c540148535222e000406080b31446299453a92ff0c1e2f4c7ad871b23de3bb48f584d317520bb45e3417f89d20a1426380011376053c2778ca9037e43340bf44ef89f649440008f15016629b453a8639056e2f545de8295260513a6142800126c61b3c2638c7489a703040598bd689a332cc5ea827519d1132e884908d2502372a142c4c700d2000414289ba80d301bc31781af09f61d7c3dd86830d1e01a2263c001039626ea262ccf519520d3c37b86fb0e2a0b840bd44c19bb218a21e1c4f30a6a32a41a787150fe901a60609108803b00741ec89431472439403486cf001e073c08f83c3096f02cc60c8ba1029732a486640698a62067c0e790e5016618bc234806915960b2c55d8481155218ac307814a8597062c06788b30ee21dcc8068e210a02496a034c12f028e01a4060862b154618345cf40698c5e2b2430682cb18e21a9c03441478c2a051a07ac7151ae1007651c84b707b21304007894321ca03d400e89de81eb43941e181cf023e007407a44c187b2250c4ee90e5097f322c40d44b787b212dc8b589dc896f20b447b44ab800229e2227c18b0002113c0148efb194a2902227c1b100021d5c7458335089e12ac3c5881522c228ea256c18b000228fc5c18a628957062c0008a3d17062982252c00114e9126600786cf026e404c4a044878eba3a2a225c44b128111b605a814488bb0af466a444f8316113a22cca6508ab2054536444fa1323bec54e444b8d624de477d440382be100a20bc07300e227b21eec00102be297423e807307b910461bb840786ea31da201c00f026e045c61f43ff8eba3a9a1fbc1cd0a6205543fa43dd87ee0f742a68b491f5e30421fbcc351f5e2dd21eecc3f1f5e2df21ecc00114f50f5e00089f487ab1164274428583964394000889511260a121e9c1cd18ed0f1e776801c850b053c757828481eb14a424a80f51072210c3fd84bf095612b44d98e0f13821bb483c87831ce2101c4e343c58002246a1e1c6b115990ee63588f30803b073c19f81531036322c00e43ad9646003a1cbca750c1629921b9c45521310826371820886db00fc21b436185fe498491a4359805e1ada1a8c26f04e2313c81b8b9a869f030429b90608577001415d434b8a5214b454e43358eae122446743218eae123c467430b891637b2182cd6d075a2f8a17ec49107cd0a1e0e584fb050d0b761028e6a8597183449a812e85770ff47f842b58bc2122c8188dec850f14cc3dd875f1e110a168d4814f1fad0a0e279838b019635cc9f6871b21d1099e24281338afa194409942659f5e3a0a05ec4f30a6242b405e83a51911098687d81f084430ce477c4207867243420fbc36b1e4907661aa8cd88367160c1cb41a988de4ad20cfc1cf1069063e18081f6831b19ec8ae4187860647220c0c00f12f505be27b845c82d300fc1ee4165890e0ffa00ec01d1fed058628792e88297101474b41478a56105a0a0c3471b8104fe9448f90827b088435c41339bba36a2098c585223904be2978c428253027c3cb411d8a5e23c40b088ec81fb1b8c1e240fb888e1f1a07ac52f1c2e3d644da40c98982356204bc2ff06ad01f60a9853109e6126c0b7930505ba4804192406f9e0e5012034c4251ae101967b6826680c301cc23980fc80bf0d4c291400180c2000402f802924522b0c08789d1033e384473c8a4c80c3017c000802924522b0c08784fb00c22b0429a93db0eae2a742a78489102a2ab202fc06900be13cc037806500fa02a407a809727b61264363928f1ae239a408681290722032407d811d06ca052a08ecac908fa2a5207dc05f00d201bc032807d09e6) (ReplayFast.packedGroup 6 0x95434691f087c710b488343dda74e44621edc0e518090f666ed8e9d1e0d0f5e3d488030b990f0e060831b97b20f0c6af405180a202341ed83e306350f1e0199128878b166c5a843c3850232da1dcc8db00e6255a1d6c0ef16f90e8e0708b7c86e7245403a88fa8697236c4ac87f112ad0c864cd863913210c7e13a8bd885f3382429142f3a53625a41b4898085db476419b81028597074463b426784ce29a41b18a4885070da41b38a4284cf0d9c1b48a3a838b07144c3861513390716306860f131505d66b884250c5d04ce2b285730c4d049e301870681a745646af8d93267d004e09980d30026057c0938c3f022e07140ba8402838b00040ba8a208267034c009815f0265034e06980c300021d6c51141ad9b321ca498c908e828f05c463841319296370a069c01301a6030a08acc5d173609ec62740f78df64c62069c11502be1d6c06981370262057c07b41318eb61d5c0af80d3021e04dc08a800114ea02cc1ee8c1125fe15340608c3520da11d453640d38eb604540af806f0786034c0a381ad026244220d6c15f03a20696638896d189d051e279849b0eae14d438b871b250235c43fa8105083e1302098c15f022a01bc1e180d3254a1cec1d2885321be0a3c1468d8b003e010c3ab875b00de437c1468d8b05160b248b98ecd0a9a2d0412980b317a213fc5c78bb1179a2f3c1e581311751034e6fd871b028d030e06980130186100c0af81a4835700cc7c180ba834b049c0ba417f8bf63dda0bac0b317b23cdc06040d382ea030c009815f0002049c0598c3f17b2045c0608a210a66034a0bac01302be030c099c115187e049e1d28f99024d030e061801281eb00cc7ec40c381ea1d740af80c3026e003c367811702e9030e07a875d02be14c4279806f02660e947cc80c309960dec0bf40c382be03d409983a51f3201bc3ae80c302ff18bc23484f30a62313c5cd8281276e46542fd92810c4d030e03784f30eba0dec2a680c32212423492692ee826701bc27985310eba37ec6fe91dd0d3a1a7c7bb906122120c7c86f40f58002288c0af811501ea04dc099875d0d9e05d661e9091056e3cac608413382be03d409b811500020be207bc1d1182103d603780f70eba03d431580c122120dec9fb40f582be045407b806f01ea18bc099815f074a3e649fb40f78ebe0f6408a815f02ea0e947cc800114f201bc08a86e701662ea40f280f707ae0b0c5de417580de13cc2988dfb183634cc34e9061172e051c13d86851845051e60d8c3905022e5a099c4f3228e109460d8c3917160a0413b8b971b6e307a07bc52f04fa09ec64d870e819b31440f8804102f901a627b8f071eca1ad200ec6e31875004e00e8069002603dc872875b019a04cc48380b9218d04ce066875b21ca14d40c58d9d120a02cc5ec80d3001e3e7c294890b035611f43c58d511afa1fb42408d9112110336066875b21ca0eb43ad90e50a6a034c093c0b317b1034e27980d281ef004c093818b01ee04cc51b86e724f628aa099c0f709f6121c51a8a370dce4b4c4218793025d03de07b81cf01824fda07bc1cf09f6121c09980f7001e1b3c848811f096d03de07b8133839e13ec299855108d202cc15b8fc081ef073c27d85330aa211a4928848702662ad405980cf22263ffc086805d034a3bc407b41338dce073c27d85330aa211a49288487036202cc37287731ffe2a142bc4127921a049c06093b117b21d74315813302fd049e0c581270896003a093c4f3090e24ec0a380f5106e43a409341478a661544928812788d20b2c49840f589e6121c037853306f20dec2a680c321723482061d1dd200a3ddc1a791088027004c3ad90e501860f4c47540c38186004a066c75b21ca4ec486340c38eb643941d690e509e64df4479401381ea004c1e389ae802703340098127028e196c315800f023e1b3c1e3936b139202e43078c4701862f9a0a3c65b0c56003c358860d0d9e3572093c0cd0026049c36783c726d627644e4875d017203045f641278026003c82c84ed039e0f1c4eb85571381033600981cf09f614cc928855108d2049c0a38a3702ea03320a3c127039e13ec92880cb090e206c4d64127839e13ec299855108d24944738800f024e051c4ed81cf09f649440bac0cb1035051e82c83b909da20e44e08a87029e4082093c1cf09f649440658e71090e051c82c84ed151d004e0e7853100de049c060819f0c56004c0ba81ad1392183c0bf41ad8c1a05fe0598bd28027053c8b591a90026437a0bac531033e049c3158c8b028e0304298819f1036271405c934e824f049c25f89da824f073c298819f191618bc23484fb24a2049c25f80cd8dce03320a3c81b13b1049e40d89d681eb03d40934133826624f430a892682671834307892a824f1264486411d8d62250207ac0f5024e1d74315811d018201bc1559108823b03d4093875d023a18ac9d880c111e601bc86f8bbd02b60a340e2411d839a047447a4127a76206bc41b81cd08d223d4476852f0c2a051c1b940f5816601bc27984870a6223cc0e683f723ba3ddc5cd93b9215a36da034c01d02fe01a407a8175024e0d2c0148001144602cc0c58001023e06b43c587910eee1fa44138a7514ca0adc3078413035232fc23d90eb14ba468c536412782ea00041418a23016603045cd80b3018201bc5ec8ba90a9a079405980c1179e))) (q (q (ReplayFast.packedGroup 6 0x22a405b8cc0816321ac06580b10902214c000889511521d6c2af40b190de3774058829b052a225400580190eb602ec5db486f800221aa429c0cb0912214a436d34110c7423c42ec37b2771157e29a8405001615d400c85670c5202fc39391590abe4c640fa82c11755216e316855fa1be157c884485981960e2c1c7938490a719346ee484781363e648328314908710b46cd435182e231c462d835118b921061fd8dd9086d1fde19c87f6907f007471e483b8caa0a22399c3710f9235f472287328df3073c37c48359c9a0a64727482d9f4237b2032c26900c919be155866f0ccd1e463c88a5c8f771eec52047cd8d5e27d2336c9a50002251232fc66d1a1e345c32f8d188cdb19b433486631a3d19b63e68d108ccf2d7c333866d1aed19be332866f1ae90cae195895e904f342461384a71a3510461bc8410903f046447442af855e2f12241c6b112cd10462418410903b09fc5cd480da21236dc847480b8a6e4a02403c4e30649157e147828d0abd20063ee8d588ffb1c6c18846b58a6e1ad23fdc5351f1241d424947f99f3e13cc9ed45ad8a3216b478e47f785a60c72114ccc916c208a464647f58eaa030a3f9c1cd06f91fc660d8cab094e32d20a8c07b02a11fbe18b810706211fae8e08f588fd3084c5ac47e3997634dc1148b84857b11f415e47e197122e042538b468fbb278c51a85c914511f6e13f8cfa857b0af482147d9806e00d418b47d3856245fa23fc53b08fd1f460008a6c8f9f078477e47cd8cba344a3e3c379258d1e7628a8e7e8ec339b41478f928ce7371442f44118822243a23bcb3b08ee3e4a1acc46f0f3904f6331813c865f02743394243841e0cba028c24300a10bbe177835882b302c40ac46e980024a6a293c1cb0ec112fe11f8526893b08e425f447f88fe1ba21ced2eb0739058624e81608e7b1cf46ed47c381ba032c7f644fda11a1064884408389fa020a3e0c1270a451ef621884208f7700044b747b782b61b5c7d1458794fa00044d1452b8a56161a041c33b02a604ac04181828f6b2afc3f24525906e003a276c4ed0a491ece5938b2d081e2bba3cec0cf1ec21dc405b92e28f37057c03883b888af128c000811708ad1e669d78ba28f2f1bc48cf4793800226223c8c00113091e3e0878998895712ac4cf478d932600045374789937a00044a8478782b63e8a275d0e909ae13aa3becfbb1f0d015602a8db88ef300c46fc46f18de21f2a3b9c88b0002218a3b6cfdd10411da615b80b317311d962e487e30f351d8627d8fe68e8f2684626896e8e8326944fc89e68e7718345a5428394fa0a0c4de4477853642a20aac15508ed1cde000894e8e6748cc7b547138c7211d4389472f80022682396c001133d1c8623a931e8c1f2a6c7388a888a8711ec30785428e23138c7d1470b828631e2382d1b91e662d3a292c5251c551bf68498ed524b91bc671890928ddf03ac0788b2e8dd703bc5c64181821e0602372c14306ce0dc43e68789273a467236ec47313211ae635c84648d93297423c8a648d7b25e423789768d73118c26b85110aa101d6038807512491ade4c2807711d11ace40089008d5f00044af46ab813641921d1c3a317b118fe1e6863e8d37158434d46a98b3618b234dc56b0c5909d65fc827517e918ee31d8b3483672d545a182eb16d5009e01381b28d3329d4348c001133519de01489968ce732a40d1464399c2307c2538cea8c7f352c5ba83cf1a8518ee5b1827516a918de61b84a71aad18ce31b86330c7518f602a83e681630e341c780b08c6f18dc5c7463b97f6039467d4637977a03ac5e7463381e2038c600461795f62c1413d8ade8c27026c7d24611896a2c12305cb97179a129c5eb445988b22d945de80ef19f5181627081828bfb2bfc3888ade8be332146c380c08bcf32bc5e8827519c917869db8b9a8baf04dc2dc45d5a16a1c92252c5b10bcd08be1178cfd19e608d45b24227844e325c5b2822d19f9098e13184a516c917162e28b488ba7000c00680ba894b129467d43dd879e0f722e6cce321fa2f3a2e2cb9b01c22fba2e0c51527a116e6215800e8b17144c3b445798a263efa22bc457120515be4f9800112b9034e0698cb68aaf335c5864527806646c2286ccdd1a6209dc651450b8a164a74662450b8a1608549ae8ca28a172d541098b6c879b0f346a283d116e50f361e583cd16ed13de27b8d528a132d545bc827716c50b9e2848ca105ce306a284c2e505e230b2269c4d31a99140e2818caf16aa08d465145038a0608a41158b76865f07dc197891a8a0734bc1168b6c8a03300c5c7828117e913de657827719c913be5fa827717f113a66a68cad05022f3a269cce304ee32b2265c5331b2d12960748bfa86970d2c4a2445988b21292263c70723be47b43518313206913162ca876c89833db40e3445981e603b45e7426388b22dd40758b3e81eb03d413144bf806e44ea25bc28909ae43a225ac40115bd12b66688ccb094e3072252cb3501e22dd224cc4d70b79015e02b80de890f2c7458884a715e908c60398a92845f08c45bb822f1a5d08c6119823116d9014e13e8d5280a3014c0198050844f089c5aa8233195d089e113822516ed120e627827d18e10e562c68031072a4b0c82e445981e6039c600444f8b5218fc891444b83be36d498c44139f6a3522201c3e1087504f61e8813c87ef) (ReplayFast.packedGroup 6 0x8cc5e0432b80020caa3f9c00113311f263e487cb1afa39147188e3716511db66e9847516891c4e23a876d0e251fae6258b9101c22efa260c26d033a13023e2c59b1bc919be0ce835c8cd7067484f4667887610e42cd83fb0c4d197e32f866f0cd6199a3cec56b07f621d237cc5950d2517d62de857c8a273c1c21b43d38a3a144c01e8045087105662c183cb0b4a4b120aac07f0d3103f60ad85310936055444387c3112214843ce8f1b041615340ac822f0bea03f432c422f818a0aa2110c81122c21f1408688390fd506160ad8f4a828b2d6c3618d7080ff266c2bd8145045e01fc75b8a3480ff28d40598a4f00fe06141178bd9195203046ce81ab16fa08841d7810f24fe14a461f8db3022e1e2c8b0893e845f1d6c5634185a1ca073c80d8aca80ff02cc0c2807f1139061605981850eb6276449e81cd173623140aa91e500664d84509418581662f640608d9d03562df40c28221927a01cc548418581662f6465483af021e49fc61f811707a623c20a2c57b146a05140c286f9149d061656487f313ae061452783370d4e08841688e4f1c9a3bd41888595051612741178a108fe71fcc82d89108fe707340598b9b018239c40d58b4900e62a3a0a2c7f3159202cc0a289d6913b2f649d980c08fe715ec51a81cd066e1fcc8b98eaf051a0a44220855110371c240a3862b085a4fda3c0ce7b05fe0dfa3a3d1bd054112ee25d889c8d23174c05d8871013e0d7203fc7470d22275c03f875514e901fe03f80128e8f1a444be881b1299175601489988abb2bfc582826f15f506b60d6809f211d104e29a872884c31d6c2ea859f226244cc06490e30e8e1b1c540908b04c2371487282c5082636741ab8bd90f0225aa209cb7d0bda356469a8c3f26461572064c7470baa167c0fa8005226644c487186c7150209846e2828b0a6a228c8ac85fb051a0b14314894b0702227c20284b308d222945be80c9082603845fb48a596722f7c5d98fb517c9228e20c8d62913f17b46ce8de68e8f09841bf45d58baa3714451859b03ea0104647800504c2227c77a9137001e2284359c2d1083101d603a86b28bab3714451859b03ea01042ea8c8f001e10ac0e6874f1a721d1c451859b03ea01046e291370166182a2eacdc51146166c0fa8041191e1bec00788a508560dec2ea48a59b8a228c2cd81f50082323c0078261113e3bd41a98ec1243a14ec73d837b0855228e3ad8722913f1d6c47e42619b8a2f8436f8261219e437444f426197c2371436f8c8f04c2003c17d8eb11cf60de4215426197c2371436f8c8f04c2001401e889f0832003c450837508552286691917f0c1609c460f84a719c1227e647872306ee2272130cbe11b8a1b7c64781f504c2158c2cd837706f2051c8a5889d9132003a0bed08b0b3e44c40be489b83ca257a44cd17f0c1609fc61c8d47094e357244bcd4d195a09f467d489598e2313c13e8c5c907f18042be400b801620fa032c00b00c916b600585ac88ff002c23f4155801605522f8c00b0be1112e005844a8983002c260436180160d8215ac00b05691236005848c9123002c9d145498016152240dc00b1035223e00589aa911b002c7d6488b80163eaa444c00b13a5221e0058fee8a0f002c2834885801637ba110c00b0441220e00592349103002c7e4413f801604fa103c00b040d21fe005925690fb002c96446c580161b121ddc00b077521ee0058e8e90f3002c91148778016443a419c00b106521d60058fa690e7002c88548718016378a437c00b1e3921ae0058e3c90b7002c7544859801636d242ac00b1b0d15f6005857c803f002c00f4853879a2dd22b4c56924e91fd61158217175d16d63fa822b0b691fd6643821f19451f8e3f187f5045608b45b847f59dee329a029ccaf00a633f23f4c99b0b92261234dc69b08a515ee17180128aef1e2430a89b7000225220fbc1f713e915d626f8df68acf33c461084a719dd0d3629b90bd09790be68af82f8867f08dc899422984522f0c10e87e8863f0c7c65b42e59986342c7da8d16802300440eec8930002219a0d9c1df03b64232008c87b0022077c0f0857703b615a40d981dd05ca0d343c08ca104ee375469e41b383be076c846908f0ad215dc008862d086621ec2bd90bd0acd004643d81df03b600240f0801106ae0cfc2ba8eef21ca220442a808b254a01cc0d94575867e1d640ef81e10f010cfe43d857503be076c0ee8c85211907760ef81e106ae076c0048011058221d40f281dd067e2154044807116a915d643d81df03b607842ba82e5069a328413b8d3d0f020ddc38d8d20869b0b9443d81df03c20d5c0ed834d18c20ddc6a042e590f6077c0ed81e119b632441728cdd06ee1e022bac1df03b6423c84a81df03b64234847843310f607843c0871b0acf237c95286b51749157e3ad87f48a87144c855438f8016077c831438d8bda20021c5ca23019700044b340b1880a02dc30a862b01822f4a00cc42d0bc1002e05880cb0716002c2ba80190ace501405d885910b5032e43780b101960e2c2ba85670abe225c45d838f0c5a22ac1c6875d118e228487a80b70a862f742428393113d0e3e05885750ace35cc4298626871b032c1c7838d10d612247e5486b816215d42b386271ae622846af455f90a615d42b380b10c4e35cc45488c3019643d42af8543090a22722afc38b1172)) (q (ReplayFast.packedGroup 6 0x1414682970536002406887f92452020c1438533091e022c03882cf20ca00fc91785d90bbe21ac136841902c22102038c7f9245201a4041828701160024002848f00e21a5c34a85d90bbe21ac20c4071891e01c4042c03708b101c63fc922900d2020c14381370d9e022c00191091e3e19fc9b1922f010a00041598fbb232e45fc03840d18ff248a40348083050e14cc24784f3106e034405490ad074e2124861808b0d12064c146922e81a3123c41b849b00d214cc80180d1023e064ca028dc5083e0b0c5d54193a11a1a1486f411f8936148c6e180d927b204fa068d003091e20dc3fc922900d2020c14385330a3a162c21c868507363ec422c40c3a7ba01a2041c1cd20ed01a606880830186123c02384fb1d164b2c1fc86450a66047c7a384390d0a42346e78069077606cc446411f87f2123c96580470326413427d8e8b0a66400c167803f007a047c21b8e550cfe0f320c9c4fb1d16123c1fc86450a66190433e867b1b2e10f48478c850b42373c03483bb0af903460688083259614cc0c9819f1249064e04192cb0f21047e1fc8533091e3dbc32684b70d0a365c7ce843c81a3020c0af80c389d61d7432681d122e101561fc853300a9020e0c99229091e1fe41408001055a079c06780d114f6224c15c80c314460d141ff822108e61eec52e812525b2020c08f8e4c81870b8c06143ff8002288c1a282210f761894726829718010ae600082b903a2246c738811715a6297215cc48f021e114c0e8862e855b0a040008533091e26ec4e6875d07fe3f344e0428181a2253c4bf92291342079c067836703260acc39941e781a206563e88990832703443fc84aa823f09a400f40d18a66067c3ae82c520d60dfc19b808a80e3263c239898280b7016c00f406d860247ba031c08b00c601b4357800100e20ae4068896f05a23b341ab828d16c9034637383651e4101b608f8d9d011d018e37380010e6e0d9c0a186af066221944348edb055a4f4c06887430f961f2437286d9021a14140c981951c62018c03686b70b761c3c3b389990c121ab208fc00112be0dac299848f055a0cc408f828103ce1a1429285b5a66605b2292c43d099604ac4a541e7855a123c64b81e70a4a4424846867f19fa43dc65e82970c6514962478cfb080a0d2433d867f0866340467e85cb19f10d26019880c850314cc24780371b8a43bc21d843707fa05b208fc533091e33cc586868b0d0a34bc698811f1b8a10ec2a181e59b02419208fcca30b6a0a048258bc88117047c4b3811f0bd6123c0f2845301160d2444d8ca288a71d7429241e5823e17ac29987f9094604dc3678f3f069241dc1ff9187103e306c5a181e50771047e2f58533091e1fe4229875d07fe20dc09b86cf021e18dc08f8c1b187a07949b34637811e27546bf8b4288a717ac3fc845309e62834009461d9e7e348409b81072175114e36781370002043c9b184528bd7123c40990dd219e10ea265c43d1b86437a20bcfb50c6d0dce20b8372824f0d54093439596e62ddc5ae8853072a2d52246ce4d0691115e57d8b1904fa2c1213bcaff163209dc57d44538692022c6188f3f08ae25821a2c33b1445096e0398f7a808f1224326804708ca118c272851f038e096c000894f0c9a011c82686491b46122412d8001131200044c2800113420d9c23c8d3a84b712243268047113a1d7412d897e8657147c7a6425b8c9a122402384630a3e3d34324864d008e4134244889d0eae1d744dd84ab04b329943f38a7a84230b444a5416f82de2dd444386ef167905be3f586ea82cb16d45ab412b85a20d22045c08b1649036e5bc8b6504fa2d52023c4890c9a0a340b28297014a077c24685fb0832011c36a853307f2187c27284e310f20d4c193404782de02941468165091a1064244864d01ba0a5c06d8047025607443ae939f0d2e409434d84530a6a19143c0894a8257030408a4047814a123420c85fb024a0e3c12c8047068a04ac99a89f482570acc62e4047825603040e783350c5a165c2cc831702f2011a0b7c28d02ca12342fd864d01ba0a5c06d80a502de187430f85970b32163c0608f1f1ae241543ae9363056631742a281d10566000424484fb1b1e154412d82110656387c5de421192aa25944b1847904211236884880d018200fc265416f84da12343ab875d02de0304316910882df09b424481df0daa14cc8b883f909c60f040e88879089615f41a988710d4a05bc367448d891220dc9cf84b70d2a1a5c31686fb0a6a0cd495790471af10eee36093a0875b35441d68bd8864b004c4aa416589120a3432680a50776106434986f9052e1d1c2b581651f1a17ac27284e3049a0c9222fc10906250eee244864d051a1be406d80a504d60eec246887d0c5a1d5c9f586fb0a6a48c439284d71502117a43ec64d051a1224349824f01b60eec22c46f98b361be243bc1f921021be2246c1df0daa14cc51983f909ba0f042cd84390896011424643bb83be00f45b788710a6621dc1dd8dcf10f92276232846309ae413a1afc87106bd20fe56d8b01161d181626a86048ddf312c377477d8b5620fa196c24b18a1090e2358d6c83ef000419688e881170b8c12181f680ab01543be808a80ab013c02a47078d461c1a443c0eb01ca2cca3f5c0e90fd51bae5c880f30dd508ce5e08233045a325243ac4291b5d204637083268467) (ReplayFast.packedGroup 6 0x46521cdc547058a1d5403f875b051e0b041bd9251142a183450b8c8314110e561ca807e87170b143aa807f10ba0a3c160837b07160e5627484ff0bda0e4e73880c08717056416082c506f60ddc60b91f10a150dbe2778c0282b30564145837b028d0dae25f91b1006e437a0acc37b051605641b583c50bc10dae1bd81590522171213ac275171d0566160913705260dec1bb8c6318e6313c1b58405085a10cc6368c6b02b237fc6374159806208ac0ac436b858244dc1bd8c4f15f20ddc63182c50c561c7438d8717225a3a0486b8c6f1d7641221b2c59b008207d21acc62b0bf220ac2cb8628868b007406043318bf61aa2195c53519264faa193c0c115be155c9d84305863e2eea16fc60d140d0b7693b85e48197032c4b042b99ce218aa15acb5713c50abe2998a3322e20fe4328920a855b0e2c3ae82c5236e41ac00e838b01821d74009896512aa02dc15742878196004c4b04281a2b2364c884427b8b2e141a0acc66302b109ce2b1879c80cb077c032425d85c620920bec6df02f9096e3398818824f1a8c093424383be1df2108c03d0c25079e3e78010839346ac00841bda51221aa0cfc1e10d3e15f20c2c4f90569038e238876481871f3c8a9408388de0e4c06180ed01ce1ed46d5406b82de0244000801d00d61224023808311ce238c470839308f20c146b680ad0756067a041c06b091205bc048836b003a020c3c7825b0f2101a624480dd00d101ae0b78001003a0614071907d11d22624000898507ea11bc373853f076e13c40398c0d0e6e1e3c24a8e5100d61f7c063878303123d32094c36706b1038e07187f302de0244000836b003a12ac3dd89890f2247dc1b283931ac9038e0008999030a05bc048800106d6007425589890f2214d48fb86fb0726038c094419f9bb6437a0b7c09102de3a9c288917b030b00044c8416f8122124400e8d5108de1e4a094c3930485038e39382b30d0e3432061c06b01c613b2048c0910252030c37386fd010504a6000836b06ce0d944a78eed0f7502463ab836b09561b9c04880830002259c0fb879681a313cc298801d0d0612443478dd1211e04a488440c38eae1cb2048c75706d612ac04180c301a21abc373836b24321eec849800111d220e46be8e4501223dac3db894e81a3000447480c30dce020c378833106dd030e1b283670106030c3ab800106d600743c489711d9a38ec7268111051a15344c980c1056611bc05b8bbe81870d9c04180010dce253c08881c91321020e000801d131101a6326889c80ab19ec33f888d1f7a1394104401d8ff248a40348083050e030c48d80c3003a39c424787f9245201a404182870f2239c40398c6d169211cc02a8a6c81870074738848f00d2020c0008c6d27ba1b743c840719dc210da031ca5700e6245a00ec0c3091e0074068807100d21fe49148083050e0b0c047811f00c5034624783f91b72118c26b867d1d15030e038801d00d21fe49148083050e123c31981ab04c501c600e80690a66123c27c8d9d01a201c41cf84cd21620f9a038c071003a01a4247816f017618ca038c0d11b3a13e400e80690a66123c3428071018605be0cd8f4c81870b0c05d843d01860fec86f81df098101c6002807082c32bfc06ccb0504e62c62068cd9d003a01a4299848f0bc619fc34580d1226a203419584cc81a3100c0b7408b826a0c52038c009000e20b2031cb7500d21fe49148083050e01c4239878d14da48a4000872f00c62392038c06901061e4200ec0690ff248a404182870a66123c00e900300e2476c04580c301a213e46ce8193014a058406c826c82c3077c2b585730bf60e7206cd003032602940ef828d0f86203416b861f0cfe37d422540d1a006047c59a863b16aa0a3413d8b6481873714877843a80e30b0c034801d200606f40dd80d10ff248a404182870a6606cc038880d211a187c30c8297014a0a6c20c80d911221284061854b0cfe09747d882db1296061443d40c3836614cc2478d9d0d2e3fc42ec894b05be2232038c069003a400c3fc922901060a1c24784591f6212746ce80710ff248a40348083050e0074801848f08b21274027829b071e1fdc43b4071a3862eaa00ec48f003a0b0c0428071000a0074161819f0ff24234167922f0cf246ea00ec069037a06ec038801d001200143fc922901060a1c247808b018605840cf8619111a127c04284fd1bee1c1c34e8846810b00f4042419f97564194847416180120d5c1ae82d907a6223484740c380e2001414880c3059e419401f819f091e101432d81610a121a041ca419f891e48fc6ce416180d21fe49148083050e047e1b980010f3623a2061c06903760a443fc922901060a1c04581bd00e2007400480d1091e030c21d90df073e373a061c533091e1a14446854f05aa2e4a00ec00901a21fe4914806901060a1c24784050186047c00e82911052001432d82cf20ca3e6401f92ad02c21a2c340934082c30e541b9882f000212b420b83b9042a32aa08fc0090ada158470540c38ada158416182dc803b191c3fc922901060a1c299848f0dc6083400e832705420b0c045848d05f6132c0c986810932153a038c0690376001400481bd0a66123c0388161018610f430f811f083105860388069037600240de8533091e00fc06184370c3e380408fc86b05a23262061c2111b8501c603481bb0186)))) (q (q (q (ReplayFast.packedGroup 6 0x8e604380d90936168424f86ca8423036424d848b1bb507c624d849f2209021e06c808703e209346e241f181b2021c24d8ddb09ba13546e2824b0471021e2508087093e07c417080d909be13847d18dc483e303641688f0682bb37142f185db0492030c7a88243070d030e24d8aff02c20ecc138408781860aac06c804503b6128426f8dc5010e0584108815d15bd021e06c8f070626371406182ab008a126c6ed84a109ba13541d9842504e22bfc7a885db07de021c09a40c381b2030c582849b09ba135439e8b188187126c06c8ddb0b42137426a8f0703e2030c5a8823989160fba0f8c0d91b8a181c02281db0942137c0b0821115b2057604f815d003d043e8038af881b3043c06c8301061a0c1c26e84d503e2030c1f683c503e2135426e810f01b20c1c186830101860fb4123830504722c6413c8b11161a2c5c57f840f0516281410f8afc818716540614239872a2b7a0f8c39501b207c41b2821b84222b7a0f8c4d5021e036418381f109ba0fb4180823922a908468b78b0483e3043c06c804109be13842ca8e5d03e9036608781f10612138406c8db1060a0c9a06cc0d903e2167c5a88b0481b3043c0f88303055608441518aff05ea03640ed903d03ae44dc127823915ea2c4458b8b0b15e22bf40178389020202646e4821a85eb12d408742a3821e0aac1514211821e0aac10882a385ea1842108c10f03e2135426e83e907da1004155859f03b62b7c0b09133205e084415141f1872a07c217ac30516dd07c60878611090e126c26a84dd05ea0fa41f6868d060a2a749da8af903e2153459642f5821e0bd41e2861085eb0c1412bc49b090e2a7458c81f1a36a2b7a087c49b09aa0e541cd911504ae00dc84481f121020cb404382f5113212ec08780ca85eb20fc1db83ab15aa0bd4575425789aa13741f6859507d244541ca849f093613840fc8e8504ae36c4368849b090e155c15043b7907e2bdc17a8b2a8757181c13f883f15e60bd4584439b89ba135486a935907d90e56060830589160c121c3c60516322c142ab8b1b0cc224ea1accaff04e32b7c1388b04860b137426a83e9049e0f9a150c00f12320004473420389364b6a064d3af040603241ac80c105420de45db42a184060e1c1bf4203858a18ac3a78155072a0c141308fdb01820eac15082c104050a865e8866517a9080e06080c90c560c1413083951fb618a40ed835915b22edc1bc871d0e3637641cf908105420a9410181bb07350eae1ca8fdb0c561bfc182857104c208ec06482a0860b032406083050182032484643958b360324060908d0b360324060830580460c12064d3af01910e4e05b80b3131503261ac838701820e4c1ca82c50192441a1cac535070e03042fd8f5b198e18a48838bad0afe163c2cb859905560dd4146828f05162f9473d8bdf092e09745ca87f50ef22eca1c9c5fb018218b42cb85991ae2003c305862b058a0d640e785fb0c5a165c2cc8d71026e0e1c9a640c9a08e03221acc3950bf60d64316859b018204541c98359872a3c341d58383051a0d6474887fb09ae0a3c23343ab872a3c3466380c1004604521d3c1f9068607d21cfd08d218a0114020839d9142003a1cdc871014621cc22f81a2872b4eac01180c10f310e4e162862a870f1d743ad862a86f71b8c2ee85bc86ef42042894351846a0e1a15cc75d02e3008c846886302961c6c31584331eee17dc0b8855d21ae451c8eb40cd819a0abe011837c82b305c46ec80810c521c5c6fb414b90c6052c011908d02e21d6c315842d04de10cc6b88ca924fe0562137c1cf249d017e02f927f1e8a0c5c1f587dc819b0cdc01180cc8297008c0a5837906a20cdc0a5c863004642340608619086610d43ac87530aba052c18b831121ae3934383414b81820ab402f8f3f0d6a052a12dc3171e7e0ab2117c337062d05c638e84350c55056684684f5211a003c1d9917f0c8609bc3f840cd86f20d4202fc2e31a4237cc79f4023858a0e2c3ad802308d20dec066860d02e2017c147828d0d710336162838b0eb6008c0ac82c106f60ddc12d8393045e03345cf828d01ca2fc212dc47d08f611a42f682b904b627ec220925084b7096c60b862b226e0aba15cc47d08ea2a1a066c2c506f60e4c11793ac80bf11d423d847d0c1d008e066815905820b141bd837707360ae402f839507ca0e7c147828d0bf60e74733871b1d02008a1cfc2c1058a0dec2f0826124ee44aa02fc39b019a0dec1bb805f0bc20f1460a839b00be0ae4160837b0bc209841628a151036257a02fc75b058a033415c837b05820e741bb8159182e0b14315841b08520b14160805f073b098482b439b86f603349ad8c6c872b0b0439542b986f631b2117c75b0571017e16285fb0eb63ddc1608755051a0a3c0ac837b06ee257c2af8311024e2be402f822e87171d5403f40cd819a0e2c0ac837b06ee0b7c127839484b7096c633439598c6315410f8c6e85bf4d7c631425b98b2087c63f40cd85820e2c130815906ee03340c3831c819b0ddc1bd82c10716056416280cd25320c0418e40cd872a0984066831318e2371416f8a130c2a280c12d842b14150b7e6e282df0c1a096c2158a0e84b714dc12d40cd819a314447c8a350e7627921cac2e32532438c4fe405b89c21374250805a8717217414782c1058a0dec3ad875500fe0e2c1ca839b0b86) (ReplayFast.packedGroup 6 0xb920a3c677005211d44c7413b9e5e15342a585452512223c736864f0c961c041648761051e07b40e8835d068e146c28f812b2502482c86b916882570d7428f928921be03041d48690824b0c5c0958314823f4a2438082d70c5640ac16881a1125e007c0f7831500764422089ca6d08ea1a6206cc125068e0544932813e81131d348df40478586064c0238687078a44dc34283ac808f064c089933d0112044c14582c3032637140238b5302a60cec18e8441230a063c271818316a2093c2b1826d05fa4cda023c11301120a2c312874b03260b0c628935902260a2c1468dc5058a0074023811f0d1e004c06c82110d79047e1d18c048113044c14682c303260b1400e808916de04ec76681d103ae2d24248811e8277044c0c982c316a600745b780471b8a501414582c5245204ec18e8be10612051c0f1800100d6265455385870e0a25ca0f1c181016e182a0a3c7570e4502de05980b682770b0c162819302260a341458089003a2dbc914818f16a60bec0a3880f1b8a50140f181d11e9a066c78d826d0ac6087c0c0813b0c15087e000806b1341051e8b982df18d21d044f5866c82270d140878cec811337141278088821f043c345868f0586064c6e2801d280a1d4406085cd1c9a438c628929900260fac1e681130c16260a087c68f0586064c6e282c5028e0d1421d85cd021e337c3ab8751043e000404886e912a5087e141821f01662f4c2bb861504cd087e1798946821f1a2c34782c30326371416281cb011204441f583cd0422043c4ba41f180b60c3c15640f781ee1c9a06ccd4d01b22dd20c9c34503e21a140c9828d0a021a3c274867d058a00743ab804704221af4059821f088e2f5210fca61269e29ba108c751003a0004048899508de263205bc0b712ed07c618d868721ce0a345ec83db1aa1022601b808f0112124427c863c83d7452c9a041d797362fbc0728c6c82bb00742378473154e29940b78a82827702cc1c98977016e1854658913317a504862fd90e68227044c0778b72822703bc2058b7b1686129c54e410f800202cc1b98b348207370c3e0410186220ab207acd531f6a351a06ccccd1a860b346a540ab851e437a043cd9d276600cc06d833d00e9005e176801680cf0f8c06440178dc2411400b8067010e1ffc3a787451cee0dfc3a48103268216840f6809501824ebc81f8295171e2a142e18be8812b36742bc81ab00ea2df2043c08700cf019c1bf4087802e165c064924d1b3a00749d9858f0b361664043908d2206174c654842d01ea017a043c0170b36163c2cb80c9249a3674299801d0c464ecc7978e77010e179c160903f011e17bc2818a1112be0b1c5044087819232a42118b21065e49fc29191690205005e28380170012076c0ef8077003a021c3a78568810f076c0ef8c8521bd01de06480bf21bd019e147874880b70b9c903404999f22d9467e8fb51979010627985310225009e15783808043013c00f400b810e01040058247266e4192005c04122a2009c010849b010e373c28c850f0016181484580c10e52101458c8b0d16222b4458b804900cd002e02091511fd6002c010849b010e373c5888ad10aae2c5c1e789208083009c005849b010e373c020849b0ba9010624d85170a1e10fc54e80410d1e1eca020c40d15c62ba42048ae4804f137c2708021004e0f14010855700420f14302800b09360a82013c36523de08dc893400b804e008426f800b0b360cfc82040278016016c24d80871b9e145c28780270872121c59086850e3618aa013c07715f2016c010800b078a18142cd849b010e373c0ed849f09421a1c0e882c9046e009c24386d103d61f0c020407795f2143c02d800b0936021c6e78517019210e40e6848100ee121c1e2859b03b6127c24d8095046e1b440f58027008102562cd849f0936098436540778b360b047a781f480b7137c0058365046e1384010912723dd010628d851700b5009e11b824909ba137c7a8828f0b79002e24d84a1004e0104005405b8156016a005c0270936021c6e7800b0606121a005c02722be008424d80871b9e076c28d84e1090e167c005404180820c0409d40279632145c287849b010e373c013843f00ee08dc1458adf16220dac2078ad1010e2c8404a85b10d1617a204acb17079e2a0a03bc02122a9019e1e783dd0c1a2a4a013d1510042126c0438dcf004e2c645868b11162e01240878ad1079e0b34500823715f9012611a821f15a212fc57e40278042126c0438dcf09be1384243859f067e0c8a010c021048a00f489b900316320084122803d03ea158c86e82fb00ce452c57f8be123aa454424d80871b9e121c58e8b0b15ea2c5c578810116220bbc013815f011e2b42013c389005e009c02487d480cf146c28c835a8043008424d84a100ee4a7c0334077893e126c8424067848a008486780d88043091424d80871b9e0b8c18382fb061203640338aff0042000458e8b11090e2b7c5858af521e2162400789f10172040452c80772661019e2cd81f5000a146c28c835b083100862cd81f50042126c0438dcf03ae2c442438adf16162bd487883891306256c04a810100ce01dc09040d98a1e126c0438dcf0a2e10fc12b4087810e084406c849b221a07c42d0849f21160572108c087042208e426e84d507de036424d8ddb0b42145c2878b5101864cf421e871b1b35)) (q (ReplayFast.packedGroup 6 0x442cb81150192163c2cc924d0c464ecc001802706ea16642cb85d6804f03249d9801720d63674299807f00ce153c702824b026e003c26a8419004e349c1a9814b220d009e3ee82b7104d0056006801506ea2034884808701810056006837f002a000c29a87272682007e14581d9063900560e785650ac2004429884f3020a37f41d28f990635003601180450a9615343ad875d005e15141bc800302e204c4940811e80071b3c01381cf026e096c30e800320d6005427c838c8007003400f80070006005c3678027039e04dc12d807f0c3a158c00781710046153401785451b7604c4192811f0562399c2cc920b00be209a00ac00d003e1b3c01381cf026e096c835810b007e03046ce88430bda168a006c6cf004e073c09b825b0aca158c002800d20d60dfc09384db09c2139c00a8077013a030405085331086366c291842701290056145826923a1003600a800d02e2008c2a6854504d217fc6e1920b023d049e01386cf039e187409b825b20d60dfc0938077018236741c6407780ee437a093c015051609a48fd401f8ac6004441980270176003c0e7813700221b3c00f802f20d6042e18d8077839e1b3c30e8137001e03246ce863712cd007e05d91e1063a082c00f810b0a2a21c427e826d004601dc86f854f084a0c7c2b341058a621d6c29c814510de1c9c42a80c880cb14c424d8d71082601946ec841f1ae2104c2cc862880cb07440cd819d1ae237ec021873900ca13cc1a7833902f101966fd810503ce35c402181d10e72019407e4115911a0322084c0311ee5036e3ae838a819b340c13f8bd680db0c540084045808a03340118109019200dc21984350bf601b41be811501b6419c19b82ad0eb6189a08ac04504660332084c045019a027c01190651129036e2cb91c70b7101b6755837c808b008c9d4802300da00dc08a859b019204c406d810920ae1a0c758843906fa01141d34109a3ce098206dc02300da04542cd8419000a07d48f2908080db31c440e8c5c80ab3c1c44c803d20ca0304050837680a70c04950403780a604240178037007a078404e85d3003d014e01b802f0192014c036843509ea10cc21190371d56166c168800f090e05642918dd90ea61d6426340378eb600bc06d8dc5006e0bec06481e105aa015406480db085e008c017905710620d646ec87c5006e0b4c16882fb06fa07340d180a30549036e01780c9006e049c18080530b360784011800f114217ec82b80db0afa19ec2fd82d1041a1d1a093c53710bd036e16a8037819200bc0299081277647bc7838023073a420401b90cf03ee377a029d08b0d3e0c0c38d86d31e0e0d32017c023024e00bc84691090bf61c6c3ae8f76805f049c011802f00a60df438d82ff217d014e0118895005f0304093869f03c2008c20281ad211e115c04f824506aa0d4c3de841d04761d7401785910486067c2d785b10daa0a9c2e981cd01bd00be0118897211e027c1bc80531f3205b406d87c707d60f440c680f313fe33e42c1802e84770fec11d4245804606b4847809f08ae049c34f81e11b86452c98c823b021207340d1423b8ac6148c13985370d9506b60d68e01057106b60d680c5057106b609385970e364c1c0cf82d12011052e70083551bed0316290851b0a2a0312093c1ad0192008c00b875b0a66052c137842d211a185c0938875018b0d4c062414b8eb6005c3ae81ad0192008c11d814b06f2473c0ba82dd001e0cf4047831907e20c949b38c7482970abc11d861d035a0324299854b029642e400781370489092e04f8f7e848b1d743ad85fb0c4e1664733838b002e008c81987d3064908ee3ad81ad0eba03242998337062e08ec2a5814b0bf6189c94090f90d6508ee19b82ae846b08d46ae41ad882206b211cc2f7184508de6e182f9229508d665a827d1a0506b60119109046a06b429d80c0846b008c847823506a60d54884809f1f32008c1be845722123cfc18b8193046e144421084bd001e005c2a680c1112e3ca411c860d0026120c6ae4239832611d4518423780460df422b85450a4508d6011908f2212027c6e1914b26320df411983170a8a0be2119c09f1f31087e26e849f0be9079600581e48423094400d40178eaa005a0fbc67f20ad07be34582530591078e5f9857c83af07dc4bf41c58cb20f5429141bf847612920d0c15b102105360a6899883270ab451a418f8f262992032c19d05ae01941ae402f8796197c334829b053230a45ff8c9d198600bc10b804d0b4e4bc40ff418d86a208ca0c1c0a501362a7a045d0cd0d6a37c200dc047059100260f080090036022a0bcc2c909f9059e6f88f3682a31c0c6d69382828f429c3688629210d04ee0ed81df211d04ae913852280934a243298e6d0c9e0124224819f06ae0a6409583091c9d04ae7979289009211140b3854d1cda194c3278449033e0d5c147864b1d62252c099811e824b06fc00081c4823f4424406836d01810126736864b1e5e4a24380888f0a9604ec768811f0c561f1433c818d0b321014024869100764a1a024d36d05ae423430b8299009220f409f90f30fb205e4092411f9cda192c768813b1e5e15342a585452512223c8f187010ca604ac0f785a10b3e1a4421d811e82574db4406812b112e4424856803f00760a640608033080a036c0a3818307e205442b741839c0645fa0a8c0530cd2) (ReplayFast.packedGroup 6 0x3c9c8a28c38815f300c5e980e51a9901be1458cce80a7005c0294063856e0552029c05302aa357c01182b719fd014e6af865b01b5012638085350e9a396c0448597110100a602980291eba00040579109009201bc9b186cf019a3572024c053005202bc88480631eba02dc13586531e5a06cc27d8701018615f442d86db009203640be40c383da4db40598bbc815f00040318f5d0052014c05b826b1e5a13ec380809d0c5605fc9778e670c2e14cc4058f1f26c6030c1a98875249e034c057873f0091034e7ae800100c600a402980b7013a3cb431586170e0205fc1358e6725de13ec4058f1f01860d4c43a90e11cda138c144811281874d8c18a831102ee0d1c11389f4816f06cc3808bab211a166c796813310fd0276198801d20ad014e00d917900c500a603180c1003a00a48bc82c880531c047ae806309f60d3c0608533003a00a4029809d013e02ec7cc803f016e115c8eb8486816f1c040318f5d013a027c05d803f1f3213ec1a780c10a6600740148053000202dc06182351c321b3a061d36302824db464040b7816e027c7cc87011eba018c27d834f018214cc00e802900a600046fb91d706a605ec18a8a22813b13ec1a780c10a6600740148053211e157486b843323ae02740b6923926da45fa029cc850ba6079499e9065007a0d7c6c08053030e030c24340b7818214cc0318701249e4d6c06980b7267a41940b08d8081a7018c27d8701069e030400e8f5d00020b2406c936326e502de03180c10a66493c9ad889480c7034c0d881d11d42034c0d881d10002018c29980b70ce1018e06980010e02018c26a84f3030212ac0d880b303a204bc5cd87950182435c6c080bb108a0074608803f022e10ac976893a80c7034c0d881d10aa61d440698701251206c40e880b300c60494060862b173d018e05981b103a200049288e711736174c348912100662fbc5a480cf00c5034e0698d9503a1034e0008477137502560ae8a6c80ef422c03b908d0bf602547bb8597003a18b204ad08b00ee1c6c8834077a116165c01d807701a61c6438f81010dfe02547c7410181a61c64845809d1f3103de2ae90d6813b027c04e855d1bed034e03b908b046618ac7bb855d086a17dc86b40778466422c03b8e04812b127c2ae81df0bf615f203bc67b04663e6404d82a480cf2bec5888af1163634fc57e405f81824ecc6ce807480b73484080402186f2011200fc03301360082006d16703a1000e001801f001a0b040f9400d80b6007c0068045035e000c02f86cf0da23a5434f90e705162e4a02fc00d008a017c06485330aaa10949d981af0bad017e00681a500b700340228003206a016c9a0800d00b6000c00f8045035e004404f828f00ce1b3c02f914b1bd6479c14580c10a6636742a985ed1cea078a02fc603001a011400f826b051603042998553046e2e4a02dc045019210b42998554803f00340228382801b0034037805f00ee1d6c02d910706ea017c03b875b00220034082801f00b601bc160889f21ce0a3c145837a803f003402f80770eb6016c03784f30a62015439390df06ea007a02fc00d00de1d7400e805b00bd01de006806f0a62000c013805b00ee0034001853100de009c18d805b801a073c65481670181015640690ad2211009e011854d004d0036006805b00a9019e29a80f680b7000c83581f280ab005c0e78003026e003402a837500b6096c30e8067012a03046ce81ab01a60b0414582290649034e0e78003001e04dc006805506ea016c12d861d00ce02540608d9d03564d041d98d7f0fc1025618d80778242189a033c00d00b61c8c0648d9d00aa0dd40e7813704b61874160872b1001016e02a8375001a0734001805b01821b3c033871926b6210c211832b09b61b449e7832e80cf016c367800d018214cc069405b801a016c6ce805f81920c6a02dc055001a016c00186cf0a6a0b140a3405b80aa0dd400681cf026e000c00e86d120161a7c02d82c1011e1f742f3828b0569015600b805f0192007403f800d1b3a01540e7813700061b44805869f06fe0cf415b93250fba347202fc055001a442484780c10a660a043674055801a015488480c1101a021c1bf4055801a000c06483e3019200746ce85331c0a03242fd86271cf6380415d8418801b073c09b800f0006008c2a6875b0eba1514367800d004f0ae4017813125de047a006c1f9206a015482b839e8007000c037859b0b3e003401180450a9a15140e7800f026e0152006c00300de003401381cf026d009e001800d25320cf41c2400d8006167c783806f001a0304013400d801a005c02f807f0006167c2cd87230b2a3c1c03785630ac23ca49d986591af6003c033801312cd019e08e81191825003600b805f00fe000c2cf859b0e461654783806f0ac615840e7800f001a03047948d9d0cb206ac033400d800601bc00781cf002e017c03f859f0b361c8c2ca8f070ac6158444c90d5001a3ca46ce865900cf35ec3f08d7f023a1ac4118405f8006167c783806f003a017c0e7800f01824ebc09b860a80bf3c1c3ba929921ba009e007800da75e182a001c003001a008c022854d005e151484780158262047a006c027063603041a28533002a0032013c015004e168c18d80c10862109c2aa4027863606bc2b180c10a661b3c8ac81ea801b011483a91e70bd9000e00685650ac2))) (q (q (ReplayFast.packedGroup 6 0x439c38c908319520b82029c42d21cd01360288f130a760134310871b0e2e014c03c8063192e08e47644053800601bc029804d042207bc036843307d6000c31f879080db000c03781ef0bce014c87f8211009a188478981550cc6134414a806c80df013438b871b0c42014c02880031e2614ec79f8d21020e01e400d806f00e243fc2f381550cc61344149825f18a63a02038c10700e101e607b908c80e310cc045406f8006006c026871b00a2187402686230c360044442917680db18ec0748274809b0144001853b211e013427b81ef00da1ca46cc86f704b901b684780030036013427b825503de143413b90df00a23c4c29d87150af6435c0eb84fb24710136847810f009901566c08070809b014c2698f13009a0552029c54d277200662a6801880a3000c7898286809f0784036404d8cd2007a025c047211d00e6317924f24fd00d60ce90a92786360c06a84e1025500c61a29106805b03140a5402b803a196c06d93af218d009629a8088803f00e40128cff1a9a03c45e980eb180603cc5bc813b1952007a012c0d9004a00ac6ad801b005a2de412380aa805b00945e9802b1ab6038414a8c02804b006c0128249006900960188b79009a006c0168ccf1a620874025802b1ab60a3c67381d5163232c412f80250b560a54601809901d207ec6a687ad0f5e05a43d28d4719720e242c68d5d0ece35ac2c880ff05c60bc41428dc7002230e485a885921ad013601a8253003500d6060803116f200b4667802b1ab6101414a8c0301ea03a42138d4c8063357c0188d4d0056356c0168ccf0036084414a820f048e09546018cb11aa601342c285a703fe1ec4401803508fa174201acd530b0a333c2c08d3080631534638402d80560a4c6ad402b805a33fc01c8d4d005603c4075808517a6400c601402d805a2de401c8d4d005603bc0748bd30d56300a016c02b048e0392015ccb1006200ac01a802d16f2013c0288fe9221101461078b19078e354c10b822b00a2333a016c225042a00b201ac035211e4424029932f16f1014e0298ccf18e200c401a81832212423c67f802b19622c6401282190f5a43247cc87a51a8e30e4996858d1aba07a417182eb1a4a174c02a81bb018232a420e83551b8d0156884912109020302029c031006a0a5c847403988d2465201accb1006a2de4012802b00620a441468ccf21be448c04d87ad0f4a43246a3858d03d201bc658803516f200c41488ccf224600ac14690df21921ec440185a91abe351c01181ef1aa616141e785d0806b00c4027802b006a354c12a83c71fd100d601880351a6201ec06c802b1962357c2ac823f051a333c86f81fd013600cc05f87ad084e1e940848d468057014c5bc802b006a014c5bc8349221100d606c8210805700c46588d310056088c109802d99fe0a44667402b8062014c5bc8d3100f6013c658802b187200b401a807d00f24cb40f48d5d0b1a351c1f0910d0072023425884af04aa015203cc031052e01e4667407d806a32c40158c39005a00c40298b791a6201ec0278d4d0c62354c27f85850b4a3dcc0c987a70f520c5c3bf88030b9e0f241e58d47007216741d88fbb071e128c0af80ff024500d6658802b187200b40e4803100a62de4698807b1a9a18c486f8033003e03fc0498d5309fe16142d28f7303261e9c3d483170efe200c2e783c907963ec46a3815f0b3a0ec42518122805734c40298b7900fa354c05787a30126014c5bc8035006201ec0278297071e333c07f81071a4a37843d6802b0f72156a057c07d1aa6014c5bc80311a6232c43d58093052e07f46674093a11e036412a801a80fb00c40298b791a6201ec6a68cb10b0a169433183d7005732c40f4802b059e2f4a03dc04f19620b8c14282f1002230e401a8107071e007c86f407999621e8c3d581fc80a7014c67f8d4d006201f41468cb100620a446678215004a339c86f809b00f201ec698825301c901e689187af0ede17cc025807908e611f4227407d80a633fc65880251a9a00c43188d5309fe16142d2822d07a2173c40b87a51ee6036400d828d21be04f404d8ccf047a01be0378d3080a703cc6a64031980600c467f805301ce2de2037c2f100dd01ee0b1806f9f3230e2028c0511a61014e0378033101a00c6318807b16f2036403780331806006c018820f047e09546a684ff199e03ec2f98db719cd00c603d8b7900de300c658805301821aec00d8211080a351c107823f1a6200c42c68ccf224a37e43d682e305e20a143eb8c3900fa128c1cc407b80de300c658802501b2006c65480c1041e1014049807b0d76354c6a385850b4a0f3c9aa911880f7083c1208ccf224a1eb43d287d702d201ec6a38c390b1a0e6401d81e909462372049cc0301d2353203dc20f04a609040b48d31199e351c1788d2a80df300c5e980af018644241fb90df221232c46a9807b042e01ba03dcbd30186437c884828b016e351c1c48cb11aa616145e9802b0126437c88481d30c62333c02691251bf21eb4171876301fe0364108801b1a623c9c17882851872371c01a835324760d541bd8d5f0d1e06f409f807b02721b0c3af40b7a21202dc0698b7907be09448c38c7081cb006c06cc0231abd034e0708bd2819b08f400d40b79962354c2c28bd300564424698822b016e030e0708b78816f34c4658803907be46cc6678df905e2) (ReplayFast.packedGroup 6 0x14b43b540198b9211f495c4017800625fc96b8da514ca11743c84015800645843b88369036e0af440287a10f221b5c42884851e824e4c28b9214801f000c8b0878b0682088425584b9029a14a46d9400d80061f32005d075222e06bc2aa806b092500261e484050951001e5ec919701da2df2002c00303b6077c0044003800e1d6c0028007004200bc011800b008a000c2a2854d004e0c442cb80150571001e003801906ea00340ef8329000a000c00b81cf039a0d0c015807f003602b404f80c100be3e6405d816d0a66367479b80870bda003c700884326b6108c26a84d716ea00b418a86a702fe165c1b0803d1076062448f815106960ac43f48b66803700640038375006500360028007080e3812003c00d000e00141e14007a7663674003837f0582017c3bd4007800e0036002801f01920074006837f002e01fc9d982c121ce00746ce92771cde023c147828b096e059450b80750e1a2822006c37f0192001400686230006077c00d8d9d003a0b04147828b0bda0dea019c005220d007e0648005003e00342168003276620dc8b48ca924fd007e0648005013e3e640018843061e1354016400b83e2016c03b8036800f0c6c002c019006637140e78005226e419406085b5014214cc21b854d00be2df2002c0331b8a5014007802b04c2007c00380230009001e6e28bab06ca475c4504005803e006401981cd0056000c130800b19da03242cd88310a6607d46ec8005000e3adc0d1401f806600ac0018039003e16548fa81f5000a3adc136401f80663714a028261013a00e401d802b051e005c03f8043003d00ee007837f1b8a2f8436f8898807300cc130809d1b8a501400180230072147428f8dc3026244fc01f40398066371401580170032073403f8261013a008c2a6854b043600ec2a286670072008402582990536118427288068097197c7fe85ec807329fc025865f007248ac05280568097131430083e7077a1962021cd590cba358201ec5230e320202019d06b004600cc01e9003267a472a019c017008a008401180430eb6000c2a2804b0066027410d8dbb05aa0b4c08180a7034500ce010802300662eaa025c2070005010e0e68044807f003c54088988077007c3ed8bce80730a9c0df865e806f423c1199108806700dc6dd401b8a7621bc00d86bf0e49006e43788551db90036004800d0033011463b400d80120034846802321cd0036004800d0a76006401c801b1cf6025c004853b001a006401c801b06ae1e0400c86230c36002429d800d0072006c73d8357033e07843539163001e1bec2168621015a0d743488189006643946ce884309ae20ec6a8892302a20b0444f87e312bd00e601080370ff9006e00680090032108c29d90e5075e1d6c0e6884319520cbc649927f0e3208ba00cc86d001300248738019001200fc21688ce80330024006801927d613647028787003500660048053007d002601f80190a7600fc38b803b0e9a1c6c025800d00724234026800904221f6418887ef00da15440e5806502690026026804b0072423400d803f0e2e00ec3a6871b001a002428f81990966010c027813500ca05d2027c3470a4d002601f871b007217f40068717083e35c401d908d0036186c0e08009009e056c10486c4809b00e4846801b007e1c6c02a800c807314ec01f871700761c6c311861b001a32a401c8317009a37dc0278e2503763aec14f404f8672006a026c4e109be146c2ae804f052a071a01cd0d70072072c7f5403b80a200fc38b871b0c46186c025800d05c6018c219804d02b215d424f855d0036083c027803b200617c41028066809f006c18b804f03de08f410f404d807e018c028804d0e2e1c6c006853b0a36435c18b85d322420a9406682a880c7423400d80510bfa013401f87170e36186c025800d0a764fcc19c81e70d8a018c1fe852301460aa2036c4fb09e63f52031c6e3211a006c1548dd701bd0146028804d00961d3401f861b0cb216cc2db800d211a006c19c91fd03a21782028c74d0096013401f861b0cb216cc006805109c215747d1801a80a3003401f84230e2e32a429d85231b0239340d1404d809a00fc38b871b0c46186c025800d0a7619540288ca900c636e414a80d70aba03dc9f1804f0afa1a840d140638e2e32a43a6871b0c3614ec26b84e509c613740e28d8121ae0c540d182d90be1014624083f9001a0144846404d89021d3401f87170c46012c006853b25ae4adc8b882890a96139426e83c108b647fc06b804d21fe13442f3866302a9013665490d703461a842f8403f801a437c02683f909023ca401f806320064b5a031d08f00a3006c14a846109ca1c42026c04d2682423c13b90df001a14ec642801b0ba644841b7805109f64ee42a684d300c61c546c0816d01d21422031c3470a761ca418b815302e6150c80085930b5901460e893b8809b0094025934121be00349dc854d0a96072c6428ca9009a3b1436380a90df603f2026d0df1952423c00d8c85268209dc006927f009a014402ac339062d014629d86bf0e2a360402a83fb0309013686f8ca9211e006c6428277001a14ec02685430b82210439488830dc61e1a026c03f1fea3c6c444404b8c42012a006c04d00c6440429d87251dba0144001820321ce10b4211884321ae155465484fb264a00346e34063809a014437d86f72682)) (q (ReplayFast.packedGroup 6 0xdc406387cb25ae38c484b8010801b3c4c003400b8006001c00487bb03ba002c0e5814f005a3a844e58e71038212ac5a68011031204b429584950299002e001800100121eec4a78197231d001e00180070d32005c00487bb0016000453d8013003226ec1b481b922c2008c3c2801f09f6054c00780150019007e00180011376074448d86cd0286007c743801a803f000c0868117251e053200cc003000e1a640058001003200243dd801305c629ec37981dd0a92246c05982b723320b249f9820f06721e1c8c984e30dae0ccc3df87ab003e1cc431886390c6a008c6e680dd08ca334c2a68c54803f212c4268e210eee4362005c003000e1a64005801912fe00243dd811b1341006623d847508fa0044011906d0035002e001897f00121eec4d080070d320afc72c894e800f000c00b853500121eec023801d0eae3bbc008801b08f20064011801f12fe26840058451129e3c2c03580210d8e099405e8006803f000c00e8011002e006401183f500121eec000852d016a007c53d40238006065200cc0030eae01a419a40178006008c3af801d008e006400b802514da193424480dd1e2e18cc13186b903964e2a012c00300461d7c00e80110012005c4bf8013095614bc3dd81910dda05742e38003092a2c4c068814c8047000c01180110032005c255897f0a5e00243dd81910dda2c7c1d0869900d229b429e80b50829008e00180090f76005c4bf819109561bb400e90190d3100660018009002e29ec25587bb13760da400c86990ebe008c00880251aa212040dc8a6c8047000c4f0897e8033000c00487bb002e29ec4dd897f095600742368010802f00044d080190006005a00cc003000200243dd815713410046001818e8013000c0048699056e0042004c00300220acc00e8a650556008c00c86fb1dde00c400d83d9280a00245384019800600441598023004e26ec4bf80190955009e0018011056625fc00e8a650a5a3cb47768069123602d45368095004e124400d8073010605340608b39011e486413240278006246c41b8be314e239cc0e1402380060044159801d14ca3cb44bf8757095600644dd8111012a00ba00cc0031e5a007412c401180223b3406380328023000c00880010032007453280231376009c5368335005100ce00180110002006400e8a65016a011c01b8eed2222246c536803307ea1fb47be844d00360ed427c84911ace2efa019c0b50ee21f940308ee321d64dec00d80c700ba0e4427c84911c0e3b2a013c1a927dd00660018037002200040118699004e299405a80c10af6288c00c80330ed100a601a84aa804f000c008800100461a6401b802914f60774059857b144600ec53686390072486c24589bb00363bb448d80e3004d00ee0018289096e1394445875e8073000c008800100461a6401b802914f618e46a740378006004400080370072299423d86991dde1b2201cc0290022000400e80030d3211a4089847d07f23ff400d40378006008c0088001006e299400e86990ebe009201bc0030022000401184ab006e00d44dd403780061014234802900220004364846f1e1e29b201ac0030316000456b8a7a8053000c00880010052299401a89bb006e193422a4037800600dc0088001006a26ec0c5802914ca02e4296863100461a648c5857b1046288c7108937106a069c53c833b021a246c947938314e100de0018011000200d44dd818b005229940118a7b006e11ec34c4037800614b429f8001008e193453683f508d6006c77784ab0dce42645819068806b000c00880010052299401a847b08de1a643268a6c806b000c01480c10022000453280b9005e1bec29a866f006a0a3c019d3cd178900be00184ab0c2a31f2014c0030052004400080230af6288c726828f233100a60018023003a004434c80250ebe00042bd8a2303ba044c37d86510caa1b12012cd9d08fa006a011c00300520046001897f004a253c01780110d3226841b381b91322008c4cf800303ba350463493a503a2152c23d847d02a6262423f801a8047000c3848022805f000c4a781dd0e020124796899f0d3248ec92586310eda2642012c0031dda000447488671d9a44446ca80c701aa26444d080110d320c84390871308ea1dc4410899f02d603e497d86750cd6006c9d7805d0b7e0b6c27c830a802300044d08047003a05bc0488989003611e468a8489132200444748eed0252253a008c001134202440b7801b003a262423c8d15091226440af8c0d00e601ac4a78b6909e614c47bc8ecc800b000c016897f000600140168a79000648a434c8ab1005d0016016874d1e1600440c092b3004a165c017801b0a0e000c42b8861000a20243b94011a56600942cb874d0dea3a740088506805f000c3dd802d000600a44bf402d800200b40a48990805b00b4914802f00b2000c34c8001057e006c2398cfb02b600cc8bc925511d209441744033801a17b43f48d4a805f000438480b1131100b6001800103ba267c95985350e9a09ec044402ba2f20032013d2190019008e3af8d408043051441b84f327da1c8c21289b8803f1bcc29f81911b6603043c58add0f05006e00187908033000c90c82c8802f02443af4015800625fc1b486f3031615040dc916114da1f7c3b88015018e005c31887351096213c3cf81b50986132426780190f2236846d383f314ca) (ReplayFast.packedGroup 3 0xc00380050ea21a6400684ab000225fc0048ab10f7500160038005053a008a002c003000225fc00289bb000e110c40a80cf002200746ce86990226006c005891b077e1dc415e802a8017000c0af82ca800b000c000897f001a12ac00487bb0322001c00281491b3a008c008846f07ea502c91483968003000c0098699001a12ac00782bf004611d48cc82c90006000400487bb0016003425580130d32001c47482bf0e16253c98b82010196068475680410299004e91480068017000c003800b24521a62005c0030016008c00684ab001f000c00487bb0002001c0a4894f06c6065c32b82bf22da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28726 : (runProg 6 (evenMask 217) (s28726,get4 s28726 0) p28726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h60 h64 h72 h78 h87 h91 h94 h95 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28726 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R Z5387 u60 60) u124 124),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u109 Z1931 109),(R (R Z7139 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z181,Z4518,Z181,Z181⟩,⟨(R u22 Z1114 22),Z5792,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u112 Z2077 112),(R Z7389 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,Z2879⟩,⟨⟨(R u1 Z414 1),(R (R Z4949 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z6454,Z1341,Z1341⟩,⟨(R u45 Z2299 45),(R (R Z7657 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z614,(R Z5156 u78 78),Z614,Z614⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z6868 u64 64),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u49 Z2523 49),Z3418⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z999,Z5611,Z999,Z999⟩,⟨Z1976,(R Z7226 u64 64),Z1976,Z1976⟩,Z2774⟩,⟨⟨(R u65 Z227 65),Z4636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5832 u60 60) u124 124),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7435 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z481,Z5023,Z481,Z481⟩,⟨(R (R u91 Z1409 91) u95 95),(R (R (R Z6598 u30 30) u64 64) u94 94),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u109 Z2327 109),(R (R Z7688 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3205⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1771,(R Z6930 u16 16),Z1771,Z1771⟩,(R u113 Z2558 113),Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,(R (R Z5714 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1995,(R (R Z7271 u64 64) u95 95),Z1995,Z1995⟩,Z2816⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (R Z4711 u60 60) u124 124),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u87 Z1232 87),(R (R Z5860 u60 60) u124 124),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2213 43),Z7507,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2982⟩,⟨⟨(R u43 Z516 43),(R (R Z5054 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1447 91),Z6745,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3248⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R (R Z5282 u60 60) u124 124),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u107 Z1827 107),Z6978,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2634,Z3589⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z4150 u78 78),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1040,Z5761,Z1040,Z1040⟩,⟨(R Z2044 u111 111),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2844⟩,⟨⟨(R u8 Z354 8),(R Z4912 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1305,Z6073,Z1305,Z1305⟩,⟨(R u107 Z2234 107),(R (R Z7598 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z573,(R Z5117 u78 78),Z573,Z573⟩,⟨(R Z1518 u95 95),(R Z6805 u64 64),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u113 Z2506 113),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5346,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,Z7023,Z1879,Z1879⟩,Z2670,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R (R Z5400 u60 60) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1955,Z7155,Z1955,Z1955⟩,(R u22 Z2743 22)⟩,⟨⟨(R Z188 u72 72),(R (R Z4544 u60 60) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R u22 Z1121 22) u30 30),Z5800,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u112 Z2083 112),Z7405,(R u112 Z2083 112),(R u112 Z2083 112)⟩,Z2883⟩,⟨⟨(R u65 Z449 65),Z4984,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1348,Z6486,Z1348,Z1348⟩,⟨(R u45 Z2310 45),Z7668,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩,⟨⟨Z618,(R (R (R Z5169 u60 60) u78 78) u124 124),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6883 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2530 49),Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,(R (R Z5622 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1983,Z7234,Z1983,Z1983⟩,(R Z2783 u86 86)⟩,⟨⟨(R u65 Z239 65),(R (R Z4640 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1200 87) u95 95),Z5837,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2177,(R (R (R Z7453 u30 30) u94 94) u95 95),Z2177,Z2177⟩,Z2952⟩,⟨⟨Z495,(R (R Z5033 u60 60) u124 124),Z495,Z495⟩,⟨Z1413,Z6658,Z1413,Z1413⟩,⟨(R u45 Z2336 45),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5205 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1776,(R (R Z6937 u30 30) u94 94),Z1776,Z1776⟩,(R u49 Z2588 49),Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1028,Z5731,Z1028,Z1028⟩,⟨Z2012,(R Z7292 u64 64),Z2012,Z2012⟩,Z2821⟩,⟨⟨(R u8 Z302 8),(R (R Z4721 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5870 u60 60) u124 124),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2218 43),(R Z7530 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2992⟩,⟨⟨(R u43 Z530 43),(R Z5065 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1465 u124 124),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u112 Z2479 112),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(R (R Z3262 u95 95) u111 111)⟩,⟨⟨Z809,Z5290,Z809,Z809⟩,⟨Z1837,(R (R Z6992 u30 30) u94 94),Z1837,Z1837⟩,Z2647,Z3614⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u87 Z1082 87),Z5767,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),Z2049,Z2049⟩,Z2852⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1311,Z6086,Z1311,Z1311⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7602 u30 30) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z588 u16 16),(R Z5138 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1588,(R Z6828 u64 64),Z1588,Z1588⟩,⟨(R u113 Z2510 113),(R (R Z7807 u64 64) u95 95),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3326⟩,⟨⟨Z907,(R (R Z5370 u60 60) u124 124),Z907,Z907⟩,⟨Z1885,(R Z7033 u64 64),Z1885,Z1885⟩,Z2677,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,(R (R Z5412 u60 60) u124 124),Z990,Z990⟩,⟨Z1965,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1965,Z1965⟩,Z2751⟩,⟨⟨(R Z193 u72 72),Z4576,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1180 87),Z5812,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u112 Z2092 112),(R (R Z7414 u30 30) u94 94),(R u112 Z2092 112),(R u112 Z2092 112)⟩,Z2888⟩,⟨⟨Z465,Z5008,Z465,Z465⟩,⟨(R Z1355 u94 94),(R (R Z6574 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2315 109),Z7674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,Z6895,Z1731,Z1731⟩,(R u113 Z2550 113),Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,Z5636,Z1007,Z1007⟩,⟨Z1987,Z7255,Z1987,Z1987⟩,Z2787⟩,⟨⟨(R u8 Z258 8),(R (R Z4663 u60 60) u124 124),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u22 Z1214 22),Z5842,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2198,(R (R Z7457 u30 30) u94 94),Z2198,Z2198⟩,Z2965⟩,⟨⟨Z505,(R (R Z5039 u60 60) u124 124),Z505,Z505⟩,⟨Z1430,(R Z6715 u16 16),Z1430,Z1430⟩,⟨(R u112 (R u109 Z2356 109) 112),(R (R Z7737 u30 30) u94 94),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,(R Z3232 u64 64)⟩,⟨⟨Z724,Z5262,Z724,Z724⟩,⟨Z1781,(R (R Z6950 u30 30) u94 94),Z1781,Z1781⟩,(R u113 Z2605 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,(R (R Z5750 u60 60) u124 124),Z1032,Z1032⟩,⟨Z2021,(R Z7302 u16 16),Z2021,Z2021⟩,(R u87 Z2829 87)⟩,⟨⟨Z315,(R (R Z4725 u60 60) u124 124),Z315,Z315⟩,⟨(R u91 Z1281 91),(R (R Z5994 u30 30) u94 94),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2224 43),(R (R Z7537 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z547 107),(R Z5071 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),Z6779,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u112 (R Z2483 u111 111) 112),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u112 (R Z2483 u111 111) 112),(R u112 (R Z2483 u111 111) 112)⟩,(R u112 Z3298 112)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z5300 u60 60) u124 124),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1856,(R (R Z7004 u30 30) u94 94),Z1856,Z1856⟩,(R Z2652 u60 60),Z3618⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4243 u60 60) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u22 Z1098 22),(R (R Z5776 u60 60) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2055,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2055,Z2055⟩,(R Z2862 u64 64)⟩,⟨⟨(R u8 Z369 8),Z4933,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1321,(R (R Z6134 u30 30) u94 94),Z1321,Z1321⟩,⟨(R u43 Z2251 43),(R Z7632 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3119 45)⟩,⟨⟨Z599,(R Z5146 u78 78),Z599,Z599⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6847 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),Z7833,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3392⟩,⟨⟨(R Z930 u86 86),Z5376,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1889,(R Z7064 u16 16),Z1889,Z1889⟩,(R u49 Z2687 49),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,(R (R Z5605 u60 60) u124 124),Z995,Z995⟩,⟨Z1969,(R Z7186 u16 16),Z1969,Z1969⟩,Z2763⟩,⟨⟨(R u1 Z206 1),Z4600,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),(R (R Z5820 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7428,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨Z475,Z5015,Z475,Z475⟩,⟨(R u91 Z1388 91),(R (R Z6586 u30 30) u94 94),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2323 109),Z7679,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3189⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R Z6920 u16 16),Z1756,Z1756⟩,(R u113 Z2554 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z5651 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1991,(R (R Z7261 u30 30) u94 94),Z1991,Z1991⟩,Z2795⟩,⟨⟨(R u22 Z267 22),(R (R Z4684 u60 60) u124 124),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u8 Z1218 8),(R (R Z5851 u60 60) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2204,Z7474,Z2204,Z2204⟩,Z2971⟩,⟨⟨Z509,Z5046,Z509,Z509⟩,⟨(R u91 Z1441 91),(R Z6730 u64 64),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2361 109),(R (R (R Z7769 u30 30) u94 94) u95 95),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩,⟨⟨(R Z749 u16 16),Z5273,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),Z6967,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2616 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4109 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,Z5755,Z1036,Z1036⟩,⟨Z2034,(R Z7316 u16 16),Z2034,Z2034⟩,Z2834⟩,⟨⟨(R u87 Z343 87),(R Z4904 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1287,Z6054,Z1287,Z1287⟩,⟨(R u107 Z2229 107),Z7574,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u107 Z556 107),(R Z5081 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z6792 u64 64),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u49 Z2490 49),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3305⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5308,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R (R (R Z7008 u30 30) u64 64) u94 94),Z1867,Z1867⟩,Z2661,Z3637⟩⟩,⟨⟨⟨Z165,(R (R Z4457 u60 60) u124 124),Z165,Z165⟩,⟨(R u22 Z1105 22),(R (R Z5786 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u8 Z2062 8),(R (R Z7374 u16 16) u95 95),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2867⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4939,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1333 u30 30),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z7653 u30 30) u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R u109 Z3139 109)⟩,⟨⟨Z608,(R Z5150 u78 78),Z608,Z608⟩,⟨Z1670,(R (R Z6852 u30 30) u94 94),Z1670,Z1670⟩,⟨(R u113 Z2518 113),(R Z7847 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3397⟩,⟨⟨(R Z934 u86 86),Z5381,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1918 109),(R (R Z7098 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z968 87),Z5393,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1939,(R (R Z7141 u30 30) u94 94),Z1939,Z1939⟩,(R u113 Z2725 113)⟩,⟨⟨Z182,(R (R Z4541 u60 60) u124 124),Z182,Z182⟩,⟨(R (R u22 Z1116 22) u30 30),(R (R Z5793 u60 60) u124 124),(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2078,(R Z7392 u16 16),Z2078,Z2078⟩,Z2880⟩,⟨⟨(R u65 Z434 65),Z4981,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R (R Z6457 u30 30) u94 94),Z1342,Z1342⟩,⟨(R u45 Z2300 45),(R (R Z7658 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z615,(R Z5159 u78 78),Z615,Z615⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z6873 u64 64),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,(R u49 Z2525 49),Z3424⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R (R Z5614 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1979,(R (R Z7229 u30 30) u94 94),Z1979,Z1979⟩,Z2777⟩,⟨⟨(R u65 Z231 65),(R (R Z4637 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1197 87),Z5834,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2155,(R (R Z7444 u30 30) u94 94),Z2155,Z2155⟩,(R u113 Z2937 113)⟩,⟨⟨Z483,Z5025,Z483,Z483⟩,⟨(R u91 Z1410 91),Z6630,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (R Z7697 u30 30) u94 94) u95 95),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z665 u78 78),(R Z5192 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1772,(R (R Z6931 u16 16) u64 64),Z1772,Z1772⟩,Z2574,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5715,Z1023,Z1023⟩,⟨Z1996,(R Z7277 u64 64),Z1996,Z1996⟩,(R u87 Z2817 87)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4712 u60 60) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1234 87),(R (R Z5861 u60 60) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2214 43),Z7508,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2989⟩,⟨⟨(R u43 Z519 43),(R (R Z5055 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1450,(R (R Z6755 u30 30) u94 94),Z1450,Z1450⟩,⟨(R u112 Z2476 112),(R (R Z7776 u30 30) u94 94),(R u112 Z2476 112),(R u112 Z2476 112)⟩,(R Z3258 u111 111)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z5283,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u107 Z1828 107),Z6979,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2635,Z3591⟩⟩,⟨⟨⟨Z149,(R Z4158 u78 78),Z149,Z149⟩,⟨Z1041,Z5764,Z1041,Z1041⟩,⟨(R Z2046 u111 111),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2846⟩,⟨⟨(R u8 Z356 8),(R Z4913 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1307,Z6074,Z1307,Z1307⟩,⟨(R u107 Z2238 107),(R (R Z7599 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z579,(R Z5118 u78 78),Z579,Z579⟩,⟨Z1575,(R (R Z6809 u30 30) u94 94),Z1575,Z1575⟩,⟨(R u113 Z2507 113),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩,⟨⟨Z883,(R (R Z5349 u60 60) u124 124),Z883,Z883⟩,⟨Z1881,(R Z7026 u64 64),Z1881,Z1881⟩,Z2673,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z5404,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1956,Z7160,Z1956,Z1956⟩,Z2748⟩,⟨⟨(R Z189 u72 72),Z4558,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1175 87),(R (R Z5804 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u112 Z2086 112),Z7406,(R u112 Z2086 112),(R u112 Z2086 112)⟩,Z2884⟩,⟨⟨Z455,Z4987,Z455,Z455⟩,⟨Z1349,(R (R Z6498 u30 30) u94 94),Z1349,Z1349⟩,⟨(R u45 Z2311 45),Z7669,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z5170 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6885 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R (R Z5629 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1984,(R Z7237 u64 64),Z1984,Z1984⟩,(R Z2784 u86 86)⟩,⟨⟨Z244,Z4644,Z244,Z244⟩,⟨Z1201,Z5839,Z1201,Z1201⟩,⟨Z2178,(R (R Z7454 u30 30) u94 94),Z2178,Z2178⟩,Z2953⟩,⟨⟨Z499,Z5034,Z499,Z499⟩,⟨Z1424,Z6694,Z1424,Z1424⟩,⟨(R u45 Z2337 45),(R (R (R Z7733 u30 30) u94 94) u95 95),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5241,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1778,Z6942,Z1778,Z1778⟩,(R u113 Z2602 113),Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R (R Z5735 u60 60) u124 124),Z1029,Z1029⟩,⟨Z2017,(R Z7293 u16 16),Z2017,Z2017⟩,(R u87 Z2822 87)⟩,⟨⟨(R u8 Z304 8),(R (R Z4722 u60 60) u124 124),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1254,Z5871,Z1254,Z1254⟩,⟨(R u43 Z2221 43),(R (R Z7532 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z533 u27 27),(R Z5067 u78 78),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1466,(R Z6775 u16 16),Z1466,Z1466⟩,⟨(R u112 Z2480 112),(R (R Z7782 u30 30) u94 94),(R u112 Z2480 112),(R u112 Z2480 112)⟩,(R (R Z3263 u95 95) u111 111)⟩,⟨⟨(R u112 Z810 112),Z5292,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1849,(R (R (R Z7001 u30 30) u94 94) u95 95),Z1849,Z1849⟩,(R Z2649 u60 60),Z3615⟩⟩,⟨⟨⟨(R u8 Z153 8),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u87 Z1083 87),Z5770,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2050,Z2050⟩,Z2853⟩,⟨⟨(R u8 Z363 8),Z4924,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1315,Z6094,Z1315,Z1315⟩,⟨Z2242,(R (R Z7603 u30 30) u94 94),Z2242,Z2242⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z590 u16 16),(R Z5140 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,(R (R Z6830 u30 30) u94 94),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R Z7816 u64 64) u95 95),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3327⟩,⟨⟨Z923,Z5372,Z923,Z923⟩,⟨Z1886,(R Z7035 u64 64),Z1886,Z1886⟩,(R Z2678 u124 124),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,Z5413,Z991,Z991⟩,⟨Z1966,(R Z7183 u16 16),Z1966,Z1966⟩,(R u22 Z2752 22)⟩,⟨⟨(R u1 Z195 1),(R (R Z4578 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1181 87),(R (R Z5814 u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2098 u72 72),Z7419,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2889⟩,⟨⟨Z470,(R (R Z5009 u60 60) u124 124),Z470,Z470⟩,⟨(R Z1356 u94 94),(R (R Z6577 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2316 109),Z7675,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z5176 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,Z6898,Z1742,Z1742⟩,(R u113 Z2551 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R (R Z5640 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1988,(R (R (R Z7257 u30 30) u94 94) u95 95),Z1988,Z1988⟩,Z2789⟩,⟨⟨(R u22 (R u8 Z261 8) 22),(R (R Z4664 u60 60) u124 124),(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R (R Z5847 u60 60) u124 124),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2201,(R (R Z7458 u30 30) u94 94),Z2201,Z2201⟩,Z2966⟩,⟨⟨(R Z506 u78 78),Z5043,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1435 u27 27) u60 60),Z6719,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z7739 u30 30) u94 94),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5265 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z6958 u64 64),Z1782,Z1782⟩,(R u113 Z2612 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3962 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,(R (R Z5751 u60 60) u124 124),Z1033,Z1033⟩,⟨Z2022,(R Z7310 u16 16),Z2022,Z2022⟩,(R u87 Z2831 87)⟩,⟨⟨Z318,(R (R Z4726 u60 60) u124 124),Z318,Z318⟩,⟨(R u91 Z1283 91),Z6033,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2225 43),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2997⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z5072 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1509,Z6781,Z1509,Z1509⟩,⟨(R u112 (R Z2484 u111 111) 112),(R (R Z7787 u30 30) u94 94),(R u112 (R Z2484 u111 111) 112),(R u112 (R Z2484 u111 111) 112)⟩,Z3299⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5301,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,(R (R Z7005 u30 30) u94 94),Z1858,Z1858⟩,(R Z2653 u60 60),Z3620⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4244 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u22 Z1099 22),Z5777,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u8 Z2056 8),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u8 Z372 8),(R (R Z4934 u60 60) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1322,Z6186,Z1322,Z1322⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z7643 u30 30) u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u45 Z3121 45)⟩,⟨⟨Z602,(R Z5147 u78 78),Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6849 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),Z7834,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3393⟩,⟨⟨(R Z931 u86 86),Z5378,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1890,(R Z7065 u16 16),Z1890,Z1890⟩,(R u49 Z2694 49),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,Z5608,Z996,Z996⟩,⟨Z1972,(R (R Z7193 u30 30) u94 94),Z1972,Z1972⟩,Z2768⟩,⟨⟨(R u65 Z221 65),(R (R Z4610 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),Z5821,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7429,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z476,(R (R Z5018 u60 60) u124 124),Z476,Z476⟩,⟨(R u91 Z1395 91),(R (R Z6590 u30 30) u94 94),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2324 109),Z7680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3195⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1768,Z1768⟩,(R u113 Z2555 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z5709,Z1019,Z1019⟩,⟨Z1992,(R (R Z7262 u30 30) u94 94),Z1992,Z1992⟩,Z2801⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4688,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1219,Z5852,Z1219,Z1219⟩,⟨Z2205,(R Z7482 u64 64),Z2205,Z2205⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z510 u78 78),(R (R Z5051 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1442 91),(R Z6732 u16 16),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2363 109),(R (R (R Z7770 u30 30) u94 94) u95 95),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3238⟩,⟨⟨Z752,(R (R Z5274 u60 60) u124 124),Z752,Z752⟩,⟨(R u107 Z1815 107),(R Z6970 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3560⟩⟩,⟨⟨⟨Z139,(R (R Z4110 u60 60) u124 124),Z139,Z139⟩,⟨Z1037,Z5757,Z1037,Z1037⟩,⟨Z2035,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2035,Z2035⟩,Z2840⟩,⟨⟨(R u87 Z345 87),(R Z4905 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1292 91),Z6062,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u107 Z2230 107),(R (R Z7579 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5082 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R Z1515 u94 94) u95 95),Z6794,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u49 Z2492 49),(R (R Z7791 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u112 Z3306 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1870,(R (R Z7015 u64 64) u95 95),Z1870,Z1870⟩,Z2664,Z3639⟩⟩,⟨⟨⟨Z175,(R (R Z4458 u60 60) u124 124),Z175,Z175⟩,⟨(R u22 Z1107 22),(R (R Z5787 u60 60) u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u8 Z2065 8),(R Z7377 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2868⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4942,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1335,(R (R Z6314 u30 30) u94 94),Z1335,Z1335⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z7654 u30 30) u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R u109 Z3141 109)⟩,⟨⟨Z610,(R Z5151 u78 78),Z610,Z610⟩,⟨Z1671,(R (R Z6854 u30 30) u94 94),Z1671,Z1671⟩,⟨(R u113 Z2519 113),(R Z7848 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5382,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),(R (R Z7109 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z969 87),(R (R Z5394 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1943,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1943,Z1943⟩,(R u113 Z2726 113)⟩,⟨⟨Z183,(R (R Z4542 u60 60) u124 124),Z183,Z183⟩,⟨(R (R u22 Z1117 22) u30 30),Z5798,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R u112 Z2080 112),Z7399,(R u112 Z2080 112),(R u112 Z2080 112)⟩,Z2881⟩,⟨⟨(R u65 Z437 65),Z4982,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z6458 u30 30) u94 94),Z1343,Z1343⟩,⟨(R u45 Z2301 45),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z616,(R (R (R Z5162 u60 60) u78 78) u124 124),Z616,Z616⟩,⟨(R Z1677 u94 94),(R Z6877 u64 64),(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u49 Z2526 49),Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5615,Z1001,Z1001⟩,⟨Z1981,Z7232,Z1981,Z1981⟩,Z2781⟩,⟨⟨(R u65 Z232 65),(R (R Z4638 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5835 u60 60) u124 124),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2171,Z7448,Z2171,Z2171⟩,Z2942⟩,⟨⟨Z488,(R (R Z5026 u60 60) u124 124),Z488,Z488⟩,⟨(R (R u91 Z1411 91) u95 95),Z6638,(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u45 Z2334 45),(R (R Z7701 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5198,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1774,Z6933,Z1774,Z1774⟩,(R u49 Z2576 49),Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,(R (R Z5722 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1999,(R Z7282 u64 64),Z1999,Z1999⟩,Z2819⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z4714,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u87 Z1236 87),Z5862,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2216 43),(R (R Z7522 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2990⟩,⟨⟨(R u43 Z521 43),(R Z5057 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1451,Z6758,Z1451,Z1451⟩,⟨(R u112 Z2477 112),(R (R Z7777 u30 30) u94 94),(R u112 Z2477 112),(R u112 Z2477 112)⟩,(R (R Z3260 u95 95) u111 111)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z5288,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u107 Z1830 107),(R Z6981 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2640,Z3595⟩⟩,⟨⟨⟨Z150,(R (R (R Z4177 u60 60) u78 78) u124 124),Z150,Z150⟩,⟨Z1042,(R (R Z5765 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z2047 u111 111),(R Z7357 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2847⟩,⟨⟨(R u8 Z357 8),(R Z4914 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1309,Z6078,Z1309,Z1309⟩,⟨(R u107 Z2239 107),(R (R Z7600 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3105⟩,⟨⟨(R Z586 u16 16),(R Z5119 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1576,(R (R Z6820 u30 30) u94 94),Z1576,Z1576⟩,⟨(R u113 Z2508 113),(R (R Z7802 u64 64) u95 95),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3322⟩,⟨⟨(R u22 Z894 22),Z5350,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1882,(R Z7030 u64 64),Z1882,Z1882⟩,(R Z2675 u124 124),Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z5405 u60 60) u124 124),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1959,Z7164,Z1959,Z1959⟩,(R u22 Z2749 22)⟩,⟨⟨(R Z190 u72 72),Z4560,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1177 87),Z5806,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2087,(R Z7410 u64 64),Z2087,Z2087⟩,Z2885⟩,⟨⟨Z459,(R (R Z4988 u60 60) u124 124),Z459,Z459⟩,⟨Z1353,(R (R Z6534 u30 30) u94 94),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z7672 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),(R Z5171 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6889,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3452⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3842,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z5632,Z1005,Z1005⟩,⟨Z1985,(R (R Z7239 u30 30) u94 94),Z1985,Z1985⟩,(R Z2785 u86 86)⟩,⟨⟨Z247,(R (R Z4661 u60 60) u124 124),Z247,Z247⟩,⟨(R u22 Z1212 22),(R (R Z5840 u60 60) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2180,(R (R Z7455 u30 30) u94 94),Z2180,Z2180⟩,Z2963⟩,⟨⟨Z500,Z5036,Z500,Z500⟩,⟨Z1425,(R Z6698 u64 64),Z1425,Z1425⟩,⟨(R u45 Z2338 45),(R (R Z7735 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3211⟩,⟨⟨(R Z696 u30 30),Z5243,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1779,(R Z6945 u64 64),Z1779,Z1779⟩,(R u113 Z2603 113),Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,(R (R Z5740 u60 60) u124 124),Z1030,Z1030⟩,⟨Z2018,(R Z7297 u16 16),Z2018,Z2018⟩,(R u87 Z2823 87)⟩,⟨⟨(R u8 Z307 8),(R (R Z4723 u60 60) u124 124),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1276 u27 27),(R (R Z5872 u60 60) u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2222 43),(R (R Z7533 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z542 107),(R Z5069 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R Z6776 u16 16),Z1477,Z1477⟩,⟨(R u112 Z2481 112),(R (R Z7783 u30 30) u94 94),(R u112 Z2481 112),(R u112 Z2481 112)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u112 Z813 112),(R (R Z5295 u60 60) u124 124),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1850,(R (R Z7002 u30 30) u94 94),Z1850,Z1850⟩,(R Z2650 u60 60),Z3616⟩⟩,⟨⟨⟨Z155,(R (R Z4241 u60 60) u124 124),Z155,Z155⟩,⟨(R Z1093 u86 86),(R (R Z5771 u60 60) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2052,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2052,Z2052⟩,Z2856⟩,⟨⟨(R u8 Z365 8),Z4929,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1316,(R Z6097 u64 64),Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z591 u16 16),(R Z5142 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,(R (R Z6839 u30 30) u94 94),Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R Z7822 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨Z924,Z5373,Z924,Z924⟩,⟨Z1887,(R Z7036 u64 64),Z1887,Z1887⟩,(R Z2679 u124 124),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5415 u60 60) u124 124),Z992,Z992⟩,⟨Z1967,(R Z7184 u16 16),Z1967,Z1967⟩,(R u22 Z2754 22)⟩,⟨⟨(R u1 Z200 1),(R (R Z4580 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1184 87),(R (R Z5815 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7424,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2890⟩,⟨⟨Z471,Z5012,Z471,Z471⟩,⟨(R Z1358 u94 94),(R (R Z6578 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2317 109),(R Z7677 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3185⟩,⟨⟨(R u45 Z633 45),(R Z5177 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1754,(R Z6900 u64 64),Z1754,Z1754⟩,(R u113 Z2552 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R (R Z5647 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1989,(R (R Z7259 u30 30) u94 94),Z1989,Z1989⟩,Z2792⟩,⟨⟨(R u8 Z262 8),(R (R Z4681 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u22 Z1216 22),Z5848,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2202,(R (R Z7459 u30 30) u94 94),Z2202,Z2202⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z507 u78 78),(R (R Z5044 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z6722 u30 30) u94 94),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z747 u16 16),Z5267,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z6959,Z1784,Z1784⟩,(R u113 Z2613 113),Z3531⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,Z5753,Z1034,Z1034⟩,⟨Z2028,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2028,Z2028⟩,(R u87 Z2832 87)⟩,⟨⟨(R u87 Z340 87),(R (R Z4727 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1284 91),Z6034,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u107 Z2226 107),Z7552,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z551 107),(R Z5075 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1510,(R (R Z6784 u30 30) u94 94),Z1510,Z1510⟩,⟨(R u112 (R Z2485 u111 111) 112),(R (R Z7788 u30 30) u94 94),(R u112 (R Z2485 u111 111) 112),(R u112 (R Z2485 u111 111) 112)⟩,(R u112 Z3300 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5302,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R (R Z7006 u30 30) u94 94),Z1859,Z1859⟩,(R Z2654 u60 60),Z3632⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4270,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u22 Z1101 22),(R (R Z5783 u60 60) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u8 Z2059 8),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4935,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1323,(R (R Z6198 u30 30) u94 94),Z1323,Z1323⟩,⟨(R u107 Z2270 107),Z7647,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z603,(R Z5148 u78 78),Z603,Z603⟩,⟨Z1668,(R (R Z6850 u30 30) u94 94),Z1668,Z1668⟩,⟨(R u113 Z2516 113),Z7837,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3394⟩,⟨⟨(R Z932 u86 86),(R (R Z5379 u60 60) u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u45 Z1892 45),(R (R Z7073 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2708 113),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,Z5609,Z997,Z997⟩,⟨Z1973,(R (R Z7206 u30 30) u94 94),Z1973,Z1973⟩,Z2771⟩,⟨⟨(R u65 Z225 65),(R (R Z4612 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1193 87),(R (R Z5825 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7430,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z477,Z5019,Z477,Z477⟩,⟨(R (R u91 Z1407 91) u95 95),(R (R Z6594 u30 30) u94 94),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u109 Z2325 109),(R Z7681 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3198⟩,⟨⟨(R u109 Z660 109),(R Z5188 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,(R Z6926 u16 16),Z1769,Z1769⟩,(R u113 Z2556 113),Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1020,Z5710,Z1020,Z1020⟩,⟨Z1993,(R (R Z7263 u30 30) u94 94),Z1993,Z1993⟩,Z2804⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4709 u60 60) u124 124),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u8 Z1220 8),(R (R Z5857 u60 60) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2206,(R (R Z7503 u30 30) u94 94),Z2206,Z2206⟩,Z2978⟩,⟨⟨(R Z511 u78 78),Z5052,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1444 91),Z6736,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3239⟩,⟨⟨Z755,Z5275,Z755,Z755⟩,⟨(R u107 Z1818 107),(R (R Z6973 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626,Z3566⟩⟩,⟨⟨⟨Z141,(R (R Z4111 u60 60) u124 124),Z141,Z141⟩,⟨Z1038,(R (R Z5758 u60 60) u124 124),Z1038,Z1038⟩,⟨Z2041,(R (R (R Z7334 u16 16) u30 30) u94 94),Z2041,Z2041⟩,Z2841⟩,⟨⟨(R u87 Z346 87),(R Z4910 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1293 91),(R (R Z6065 u30 30) u94 94),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u107 Z2232 107),(R (R Z7588 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5084 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z6797 u30 30) u94 94),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u49 Z2496 49),(R (R Z7792 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u112 Z3310 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5311 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,Z7018,Z1875,Z1875⟩,Z2666,Z3641⟩⟩,⟨⟨⟨Z176,(R (R Z4459 u60 60) u124 124),Z176,Z176⟩,⟨(R u22 Z1108 22),Z5788,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u8 Z2068 8),(R Z7380 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2875⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4943,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1336,(R (R Z6366 u30 30) u94 94),Z1336,Z1336⟩,⟨(R u107 Z2277 107),(R (R Z7655 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z612,(R Z5153 u78 78),Z612,Z612⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R (R Z6855 u30 30) u64 64) u94 94),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2521 113),(R Z7851 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3412⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5384,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1925 109),Z7112,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z5395,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1950,(R (R Z7151 u64 64) u95 95),Z1950,Z1950⟩,Z2734⟩,⟨⟨Z187,(R (R Z4543 u60 60) u124 124),Z187,Z187⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z5799 u60 60) u124 124),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2081,(R (R Z7402 u30 30) u94 94),Z2081,Z2081⟩,Z2882⟩,⟨⟨(R u65 Z440 65),Z4983,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z6469,Z1347,Z1347⟩,⟨(R u45 Z2309 45),(R (R Z7666 u64 64) u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3153⟩,⟨⟨Z617,(R Z5168 u78 78),Z617,Z617⟩,⟨Z1678,(R Z6882 u64 64),Z1678,Z1678⟩,(R u49 Z2528 49),Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,Z5619,Z1002,Z1002⟩,⟨Z1982,Z7233,Z1982,Z1982⟩,(R Z2782 u86 86)⟩,⟨⟨(R u65 Z237 65),(R (R Z4639 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5836 u60 60) u124 124),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2175,(R Z7452 u64 64),Z2175,Z2175⟩,Z2946⟩,⟨⟨Z489,Z5032,Z489,Z489⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z6650 u64 64),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u45 Z2335 45),(R (R Z7703 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z693 u16 16),Z5202,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,Z6934,Z1775,Z1775⟩,(R u49 Z2579 49),Z3493⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z1027,(R (R Z5729 u60 60) u124 124),Z1027,Z1027⟩,⟨Z2006,Z7288,Z2006,Z2006⟩,(R u87 Z2820 87)⟩,⟨⟨Z300,Z4716,Z300,Z300⟩,⟨Z1245,(R (R Z5869 u60 60) u124 124),Z1245,Z1245⟩,⟨(R u43 Z2217 43),Z7526,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2991⟩,⟨⟨(R u43 Z525 43),(R Z5063 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1453,(R Z6763 u64 64),Z1453,Z1453⟩,⟨(R u112 Z2478 112),(R (R Z7778 u30 30) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(R (R Z3261 u95 95) u111 111)⟩,⟨⟨(R (R Z776 u95 95) u111 111),(R (R Z5289 u60 60) u124 124),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1833,(R (R Z6983 u30 30) u94 94),Z1833,Z1833⟩,Z2641,Z3613⟩⟩,⟨⟨⟨Z151,(R (R (R Z4178 u60 60) u78 78) u124 124),Z151,Z151⟩,⟨(R Z1068 u23 23),Z5766,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2048 u111 111),(R Z7358 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2850⟩,⟨⟨(R u8 Z359 8),(R Z4915 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1310,Z6085,Z1310,Z1310⟩,⟨(R u107 Z2240 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5124 u60 60) u78 78) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,Z6824,Z1582,Z1582⟩,⟨(R u113 Z2509 113),(R Z7805 u95 95),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3325⟩,⟨⟨(R u22 Z895 22),Z5363,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1884,Z7032,Z1884,Z1884⟩,(R Z2676 u124 124),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5406,Z989,Z989⟩,⟨Z1962,(R Z7176 u16 16),Z1962,Z1962⟩,(R u22 Z2750 22)⟩,⟨⟨(R Z192 u72 72),Z4574,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1178 87),(R (R Z5811 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u112 Z2089 112),Z7411,(R u112 Z2089 112),(R u112 Z2089 112)⟩,Z2886⟩,⟨⟨Z460,Z5006,Z460,Z460⟩,⟨(R Z1354 u94 94),Z6554,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2314 109),Z7673,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z627 45),(R Z5172 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6892 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R (R Z5635 u60 60) u124 124),Z1006,Z1006⟩,⟨Z1986,(R (R Z7248 u30 30) u94 94),Z1986,Z1986⟩,(R Z2786 u86 86)⟩,⟨⟨(R u8 Z249 8),(R (R Z4662 u60 60) u124 124),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5841,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2195,(R (R Z7456 u30 30) u94 94),Z2195,Z2195⟩,Z2964⟩,⟨⟨Z501,Z5038,Z501,Z501⟩,⟨Z1427,Z6713,Z1427,Z1427⟩,⟨(R u45 Z2339 45),(R (R Z7736 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3226⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5244 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,Z6949,Z1780,Z1780⟩,(R u113 Z2604 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R Z5747 u60 60) u124 124),Z1031,Z1031⟩,⟨Z2020,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2020,Z2020⟩,(R u87 Z2828 87)⟩,⟨⟨(R u8 Z309 8),(R (R Z4724 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1278 u27 27),Z5953,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2223 43),(R (R Z7535 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1489 u30 30),(R (R Z6778 u16 16) u64 64),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R Z7784 u30 30) u94 94),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3294⟩,⟨⟨(R u112 Z822 112),Z5299,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1853,(R (R Z7003 u30 30) u94 94),Z1853,Z1853⟩,Z2651,Z3617⟩⟩,⟨⟨⟨Z156,(R (R Z4242 u60 60) u124 124),Z156,Z156⟩,⟨(R u22 Z1096 22),Z5772,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u8 Z2053 8),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2859⟩,⟨⟨(R u8 Z366 8),Z4931,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1317,(R Z6098 u64 64),Z1317,Z1317⟩,⟨(R u43 Z2246 43),(R Z7617 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z592,(R (R (R Z5145 u60 60) u78 78) u124 124),Z592,Z592⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6843,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7831 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨Z929,Z5374,Z929,Z929⟩,⟨Z1888,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1888,Z1888⟩,(R Z2680 u124 124),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R (R Z5416 u60 60) u124 124),Z993,Z993⟩,⟨Z1968,(R Z7185 u16 16),Z1968,Z1968⟩,Z2762⟩,⟨⟨(R u1 Z201 1),Z4584,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1186 87),Z5819,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7425 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2891⟩,⟨⟨Z472,Z5014,Z472,Z472⟩,⟨(R Z1359 u94 94),(R (R Z6582 u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2322 109),Z7678,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3186⟩,⟨⟨(R u45 Z634 45),(R Z5179 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,(R (R Z6908 u30 30) u94 94),Z1755,Z1755⟩,(R u113 Z2553 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,(R (R Z5650 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1990,(R (R Z7260 u30 30) u94 94),Z1990,Z1990⟩,Z2793⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4683 u60 60) u124 124),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R (R Z5850 u60 60) u124 124),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2203,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2203,Z2203⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z508 u78 78),Z5045,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1440 91),Z6725,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2360 109),(R Z7762 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z748 u16 16),Z5269,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6962 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3553⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,Z5754,Z1035,Z1035⟩,⟨Z2029,(R Z7315 u16 16),Z2029,Z2029⟩,(R u87 Z2833 87)⟩,⟨⟨(R u87 Z342 87),(R (R Z4728 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1286,(R Z6037 u16 16),Z1286,Z1286⟩,⟨(R u107 Z2228 107),(R (R Z7569 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5079 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1513 u94 94) u95 95),Z6788,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u112 (R Z2486 u111 111) 112),(R (R Z7789 u30 30) u94 94),(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,(R u112 Z3304 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5307 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R (R Z7007 u30 30) u94 94),Z1862,Z1862⟩,Z2660,Z3633⟩⟩,⟨⟨⟨Z161,(R (R Z4302 u60 60) u124 124),Z161,Z161⟩,⟨(R u22 Z1102 22),Z5784,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2061,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2061,Z2061⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4936,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1327,Z6218,Z1327,Z1327⟩,⟨(R u107 Z2272 107),(R (R (R Z7652 u30 30) u94 94) u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z605,(R Z5149 u78 78),Z605,Z605⟩,⟨Z1669,(R (R Z6851 u30 30) u94 94),Z1669,Z1669⟩,⟨(R u113 Z2517 113),Z7843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨Z933,Z5380,Z933,Z933⟩,⟨(R u45 Z1905 45),(R Z7094 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2712 113),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,Z5610,Z998,Z998⟩,⟨Z1975,(R (R Z7218 u30 30) u94 94),Z1975,Z1975⟩,Z2772⟩,⟨⟨(R u65 Z226 65),Z4616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5826,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7433 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z478,Z5022,Z478,Z478⟩,⟨(R (R u91 Z1408 91) u95 95),(R (R (R Z6597 u30 30) u64 64) u94 94),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u109 Z2326 109),Z7682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3201⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1770,(R Z6928 u16 16),Z1770,Z1770⟩,(R u113 Z2557 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z5713,Z1021,Z1021⟩,⟨Z1994,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1994,Z1994⟩,(R Z2810 u23 23)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4710 u60 60) u124 124),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u8 Z1221 8),Z5859,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2211 43),Z7506,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2979⟩,⟨⟨Z512,Z5053,Z512,Z512⟩,⟨(R u91 Z1445 91),(R (R Z6739 u30 30) u94 94),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7774 u30 30) u94 94) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3242⟩,⟨⟨(R Z772 u111 111),Z5279,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u107 Z1819 107),Z6976,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,Z3581⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4112 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1039,Z5759,Z1039,Z1039⟩,⟨(R Z2043 u111 111),(R Z7338 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2843⟩,⟨⟨(R Z348 u72 72),(R Z4911 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1299,(R (R Z6066 u30 30) u94 94),Z1299,Z1299⟩,⟨(R u107 Z2233 107),(R (R (R Z7597 u30 30) u94 94) u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z565,(R (R (R Z5085 u60 60) u78 78) u124 124),Z565,Z565⟩,⟨(R Z1517 u94 94),Z6801,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5312,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z7021 u64 64),Z1876,Z1876⟩,Z2667,Z3652⟩⟩,⟨⟨⟨Z177,(R (R Z4460 u60 60) u124 124),Z177,Z177⟩,⟨(R u22 Z1111 22),Z5789,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2076,(R Z7388 u16 16),Z2076,Z2076⟩,Z2877⟩,⟨⟨Z406,Z4946,Z406,Z406⟩,⟨Z1337,(R (R Z6414 u30 30) u94 94),Z1337,Z1337⟩,⟨(R u45 Z2297 45),(R (R Z7656 u30 30) u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z613,(R (R (R Z5154 u60 60) u78 78) u124 124),Z613,Z613⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z6862 u64 64) u95 95),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨Z2522,(R Z7852 u64 64),Z2522,Z2522⟩,Z3417⟩,⟨⟨(R Z960 u27 27),Z5386,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1930 109),Z7114,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2719 113),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28726 ok28726)
