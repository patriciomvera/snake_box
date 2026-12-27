import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s25245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139937992756) (lf 57349) (lf 57349)) (node (lf 7449485327) (lf 7822194198753371848744) (lf 7449485327) (lf 7449485327)) (node (lf 1843417) (lf 1114120) (lf 1843417) (lf 1843417)) (lf 16980599027)) (node (node (lf 9597722763) (lf 1144027568137027662) (lf 9597722763) (lf 9597722763)) (node (lf 991273) (lf 8265006130714777223212) (lf 991273) (lf 991273)) (node (lf 15906676933) (lf 91270471270436) (lf 15906676933) (lf 15906676933)) (lf 3457327)) (node (node (lf 253975) (lf 1144008871808172060) (lf 253975) (lf 253975)) (node (lf 99135754527527676485861384) (lf 9298113875234985246772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 7674728331454972461094) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 26940786663433) (lf 8855193846986918133790) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 9150593976835685220424) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367650955440) (lf 878294296917508126))) (node (node (node (lf 1089541) (lf 900825489529700416) (lf 1089541) (lf 1089541)) (node (lf 62126769446953) (lf 7379562412976084877352) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101305037) (lf 90169349013516) (lf 15101305037) (lf 15101305037)) (lf 1139548161054703836)) (node (node (lf 13758472331) (lf 1117015860944044099) (lf 13758472331) (lf 13758472331)) (node (lf 16980025517) (lf 9371864818334892130348) (lf 16980025517) (lf 16980025517)) (node (lf 15503777959) (lf 114360618450986) (lf 15503777959) (lf 15503777959)) (lf 3293509)) (node (node (lf 2080612379) (lf 1080969471201902620) (lf 2080612379) (lf 2080612379)) (node (lf 7181295691) (lf 8855337980866691924032) (lf 7181295691) (lf 7181295691)) (node (lf 139104396091597) (lf 9003074050948594499626) (lf 139104396091597) (lf 139104396091597)) (lf 3408249)) (node (node (lf 92919941079177) (lf 7527082316872943042590) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206733) (lf 9298113888429124780108) (lf 15101206733) (lf 15101206733)) (lf 112434676543674628493180980) (lf 1008913529518686238))) (node (node (node (lf 11074183301) (lf 1116999922857476160) (lf 11074183301) (lf 11074183301)) (node (lf 98968060313746) (lf 9298077839840896450600) (lf 98968060313746) (lf 98968060313746)) (node (lf 843877) (lf 9002776796880513089548) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 11879440525) (lf 774706000279355420) (lf 11879440525) (lf 11879440525)) (node (lf 1614019) (lf 9298276000423524368428) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 1900648) (lf 128108608430249) (lf 128108608430249)) (lf 3440975)) (node (node (lf 303139) (lf 1117004865827602460) (lf 303139) (lf 303139)) (node (lf 12249124497688531386436) (lf 8265096213702441074752) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 8560226106682844512324) (lf 8523735119) (lf 8523735119)) (lf 3441023)) (node (node (lf 876587) (lf 7822320294045380313118) (lf 876587) (lf 876587)) (node (lf 1098999269854716100) (lf 8855446074954330406990) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9298276040563618382004) (lf 1008913530189774888))) (node (node (node (lf 9740205152082650513412) (lf 927853686511222860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170901) (lf 9298275998224501112872) (lf 12148170901) (lf 12148170901)) (node (lf 1597603) (lf 127552879132686) (lf 1597603) (lf 1597603)) (lf 3473693)) (node (node (lf 12013707411) (lf 954855485616750620) (lf 12013707411) (lf 12013707411)) (node (lf 8412670172895966150788) (lf 9298059832039456702516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052578913616040) (lf 96768029491236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391835)) (node (node (lf 8412526040113757855906) (lf 1135030259721961500) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12322920481182758518798) (lf 7822338331533634011208) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 62129856946225) (lf 112161125400604)) (node (node (lf 59926672416781) (lf 9298113863140357341214) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630359) (lf 9372081013107238862932) (lf 1630359) (lf 1630359)) (lf 8121131113) (lf 927848737165393964)))) (node (node (node (node (lf 1204357) (lf 954862087988478004) (lf 1204357) (lf 1204357)) (node (lf 7449403407) (lf 9297933724652820332584) (lf 7449403407) (lf 7449403407)) (node (lf 1007691) (lf 90169080578056) (lf 1007691) (lf 1007691)) (lf 1144052860663513322)) (node (node (lf 10403045515) (lf 1080980471888609364) (lf 10403045515) (lf 10403045515)) (node (lf 8120705065) (lf 9371810775139363586092) (lf 8120705065) (lf 8120705065)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 1237127) (lf 927840484519739420) (lf 1237127) (lf 1237127)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 130853024677926) (lf 68727060930637) (lf 68727060930637)) (lf 3342701)) (node (node (lf 57727112241161) (lf 6641602572536254922782) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 9298276015816687157320) (lf 62128917192777) (lf 62128917192777)) (lf 16577880243) (lf 864780749256523806))) (node (node (node (lf 4630585349) (lf 927847087293972544) (lf 4630585349) (lf 4630585349)) (node (lf 12953460909) (lf 8855301938875533361192) (lf 12953460909) (lf 12953460909)) (node (lf 16980353229) (lf 107761535320076) (lf 16980353229) (lf 16980353229)) (lf 210015244730478)) (node (node (lf 918828891447050372) (lf 1144037461594194016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16912908460) (lf 8265096202707324796972) (lf 16912908460) (lf 16912908460)) (node (lf 66528037642313) (lf 1392682) (lf 66528037642313) (lf 66528037642313)) (lf 3424585)) (node (node (lf 10671579275) (lf 918844280247222300) (lf 10671579275) (lf 10671579275)) (node (lf 13758980235) (lf 7600977398250670227520) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 107763951239216) (lf 139104127393965) (lf 139104127393965)) (lf 3187075)) (node (node (lf 128104984289445) (lf 8855247890182446678046) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948553) (lf 9298167931624653324364) (lf 16174948553) (lf 16174948553)) (lf 139104664576181) (lf 1116999920575774750))) (node (node (node (lf 1105927) (lf 1144021520621748288) (lf 1105927) (lf 1105927)) (node (lf 133052920774802) (lf 8265096200508301541416) (lf 133052920774802) (lf 133052920774802)) (node (lf 1990885) (lf 97865930522636) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 11879424137) (lf 918821190502694940) (lf 11879424137) (lf 11879424137)) (node (lf 46734412161093) (lf 7527136372163099492404) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899593) (lf 1998964) (lf 136904835899593) (lf 136904835899593)) (lf 3375445)) (node (node (lf 1368227) (lf 1008919572671741980) (lf 1368227) (lf 1368227)) (node (lf 121509793800333) (lf 9371900858127027437632) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058063) (lf 127556503011396) (lf 132507192058063) (lf 132507192058063)) (lf 136352529055779)) (node (node (lf 1053936882281627786) (lf 9371846796239801221150) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1098999269653250196) (lf 9298239990318203011150) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2023543) (lf 1116999921246863400))) (node (node (node (lf 1122439) (lf 1080976073842098252) (lf 1122439) (lf 1122439)) (node (lf 16443154597) (lf 7379508371979579588652) (lf 16443154597) (lf 16443154597)) (node (lf 7852597349) (lf 1212436) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 1220629) (lf 1134999473395925020) (lf 1220629) (lf 1220629)) (node (lf 6912794631) (lf 9150503893848021368884) (lf 6912794631) (lf 6912794631)) (node (lf 7315742763) (lf 8707800041680603316260) (lf 7315742763) (lf 7315742763)) (lf 3375457)) (node (node (lf 335911) (lf 1144046255204073500) (lf 335911) (lf 335911)) (node (lf 131405532684431) (lf 9298077857433082495048) (lf 131405532684431) (lf 131405532684431)) (lf 13577312605488510992464) (lf 116561319460892)) (node (node (lf 11611234445) (lf 9298167906335885885470) (lf 11611234445) (lf 11611234445)) (node (lf 6510288981) (lf 9298276029010826690656) (lf 6510288981) (lf 6510288981)) (lf 136905708437720) (lf 1008913530458210348)))) (node (node (node (node (lf 1204359) (lf 1080962877555081268) (lf 1204359) (lf 1204359)) (node (lf 3288703017) (lf 7527082322370501181480) (lf 3288703017) (lf 3288703017)) (node (lf 1810635) (lf 8560081958509419560968) (lf 1810635) (lf 1810635)) (lf 208915598884972)) (node (node (lf 13624500363) (lf 1135023667417153620) (lf 13624500363) (lf 13624500363)) (node (lf 172631513251882) (lf 8855337969871575646252) (lf 172631513251882) (lf 172631513251882)) (node (lf 108203214782563847118569510) (lf 96768163708966) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3350935)) (node (node (lf 14563844233) (lf 1116991671687872540) (lf 14563844233) (lf 14563844233)) (node (lf 8560262142083443769540) (lf 9372026952319524274228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630630956) (lf 9002803834970951778346) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3482023)) (node (node (lf 2751766537) (lf 7822194193255813709854) (lf 2751766537) (lf 2751766537)) (node (lf 14027448525) (lf 8265069198701746569292) (lf 14027448525) (lf 14027448525)) (lf 68727329415253) (lf 918823944785068062))) (node (node (node (lf 4630814725) (lf 954868679756505152) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607913) (lf 7527172394363048755240) (lf 132504104607913) (lf 132504104607913)) (node (lf 193520556769360) (lf 6493992581253686394892) (lf 193520556769360) (lf 193520556769360)) (lf 17114816751)) (node (node (lf 5301854223) (lf 1135039060579942512) (lf 5301854223) (lf 5301854223)) (node (lf 2080960) (lf 9371900847131911159852) (lf 2080960) (lf 2080960)) (node (lf 108807456308923179341512744) (lf 134152364916786) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342667)) (node (node (lf 156132597514252) (lf 1080973869248479260) (lf 156132597514252) (lf 156132597514252)) (node (lf 8634004080183119200394) (lf 9150503900445091135552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368015970476) (lf 127555160834096) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3416479)) (node (node (lf 1044928033423917192) (lf 7527136360068471586846) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327403610133) (lf 9298276018015710412876) (lf 64327403610133) (lf 64327403610133)) (lf 136905641205973) (lf 864783498371137576))) (node (node (node (lf 10134560903) (lf 1008916280780783688) (lf 10134560903) (lf 10134560903)) (node (lf 7852171315) (lf 9371900844932887904296) (lf 7852171315) (lf 7852171315)) (node (lf 1990887) (lf 8707908114877520871436) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 96766553849992) (lf 1080950779503951900) (lf 96766553849992) (lf 96766553849992)) (node (lf 117111747322053) (lf 8855301945472603127860) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803241) (lf 91270471270436) (lf 136905372803241) (lf 136905372803241)) (lf 3490133)) (node (node (lf 88255274378863047984037892) (lf 1144027563506122780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132620) (lf 9371954901322555981888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372026984762366017742) (lf 127557308317776) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107213658325020)) (node (node (lf 26941055131685) (lf 9298077834343338311710) (lf 26941055131685) (lf 26941055131685)) (node (lf 974919) (lf 9150593983432754987092) (lf 974919) (lf 974919)) (lf 974951) (lf 1144021519011135528))) (node (node (node (lf 11342520453) (lf 1135019269370642508) (lf 11342520453) (lf 11342520453)) (node (lf 417831) (lf 8264952087519248678956) (lf 417831) (lf 417831)) (node (lf 7315693605) (lf 91269397528596) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 10182981059645083369476) (lf 900814488306286620) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8486430125394151096454) (lf 8265069185507607035956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 130852890460196) (lf 15906726091) (lf 15906726091)) (lf 3490145)) (node (node (lf 1035920284480454790) (lf 6346436652957855711262) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071971074416623758) (lf 8855365006862502707272) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192107241) (lf 131954482479132)) (node (node (lf 15906218149) (lf 9372026940224896368670) (lf 15906218149) (lf 15906218149)) (node (lf 8120967257) (lf 9372063014101892137072) (lf 8120967257) (lf 8120967257)) (lf 2056315) (lf 1116999921515298860)))) (node (node (node (node (lf 1597579) (lf 1135006073083625524) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 8855247895680004816936) (lf 7583703081) (lf 7583703081)) (node (lf 1663131) (lf 6272559594774731063308) (lf 1663131) (lf 1663131)) (lf 16980599021)) (node (node (lf 24740957888517) (lf 1080987066810892384) (lf 24740957888517) (lf 24740957888517)) (node (lf 1414197356559417370) (lf 7600977387255553949740) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 15638257831) (lf 1359910) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 118757323341960) (lf 918839882200645660) (lf 118757323341960) (lf 118757323341960)) (node (lf 8560262142083443769480) (lf 7527172407557188288576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307900154029) (lf 8707800044979138199594) (lf 130307900154029) (lf 130307900154029)) (lf 3277173)) (node (node (lf 7046832169) (lf 9297933719155262193694) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353743) (lf 9371873843126332932172) (lf 132506252353743) (lf 132506252353743)) (lf 66528305913909) (lf 954870333990141982))) (node (node (node (lf 13221568645) (lf 1080969474624847936) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 9371846801737359360040) (lf 1466419) (lf 1466419)) (node (lf 123709823844560) (lf 6494019602851450667020) (lf 123709823844560) (lf 123709823844560)) (lf 3252619)) (node (node (lf 13892706439) (lf 1144050657881211000) (lf 13892706439) (lf 13892706439)) (node (lf 1581233) (lf 9371954890327439704108) (lf 1581233) (lf 1581233)) (node (lf 136905372803303) (lf 127557308317776) (lf 136905372803303) (lf 136905372803303)) (lf 3457357)) (node (node (lf 1288046537603203086) (lf 927853678659469340) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 59928820162629) (lf 8265069192104676802624) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211047) (lf 107764085456946) (lf 7584211047) (lf 7584211047)) (lf 3539325)) (node (node (lf 368683) (lf 9150449838557864919070) (lf 368683) (lf 368683)) (node (lf 1531287650886656020) (lf 8855392031758801862734) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 139104664461493) (lf 954855490918711336))) (node (node (node (lf 13355835527) (lf 1135017068199903304) (lf 13355835527) (lf 13355835527)) (node (lf 7852171301) (lf 9371954888128416448552) (lf 7852171301) (lf 7852171301)) (node (lf 1925315) (lf 6493992582353198022670) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 114361021612168) (lf 774711497837576220) (lf 114361021612168) (lf 114361021612168)) (node (lf 8412670172896167502018) (lf 7822320306140008218676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150666052579048063144) (lf 93469494558756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424599)) (node (node (lf 99517145063557) (lf 1135023662652096540) (lf 99517145063557) (lf 99517145063557)) (node (lf 61028197556239) (lf 9298276011418640646208) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788341966) (lf 130857453863016) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 107214463729692)) (node (node (lf 59926403964965) (lf 9298086841542593069086) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777863) (lf 9298239993616737894484) (lf 1777863) (lf 1777863)) (lf 17114783987) (lf 878307491996762156))) (node (node (node (lf 13490266249) (lf 1080977173353726030) (lf 13490266249) (lf 13490266249)) (node (lf 434217) (lf 9371756731943835041836) (lf 434217) (lf 434217)) (node (lf 16443580645) (lf 96766955749396) (lf 16443580645) (lf 16443580645)) (lf 3375405)) (node (node (lf 14295408773) (lf 1008900880973791260) (lf 14295408773) (lf 14295408773)) (node (lf 57729259970569) (lf 9371873829932193398836) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 7674638259462424887334) (lf 16040943787) (lf 16040943787)) (lf 3228003)) (node (node (lf 2751782949) (lf 7527028273677414498334) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412365) (lf 8855392028460266979400) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367919587536) (lf 138551552344092)) (node (node (lf 3288686607) (lf 6641602578033813061672) (lf 3288686607) (lf 3288686607)) (node (lf 16711885013) (lf 6272532570977943535624) (lf 16711885013) (lf 16711885013)) (lf 1040507) (lf 1144021519279570988))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918833290969448500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000655) (lf 8264916056523206393896) (lf 2886000655) (lf 2886000655)) (node (lf 16711885001) (lf 6125057697579801018376) (lf 16711885001) (lf 16711885001)) (lf 16980599019)) (node (node (lf 10403029131) (lf 1008922875703066708) (lf 10403029131) (lf 10403029131)) (node (lf 4362510377) (lf 8855301941074556616748) (lf 4362510377) (lf 4362510377)) (node (lf 15906676901) (lf 93469494558756) (lf 15906676901) (lf 15906676901)) (lf 3211569)) (node (node (lf 188423) (lf 864790088797028380) (lf 188423) (lf 188423)) (node (lf 128106595147973) (lf 9371900851529957670964) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 114360350015526) (lf 68727060930667) (lf 68727060930667)) (lf 3342697)) (node (node (lf 57727649128487) (lf 9150341752166807830558) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395977) (lf 9298167929425630068808) (lf 53331750395977) (lf 53331750395977)) (lf 1085497268139327664) (lf 878296495940796446))) (node (node (node (lf 872488965) (lf 900827140743299136) (lf 872488965) (lf 872488965)) (node (lf 11216124835161333661736) (lf 7527136365566029725736) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16980386013) (lf 91268860657676) (lf 16980386013) (lf 16980386013)) (lf 2089087)) (node (node (lf 11610988677) (lf 1117015865977405536) (lf 11610988677) (lf 11610988677)) (node (lf 12886376620) (lf 7822347323339725979692) (lf 12886376620) (lf 12886376620)) (node (lf 1908841) (lf 127554758180906) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 237595) (lf 1116998268757737500) (lf 237595) (lf 237595)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091565) (lf 129753781469226) (lf 139104396091565) (lf 139104396091565)) (lf 3424633)) (node (node (lf 128104447402149) (lf 7600869293167915466782) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948557) (lf 9371900864724097204300) (lf 16174948557) (lf 16174948557)) (lf 139104933028083) (lf 1080953531370700830))) (node (node (node (lf 13221666949) (lf 1135012670153392192) (lf 13221666949) (lf 13221666949)) (node (lf 133052988022946) (lf 9371864816135868874792) (lf 133052988022946) (lf 133052988022946)) (node (lf 106994141370981130044981282) (lf 6567833600744187363340) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 11879440521) (lf 810734797835190300) (lf 11879440521) (lf 11879440521)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 134156257230956) (lf 136905372803301) (lf 136905372803301)) (lf 3457359)) (node (node (lf 352291) (lf 1135019264605519900) (lf 352291) (lf 352291)) (node (lf 12248998395249496195084) (lf 8855392024062220468288) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735787) (lf 8707800059272789360708) (lf 140203907735787) (lf 140203907735787)) (lf 3473791)) (node (node (lf 129204227498123) (lf 8855337962174994251806) (lf 129204227498123) (lf 129204227498123)) (node (lf 990910679573102740) (lf 9150593980134220103758) (lf 990910679573102740) (lf 990910679573102740)) (lf 9150688575524852891828) (lf 1080956280485314600))) (node (node (node (lf 9740205152082650513412) (lf 954875282128011340) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443154611) (lf 9372062974519473537064) (lf 16443154611) (lf 16443154611)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 12013723795) (lf 1008898681950502940) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 9002812838871671652388) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 1144037459110920220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405666967751) (lf 8265060189303468556360) (lf 131405666967751) (lf 131405666967751)) (lf 62129856716849) (lf 112163272884252)) (node (node (lf 59926403915789) (lf 9371900839435329765406) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023575) (lf 9150666047623862812768) (lf 2023575) (lf 2023575)) (lf 13872496543863466164312) (lf 954857689941966892)))) (node (node (node (node (lf 1335429) (lf 954870335466537012) (lf 1335429) (lf 1335429)) (node (lf 1360147563826987046) (lf 9371720700947792756776) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 614427) (lf 6494001586253917896712) (lf 614427) (lf 614427)) (lf 2072701)) (node (node (lf 11476787339) (lf 1117009266760155220) (lf 11476787339) (lf 11476787339)) (node (lf 1405189058732654632) (lf 7527172396562072010796) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 10671546515) (lf 954862082686615580) (lf 10671546515) (lf 10671546515)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 6567833617236861780010) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 3288670245) (lf 7084324430306089467934) (lf 3288670245) (lf 3288670245)) (node (lf 114912858317001) (lf 9372062992111659581512) (lf 114912858317001) (lf 114912858317001)) (lf 1126035163149394098) (lf 878307491057238046))) (node (node (node (lf 1409392645) (lf 927848738507571264) (lf 1409392645) (lf 1409392645)) (node (lf 132504104607917) (lf 9150449844055423057960) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135030266232471756) (lf 127552744914956) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 210015244697710)) (node (node (lf 1171471) (lf 1144037463741677664) (lf 1171471) (lf 1171471)) (node (lf 138551351476396) (lf 8855392013067104190508) (lf 138551351476396) (lf 138551351476396)) (node (lf 66528037642281) (lf 129754184122416) (lf 66528037642281) (lf 66528037642281)) (lf 3457353)) (node (node (lf 86871821664394) (lf 927851479636181020) (lf 86871821664394) (lf 86871821664394)) (node (lf 15772278987) (lf 7822338327135587500096) (lf 15772278987) (lf 15772278987)) (node (lf 9298240007368016167116) (lf 114361021104176) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3219847)) (node (node (lf 128104447385737) (lf 9150395795362336374814) (lf 128104447385737) (lf 128104447385737)) (node (lf 16175079633) (lf 9150666036628746534988) (lf 16175079633) (lf 16175079633)) (lf 139104933028069) (lf 1134996726899245086))) (node (node (node (lf 2617319431) (lf 918844288233209928) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 8855392010868080934952) (lf 1482805) (lf 1482805)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 14026907785) (lf 927828389891653660) (lf 14026907785) (lf 14026907785)) (node (lf 97926681079912863791333380) (lf 7600923348458071916596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 6494001601647080685604) (lf 136904835899561) (lf 136904835899561)) (lf 3391829)) (node (node (lf 1400995) (lf 1080977167783411740) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735759) (lf 129755526299716) (lf 140203907735759) (lf 140203907735759)) (lf 89620801110044)) (node (node (lf 1053936882281627786) (lf 7822338308443889827870) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 729159) (lf 9298276019115222040654) (lf 729159) (lf 729159)) (lf 8523817079) (lf 1134999476013858856))) (node (node (node (lf 11342520455) (lf 1117004865827602499) (lf 11342520455) (lf 11342520455)) (node (lf 16443154581) (lf 7527082324569524437036) (lf 16443154581) (lf 16443154581)) (node (lf 7047258181) (lf 6567779561946705330196) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 46731190509587) (lf 1144006672784883740) (lf 46731190509587) (lf 46731190509587)) (node (lf 13893181639) (lf 9298077846437966217268) (lf 13893181639) (lf 13893181639)) (node (lf 7181262891) (lf 114360215797796) (lf 7181262891) (lf 7181262891)) (lf 3408225)) (node (node (lf 127004935774343) (lf 1135043453861691420) (lf 127004935774343) (lf 127004935774343)) (node (lf 1071971074416656582) (lf 9371864833728054919240) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13577312605488510795824) (lf 123156241842204)) (node (node (lf 11879686309) (lf 9371954882630858309662) (lf 11879686309) (lf 11879686309)) (node (lf 5973385289) (lf 9372063005305799114848) (lf 5973385289) (lf 5973385289)) (lf 1121531563521933528) (lf 1080958479508570156)))) (node (node (node (node (lf 1335431) (lf 1080971125033140276) (lf 1335431) (lf 1335431)) (node (lf 4362477613) (lf 7600869298665473605672) (lf 4362477613) (lf 4362477613)) (node (lf 2056413) (lf 96766150443016) (lf 2056413) (lf 2056413)) (lf 1711436586065756268)) (node (node (lf 7453250302387237781643) (lf 1144030864524427348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 172631513251866) (lf 9150485875051465343020) (lf 172631513251866) (lf 172631513251866)) (node (lf 16040927463) (lf 107763280150566) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 10067542152) (lf 1135006070465789980) (lf 10067542152) (lf 10067542152)) (node (lf 7969930299079227113608) (lf 9298276004821570879540) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091627) (lf 96768432144426) (lf 139104396091627) (lf 139104396091627)) (lf 3506545)) (node (node (lf 7046766629) (lf 8264916051025648255006) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573321) (lf 8855365009061525962828) (lf 123709085573321) (lf 123709085573321)) (lf 68727597867109) (lf 918841536971112478))) (node (node (node (lf 9463472261) (lf 954870336271843392) (lf 9463472261) (lf 9463472261)) (node (lf 16174686377) (lf 7822320299542938452008) (lf 16174686377) (lf 16174686377)) (node (lf 23623114840) (lf 7674584201973245181964) (lf 23623114840) (lf 23623114840)) (lf 140204511772910)) (node (node (lf 10671480971) (lf 1144046259834699888) (lf 10671480971) (lf 10671480971)) (node (lf 2080926) (lf 8855446056262632734764) (lf 2080926) (lf 2080926)) (node (lf 108807751456828358694338600) (lf 1458226) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375437)) (node (node (lf 1279038238836817932) (lf 1117002666804314140) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1679437) (lf 9298077853035035983936) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 129754184122416) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3441021)) (node (node (lf 1044931881915957384) (lf 7822284265248361283614) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 64327135043605) (lf 9372062994310682837068) (lf 64327135043605) (lf 64327135043605)) (lf 136905641205941) (lf 878307491728326696))) (node (node (node (lf 11208302727) (lf 1080973874818842696) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 8855446054063609479208) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892547) (lf 129751768203276) (lf 1892547) (lf 1892547)) (lf 3227925)) (node (node (lf 114358739894408) (lf 1116979577059786780) (lf 114358739894408) (lf 114358739894408)) (node (lf 117111478853765) (lf 9150449850652492824628) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789159081) (lf 6494019616045590200356) (lf 132506789159081) (lf 132506789159081)) (lf 3539285)) (node (node (lf 99517413531813) (lf 1008922871206674460) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854107422429315212) (lf 9150666030031676768320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788374758) (lf 129756331606096) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 94568939094044)) (node (node (lf 26941055131661) (lf 9371864810638310735902) (lf 26941055131661) (lf 26941055131661)) (node (lf 581655) (lf 9298167936022699835476) (lf 581655) (lf 581655)) (lf 16712130803) (lf 810742501865848876))) (node (node (node (lf 1384585) (lf 1144026468625399884) (lf 1384585) (lf 1384585)) (node (lf 417815) (lf 8855247897879028072492) (lf 417815) (lf 417815)) (node (lf 7852564549) (lf 6494019607249497178132) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 12147925139) (lf 918828887084204060) (lf 12147925139) (lf 12147925139)) (node (lf 1646665) (lf 8855364995867386429492) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 134151425392676) (lf 15906726059) (lf 15906726059)) (lf 3514795)) (node (node (lf 126455045701766) (lf 6641584558137745408030) (lf 126455045701766) (lf 126455045701766)) (node (lf 1071970524325265550) (lf 9298086864632337252424) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507192074449) (lf 136350381572124)) (node (node (lf 15906218125) (lf 9298275992726942973982) (lf 15906218125) (lf 15906218125)) (node (lf 8120901705) (lf 9372081028500401651824) (lf 8120901705) (lf 8120901705)) (lf 8523849851) (lf 1135001675037114412)))) (node (node (node (node (lf 1335443) (lf 1135014320561684532) (lf 1335443) (lf 1335443)) (node (lf 7583834161) (lf 9150395800859894513704) (lf 7583834161) (lf 7583834161)) (node (lf 2056347) (lf 6493920523659648335884) (lf 2056347) (lf 2056347)) (lf 16980549869)) (node (node (lf 42334217805837) (lf 1080987068958376032) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953493677) (lf 7822338316140471222316) (lf 12953493677) (lf 12953493677)) (node (lf 16040911047) (lf 96768432144426) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 14496743560) (lf 927847081589604380) (lf 14496743560) (lf 14496743560)) (node (lf 8560262142083443753096) (lf 7600959383852160712768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104396091621) (lf 114360618450986) (lf 139104396091621) (lf 139104396091621)) (lf 3309941)) (node (node (lf 57727649128457) (lf 9371720695450234617886) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206735) (lf 8265096220299510841420) (lf 15101206735) (lf 15101206735)) (lf 68727329300565) (lf 1008893184392323102))) (node (node (node (lf 10000375941) (lf 1080971125838446656) (lf 10000375941) (lf 10000375941)) (node (lf 434227) (lf 8265060171711282511912) (lf 434227) (lf 434227)) (node (lf 15101296856) (lf 6567806579146423091212) (lf 15101296856) (lf 15101296856)) (lf 3285391)) (node (node (lf 13892837519) (lf 1144052854756982908) (lf 13892837519) (lf 13892837519)) (node (lf 1597507) (lf 9150666019036560490540) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 1704016) (lf 132506789404841) (lf 132506789404841)) (lf 3490125)) (node (node (lf 157232243359766) (lf 954875276826345500) (lf 157232243359766) (lf 157232243359766)) (node (lf 44535388872717) (lf 8855365002464456196160) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 127555295051826) (lf 69826572574799) (lf 69826572574799)) (lf 3359103)) (node (node (lf 3020251147) (lf 9298023791147809767454) (lf 3020251147) (lf 3020251147)) (node (lf 134704738771093) (lf 9150539936938691559502) (lf 134704738771093) (lf 134704738771093)) (lf 139104664330421) (lf 1008898681950502947))) (node (node (node (lf 11208417415) (lf 1135017070347386952) (lf 11208417415) (lf 11208417415)) (node (lf 7852171285) (lf 9150666016837537234984) (lf 7852171285) (lf 7852171285)) (node (lf 1925283) (lf 6272640660667535507470) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 114361021595784) (lf 810740295393411100) (lf 114361021595784) (lf 114361021595784)) (node (lf 7822338331541218279556) (lf 8265042163909842763828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855486620552901755048) (lf 7674638258362913259556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473751)) (node (node (lf 125906229469349) (lf 1144030862041055260) (lf 125906229469349) (lf 125906229469349)) (node (lf 12322920481182758551622) (lf 9372062987713613070400) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1144045712696983758) (lf 134155988795496) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 105564055535644)) (node (node (lf 59926403964941) (lf 8265096195010743402526) (lf 59926403964941) (lf 59926403964941)) (node (lf 2023641) (lf 9372026969911710318676) (lf 2023641) (lf 2023641)) (lf 17114783975) (lf 900814494413422636))) (node (node (node (lf 2885787659) (lf 1117005970372755534) (lf 2885787659) (lf 2885787659)) (node (lf 991285) (lf 7379562415175108132908) (lf 991285) (lf 991285)) (node (lf 15638241477) (lf 9002812830075578630164) (lf 15638241477) (lf 15638241477)) (lf 3457325)) (node (node (lf 14295670933) (lf 1080958476085461020) (lf 14295670933) (lf 14295670933)) (node (lf 99135754527527676485877828) (lf 8265096207105371308084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 8560081975002093977638) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 22542605918217) (lf 7600815249972386922526) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434573) (lf 9150539933640156676168) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919587504) (lf 139648916504604)) (node (node (lf 7449485355) (lf 7084324435803647606824) (lf 7449485355) (lf 7449485355)) (node (lf 1777877) (lf 78074452492296) (lf 1777877) (lf 1777877)) (lf 1007731) (lf 864790095440904244))))) (node (node (node (node (node (lf 1106053) (lf 927840490224205876) (lf 1106053) (lf 1106053)) (node (lf 7449436199) (lf 8855211866882985787432) (lf 7449436199) (lf 7449436199)) (node (lf 1777865) (lf 6493992579054663139336) (lf 1777865) (lf 1777865)) (lf 17114816755)) (node (node (lf 11476770955) (lf 1008922877850550356) (lf 11476770955) (lf 11476770955)) (node (lf 8120705077) (lf 9150449846254446313516) (lf 8120705077) (lf 8120705077)) (node (lf 16443547845) (lf 96768029491236) (lf 16443547845) (lf 16443547845)) (lf 3244337)) (node (node (lf 1237139) (lf 900818886352863260) (lf 1237139) (lf 1237139)) (node (lf 128107132035271) (lf 8855446060660679245876) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930661) (lf 8781695105466144456742) (lf 68727060930661) (lf 68727060930661)) (lf 3195245)) (node (node (lf 2751782921) (lf 9297915704756752678942) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418185) (lf 9150666034429723279432) (lf 62127843418185) (lf 62127843418185)) (lf 7852679219) (lf 810737553727979550))) (node (node (node (lf 1409359877) (lf 918839888039215168) (lf 1409359877) (lf 1409359877)) (node (lf 106114751766697) (lf 7822284270745919422504) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804045) (lf 93467883945996) (lf 14832804045) (lf 14832804045)) (lf 1720444884832141422)) (node (node (lf 13758472325) (lf 1135030262339436640) (lf 13758472325) (lf 13758472325)) (node (lf 16913006772) (lf 9150512896649229615148) (lf 16913006772) (lf 16913006772)) (node (lf 62129454243913) (lf 129753781469226) (lf 62129454243913) (lf 62129454243913)) (lf 3375433)) (node (node (lf 253979) (lf 1135012667535654940) (lf 253979) (lf 253979)) (node (lf 13893214411) (lf 9298059838636526469184) (lf 13893214411) (lf 13893214411)) (node (lf 132507057627309) (lf 8707664940288851722288) (lf 132507057627309) (lf 132507057627309)) (lf 3449251)) (node (node (lf 128104447402121) (lf 7822230222052832739358) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353737) (lf 8855446073854818779212) (lf 132506252353737) (lf 132506252353737)) (lf 136905641320661) (lf 1080971123556745246))) (node (node (node (lf 13221798021) (lf 1135014321366990912) (lf 13221798021) (lf 13221798021)) (node (lf 1089970077883973778) (lf 8265069178910537269288) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1892581) (lf 8707655913298387664908) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 14026924169) (lf 864777994168942620) (lf 14026924169) (lf 14026924169)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 1933420) (lf 132506789388489) (lf 132506789388489)) (lf 3490127)) (node (node (lf 417827) (lf 1144026463994478620) (lf 417827) (lf 417827)) (node (lf 12249124497688531386380) (lf 9150539929242110165056) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192090831) (lf 114362363281476) (lf 132507192090831) (lf 132507192090831)) (lf 3506559)) (node (node (lf 94569476931722) (lf 9150485867354883948574) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098999269854716052) (lf 9298167932724164952142) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 9298262528114529304756) (lf 1080971124227833896))) (node (node (node (lf 1188989886728839174) (lf 954875284275494988) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 134702322573477) (lf 9372080988917983051816) (lf 134702322573477) (lf 134702322573477)) (node (lf 1876069) (lf 93468420816916) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 12013756563) (lf 1080956277062172700) (lf 12013756563) (lf 12013756563)) (node (lf 5302198343) (lf 7822338320538517733428) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 97867541135396) (lf 7449976939) (lf 7449976939)) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 1117024657037197340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405666967695) (lf 8855355999663247949896) (lf 131405666967695) (lf 131405666967695)) (lf 62129722695729) (lf 113262784528412)) (node (node (lf 11068532859376786292748) (lf 8855446048566051340318) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 135254427353238) (lf 9298240000213807661152) (lf 135254427353238) (lf 135254427353238)) (lf 1121531563521933528) (lf 954870334929666092)))) (node (node (node (node (lf 1597573) (lf 1008905283517022260) (lf 1597573) (lf 1597573)) (node (lf 1360147563826987022) (lf 7084360464600666636328) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 1007643) (lf 8560036922513145774088) (lf 1007643) (lf 1007643)) (lf 1711436586065756268)) (node (node (lf 13624270987) (lf 1117009268907638868) (lf 13624270987) (lf 13624270987)) (node (lf 3422904347) (lf 7600959372857044434988) (lf 3422904347) (lf 3422904347)) (node (lf 7047274567) (lf 1343524) (lf 7047274567) (lf 7047274567)) (lf 3506491)) (node (node (lf 10671546503) (lf 1008905279020367900) (lf 10671546503) (lf 10671546503)) (node (lf 128107668971721) (lf 9150666023434607001652) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129722466349) (lf 8707655929791062081578) (lf 62129722466349) (lf 62129722466349)) (lf 3408241)) (node (node (lf 26940786647049) (lf 7379472335485979164702) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573325) (lf 9372081006510169096264) (lf 123709085573325) (lf 123709085573325)) (lf 2007157) (lf 900809546275553310))) (node (node (node (lf 4630618117) (lf 954868679756480547) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 9298023796645367906344) (lf 16174686381) (lf 16174686381)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (lf 1720444884832141422)) (node (node (lf 2080497675) (lf 1117024662070427760) (lf 2080497675) (lf 2080497675)) (node (lf 17114341535) (lf 9150539918246993887276) (lf 17114341535) (lf 17114341535)) (node (lf 62129453998121) (lf 1441840) (lf 62129453998121) (lf 62129453998121)) (lf 3490121)) (node (node (lf 1279038238836817932) (lf 954873077803057180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893197963) (lf 8265060184905422045248) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 8707908134668730171440) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375485)) (node (node (lf 792726454291169416) (lf 9297969747952281223198) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8855446076609906966728) (lf 9298239989218691383372) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 139104933028053) (lf 1135014319085289502))) (node (node (node (lf 4764852231) (lf 927851487487967304) (lf 4764852231) (lf 4764852231)) (node (lf 3557187621) (lf 9150539916047970631720) (lf 3557187621) (lf 3557187621)) (node (lf 1876131) (lf 8707800028486463782924) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 14027202701) (lf 954849988058529820) (lf 14027202701) (lf 14027202701)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 7674593222366639472676) (lf 128108474212521) (lf 128108474212521)) (lf 3424597)) (node (node (lf 1466531) (lf 1117005965339246620) (lf 1466531) (lf 1466531)) (node (lf 8117504253868195217548) (lf 9150593972437638709312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485263) (lf 130855037943876) (lf 140203773485263) (lf 140203773485263)) (lf 107212987154460)) (node (node (lf 128654337392778) (lf 8855355976573503766558) (lf 128654337392778) (lf 128654337392778)) (node (lf 974937) (lf 9372081009808703979598) (lf 974937) (lf 974937)) (lf 991351) (lf 1135014319756378152))) (node (node (node (lf 1122437) (lf 1117004870861127756) (lf 1122437) (lf 1122437)) (node (lf 134702322458773) (lf 7600869300864496861228) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852630117) (lf 9002749779680795328532) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 46731190509573) (lf 810742494416699420) (lf 46731190509573) (lf 46731190509573)) (node (lf 13490512007) (lf 9371864822732938641460) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 127554355527716) (lf 16040960235) (lf 16040960235)) (lf 3440993)) (node (node (lf 92370185240710) (lf 1144050653250650140) (lf 92370185240710) (lf 92370185240710)) (node (lf 936862535504150670) (lf 7822347338732888768584) (lf 936862535504150670) (lf 936862535504150670)) (lf 13577312605488242360368) (lf 123158389325852)) (node (node (lf 11879686285) (lf 9150666011339979096094) (lf 11879686285) (lf 11879686285)) (node (lf 8120901717) (lf 9372081019704308629600) (lf 8120901717) (lf 8120901717)) (lf 136905708339416) (lf 1080971124496269356)))) (node (node (node (node (lf 1597575) (lf 1116991674574110772) (lf 1597575) (lf 1597575)) (node (lf 7583703085) (lf 7822230227550390878248) (lf 7583703085) (lf 7583703085)) (node (lf 1810587) (lf 107761266884616) (lf 1810587) (lf 1810587)) (lf 208915598835820)) (node (node (lf 1155085) (lf 1144030866671910996) (lf 1155085) (lf 1155085)) (node (lf 172631513186330) (lf 9298059827641410191404) (lf 172631513186330) (lf 172631513186330)) (node (lf 16577798375) (lf 127554489745446) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 118757323341960) (lf 1144013269854748700) (lf 118757323341960) (lf 118757323341960)) (node (lf 8560226109437932765320) (lf 9372062981116543303732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 8707664936990316838954) (lf 132507057873101) (lf 132507057873101)) (lf 3539313)) (node (node (lf 57727112224777) (lf 8855211861385427648542) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595529) (lf 9150512914241415659596) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867093) (lf 927831144039825438))) (node (node (node (lf 10000343173) (lf 1008911880586788928) (lf 10000343173) (lf 10000343173)) (node (lf 16174817457) (lf 8265042157312772997160) (lf 16174817457) (lf 16174817457)) (node (lf 23623114832) (lf 8707601870102859120652) (lf 23623114832) (lf 23623114832)) (lf 3162371)) (node (node (lf 13892706443) (lf 1135043456478969976) (lf 13892706443) (lf 13892706443)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487591464) (lf 129755526299716) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391821)) (node (node (lf 156132597465100) (lf 1135017065582231580) (lf 156132597465100) (lf 156132597465100)) (node (lf 44535388921869) (lf 9371864829330008408128) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007367613317292) (lf 130853695766576) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473789)) (node (node (lf 1044931881915941000) (lf 8265006123018195828766) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1531287650886656068) (lf 9372081008709192351820) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 136905641074869) (lf 900827139132686376))) (node (node (node (lf 13355786375) (lf 1117002669690388552) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 9150593959243499175976) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892515) (lf 91268994875406) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 936845489046913160) (lf 1134993975837704220) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835670185) (lf 7674611236765148987428) (lf 136904835670185) (lf 136904835670185)) (lf 3359063)) (node (node (lf 95119098552453) (lf 1080980466318344220) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854109071898083468) (lf 9298239982621621616704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080995317913796814) (lf 130855843250256) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107213926793244)) (node (node (lf 59926672416811) (lf 7822347315643144585246) (lf 59926672416811) (lf 59926672416811)) (node (lf 974871) (lf 9371954912317672259668) (lf 974871) (lf 974871)) (lf 17114800375) (lf 878300894926897196))) (node (node (node (lf 1646729) (lf 954876383787122766) (lf 1646729) (lf 1646729)) (node (lf 974899) (lf 9150395803058917769260) (lf 974899) (lf 974899)) (node (lf 6778560549) (lf 8707628896098669903892) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 14295408787) (lf 927836086473162780) (lf 14295408787) (lf 14295408787)) (node (lf 57729796874311) (lf 9150512901047276126260) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846282987) (lf 6494019617145101828134) (lf 16846282987) (lf 16846282987)) (lf 3539297)) (node (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 9371873840927309676616) (lf 1712209) (lf 1712209)) (lf 132507192074417) (lf 136352529055772)) (node (node (lf 8707655931444491223180) (lf 9372062969021915398174) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101272277) (lf 9372081032898448162936) (lf 15101272277) (lf 15101272277)) (lf 8389615723) (lf 1135014320024813612)))) (node (node (node (node (lf 1597587) (lf 1144013272338382900) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 9297969753449839362088) (lf 62125695672361) (lf 62125695672361)) (node (lf 137453719077018) (lf 8707529812508821061644) (lf 137453719077018) (lf 137453719077018)) (lf 16980549853)) (node (node (lf 9887797121270128132100) (lf 1117015860944044067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16980123829) (lf 9150503889449974857772) (lf 16980123829) (lf 16980123829)) (node (lf 16040911015) (lf 97867943788586) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 14496727176) (lf 954868679756480540) (lf 14496727176) (lf 14496727176)) (node (lf 1663051) (lf 7822320312737077985344) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 8781695107665167712298) (lf 132507057823949) (lf 132507057823949)) (lf 3342709)) (node (node (lf 7046766601) (lf 7084360459103108497438) (lf 7046766601) (lf 7046766601)) (node (lf 16174948559) (lf 8855392030659290234956) (lf 16174948559) (lf 16174948559)) (lf 68727329169461) (lf 1008895937332641822))) (node (node (node (lf 11074117765) (lf 1116998268757737507) (lf 11074117765) (lf 11074117765)) (node (lf 417811) (lf 8855355982071061905448) (lf 417811) (lf 417811)) (node (lf 15101296848) (lf 7674611223571009454092) (lf 15101296848) (lf 15101296848)) (lf 3293443)) (node (node (lf 927828394254614662) (lf 1144052856904466556) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 565315) (lf 9298239971626505338924) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 129757942218856) (lf 136904835915977) (lf 136904835915977)) (lf 3359055)) (node (node (lf 157232243359758) (lf 1008918473160097820) (lf 157232243359758) (lf 157232243359758)) (node (lf 59928820162573) (lf 9150512907644345892928) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523751535) (lf 129754318340146) (lf 8523751535) (lf 8523751535)) (lf 3383707)) (node (node (lf 7181017131) (lf 9371810767442782191646) (lf 7181017131) (lf 7181017131)) (node (lf 134705007206549) (lf 9298113889528636407886) (lf 134705007206549) (lf 134705007206549)) (lf 9298276040563618513108) (lf 1008898686447255592))) (node (node (node (lf 13356032135) (lf 1144024267454660680) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 9298239969427482083368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 8560054940210190172174) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 3422724115) (lf 900812289282998300) (lf 3422724115) (lf 3422724115)) (node (lf 8412634141899923931268) (lf 8855337974269622157364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 8560081973902582349860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490135)) (node (node (lf 125906229502117) (lf 1080987063388209180) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322785372643846045710) (lf 9372081002112122585152) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1974385) (lf 130857722298476) (lf 1974385) (lf 1974385)) (lf 107215269134364)) (node (node (lf 26941055082509) (lf 8855392005370522796062) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777815) (lf 9298276022413756923988) (lf 1777815) (lf 1777815)) (lf 1144050661371822310) (lf 900827139401121836))) (node (node (node (lf 5033287691) (lf 1135020366734786638) (lf 5033287691) (lf 5033287691)) (node (lf 532521) (lf 7527136367765052981292) (lf 532521) (lf 532521)) (node (lf 15638241445) (lf 97866467393556) (lf 15638241445) (lf 15638241445)) (lf 3506477)) (node (node (lf 954862087049461892) (lf 1116987273641295900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99135164195684672269221896) (lf 8855392017465150701620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 96768163708966) (lf 15772246187) (lf 15772246187)) (lf 3457383)) (node (node (lf 57727112241189) (lf 7822176178857304195102) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 9371900862525073948744) (lf 53331750412361) (lf 53331750412361)) (lf 8892402629997261095088) (lf 139651063988252)) (node (node (lf 3288653839) (lf 7379472340983537303592) (lf 3288653839) (lf 3288653839)) (node (lf 15101272265) (lf 93467615510536) (lf 15101272265) (lf 15101272265)) (lf 1007723) (lf 878307492533633076))))) (node (node (node (node (node (lf 1138821) (lf 927848737702264884) (lf 1138821) (lf 1138821)) (node (lf 7449436175) (lf 9150359772062875484200) (lf 7449436175) (lf 7449436175)) (node (lf 2040025) (lf 8560027915313891016712) (lf 2040025) (lf 2040025)) (lf 17114816747)) (node (node (lf 13624254603) (lf 1080980469741125716) (lf 13624254603) (lf 13624254603)) (node (lf 8120606761) (lf 9298023798844391161900) (lf 8120606761) (lf 8120606761)) (node (lf 16443547813) (lf 97867541135396) (lf 16443547813) (lf 16443547813)) (lf 3326265)) (node (node (lf 1302679) (lf 918833285130780700) (lf 1302679) (lf 1302679)) (node (lf 128107132035269) (lf 9150593965840568942644) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722662957) (lf 127554489745446) (lf 62129722662957) (lf 62129722662957)) (lf 3244397)) (node (node (lf 7046766631) (lf 9371702681051725103134) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 9298239987019668127816) (lf 62128917192781) (lf 62128917192781)) (lf 16443662515) (lf 878300893987373086))) (node (node (node (lf 2483101701) (lf 918841539252813888) (lf 2483101701) (lf 2483101701)) (node (lf 11879686313) (lf 8265006128515753967656) (lf 11879686313) (lf 11879686313)) (node (lf 16980353237) (lf 96766418878476) (lf 16980353237) (lf 16980353237)) (lf 210015244730486)) (node (node (lf 13758734477) (lf 1135030264486920288) (lf 13758734477) (lf 13758734477)) (node (lf 16913006764) (lf 9298086849239174463532) (lf 16913006764) (lf 16913006764)) (node (lf 62129454243881) (lf 134151828045866) (lf 62129454243881) (lf 62129454243881)) (lf 3408201)) (node (node (lf 10671579283) (lf 1144019866924613660) (lf 10671579283) (lf 10671579283)) (node (lf 15772262603) (lf 9371846814931498893376) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 97868346441776) (lf 130307497500845) (lf 130307497500845)) (lf 3506553)) (node (node (lf 97318121808009) (lf 8264952079822667284510) (lf 97318121808009) (lf 97318121808009)) (node (lf 15101206729) (lf 9150593979034708475980) (lf 15101206729) (lf 15101206729)) (lf 136905641320629) (lf 1116982328389730334))) (node (node (node (lf 7231862348606289805445) (lf 1144019869408149568) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1089970077883973778) (lf 9298086847040151207976) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1925349) (lf 8707664920497642422284) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 14027202703) (lf 900806791724777500) (lf 14027202703) (lf 14027202703)) (node (lf 1613893) (lf 7379562419573154644020) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1949806) (lf 132506789388457) (lf 132506789388457)) (lf 3539279)) (node (node (lf 1351843) (lf 954876376337989660) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531337228) (lf 9298113881832055013440) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 140203907735783) (lf 8707908145663846449220) (lf 140203907735783) (lf 140203907735783)) (lf 3539327)) (node (node (lf 128654404575394) (lf 9298059819944828796958) (lf 128654404575394) (lf 128654404575394)) (node (lf 1098997070629994644) (lf 9150666037728258162766) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 9298276040562678857908) (lf 1116985077504344104))) (node (node (node (lf 1188989886728839172) (lf 1008918479804039244) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12148056213) (lf 7084360466799689891884) (lf 12148056213) (lf 12148056213)) (node (lf 7315726437) (lf 129752305074196) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 801725406134829203) (lf 1116985074618007580) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 6912811079) (lf 8265060178308352278580) (lf 6912811079) (lf 6912811079)) (node (lf 7315742795) (lf 107763145932836) (lf 7315742795) (lf 7315742795)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 1135039055815114780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 131405532717199) (lf 9150503904843137646664) (lf 131405532717199) (lf 131405532717199)) (lf 62129722499121) (lf 116559171977244)) (node (node (lf 11611234469) (lf 9150593953745941037086) (lf 11611234469) (lf 11611234469)) (node (lf 1777753) (lf 9372026976508780085344) (lf 1777753) (lf 1777753)) (lf 136905708437736) (lf 1008900885470511148)))) (node (node (node (node (lf 1138823) (lf 1008913530995081268) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 7379508369780556333096) (lf 1450033) (lf 1450033)) (node (lf 190223699492890) (lf 91268592222216) (lf 190223699492890) (lf 190223699492890)) (lf 208915598884980)) (node (node (lf 11476885643) (lf 1135023665269669972) (lf 11476885643) (lf 11476885643)) (node (lf 172626681348122) (lf 7822320301741961707564) (lf 172626681348122) (lf 172626681348122)) (node (lf 7047274535) (lf 93469628776486) (lf 7047274535) (lf 7047274535)) (lf 3522875)) (node (node (lf 10134659209) (lf 1080962874132037660) (lf 10134659209) (lf 10134659209)) (node (lf 128107132035209) (lf 9298239976024551850036) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 8781442906086034505770) (lf 68726792233005) (lf 68726792233005)) (lf 3457393)) (node (node (lf 57727649128485) (lf 7527046288075924013086) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595533) (lf 7822347340931912024140) (lf 132505178595533) (lf 132505178595533)) (lf 68727597867123) (lf 900827138461597726))) (node (node (node (lf 4630683653) (lf 954868685058244672) (lf 4630683653) (lf 4630683653)) (node (lf 12953460905) (lf 9371810772940340330536) (lf 12953460905) (lf 12953460905)) (node (lf 193520556769360) (lf 6272631652368769122316) (lf 193520556769360) (lf 193520556769360)) (lf 17114816759)) (node (node (lf 2080497671) (lf 1135039058432458864) (lf 2080497671) (lf 2080497671)) (node (lf 1573022) (lf 9298113870836938735660) (lf 1573022) (lf 1573022)) (node (lf 66527500509225) (lf 129754318340146) (lf 66527500509225) (lf 66527500509225)) (lf 3244363)) (node (node (lf 156132597514260) (lf 1008916274136809500) (lf 156132597514260) (lf 156132597514260)) (node (lf 15772246155) (lf 8855355995265201438784) (lf 15772246155) (lf 15772246155)) (node (lf 8855504637150434525356) (lf 9003056039848619868208) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3391869)) (node (node (lf 1044931881915957412) (lf 7379562407478526738462) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1744981) (lf 9372026965513663807564) (lf 1744981) (lf 1744981)) (lf 139104933028021) (lf 1144021518340046878))) (node (node (node (lf 9597689991) (lf 954873085252239432) (lf 9597689991) (lf 9597689991)) (node (lf 3557187605) (lf 9298113868637915480104) (lf 3557187605) (lf 3557187605)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 14027202697) (lf 1008893184392282140) (lf 14027202697) (lf 14027202697)) (node (lf 97926681115943859833552900) (lf 8265006135112823734324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803273) (lf 8560036937906308562980) (lf 136905372803273) (lf 136905372803273)) (lf 3473749)) (node (node (lf 88255274414894044227608610) (lf 1135020364117164060) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8707800064226900869260) (lf 9298167925027583557696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452495) (lf 8707908152260916215888) (lf 140203773452495) (lf 140203773452495)) (lf 92369915805724)) (node (node (lf 1417261) (lf 9150503881753393463326) (lf 1417261) (lf 1417261)) (node (lf 729111) (lf 8855446078252865290324) (lf 729111) (lf 729111)) (lf 1040503) (lf 1144006675268616232))) (node (node (node (lf 11342520453) (lf 1135019267223158860) (lf 11342520453) (lf 11342520453)) (node (lf 1098977826827436180) (lf 7822230229749414133804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7315693637) (lf 90169885884436) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 46732801187861) (lf 864785690750451740) (lf 46732801187861) (lf 46732801187861)) (node (lf 13893165191) (lf 7822347327737772490804) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603)) (lf 3473761)) (node (node (lf 126455112851618) (lf 1144052852273938460) (lf 126455112851618) (lf 126455112851618)) (node (lf 1071971074416656526) (lf 8265069196502723313736) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13577312604388730732592) (lf 131952334995484)) (node (node (lf 11611185293) (lf 9298239963929923944478) (lf 11611185293) (lf 11611185293)) (node (lf 6510288969) (lf 9298276037806919712880) (lf 6510288969) (lf 6510288969)) (lf 136905574121688) (lf 1116987276527599660)))) (node (node (node (node (lf 1204363) (lf 1116999922052169780) (lf 1204363) (lf 1204363)) (node (lf 4362477609) (lf 8264952085320225423400) (lf 4362477609) (lf 4362477609)) (node (lf 2056395) (lf 130851011411976) (lf 2056395) (lf 2056395)) (lf 16980599029)) (node (node (lf 24740957888523) (lf 1080987063388209187) (lf 24740957888523) (lf 24740957888523)) (node (lf 1414197356559417370) (lf 9371846803936382615596) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 15638257863) (lf 129753513033766) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 14496743572) (lf 900825483422728220) (lf 14496743572) (lf 14496743572)) (node (lf 8560262138234951729288) (lf 9372080995515052818484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507057873069) (lf 97867943788586) (lf 132507057873069) (lf 132507057873069)) (lf 3178869)) (node (node (lf 3288670217) (lf 9150359766565317345310) (lf 3288670217) (lf 3288670217)) (node (lf 14027448521) (lf 9298086866831360507980) (lf 14027448521) (lf 14027448521)) (lf 68727597867061) (lf 927848736225869854))) (node (node (node (lf 11074084997) (lf 1008913531800387648) (lf 11074084997) (lf 11074084997)) (node (lf 1080969475564863656) (lf 9298059825442386935848) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709823844560) (lf 90169349013516) (lf 123709823844560) (lf 123709823844560)) (lf 3227907)) (node (node (lf 10671480967) (lf 1135043458626453624) (lf 10671480967) (lf 10671480967)) (node (lf 21475369008) (lf 9298167914032467279916) (lf 21475369008) (lf 21475369008)) (node (lf 108807751488355205353373736) (lf 1605700) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440973)) (node (node (lf 1302559) (lf 1144024264971190300) (lf 1302559) (lf 1302559)) (node (lf 59928551710733) (lf 7822347334334842257472) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 134152230699056) (lf 1957999) (lf 1957999)) (lf 3506557)) (node (node (lf 1400875) (lf 8855301933377975222302) (lf 1400875) (lf 1400875)) (node (lf 1531272257522401300) (lf 8265096221399022469198) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 139104664461525) (lf 918841537642201128))) (node (node (node (lf 11208351879) (lf 1117002671837872200) (lf 11208351879) (lf 11208351879)) (node (lf 3557072917) (lf 9298167911833444024360) (lf 3557072917) (lf 3557072917)) (node (lf 1990891) (lf 93468018163726) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 114361021612172) (lf 1144001175226662940) (lf 114361021612172) (lf 114361021612172)) (node (lf 117111747289221) (lf 9371810779537410097204) (lf 117111747289221) (lf 117111747289221)) (node (lf 9150666052579048063176) (lf 8707628904894762926116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408215)) (node (node (lf 125905692598437) (lf 1117009263874179100) (lf 125905692598437) (lf 125905692598437)) (node (lf 61028331806791) (lf 9372026958916594040896) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374734) (lf 129757942218856) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 98966985670684)) (node (node (lf 24741897609229) (lf 9150512888952648220702) (lf 24741897609229) (lf 24741897609229)) (node (lf 1540295949652901910) (lf 9150666041026793046100) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 16712130791) (lf 864785697394393132))) (node (node (node (lf 13490266249) (lf 1008919579315667022) (lf 13490266249) (lf 13490266249)) (node (lf 532533) (lf 9297969755648862617644) (lf 532533) (lf 532533)) (node (lf 15906709733) (lf 8707655917696434176020) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 12147925125) (lf 954857684640038940) (lf 12147925125) (lf 12147925125)) (node (lf 57729796874309) (lf 9298086853637220974644) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 93469628776486) (lf 16040943819) (lf 16040943819)) (lf 3162467)) (node (node (lf 26940786663461) (lf 7379454321087469649950) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523156041) (lf 8265096218100487585864) (lf 44535523156041) (lf 44535523156041)) (lf 132507057660081) (lf 138549404860444)) (node (node (lf 3288686631) (lf 9372080983420424912926) (lf 3288686631) (lf 3288686631)) (node (lf 14564368585) (lf 76974940848136) (lf 14564368585) (lf 14564368585)) (lf 1024123) (lf 1144008874291871788)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144021519816441908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446957) (lf 9371756729744811786280) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305045) (lf 81373255860236) (lf 15101305045) (lf 15101305045)) (lf 16980484317)) (node (node (lf 11610988683) (lf 1117015863829921888) (lf 11610988683) (lf 11610988683)) (node (lf 16980123821) (lf 9298077842039919706156) (lf 16980123821) (lf 16980123821)) (node (lf 16577781927) (lf 107763548586026) (lf 16577781927) (lf 16577781927)) (lf 3260741)) (node (node (lf 1269787) (lf 1008911876090232860) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 8265042170506912530496) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 127554758180906) (lf 132507057823917) (lf 132507057823917)) (lf 3252619)) (node (node (lf 97318121824421) (lf 7379508364282998194206) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432137) (lf 9150539935839179931724) (lf 14027432137) (lf 14027432137)) (lf 112434528969722038816768052) (lf 1008893184392585246))) (node (node (node (lf 13221601413) (lf 1116998271643877440) (lf 13221601413) (lf 13221601413)) (node (lf 942131) (lf 9150503887250951602216) (lf 942131) (lf 942131)) (node (lf 15101264080) (lf 8707628891700623392780) (lf 15101264080) (lf 15101264080)) (lf 3318163)) (node (node (lf 9597722761) (lf 756691601501437980) (lf 9597722761) (lf 9597722761)) (node (lf 614467) (lf 9372026947921477763116) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 134155988795496) (lf 136904835915945) (lf 136904835915945)) (lf 3408207)) (node (node (lf 87421510402190) (lf 1080976068271767580) (lf 87421510402190) (lf 87421510402190)) (node (lf 59928551661581) (lf 9298086860234290741312) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 134152364916786) (lf 7584211023) (lf 7584211023)) (lf 3408255)) (node (node (lf 352267) (lf 7600959365160463040542) (lf 352267) (lf 352267)) (node (lf 134704470204565) (lf 9371900865823608832078) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513076) (lf 1008898681950724136))) (node (node (node (lf 1122313) (lf 1144024269602144328) (lf 1122313) (lf 1122313)) (node (lf 12148170917) (lf 9372026945722454507560) (lf 12148170917) (lf 12148170917)) (node (lf 1990819) (lf 96766553096206) (lf 1990819) (lf 1990819)) (lf 3440925)) (node (node (lf 10403094675) (lf 918826688060915740) (lf 10403094675) (lf 10403094675)) (node (lf 8412670170696942895236) (lf 9150485879449511854132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579047833768) (lf 8707655926492527198244) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 1117015860944044060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12322920481182758551566) (lf 7600977402648716738632) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856946281) (lf 134156257230956) (lf 62129856946281) (lf 62129856946281)) (lf 109964249595932)) (node (node (lf 59926672416805) (lf 9150539910550412492830) (lf 59926672416805) (lf 59926672416805)) (node (lf 2023623) (lf 9372062998708729348180) (lf 2023623) (lf 2023623)) (lf 2039929) (lf 918841537910636588))) (node (node (node (lf 5033517067) (lf 1135020368882270286) (lf 5033517067) (lf 5033517067)) (node (lf 991297) (lf 7822284272944942678060) (lf 991297) (lf 991297)) (node (lf 16443613413) (lf 134150351650836) (lf 16443613413) (lf 16443613413)) (lf 3522861)) (node (node (lf 1237015) (lf 1135001672419213340) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485877768) (lf 9150539922645040398388) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 97867675353126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625)) (node (node (lf 3288670247) (lf 8264898036627138740254) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434569) (lf 8855446071655795523656) (lf 62127843434569) (lf 62127843434569)) (lf 1085498367919390896) (lf 756694358199435294)) (node (node (lf 7449485351) (lf 7527046293573482151976) (lf 7449485351) (lf 7449485351)) (node (lf 16711950553) (lf 129751499767816) (lf 16711950553) (lf 16711950553)) (lf 17114833147) (lf 900818892459933748))))))
set_option maxRecDepth 524288 in
private def p25245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4436148d98a420e8c1a8465f91b227ec4b8865f14160f9c4fec1211cf1197e32f8a031b9227f232fc8d90242197c5038e7b87e239e62198a098dd2281639e8667010d27fe1f8843293fb282432f8a07087610fc21083ab074e27fc2988a0509be27f4500c5090952355a4fdca0113f6282e2008a0293f70f9c32f8a0713f6282c73bc5cd0bf239d63138e0d086539ce1d5843c940327ec5008a0b855a282a4fdc65f140e09fc4fd4a019ce628045014e738cbe281c1f884330dd21cf439d865f140e39c62e68e078bf2189a500c65f140e372450485f30b9a189c39d873d0e5a183c3088595140214d41d583a11c0e2812737c0fb078939b61f7842f871210ba735c0bb1af9020e041801e9cd30e741b84e678be63812732c4c308c6144c30186209cc711f40b04e618be6394672880869c9b03a4097465f8cbe101c2f485c907c623647268a0b022e03a42fc81230c4e1cec39e865b025d397e21383c49cbb17e472e4e2b8d261a5c39e86f30cce1bc4715813a8ce31a6c3384e5d8dd21bc439e86f30d121cec34b82950c5207ec15b4e5b88420e8421c4e5980ea136a72bc5d70ba6118a72ac5f91ca738ec728cd751c091cbe398872f0c21393e34b86f30de210ca6e0cdc10e75393632f8e4b8baa392620385e89c8f152c1b54e1b9c36199a722c6070c0a118a2c5c6050b15390e05d836c9c8310941e24e3f85a20f0271ec391064a0d3271dc1011bf1159e34986e90e5a0adc21a85670c2138e618e83529c6f02540984e358a121852719c6f30de1038607082409c63048c0974dd589863752717c6670e7a38b634982b69c570f3c2194e2988f217b22d9c5a70b66118a713c5d50b4616ac2ff8e208cdf0494043823b0cde0474379868c9c4b1bac398872f1c4717dc3074e218c66387e2a1854708c5387620381169c371cf43744e1988661ba439e86670e7635fa70bc129016604fa70ac23b0239384e20184cf0bd938466f186ca9c1f17cc6b38e051c1b1ba4705c73d0e75382626785829c0f14244ff4e058b9e189a32fc65f140216b42da82a89c07107c21d4e018a7a18a26ffc1250bee040411d82930d161cc4334813a9bfb086c15b4dfb8e621cba6fcc125027537ce39986cd077127e63758d668cbf16344fc8a0307fe197c4b88de11be537de36886f30e6e183a6f9c107022e09ac154465f91b237cc1ff81210cbe0ee41f589fd1beb0e9c21f4df387fe03a421d8117022610fc21083e300be0dd44ff85ed09460c3c4fe83eb05920ed4180c3011bd31b2c353c7310d4d27e646c858d07d237a41dc80ef13f216bc5048dd98bee37626f8cd831acd37be2038ddc8d9b1c943664ded854e16bc1514deb87d20ee46f4c4b71acd379e2f98dbf0c4e37963978de38e621cfa6bfcd7f027537861ff8dc89bbf0ee432fc6cd0e4a197c0974ddd820e045a6edc4930c6537661f48dd78c1e10cc6c1cd830e5d37562ea84b91ba7118c30385430c6537462d884f708c5373e2d185ab08c53736379866e9b971cc432e4dc9884610ea6e3c0e91b79371620381171b870f8c2f447278de21bcc3934dc18e7a1a4a6dfc5f30c1d36f60908d6d025e36ee333873d0cb536e62ea8db78b6a05461fc85e8806300c40a84db5884a0b441e144a1810a367224fc4a1093e0f920f4c03b0151072e0a5808503d2072a6d5c4991b5536ce30d847f0a6513ce27981c69b6312142df4daf883e0f12167c2bd067e0b3a350c6e70d410bb6176801e9b5b0af41d982cc9b1f11e426d471d80860efc07e46438086363a2f7c6430e39179e2f383db0bdd36ae02b81728c6b18d40014473857a11cc1d982ce8e37051c020826702cd1c66329871f0c9d1c2e20b835086ab0d5438d42e185820b8202ec05d07c91a7e24984da8cab1a7c38587188c77037434f863b0caa03c26d4c05702e1369e0b6816f001e113c0e64da5802203f2384c6430e110da60a380450912059202cc2c300b20da424d82f089e313bc278841c8df3051c37c46578582011424482dc8c7f0b04022848905bd0d5631f8656869f0d54208834e9b470ca41a84da1828e011424481628e0f1c1c33ac71f0ce9367e27e80910395091e2c382468df3121c2c382470012059a31cc6390df2110a6cec4f9039114d620f83f5087114c629884470a69366e39e86669b3311ec26b4d97890218826cac3d70cd61c9436c4d4f870a12a46a74d93940e12b45494c07836606b423e84d689c313844bb89c50956270a355c7110d551386270898309522602270c4ad095e27b226fc4e1088a137a0bbc18302ee301a6c8c3ff08750c26192836c86070c2418183e4863713e42aa431586360f6418a4d8f85820efc24282e089ef13dc27a841c9b1b101408c4d8b880a046a25bc6eb096b1cc43654441896e110425a4d89825a1b34392865e9b0f04b42188d858cba360e39886ea86870c7c1a141b1828e05240d846c58e8a0d6c322c6450d89360607d81189aff0f543134d7d85d60c941c5836c9af7302c0c38c108ab313e40e645578ab2113c2ab4d79880e046a6bbc6271aeb19bc3798744823b048c1494113823a0f740894d73811e072a6b8c4e90a2135be23c84d69adb04840434d6b87be0f6c03c83169ad3205c40a84629acf0fa42194087820204ea041c083010e10726b2c45b088e01040b34d6381c209126b0c14102a1) (q (ReplayFast.packedGroup 6 0xd3a777c58d1ddd0d9e27b836706613d0e1648f429e970ca41a64f4980720b6a7a3c47f0a593d161ff84369e8716546b384b7896e0ed27a0c43302423cfe3748d9b02713cf66dd81389e770b241db83411e731ae43674edd8b323b724b8c36112e218a279bc3b7096a1bac2184f0385923c0c1db471386b615a4322c6450e251a9e17d86a706813cd606f813e9e67172c798c5f30c4d3cbe36b87410c593cb6192836a9e5702ac17283608b8f14fc1b045c18b8e11242e04ee387fe10fa76ec431096e0ee2768c10b01cd1b7e24e81728c7b18f436f4e659cca178a1acc3590d213a5e022848902cd39961e882fa9ba3152c6d3c5ff0c65360618f835a8e7b0d0420486108e630f7c2f6472b80860b72394c53b06b51c9623d82d882b7056c0ac82e08e4703a4720471f806a00e41e1405580aa0f92388c2d507811c1607483c68e070dec28486fd86820d6c35e86b28df712e473246f78b4a3742379c3fb1d2d1b9e2038f048dcb3b44157463b84a218ea23ac1251db900c623a803089e7052c6d342cf829613ca0c0c46f059d05de0c081768d370fec6c042cb857a0b2a166c2bd0599053e0a0814e8cff1a6c33f468f8d361a3a36ec6f30db91ac637986b08cc71bcc33146ad8de61ab231bc71f0c6d194e38f86528d3b1cac34e46e38e561c12248c71109211ae638886b88cf71c4433d46d78e4a1b5a36dc7250e451b6639886d88d6b1cc435a46918e7a1b6a344c73d0d11190634886408dc31a4438146a38d221a8a325c6e70c95110e39484428c6b1ca431a44918dfa1242221c6f708851b7e37d8442881f1b9420746dd8dc6103a36dc6df081d1b66370840e87af1b6c1eb46d78db20f5a358c6dd07ad1abe36b83d686471abc19146418d620c8a001c641000518de31b80029c7f0fdc2128e3e9b57101477140e1829a0382239c02f08e536a60a48daa9ae705246d444a182961282123c14d048d1be613286f88ab3052c2ac4167828e059a0b2c14702c90b6616082d885bf0b0416f4d63829635ca0b0c14702c1058e0a3816282bf051c0af4173829205ca0e2c14b038905c60a4817082df05240b7416d829205b2198c2c506610b6e16082da85bb0b0416e42f185860bc20e6c14b0399071e0a581c68393052c0e44249829a0922122c14d048909060a682408487053412145d9829a358a2c5c5d90b15367e0a58d9e9e53041408a4f278bd2179c75385d31cc93c961c385091aa53c8e175839706313c86298850919893c7e2848f1d863e0d0278dc4cf0bc9376e2ed8dda9e33144c5014f179cf219a274bc117023603d473f4df38b3a37ca333c6670e7a3a5a78ac403074b0e9421f4f1381d23c4603a81129e1f0fa4786cee508651976398865d1c613b062ce8ec09e1704847304f098e6e1aee37986ba9e0f1b4439b46a78d4e1ad26f9c60f01de37ca782c5d50bd217b42d38dd49e0737a417d4f01816e007a77fc3ab087d3bf61f083189df7165477cc5f71bad3bde39085e29deb262c1534ef386fa3b12378c6f108653bc61c4856c9cc7051c73146f18de21bcc34b82b69ddf03a41e24eed81d2045a775c6030c02118a773c39106951aa639286a89dcb1bd471886658d361992771c10700ea045276dc5a90b72387a4c5c65f04fa262a750c73d1d411cee39e873b1c093b4e3748e018e7a1cec6f6c5f91c01262e76d898b0baa37b4724498b9db62a247728ee315063b6c4c5865e9c0b17e4702498b9dd2262c08385f9080e3b9c7698a7a9bc7173c7708e070d17378c3454ee98bf238660918d779c320f3c1e68d769dcf0fbc1c484ad1cda1ba4376873d0e4a1cec354862707a20bfc02f8d789dc73b6c3eb87d91dc60ac2772cde115013b8e20385d51c4e17a2770c5f91c293b7e2d785e68d8b1b143164e398ad20d6c2808e389dbb0fc42fc8e189c870bac1cb8e429db72a1476cc2810cbd3b5e0b48c909dab1bac398865d02613b4e03a811a9af70fec6bd4ed18a9602ec31983df1cd13b3e052801e9cef0fc473b4ecd825e3b2e6e586949d9312ac2578a909d8f0b246a44ec585ca0bfa72fc3f91cbd3b0e2f6849707c93b060778dde9d7f17542f44ebd81de04ba31ec0030dce18f26bdc5bb1af536760a58d9c9d7701d41d480d89d7302540964081880a01d406d80d9010202a401f803b06263ade1f081148da31bcc3684eb589be330235ec73d0d793ace2118e889d6317547138eaf8bca162c6ea4ead881a04ba755c3ed01de16641dc470f8e221c3a6e1c3dd1b853aa621485210c413a9e2eb84b90bc93a9621486209cbf16b472f4d7b884e39ba059c107027e046c08b80b31d49067667d819d1af53a960798e7e8d031c443404ea39bf61a52750c73b0c4d3a7e2f985971bad3a76192841c9d371bc437986971bf93a6607b801e9ceb17cc73a4e978cb604c274ac0ef0b32377a749c6630de61cda312c5f30b960fb42ca86249d2317dc747c5970c1d35de6bb813a9d1b0fec08b4e8b8b2a0ee2744c401087537066e082b69d0f27fc37587310cba3a160748e309d070fec7204e8180da044a365c0751b1518961dc86cb0da21cc437987210e7e1cdc2f186250abe183273fc06d00d2007a73ec5cb1bcd375e1f88dd69cf31cc43454a0b85920ed2503c2e50dab1cf436a83d6940717642ed846293f7103470246998d361a624b8c7430d87) (ReplayFast.packedGroup 6 0x41de029849902e141d66ba862ca0e71d4473f507187de2c7270cc5f71c31146628c8462825b0484096506f8dd241b61f48430a0d7101c2f64d6185022aea013c0271ac141a62fb8121010e19a46e58e791bf604c414a81db0c25419e2a08628a0cb0b941be835ca0c7100408b506187c61b7c319505da0ba2d941be8b92a0bf0e1c82f4b6386f60dfc5b1505f87020e245af505d86f20e0c5b8505b89da14aa82cc3f9084e16b41e04f5f88523d7a185c30b08f600e416f434787d60d1a82bc47708fe179282ac3ef20a70df4218505181be022400f504f87de10c21e9c3cb07a610c470d813aa09b0e0429d904b9d9218b41e683d108623dbc1ad4ec98e861d143618e3306b60f2c2184c0b87f601b407c8114980b0fbc1c48ea0980717ac08c819b807211ec18582dc832b12ac2548a34831f1dc4254875e83131c3c377417d82fa063c0c1819b180505f60c4819502fa302a0c4c1891809364e32f8ec91b262aea824c0c1019a0db2823c019001a02a2822c8a309522142821d043208a214c1c3884aa08b0e241c18868a087226c428837f10ed41061f48f80a07f121c0b0503d89f2072a6cbcf81027134de6938251049e093469b8c791fc633822dbc4270b6e365c1e05035837240d261bcce1186e0784677503b837232a26b1cd9f09f2358c20e503989f2071a0c4c189199540de11d8a74a06b0844669503384762442818c1a702bd40be11d89aa99c708ec5834c7b802e03f2635cc7b19c6096c6354c7b84b2095c63d502d9a7e178469d4e9587da3a52815c48302c140a601d80fc9f0f12747c350278086007a812c3870861408e02080450785408622984590aa9407e219901d8e761ba27dac3f11f69406e204835a9f633ec46b6410d87c204341b69019865a007a6dac3f71b69405e01d803f078540562a082e5063e1b12809c44904853ece08081211f6604ea808c08b0ab1403e6cd8d6ca01b0f741f08316a0173ecc04340b985de02e41b6500988ae170a18ac0770629401e70289e29bd716746f550058752036a768c1271da10186030864b0e01400e093841ca0030c7c1af4729870a0c7c17287289feb10847fa4fff9cf21cfc7024ffd873610f27fdc53f177d3fe629b86329beb0ff46fa4f5785ca3d5a571cb1109522b8a7fbc5010c213fd61d0843c9fe714242fb86109fe30b2465b4fef866210721a3c2c9068d3fb62cb8ef89fd71b7439b47138a120c7c3894df78b2a37dc1dc4fe98a1e184218ac4d307520c527f3c5970b2a2bea7f2c4510b853f8e0208f2f890e059a706c53b05ca3cba186ce0d08610c16186830507c9125624b849507c93f862e78ea19d4210c27efc0bb027d3f7616483b69fb73c1c6df4fd99c6610c27ebc00703913f561cc843c872b0bac1ca83189fa70fc46c34fd1824604c2750cea10dd13f3e0978fcd8cc61a324fccdcb13f13f2e214852106953f2620184cf06213f1e24c81729f8b1bac6e58f9e9f87388c7e0cdfb0cd13cee1f58f3a9f7f18e41914fbd87122a5a7ddc03905c13ee6162841c9f6f16546eb4fb59dea10ca7d9ce1b1acd3ec66ba862a9f5f3e0471d4e758b9e39d27d6c59d1c453e9e6cd8e3a9deb04945044e03824a04f26bbc1250bf235da266c03d02cd130626084cd08c52a1e23f84ed08c52a0e26a85ec8a9f1424479454d8a9e15342314a7f878a0f0431080f909020b7253ec0ef1e051f5e31985371f4e0d82155c7d70802380c1554a7b824204ea21dc2f107c90aae3eb84011b920aac77a87d7080210ec2108a7d1b922a1c21f8a7f01ee0eac1d38a830a6229ec16d85090592352a79cc72d0c190d1e1da8f39068d3eae1a18f3907692a062fb869085ff1aa436b82ff01fe2a027d3c6c70ce204f27d2c1011cce173c36b87409f0b04e4336853f0d860d82542c48505b123be14987d98d1e1ce2194c32906a51f5e3ec87d71f0a23bc7d28fa7150936166c284329f4f109c2d68f90951301cc08c4a8180be046a533c2eb06d523be7c28fa5150a2a047c288ef1f4a35ec5338a8307f616b475f8a891f4e29ec73686e90d123b827d4ce170de53e9e7c283fb1f4a16b4477898b09aa01e42f583e31b152a165428d7b04f6299a7d2cf851dea03ec1554fa388120d127d0c6db0d5239927cfc121025d3e7639b8f9b9c6610d2035c06b02123dca78cc54b0c65146e28d8f189f330c7c3484f978a420e8c2c14f9587c6045a7c9c4d11dbd3e462038f269f1f0b946c04f8d880e13442f64f3787d20e0c1648f369f1702e400f4f8985be12041a84f859dea03a45408a7f07d2359c3758dcb096a0edc7c283b89f0f015c0b94ef59dea044a7c2c3b31c6223ba273c4e70d213e0e2ea85ec9deb01cc77a88ee9f03386c2184f7f9bb6136a7bec07302253dee2ff8f798baa18ca7bbce85022d3dd60838eb780e6046a320c3d91d6d000e32080028997132c2314f73880e04622e3c2e50b8d3dc61f1811a9edf1b0c3774f6d820e046a7b5c3791b013da6276852e9ecf0fd470143a587fa0e927b2c4211b210c061648301076d3d8e26885e69ebb172c7ae4f618d8619b27afceeb08393d7629d862c9eb7108c21b4f59881218b24fdcd9b1c1627ec0434f5787ae1aac17f454588c60cac2a2836a9eab17cc7a9c5cb0c593d4623c8d6f08a216f26f4cde9076936760458d9c9e9f15043154f4d858e))) (q (ReplayFast.packedGroup 6 0x38cc7364f179e2e0a528abc5950d5545561d48312a2a70e8c06d4ecb856e3b2c098515192b224d416489429f133e241a6514f80e6089c08d914d836a06b40848fc6a29701c407b8112a293026c098514780d2432406b47198e3202726bfc1251afd45161d1834ea28705a464c514181d23df289fc44b003d0f2606c839d12910b5616a83c8a27b0e8c06b4db187e236c42195113864a0e441a850f78a1243da859c4011dfd405e04d8c2c8e3f14fc894460d8592444c7c742d3868242cc306404785a61c7c80b9023008d44ee10b88e4a273086c86a4e2f9c5e04ea7eacfd50a960e64208841306d60f7c3194f8f86ee3e3a89bc0b104360dc289ac5c1220a33221afc0b106bd28c65188b65095e28f2518c4ab095228c2899c32521cd44c605380daa25f38ac6fe5127a24e04f2896c5f71d46183a29ac3a70a6944a62b6864506c136c637486f51b361a2434c9128878b0f0c6d883c4a2571a5415b5129824a17dc09e82b7224f07e414a5125856a0a92355c3850d55447e2cc8af6a1f712a487d4a21895612a45105113a226447a891c2c9223d44861408a208d570b2425486aaa23f0fb41da4e659cca3f9c58450e39b3604040928a8102720c748714d419a82120624082d88d570fcc35550cb845a4012732c24b1fce16645e94437843e432a1fec3fd072610da390c50d1a951aae1da86cf096a1aac3908e64a2230b943534daf888a15521fac3f51b5d437688890dd161d0bb616182eca20b165c882511d89522b1a79cc31f1e7142ce163858d2165446e23b84d6a233165430750e58bee439288bc4a9070a15b288ac37b016240027b0c37b016204e47b09000a2271b0c36750e78a96439a1b2c0db06ca0342477c8ef1c45444686e859917b1443e24f8170a21b114c22e85dd2199428e22e8459058a428a885c44d08aa135a884c44b08a6135a6d4c1ad1b5206d2883cb17220b165458141a788a60b0c22c82c5034d440e22684550292051c26b81aea00b01d4802510189523b1a14cc04102c905160a18145053143ae02090eaa1ff092422482dca1fb05b40b7805b093d024604881cca1f712ac5194e8b87da3a2a87cc531198943de2878abea16b17cc85a50f5888e115c2de4053835e014c0da50f3843a34b279cc5f715023ce285ad0b51e6543c622484570a5543be1f683f316ed43b61bc8430a1d7120c0b34f8b816a3e2a874c48702c9439e1ce836e896f0fc42cc84b6a1bf437c39650e59fd206e48724fe98bee3fa228bc51708c543963ec8294a1c702ac1b950e185d60cb225bc383059212dc21850df9c163cca86ec5950b2e2bf2029c05302e5436e2fc90d987063a82804c4472011435e0dc8294a00314fc80050d59fe63a8e75182b69ff317247fc50d39ec20d72362c2e50d8912ee25d84c71c8943460a981aca19f07242238166a19b0b0c1f250cb8a1a15aa864c09f0146007a794c3fb01ea3ca20adc15b0369039e08280e69f2b0f6c7ca50c7859212bc6a450bb80ea42ec18b50c58e7e39e41494de98ece1da400f40679bd20bea032c0fb1ef90006032800100cd2a060928a808d8b172c2fc853b0d891ade18f850909521ada7d0c5090a1e265235bc3f30b2a0b247d086b7068110e61cd843907b20f741b6905d883204fa7a1c3ef1e853b761f88edc86030fac1804f0387d63c0a5b1d05f20b912161c08b6286470afc1914291890a0a42830c05b20c140c601b90308117022c0e2414187fe3afa018c141006106060168180877f0fd41df4fe384da3f8a7a2c4231e89406611c8297036e097c0fa4d7f85261a3473c8dcd0e7e35fa1b8ce2f02790bbe1b8836f05de40621b3ce6d07121bbc387856e86b70df4172835a811b107404683668dfb0c7c37e4703863e1c0a861cec1081a37ca860c1070236385c73f50bf863e419285ec2c32173101c2ea83e4a09b17e482650ad872e424a1fbc2c10586114c22583f721591f7e3ef87f510e21434458480ba172202c2ca881aa177114c22584dd02f6136285cc5990b2e224285bc07309b53f667ec87369bef0fa46fb48698b9e30123efc7df0a12143c3f647df90d2142c3ef50b58e7e37ec30650b387ea107c1e0509d858a1164161845307364272858c2c1058a10841d0834aa15f0b04161845308960ff41d390ad86220c4c03b84d8a15716546ad50a98baa41aa853c39f21254296160845d08960fec1e183c101f616fa851c6090839428608783e4a13f424c429509d8aa60daa822cc6b049a31b20d3c55306e506360d3816282fb411444d417b8752424a0bbc17d02f605dc667818d18190c5e16082c3080a0c5a806d00d1b15426e8108f789aff04946bf509987aa04ea84bc3a31f953f261ba8fc91f96425684a83790706213284ac86106fa212a7e5c2c1058a3f2a849c2c10586424603a84050625423e1ce82c50586391a0bdc17d182233740bd8cfa9f930b041618fc89dab3b54836508d87f20f0a820d0410275416e2d78e4a865b02d4196836c89df416c29584ef0c650efe20f83c285230efc16f428f8522103414744cb897e132a27ac49309ea118a844c1c5038e001c844508b8296072422c801ea113111c0b15087810a0712842c49902dd420e13585e8a1031f343e58e7ea0ff11f40d5907d806e058a0d2c1a520ed127624e816e80af015c0b6507b80a605c283cc05302d9) (q (ReplayFast.packedGroup 6 0x4b611480751b1604140bb81090cce42ec86491df022604b48b98007053603f2333c0750226362c082812d080a459c347914e8a6b04b403a84050a6a362c08981050cce028c8b380fc8ccf14d403a8229025a199a347c15501f9199e6c58109020a477c089840522ce45cc00380fc8a6b05dc0968075045244c485d86cb01fe041c08281092192432c06880db01560dd41cb85350cce1a3c4f689cf13ae277c1f492008d1f036c1ba80d101561362333c8d312ca25048ff894c8a6b0fc403a8229226205dc85d86cb0212041486480db072e0dd406880ab2196041c07f84310dd2366c35e85350d8e199c14089808ccf0a040558979200225ea29ac535050222fa29ac0ab1c0513660908f3f08690b864c289810a1225e20bbc12d00ea08a4898844d08aa002c6cb82e100ea10146c5900d07c2455426c412d845201d4347817721963aec04a80ab1b16044c8ef80ff01d203ec29a827b0f0a04b43ab45358f4e1dcc09081010cce04e20bbc07504521a3c6cb85350f8e05da6cbc147029206b20bbc1470292115422687bd09b205da3e3c07523be1a3c03a8229028e052422a844d080a362c08981ad07c203a426c831902ee0dd43bf87c71f8a1d3a347c53500ea08a4898868f002a0064849817b217642b41ba80651b16044c8ef80ff01d20a7c90191fd22e60254819812d024202c47e98d96a06704948195203914609ec40751fd8f0e09ec3d450338e9a1d8c3b88f610ec91a3e03a8f290d1e432479ec1090d9504b60908f3d0259365e57a8dff17952ea614088da8d8f04841f88d968d1f0a7c03a822901b60e5c1d3837501a202ac86591311b16044c8ef80ff01d203ec34786c71752049413d890f120e3d844844ba982423f1409c86691bf62ea4819827b1fe62b9a819c27b16092ea65f28bc51ec22ea27e2c3f11f8940be1f88f408d8f1b1c5e5896b17622fbc0908f608d8f17dc0928e030cd2372c73c82931f3e40ca347d1fd139e275c4f988d313da40bc80085f702460a4c34786c6a3fb47f413d89a8a3fb47f490189d8a3fb09ec8fe89a10d7e37ec7f9520393d227441f89201a31640028ffc1251ec147f64d089a92002268a8fdc3ed07e22bea8fcca1f1cee285a393c3f1095239b439385e2a3ef1cdc719906c809f101c08d8117009e00d4828513f828e44fc0b251f5806e47ce23e8164a3e305a450b51ef84e239e414751ed9efa01cc38d81aca3d7172c8f4c5f91809161e2c382428533041c70b813f01b2049c73f426d84da0a62737c3fb1cdd1f1613c87c4a3cf0fc421843f58cb61cb47188e2301d20fd28d7c5d70ba6118c6e791aea3cb152c7bd4ceb9a56062c67545bf8b8a42342df51e383ce07128f0c4fb038d477e0838d8aa3bb37047384c7f98fe095c6794439817610e4208841506da476e1f0813e848b002400381e70392115c12251d98046119c19f91d785f20b2a8ead1b11bd9474e08091d1824238ba8e7c3ab1dc502ce0598127218147362ea8f8c8993389c8b544bd899212f472247118b620fe4388500186f640028e5c3e9077147261f483b4a1df0fc48774fdd87d63f72048c4fd01210bfe1f982fea0e71d3c8394a7f884e29fa840c073210134de1258d36a02b0ddc80a51c78b9e4052086c10b021929f61f58a7ca38b0c9c27f51c39c4a10ca8e0c5ad1c7d1cc61ec8730a37f27ec8dc451d8a3a160a84cc381086918ae6cd8e0b0c5218ac2069098a37b382c2b351bb8bae17b28dcc6e9086946de0208166a36b12f42f6447f88fe171216acf2f05aa059a1a9c2c505820d4a8c8c5f30c212cee8c88b3b164146461c49190a3670fe472051b19f361d128d7c4c30bcd43861cb90e095df2bbc1c08afca35b084c15b511fa23e2ef28d5c4a90ad146a6225845d0b85469e192836ea34b02e400f51a39b0618428d0c5f7233f142c30842d785ae0f0a8cec69d0dfd466e0dc82151a25299e2ca85e287170c941c58a669c8f04f410686810cd90e3e192838f1c8d46661ce8e4691b310a446c5197871228260908a0908613f167e2843096770e2459d519589520d9a885d10b0e7d464e6c2812ca3230e0458d46ab8b321aaa8c7c1011ec1020e0848082a31b09ec5644d759aea04e28c5cf6f086146262c58e1e9ee30f6c7b85187820a03cc08a5185826e0aba8b8c5e304b604ba76dc5ff22d63b6c319511b812a45c2372c5ff0dc92c661c483871631442e73c829496770df459d41b1a21606c26b7cddb223635bc3105183a1920342148c043052146060f18caaa2ff38ac15b517d836606b42638166a2f7122416f517984262402778c4a91de145de172904f0dd21af47b545298852029c2949112a2eb01040af517381a2036c1cb80bc9c9f0fc47274047880a03e4023517181a2036c055837506b945be70d89fea2db3df4109898a87eb16341fa5131873e44c26fccd9b1bf145ae2ff8ea8a2d33a147be516782a6453a8b2c27b1599458e172837705f9444618f9110a01f403c3744a0d8502283273dc1211cf51c7e1bf82e501621c7a7c2c37f05ca02c47c25161814e0aaa8afc5371f1d3a4e28791491d2618428aec27f123d0c261c88308945312a42578a28a2b7113c2964b6d96da0e241be8bb896db2de41c08b6c82b701cc0ad4f3387062c72708cf331c223a2a0adc23301b501de03b84d3062a08cc0ad51598e6e) (ReplayFast.packedGroup 6 0x18c133802f18c900060258c83039e12240228da102ce00045fe81a1004a323a000c04b190601140e78001249e329a000c04b1906073c6d0817500460bcc0148c8f033e068c64d8ca30aca178422087010c960002014c04b190601140e7848902ce0096138825f1939008e0258c83004a03740cf8c8f0046327c02281cf0912059c01482df0cae00b62128e6e805309941388c9c804700940258c8301ba06a4651819f191e123c016846702ea14045fe82f900520b1c0e780630042329c08985e10082008c2598c250dfe050e34e806080c7099c1348c65194e018c6d640dd8096320c0e780dd01e30104133815e81bb00b4089406384d2329c1d9825f0c763272012c02d0096320c28081cf249a492c01e802502be099c0894025839e012c6418501249a492c01e8c9b249e329c236802d17fa05d4012871b04ce11f42448ca3193e0be42b280610d421c042f0844080c300a417c82cd18b60ebc19980fd002e07a2012c1cf0096320c280924d249600f49278ca708da00b45fe8c65004a018464f865722f60d241d782d50496097c64e80dd0b0a03c432c82710bde323c2cf81a324a501860128175039e012c6418501249a492c01e924f194e0ecc03086a30c9a18ec0008c9d05f2097c651847d0999018601281cf0096320c280924d249600f49278ca708da36b423982f90a1e328c23e81670496097c1aa8c9c805b012c6418501039e41fc6518467005a493464d924b00c2068464781fd017e315a030c1cf006e493c653924d249641fc6518da102be327c125825f04ce32746328585005e178432a82f701963282016c04b1906073c8188061090e12246538c9f0192309412f82670059012e0ec8ca88043073c81f8fe3090e3cbc26681750042011401b8181249a0634907819f059632946338cb524ae325c0a1807b057a012c03186470c6a037437c8cae8597076c64f8ca3191e0be48ec804b0d461934031418182ea073c9258c2d18522fdc907819f08de30ac61182f9091e012c03186490c9a1a7437082cb0a1a12c2016cc65193a0ecc016863b030106365ff81db17f9018601b818c8047073c7f1871b04ce119424181cf241e008c0208cc302be05d40cf919d03b632f492b8c97091e012c03084b2a33b32946518c9f191e476417c848f2339495e65e82f9196949561fd83c09987073c92a871b08fa120c6615255839e076c653871b08fa494a661ccc30bc232f2929c5e1194530869298c2503a23082929c1dd03a6320a928ccad03a632a2927c2691e5d493692681e103b6326a926cca503a632aa925cc27185a0754612524980e635e2923c12122fd49166d083c6a47f48fc7ee4e2d93f638b288dc2e5063e446c1a15243845e01cc06849718a8225c2758c4071d613abe2ea8eaea317173c7ac506587e20df4920918b20c949061f885cb08123a82680c2c91a013d6682a85410dd21af47058f5906b548fe36486bd1f1d48f62da91b2a477048c34846279b3629ea1e6c65b1b96382c3758627079a10ca91cc5af1c9148de20380b2a46b044c7ca830f20d50c062f38e4909460c02919c0e9012a464a918c5b51cdd48be20390c0a45b17e4703922b8e7e48a673c90d6a3af101c03a80730bda17a423c849509b5199e0838e170cce39fa83bc58d1d7d412e1bc904a98bb100c18c426d890e09b262dc46b23ad2fe60ba81790326064462d8c5d20ee2fe26a6cc171ab20be46a652278b2a39f2912c0791b15488e08280f31c39486e85e884886033e547b880e900be0c0290ad21b242948861a0855f05f5487e11d89a8a43b16745cf5219a43626aa90ad2191359202e4059214a437486c4f9859d13bd486e2cb859913c148662ca89a480ab042402a5217a42e3212669c1db19a5456e222915aa42f326c0eb8c269e8f43d47a35215911a205c2ce88b6a1bb43745f78b0d0b3a2f5a909c107055d020e08280829c9f393c15b40c1818204fa908c5951c463c1c7454f35820e046c86080c31e69483e0d48e629d8341ac23c8e4a9bf304847608ebd079e37e432d520d880e17540838e89082610541f28f7900b204fa541c407150511a6012846905f20ecc166919da33a12ca0f5c1eb20610f4635e8e0b1b020f44316520b8a1e1424555517187e2048421986eb0dda372c36d9170a4130e1c21a4de59bda37947f94f099e12184a903cdfb2341481634492009aff17e46bf520388263a22862c5f90476431470250d78246435a900c5f721ad04762fb811ca097150418f904aa3ff388c07482390b1a09ba893cd9b0d12449a8fec26703e947e66f687470d3237f28b9c3ff1f0545562c68140a1a706dc0fa48ef8bee23ba865c5f7047623ba856cd9b0acd18ae29e862aa06706e4800c23b1a2d3f4e3158e2c9f8b0de42188f990dd10c1e23d82de85b30c1c16c4f4b880210fa32ac3b31b5a19542cf4f3f8a4a0d3a62ac16918a931f68fc8a1a92f7037407847c7857232b2397c2350a6a0202394c6c91fb91afe05d839d05311a3e083811b2182199e0628439824e04fa1e9c5090be61ca439786be85db0e6c21c42d1816204f41e990d2808f01d4202842505a236d41cf8047062603d417680a11e9516860928e2e86ab03741d9858501e20d542d0462584ae093463e425384a632ca120ca1d1436286450f86251429038e12080e101c604520bbc0df0255)))) (q (q (ReplayFast.packedGroup 6 0x1b8413a81470d451b8632f844b02c61a8e0b48cd10b77062c67e4275a46e0aa2139c65f0b76050c11a80c10cbe041c365828111fa1fc43f78a93024602cc35f85f707ce10045528ab505ca41543748689052609d413986d48287041c70b81c502861b2c26f8d930cbe180402b849d1a3e35641038c608c0305a468345bb850209e453a41438182182c0838e17080e050c222845108a611542eb80b30de617140cfc4950bd5050e0838407023641e436582ad1c3a030432f819f20fe136c225844d0166050a0cfc107080e046c83c80c10cbe1a8c30041438d1e3cd4771819f0b76050c55c46a3820e1b2c15684070d461b8405984590fda1f742a9853d02d212b468246e188b61fac2a9853d02d23422351c7f70ff202ca300c60b055116ee08386cb0b9e17cc2dd87e90fda30143ee45bb820e1b2c2e785bb1e621cfc6fd8e170de61a3c79a86a3033e02ec3708b6d0c023eb453946e18b8623e2300c5f3180a1c022ddc5f30fce1fac60287da8183041c32f802f0c920ab406085bb0c021bec2038e1d0d96046c0369079053a170c37080e102be1bfc39784db0faa12b46f18a688fab34ec1388d068e5f041c365844b089a1a3c79a86a3033e02ec1c4870187022a3237fc5d723ad1bee32f86cb1ac2173c2fc8281156a301454946e19bc629ca351c68f1e6a0a62350c1ad1f8e06d234ec173180d196608392488c0300bc15882350b76173c0608649020e0a742e18de30faa1f4c35f8a6d1eb21b2c53445c39bc629c22ddc0c1005e041c2dd80731af22b0c2e1827f0555170e0398d7915860a7413d8a788b77197c4c5829d04f229e2060c9010182192447c8ded0e8a38cc08386cb1cda23c2258c21b0961030632c8649005e23e447d81071c2e1d4c3aa80c10de623da060c7530eaa0e8c2dd88ed0d3a23f40838521075e0a1415582350532160c0608ea90afe02ec23c84930b86115c2ad45bb92021a7447e85cb07e2041c29087530eaa10a406086210b1a16ec47b8e710bf23a8439f8741096a1b6c36583b50bc60bdc47840c18746148421484170836180446c834b0182160c2bf847b09e91a7608383a30a421d4c3aa84290d3a16bc75484170836180446c86fb01823e5a34ec8ed0d1609e432f468b846613442c146598c9223e447d88f312021d4c3aa865911ea02ec1ce8299046a0ac232cce050e8a38cc1bc84348caf17fc6b74655824637f40748ecc8c9b0b941bf853b20363d4a325c2e514f91926759802e8c8b14f4322464789ee156a322c5f90961190e00381668b0b36a406842cd81f60f1a017c8ff059a26640808585156e190c54a83ef0bb60aac0178f41158202ac140865f1efa48cc9214643859a26642c28ab70c8629dc78888ff01f604848058aae8c870b344cc85db055604042c28ab70fe63c4407488ff0c862abc023802f158200a41f885cd22e240bc55e9193095602ac04a92430cbd00be16689991dea00ba321c2cd133216147d98ab6859b176c15582cd055a2b12166c1071c2e161455b87f50fe623fc32180bb027e381420a84190836049c39f87451c860b3473c8e33152a2b0477083ef050229dc218865f22960dd48d246438b0a2adc08385f9154e419c3a28e3320aa1b2c54a458589660bcc7fa8585153d18ee1728377043614fc88b86451b01176e15a82a6805f101c2ed8ab70fe6359c2198435155e0fbc54a8075008e2a7c1c38379157a00bc55345e181f648f22edc3ff1cb62a7c25982f30b0b3d9c55785658592110465b44b39bea12ca2a2c37b0a1217cc8c8851d8a760f4439643458d660d121c9c3931e9513167f58ff289673acc15384b321662a42259ceb3152a12cc54984c5131a0ab454b90df1c463a447f9858d0b2a29a45458a8f084239ba262ceb3152a12cc5498f671e963a2454784210b2a2a2c284839b1e722a32259cde1152a36442108a8b239e3c84548431188020c4475f44b19b8218a2247c53b0a123572244c37708e7458c02f911a88db17cc234c5cf2029119e2c68faa88cb1b543649122888300f47a48112872b0e6c7a5435589da36bc7b44349a0463cba18cc3df0ba61512033c3eb05920ddc172806686233b8c8548e8908263de42b98ddb0baa3b047b38eb31bea0e6c26d85551efa115c13585c485b7048c7e78ee0857b133c15e42d582423e7c6dd813a859b400c91742cb814a0c1a15ec40720d60f7c2f38311063216b42d58fba84cb173c2fc8ee10d1618b20fecc95032632020d1c5d7097217b20d0c269207d06062eb85d30301067e0cf8cdb02fe33320cfc179031633e20c6c3e31ad601e43218d8c8303160c543858082873ef455f40dd80ea1b2c79e8113020a409a031cf7b0b461532030c54309fd012e262851c808b175420184bd0bd9010e1f583b8807700ec6d2403d80860b6a017c4cf072900a61d4872e804b05bc24e85db1b4d008e00c801d02563ee2010c4770ae214b2000c1b90002327c237802305e6012c64181cf004200940af8161006e11f4806402182ea000464f846f00460bcc0258c830a02073c01280290042483c0f5819f194e328c5fe8c8f0bc2123c8ce84b308d2309437f8c65007a050a014c04b1906000464f846f00460bcc01281750a02073c9268c9b249600f49278ca7099a11f465185650bc2110437f869d00523194030807917f900a60178dac804b) (q (ReplayFast.packedGroup 6 0x1cc03a81711d420df43da854102d2156c68443598b9e17e41ac875e8797173c31183e9075e101c1df800d003a00647b68113025603f414e90a30856429c1e58fb30ebe1de41728fa487971e3c1acc37d1d410c8620383211eda046c08980ff01d20d643be82d50f5d0d661d7800d003a044c07e826b1c950c861df8861091e0c5c0b1801908a60054039807502e20c843da885f055a1e3c05e80b118a90c861d7835909460c821acc00d003a41ac2f38f9504d603f2190c37d00be1c1c35486ed20d9058e24783bf10c20c5c101800d08b200642258015113608d414587c106420a6c0e487e902c60d641358def0f4202f405881b904222fe462c4359891e0efc430831708a6080c44d823505160c8414d87e908b200640e487c11c9622ac0dc85410422156c68743218f8209e4407428b880e3e341f18eb684070a2c101848f0df622aa145c3590dd242641df420386b21cb4374848f077e218418b87df1c0a1d0c361838120da14ec23084311cda3b241e5840b063e0c841b082030ed21d8c023875e840715742ef82bb1dd2080c1458075214e477c3c989d085170b04427905910b5080e6f18e050e7e39e42fc81450e86173c711811d0c220a5411f85050b3e1c5c2f784430d0e080c24884a705151f7e3b68de3101e0a7445391a105361fa21acc48f1c160d6437d8e0511551bee1df8861091e0c5c3b681230aba392c84d87b70b1a17fc84990a7114e0dd437d90cb1b72203a1acce011b36123c2ae83bf10c20c5c1ac90a70f6e217c2ae845d003a114c2258015049238ec3d7865902e21f4426d84ad0fa91ede00c84530896005472590a9055a426c26d85ff00e63df4117826b017a1a8415481ef01a10d6635e848f08a615741df8861062e101c1608019002a1e4c3ef882b055a42f46dc88732136104c2f8908d021e21fc31882a9017a05cc06881ef229e0d644408781222a1eda1accbfb06b2305a440c197030a33f243fc229055121ce09281230e9920ae43988750efa048c7cc47df877e0e0437dc44b08b215741df8861091e0c5c3c9852b0df60a6c3ef8d53075a01d46c5923504d6370a37dc00d08ba112c2e286fb1b891e4e160800d08a6112c82c829d0df63df47ca81131cb241aa18bc8370f262114415882300ea429c0bd8317104e20ec26a831f0f664134424905b04f21ff2415c2c10f26211482c882b1b36382c43f8e3b0f1521fe0838e05243520ae41b837d20de20ca3c9c8370f26209c853882307de0df443d85f7105521ee43f84308f2720dc3ae812310f61e4a43fcef50f1521ee2fb883707de3e64411872d02f63fcc41d479386f217dc3c9878b1057041c7f0921a8f273bd4876448f87fe3a247a58415084221ec24787931d1210841888e5510e5123e1ff8f4b1d12105443d8eb3077e0c7c18891cf10ea123c09186d90cd21cfc71d882a90f7041c7b680c5027d123e3be877906660efc22c845308961544295848f0ee121e629d870090ef3fd4438486190c2201a32ece670cba1cfa43ac5f90bee22f2430c797109b0ad4158482b9c0a1eba403c2b5055d1fe61bc87f39f3246e23f7ce3101d237723eed0930ebd1e5e08390bc8c5317e429d86288ecb0b04006801d003200546f490590ef11d1e092900a877f1d943ee8797077e22043f78877080235b433887471cce372443f47dd877e22043f788770802041c8868de110fe43342e48f310e7e372c7bb8764877f0efc41587dd020e42f413f887a8fbb0efc41587650f2e04043ee887b0fe621e410d91d08fe71fbc8e788768fdf1f7443d84070fde1e5c08390bd219a22042e487f310ea1fd680e8d668fe70efc41582c120b221fc6f382770b1a0b3440347ef8fba21ec1df882b0eca0b040908277100e402c43a87e18b6a0b323eec3bf04fe20aa2f1c41f21490efe3ee887b0fde201c3fa887f077e03a407d87f2877f1fd443f87650fba21ec2f187971f6a21dc3f7880705820efc43a829b0b2a41a43f045e38fea21fc3ee887b0b9a1fbc40381070d4a21d41f685952422388c07487370e66418c08b8e330da21b6c43b840520da47242f182f710991fde15685ff00451fd63f7829d100d0b361fd82cc8fe7484443a47ef8fba09ec43d47ed98d6093c82247eb835647d23eec7ed0fd6003422e801d08961f7443b80fd1d66418c2e28dc28fbb1f7444087ed0fd621d422e844b055a392c85e87970b8a03fc09287ef20811f763f588750fba383c43f47dd8fd610b43f7901d0fb91fbe7e48879070e0e2443090a710991fb63f6829d10fd1fb63b284590896182c203829b0fc21fb443b8e5b239e21843ef90470a66405a3f6c7ed0f2e1d942038d7720d241dc44047ed853a21fc3b2812305361f8415692011ffe22023f5c2c107f21fac2da82cc8fd7201c160905910fe1d946f18881055a37fc3cb47e786ea424c84a47dd90ea41b443b470787de3bca272c4e508e2144438380268783109c1e047db81363b5228bc51f0a2d1cbe6c584051df91c0e1ff85e48e030b94164870283cf079c12f90ce8dff47dc7d642e785ca0b9c7df4691863e0d1634883448d5f0fac2548a668d4b03ec7464473847632ca1ebc37705ca0b2435786d507ae1ad435286c308e51bee00e80fc8dc314942bf4273a02605920a1c0730d41030632f81070182182c0a1823504e6101c08d806d20f2) (ReplayFast.packedGroup 6 0x1e4e75985e30ed2048c75988911d12108438b88648f1f108c3fb4787829e3acc1df87870ef2048c3c788bd10ea3d7439f86d9063e21da3c7ceb3055a1eb4744810108423d844384787875e11740b1844b1d6616f43c1c59519911d262de8cc88d8f1db436388a70bee048c0a1889b02c60efc3a488850bde131443347498eda1b1c45381230286226c0b183bf08ba112c1d785950e2e16f443390a7221205f46ad46fb8b2a2212363c1430eda053c37d88ab0d8e22146bd8de3101d1bee44d83bf08b200642298015055a1e842aa80bd0a7e02c463146c78eda050c44d814f077e22ac2fc8f5d0e7e12d4755829d101d1ade053852c8ce7048c2fb8fc48287053c1df817b0ce6050c3af837d0d6e123c3be46b782f61d7c1f885cd055a1d34058810105ca1ada0a1c67302f6053c1df86fb02861d241ea85cb0f5e217c1be80b10d8d1d260bd812307e21d243d7885f06fa02c47c0813c8e933ba47ac878e8287053c08383bf02c619cc37d910d07f617341df816302f6053c33986fb003a117412487490286217c4278359244e0dd43f38fcb10b5050e00a823506fa1e0c7be826702851e0e1ac82810fa11d26006801d089603f48d48f7d02ca0c5c2e6881f1eb2200237dc2ad02f61bec3a4878184f61e1a3a4c3f11c7609ec6cd88010dd2414a37dc23508a6112c00a829b02e647b47da8459003207243c1878103720f0a339c14f02f642cc0b183bf0eda214417283f30ce61e8408085cd077e02c435bcd951c0519ce15685cd020e05ec42882c1115644342fc8f4f202a0fec39f8867110a39e484b8687244e435c0174503805e3bec3f2442f9112165445843c382d2084467a43158b2a0c820a7c31504fe053a1aec1070d95053e0a7831502c60efc1ae88a30eea05ec4568381086a1bac6e58e3101d21ada1aec163029e05ec456855d215d0d4e71886650e72388a0a7c16306ba1bec0a78353084e140c33988a310ae0fbc16083fb0eea0f0c0748ee5085d19ce13f83148a07109c456889b05820fec3b88e87078512968128f6f1f1d0d4e18a835d0df609fc0b183bf114622b444683811d3641b215dc38120da1bb435486eb0d6a0fbc172831f059248848bb414f8df6058c1ae9109077e0aec1a987930f32228c3a48857116e22341c0904f0bee1bfc37588171b9637ec71186112342166c2c885030fe21ecc25684a50abe1f2422181530ce6053c8108cf08f670b046a483b31c621dd23ccc45d08961bec0b1835d06a616f4884879902fa229c85588848f330efc0b1831506ba1bec1a98793070243bc74d84308f27214c456889b116222241be906d0b2a38921a9c163077e0b041a98853115a226c458837d0bee413c3758dfb1c463a3c2c682cd10250d4e0b183bf0f26228c42b88b70702413c2fb86eb1bf63fcc30891a110da14043f88425014e0d4a3c9c1630f2617bc091816322120efc1d690431aa205f4254885b109617dc3fc479382c644243c984250eda063c84a83ad1aa11e4e0b190a48df7058c1ae8315077e1bec759827f0eea22dc09187171fea21b238bc5f7098b0c7c26246fb84fe22b234dccef18a6075c69144618bf211822cfc4011eb50d76859831502c60d7413f885686bb0c540b183bf0b3e0fbc34d90ed0dd6372c1ae8e3101d209fc35bc27d1efa1f221aec59f0d360efc0b1877507de43b437486bd08b20064229801505021d4411981cd06b91a6e18a81630d360b0484b8687054d1a6e13f886c8d0f0e8c0538f3e8bdf1094852459f82c60c5413f88a28a0b372c8b4435d82e608261bb831f05ca3e3c104835c891f172c1acc5f907e23a8218ac163062a1ecc1408840862b058c42083bf091e20dc18a835884130824100820719e90c56160831510460df41f8843105820c54411837d0a0a1e2c083823300e6114c00a86e90dd61af46fd859f108a05cc1729097104e3dac85f8209040233f22cfce911c461ff42ca869b106514161f8850486b3058c42083bf091e20dc1f8883b07020d643c585058862129e3748d9b092302c4701435986b20efc0b1848f106e20ec1c084a7092221121acc3bf02c6123c22c8841107620dc1f880730582114c424855106b214ec8848d4d1045129e083883b10820fc403984310dd637ec74891a10ffa0aac912822702a644240da4491877e058c247883710760e04420807309220f6c8108da689230fc47b6887a891f21047fa882708023d2c6fa8f671b920dd41d588231066211435b883a88c3172c80a440b8bf2172c2a0862c879704947c24359877e058c2ae90af106e0e0442088490bf214ec1868f528643183c6fd8ef6862f1fb41288c6a85171ba48764257a3623812101cf8114f5058e0b18203077e218424783170582003400e8019002a0c841ac83cb02f60a2c12b829b0fc20a743f288951bd2224472582ad0b1a41a43cc4257801a112c0b28257103e1d6440082ad07de0df4504878684af095c13c87d084af08ec00e845d04920ab485e80ff0816095c13c875084af0b5412b8c86881709e43c043cb911222cc3db90a91b7213543e2881286b30c840b183bf0406101c1ac840b079601d40bd8d8b1eda044c07f87a501d20b52205c3bf2316058a1e5c2c1109e378c3f0880086b31dc40bd835907de1d7a190c16307d2123c1df8861062e116422980150642188c2fc85cf0796))) (q (q (ReplayFast.packedGroup 6 0x48c2f88055134e38ec3348e79052a1f1c0fd8cc680ab1f1c66385630ac2468c21a40458c0a090c31784131d12106c15681230bfe105c2f88b05102226a44098e3b02023ed4334866b05aa2c346e58e790d5203a472590a9080e09140228131052a044c07385bf09462b7404a81b700be015401c8707003e2bcc05a8092898337fc4f34231a406212c3ef8231055a1c7c3a584c10baa1cbc3b78f8d04f21d3a3a5cdff0e991cbe85486050c0e132c6ea827911c91c7e42582ad0c0a08c490187df0c0e130472590a90b1a1c7c3b6876b099609e4471471f9c461cdc7198e6d21960494439874b008a231a260c4971fda12f66ff88d2892f09ec4af423190961d5c3ac9203121a125c48883f10982243c11884bc8b030a0448842318fbe17c425d82310c6216042bd83750a0213d68d184308983480c486849712220fc442582ad11861d643ab86050c0e13d438f8905098201e439783751f5d1c7e4259203121a0ab44618ef51cd913d624b84bd9752244224bc84b055a230c3ef9203121a1d643ab86050c0e392c85484bd1baa128c23c84cb120a243c72284f511b60fbc1c48219092e10c438f86e921c624223efc5ff0fbe1ddc3bc88010c0a181c13d896b2152132c13c88e88fbf1f7c156884b8bfe0a923efc801109618bc2ff86050c0e09ec3ef82791309214e1f7919690a31ba4219484f8242281432d484b900220ae2f8866e900317fc489880115aa18c415689ad05720aa42ff841310962b844158e89161120ae0808e3b07de366c10186e9071220ac587484b8bfe206440d8045025920ae1f7843106ea0e0c2bf852515d5183e30786ea902f3a8c30848018bfe4492307c3fb0c1d1c4e17284ad0e251fe624f805c8fe717541ff8e2902811fc67188fcd02391fb673f81148fd3165c1a9436386c60bc21e2c3fb0789183e2f884131b9637ec0978eef0c1d1f9e02091f28fbf1eac3d689f3099641aa3e4c4071baa3e0a3e2c6890d2511ee7d0898e85b311ec16c41af835e064c32f40cf819e032c0fa47c1839e075438d8c188f6f1edc0ee81e103a6335a3dbc7b5186a074461f47b583aa077c61743718f6a2cd219fc3eb14150cee090837086730ce46258d45067a352a19cc3391aa60cec629433986720cfc62747b584fe2eca3d9cc21242d0c361f8830d1ea91ebe2ca91228e07425c76d40618c0e0182264d097099109162ea8ec083cf09140f344ed8baa1c0a010c4ed0041091612f8244834f069c0a14793a13a050a388c4250e211e1e84781428e930fec53f41898ada062483647419f8638ea02ec17300b7016c02e46fb8bae126483546c7995a065c36381a518011b1e65682d782fe3262131c12522fd06860d0924481cb098c0728246833b109416b4185830a06740cc8197181906160bf8187030a30420c9c19302f205fc0c38cdc83271b1c0c5819319f51b1e6658199199d05860b0815f088e3f5a360c5972439009e23880268d6f04a40e24673937626cc2ca89b88c9b01cc7b94551880e3db229ac0fd003e042437945038df6229a0a7c4590896053a232c3ed05ca1192168c31f06f20b42217c3db1b4d102e36087410c99053e85886b7029d0efe090813c8743173c83a8d6c851701d46c641f987de3e3c35e828a82f7386c21a4163895a3b120a7c2c1058a0e84210834c8287058c0a1817b115a07e4451814f08161ea415688b90bf20efc6f6904b0e8a21b471990a720aa215a205c163028605ec45683bf03f2228c1c083619dea10d20fcceb303f105ee0fc8143029e058c1df83611d66228c0bd8eb31146049422c845d08a6112c0808e3b208219a44468e79084e35ec3ba87f71ad23b8445c4361829e07e40a18163077e1ea415688b90bf23acc08388a302f644342028857238e425c43641f982c6050c1df877503f222b41b090b311450d8645b81230bee05ec1b085ef0fe621b21b0c8b702f6048c2fb888d07d23f1443688b70bee223483686eb1bf61844280812305823b5404a914482f70df40bd885683f3058c0a188b70eea048c1df81f90bde1c5c43642bb9c6640920fcc16302860efc45b877502461c5c436814f03f23fd445141f9916e22342fb83e9070237cc21888170dd637ec8d0829b0fe1050e0a783bf028610bc0fc877107020aec37491e68577366c70586c70efa0ab471d874c83f307e421783bf029e050c1f8840b070210c43758dcb0246058c3a4812f01d20aec1fd8f1106c10aee1f882bb0ce6154215dc3f1070210c43758dcb024621c444882bb2292216c29a85028e9317bc853910908ba112c2de83f1070210c437686a90dd637ec6e58123025e1d248d08e230a060a6c405474990b6224417284a905f60ecc65f45519df621921b0c123058204bc07483c70b1a173477c872710b507e60a7842f02c6006400a81f9080a429c03a85352176411c9218f6d017907e63a483bf029e050c217840b07e20e0421886e91c161b1c21683ad08521fdc42f842f077e050c1f8840b070210c425482e502c6442437486ef0e1e1af422c84530aa2116400c81cd0a7e15b41b081f91a391d261df842f08160e0465d46c78bf23d72205c42f077e053c0a183f108161d14719843120aa0dd484f440b9cf61e94156840b116510be363814302c6117422587871d66178c21787488f0f058c1df87870f251e66074858d06a5) (ReplayFast.packedGroup 6 0x22c047c08f027d1c7e2e583c18bf206e48858e0686930fec2138e9706920f02361c1e11a151a6e6888c4103c23482321c64303a6076c63b46439836075460e4625838e0714223864283af075c31281e319a5189661881d918711586312856118dd19c66e58e36893f0c9c7af4495893e12540c94631800e31ea042c08503d1183e25c8dce84b731fc12c825b18dd181e0928f171c7511f623e871a83fb121c26641df806e057a072c0e5083907761078c3703be0774629418783fa061c0bc8c88885f10bc6e445b381f6044a28aca5d095228da275cf6d02260fec07e446b8e9e066c3e544218a7a09921afc26d0fd6179a115c04d06be28720cdc19b045617dc026810708d61a942108a6314a212366f780e91e1d108608386a50842383c526446b833608ac2fb804d05ef0bdc2108de3143510866f780e9079b0f3471842f794c6287c11d82e19bde03a43f8419b809a08ac0cd85df1fda31f20cdc5f70b9a041c352819b080a045c074921105c1066e0cd859505c339dc528419b87e2388c190872d0e6e382c71986d11c0a10c4528819b147108ae156804c83370bdc8e4404d809a25fc45f81230bee182c0cd84211df609fc4ff8ef912fa25d437486eb0b1a0fec07d86891b9637ec03e8e411fa218444bc809501361404170865f0456406219ace9b1acd08fe7f983871f39066e4c184070336261c091823f1d7e25cc137c58d219508fe2ea84071d7e36dc2c68dd912f9066e09185f70b9e3cc412b8e75079a1cfc1f783e91c623f4436c897712fa03a419a8db512f101363058137033609bc4718a55084209fc51387bb0f7e013452480fb047d103e73c811c847f1d042c68e3b0cd239e408e823900fb0fec307404d8b9a04942fb810107da16549088e23064223bc07680eb0e5a1cdc11f8d9b0d122a0436a86d11c060a54275807d009a12341da846b0c7909be0cd8fb5024a040447382d51c76402c07486691b36103c6e58dfb0dd209bc098440f9f6a2932137c9ff0bee388c21984350c2216341f3833d1c8228fa0cdc1370c0e0abc34d819b0bee04843378630833704840cd8e6114b1066e20385f70242040471d82d51cc219a46cd867101d21f443e78dcb1cf212d46fd86e91fa2047404a82390d86297c0d1819b14a241042078375066a290c137858d0b66472428a8f4c84df179c6e1826f09863dcc14d907c83371f842da923d0bce370c0cd8f728d87359c7f98a51247a290a34dce4b0cd716343a0460f84de0a6c0d0460791c6049430381251c96163486588db0b6a402c47046079cc223aa2f8cd6d1b361a4c6fe435f91d2261452b8e3b020219bc33684090be217e416a86c314ca03bc52787cd0f9642a472584790b4a3de42a68dd50a6e291c52e838106bd10862ef84210c0e183a210c27b12e6287408085cd1ece285420085951d12108421f8a111bea0e6c5078465142518c67308a1e8c5f08ec313c12311dd183e13d8a168c0f181c13d8fb512e50ca621283288c0f260c50d8dff14c10b7616e83c68c0b101479145f580e608bc8f681ad08fa06ca2dfc36b06da14dc0558d750c5913de12185870b123922273c07308023adc1178f7d0212041435080411ece099c07e4159800a05621a6c23522a5056611781590d4100e620c8415014a0e4405d834d0072034a265c3251dcd12ee71384ba898317d4273861083af1edc66f8d0d03ae3112128c98314aa1d1c526424d849a094467944bb8806175478d447789ee395a1e7c0010d350f161fc83e48527100c18942259a3231340eb8ce88043124c23b8021044a136a118c3cf0c4d039e04a90d2808b011442582350462048c2f887df078a212c02280e704761814121882b09823fb415682930d121cb43468663097617fc318857b0a020aa430981f10b1a393418b44bb8f4e1ea425d82791305130615686050baa42a47c687871baa09e43bf43c58fbe08c442582ad008a039c26085ff078a26ac0918ef913fe183c90a43c58982048c30285ff082e17c42098e3b02023ed433482d51b9639e40748fd1078a025457f90410db20dd419a8ae906a214949008a7489830ab430284170826175472590a91c261e1c2c68dd50f0a1ffc1f7810120d2080c3e983750706200c29280a706a1039e02284131d121814073880d101e1f24073841310963a24583880f055a269c406804504621f7c0918417098203a426583fb046a16fc70186691cf248041408a71142e12ec8a781f10c6215ea2dfc0ab0162439c57844cb88263a24583812315f647ec7f38dde8983104c74480e7160e3df41408a1681cf0114209884b1d120ab430280e70f421e743e484131d120ab413d89e681cf37fc3ef404590961f7c02280e7098237fc85484131d120ab430286070f421e74265827912fd13063ef82311096011407384131d120ab430285ff048616fc1e280e90fd213022dfc5c10b7e1674077921119c632c22dfc27b17a1039e022884b055a1f7c30286071bfe039c3d187a51fda27b485484cb04f22602073c7df0462212c0228dff055a17fc0738fed047616fc4e28e6d0dd21a2408e45bf825a0aa2073c7df04620114091860501cd158e07481130c4a1fac2b0c24f19c9039e725858d1c46090c39b8cb30cc6093c09740b5870e3f647f94093a3420156902872c808b1f7c118884b0c6201142098e89055a)) (q (ReplayFast.packedGroup 6 0x41c2a8865920f611cc39780c103720f0c272447387461494343830b0b05039614e849f01ca3ba46f189a481cb0a7484b8429080e224c5818f270f4a180c19380e508e5008620383910a2a046c08983e1020a1c74814834f0526008406d451580ea42da289c46f055114460dc876e89cb066c52742f785ee293a24fcdef0aa200d420381a30852425c14e80fd0036049c79387a50b56127a271ce3b13c1137671d89de89a738ec4ee44cd9bda381c2e58bd689432f646f68be0893317e42fb8be0892b1f6486b4481854245ac2d485b90bfe425c29084290e06387c50182af064e471435b841c88e348043e291ac88df0e8c2928687014e08b4704843f8b0618fc1858017802e07d220cc5af22d5058671d812302c248044c843f3808a3de21efc0b10b8d0f464f18e7713bd0be67cd869684b30e8c12c42cb8a4210a41d188d905960d2a16dc9e113be3fb44d242d391262254736843516fa0dd41c08bbf1e220c9487080b91d310af62f985cf1bda1cfc6028dfb1382467c4c891d50702275403a80a704520d941c541818302179a132c21b248d096629088d90b063aa4193860e8447028476741619ada278201ec03d04b22caa08ac0f71d0100f608a8ba302c22e7c01e8e771735058649d8161139604545d18def01d2088c32e8ba0844705844e58def01d2088c14e8ae4844724ec08a82db1745071e09290c482c300f45cd811517463ba449d4115822a272c0e38b9f1c9616340b087411741071e08a89cb007a3ed45cd4199804e3dec14f8f6882c304544e58125010e366c37486691cf200f45cd816113fe2e7a0b0c11513960664595905b15ca0a7c11d82231535045612c82ad165500f68598b9d02c2272c49d803d055a2e8c29e85cf024609941e08ae505362a6a01ec16113963a2420a8107027e02ac7a58375080242cc5ce886510c62cac1768df50cce031c5c78b61022a0b9429f803d043644a469482f9182505862008eff038e2cac2008eb317422e740b0843f1bea0e6c5c7810105a61ccc15e8b9f04f60a6c57242d396c20b945cf85cd07e61b5a0b0ceb317423b8c1888df506ea0e6c5d18b6102c22e3a15ed1a11535096612c827715c9096613f8b9f0332272c4328863246d088e0dc828e83e714f410d8fd2838f071c8598b9c838f17c449d4199856a46120c1c51514c1058617285f302c105fe07c8e8082eb0b940b0c0b112e1057e700872c821f14ec2f98509063e0f44359872d05a5043628690f280971004083811480770e0c8274033806600ec37282a480770ac4019c0bb01aa0e7411a80d901ae00cc02580850a9600ea042c0bb073a0dbc734841923b5012e05d801f021a417405c403b8a9214dc1ce80bb046a035c04a80d9004e11340838ebb00e604fc154811f083207cc3dd858307b20f7c26e81171c9203a42c6803b0266196c33286890e72012c40c8dbf1039012e132823b023a22ea01dc75704f241ca018c0092051009e11a829f02c2009c1d18f970a4215fc23e8625021e01cc2fa8f8701b1009e0b0829f009608d430581830062009c0e8808503b900c611a818302c20a7c14e847d0e36057c6b285830af611141ce803b0ab5009e11a82b50aba043c0ba8073036a131c395802719ce33bc670846f04461a0c3718d710a22336427181c6804f05fc11186850cea00c460a80271a9505fe6998c1308e2009c27286771a6a1c2481c8d711a25043e11a865f0fbe01a4087811102fe16ec24a817082ff1f7c670819902fe1fa467641838c32144c14f8db300961d2414e816121d603a4759818304b203840cb4259853e1f445358a6f1e6e29a20cbc24d19ca096469f4183846a0a740b0829f21d6144c6d9804b0c321d2431881c903d21eca0b0c62502c2187c30c8197053e3df411a829d2056144c2908db30096197c15e825b053e14842898db30c321d2424087d314d629bc53487a3218e29d20b0cf7d053e08d414e84990af6060c81e8161093a1f2a0c1c235093215ec0c1829f053a3df40af8113093a032c0eb81ae893308d431282bd853a0a7c7be8e630101060e7be82350b060a7414f8e630c4a02060c5865e809708d48028081014e0a741d4804b099a12842908f9709a612640e8818281030ea415e8235025a020212ecc8d1966161c0708cc904ba31a23f8c05720f203420cbc14301aa02ec01140d5858a03520c5c197031606942ddc1790b75065e670819702fe30243f4c1a519a11f7e0c58ce1032e30220c5c1910316304a24cc499034a35cc06c436b85860b141b581428fa30a743e847cd85860b140a1839d0f991f463128a70894308d41d185211b3e15fc25088d88f9b0dac6ce8d9f06d91f2e0ee81828f930a7431288ec8f7f15fc2498582840b346c6aa82051a05035616187bb028502a61c18202802f0354808857e8013005c00480a88307197c6568c990d46060c7318cc08f770e741b647b78016006c07e4081875202023d2c4070346373c8d78e488f47187c30d8f908f430444850479d8c460aca01dc5ff053e0a747be80730bea3dc48308da70ff23e1c36f83fb0076490a312c2b90c491e16008800501f91dfe0778d891d55057e0af80f11d010746000876f03a232aa3b7c001194907460e88c8a8c4b0a7c14e903b059e18943a5d08703bb07746429181184d075e3db81d68e3f048c38f472f838a) (ReplayFast.packedGroup 6 0xa6c5e98afb1bc62f5427a8bd104de392a27ac95315f608ec5e981231cca23ba24ac6250666012424a895289cb37ec8cf449597a611e62fb846b892a467a21fd03923c23de21e1c123093d0d9e2fc922b1bd903de2fb84f481e704041e540b7a40e1cfa024c03d004201244aa80b701ee2474079836712b2416c1e143678bee0d9c46683d1a15a38ea1e1c277121503de1e1895701ee256414f827b0f9103de0248955016e0ab446683c312ae0fc43b387691fda242c1e88e6d086224b41c0840500ea3c444a3918701ee3e2c6be43d18dd21bac6cd8dfb1c06468414080ab11ee23840539242878701244aa80b7055a2334725858d0126256414f905b1ef623dc81c890b09ee40ca049c1250126432c47b829b12150e7e28080e6816f0bdc05b891d01e60d9e32c827d11c102de4ad82f7020e025c4ab828106ce238405580bb244a02da04bc7670ed248dc32c809686cf01244aa828111c208bc03980d906ea0e7c1c89241125a1b144a342f7919a39544ad4275a24e1ba205bc92d20ca251a024c049016e247407987670ed2132437382a481e709fc4ab40b78562012605b88cd01e6255c2e682ad12b61d9c3b4823506ba1afc02440f3816e233401387670ed20b6c13a40b7816e3ed44ab40b7824a009c4ac80991cc2256a04cc7670ed24734373809791c209e44854049928e3d6449640218786008401e80b705ee012413f82b1020e1cbc15184e520762ab2024c107024620bc419882d10622d0c1558e1708f208540dc83d1159a48dc5a283f108621ba437586ef0d12372c38790d7051e0a042fd85fd047a28947be9225229603a40798b1d0266007c25483670132025c024856d0a0e14e431e43d184960a8a17bc0b700420f0c01e83d104fe09dc15881cf07860084091803d087e0a9423584e517ba17dc17b44e5820e101c85e8659246e3db422684550292051c3dc84dd8a2a061a235c887111248dc5eb443f8a520a8457e8aef05f30be46fe43d196860f4409180a708d62d1c2fb843f168a0fc47f68acd08f210c437486eb0d1237ec14a8611050206dc2808a25044e47f47be447987120e0458e8e6b166d10fe419882f246e10fa235c46b20b610fe32c8acd04f228921e8c833105e041c5a485f91bc6173c5668c05163a029c70b8dab00ea0e7c07b80f31e02034a05bc021007a02dc1e882a6883327fc5a2424d8a4a0e8c1168687014e09348fe8525074608b43438dab087d0f4601e83c305b7149408383a30d0e029c16d40b787a209fc05b847905461064445848088f309fc09182a308f22ab424f8bde88f3425c21484070b5e3e4c793827d0f7102de1e8827f212e09dc05b916b0542161c57f88091d610f4609183d1055620bc24f8b4909020a8a1e8c3d108d72d14150916487a320bc26482a11692378c56643c380420aba185ce3b0bee3f048cf42f78ace1a2414a811d0246086c6fe81bf1d961a546e58e3100561c644bd42db845a1b2c21f429984d63e52126c0db01ae0c2c808857c83372f8477489e0816f029c11683a30a4a14a446c857f0f7e0c9c2ad4021816e0ab401040e597ae2ab40498bdc804300f405b80e50042066c126816182c20a62126c24d0e6e0b6c4ff86e91b36134c8d084e285b72f5c8d08bdc85332ab47da899082c30a6c0b0424d9c6637344ff84dc83370a7c14e862503350926126825c83372ab413d8a6e80430394725858d0492066c21983ef0042392c85482b904d61b1c7be8f111465008672590a908f201142e28f791bb6115c0108554849342a42ea84070bfe0a7c7bd8ddb207232a402e8c9903ee1f1a072c2ad01c9058616d8e7b17ba37fc57f40e581ca009c124829913fe1ba46cd868902c10a6626e8bdd155a19a42fb9228849308d405384730699039601380e483371ba43758d9b1bf6388c2714159a39a32640ac92230b4e09241388cb282b301141158f790aea1b1a072d1cd215210b411a87870a261b1c23586e6816f00f4072819b0532041c0918e1707862f7c1f882f708621bac6e5828114a201cc7be80e904f62c0c0ac80f309ca02dc75c924285ef2f6c1ba838105ee2efa1e1c10705a60fc426687451c6610c41ba82f706ba2db217bce17064a02ec05c81a7027e0db48d381270072126c2a9845b003d0b4e2fc8bd70b9e30141ae8b7a857b0f9c776419b807a039401382990932066c5f08bdf1bae27fc88286e90d12435c14d8ab085330a644f18fb517bd0a6677483d0833708d401383a30246378c702873f1b9639e46fd819b01d20a643088295026614040db809503b640140ad9145018218fc0fa4299820e385c447889116020a6407b80f31e01066e2e78de3004e048c2168f7d057a066c169829b07820302169c28115fd0af65ee8281149d039607283c305ee126415e8ee917b638ec3378d9b16061ba491182d2857b27844ee82bd13c50bde2a880691bde00d432c81071c2e048c17b82a92446139424f80c089cb2254449801e893f173c1e042f78aa237bc01a865906ba041c24c84070bbe08a414d80fd06be006c00e81270d1e04fc05d8b6d19d60bda1e1c0e5053e08141e1862513210f0e7748bdb156204043e382d5043a03a47be8a50840b0a7c20381071bde154414e835d0cb21cbc01a907901fa006c00e81270d1e04fc05d855716da0812072c23501ca101c0d1842d0566))))) (q (q (q (ReplayFast.packedGroup 6 0x295a0fdc04d130906b60778dea819f033c0d641bf841609c4147419b88ae155204ec0ed01d611e410d85f7024637f404c912d0d261a5c1d885910b361a2414a81c1037e027432786370c72040c2e882e90d61066605d8308830314fc1ad415984360e1c2b640e58436142440b40df82a6028e08e91ff1c61024e00580490126028c5eb8b4308022224443828503f5028e8c289dc812701240058b43179e2f5c4ff86eb1b9638c414480e91efa292a024c00b012601245a2821b08023fd401e8dc921aa2f72024c09317a2002c5a28049070e0be2049c27f012502660918eca8127024c759809300162d040248099020e01241f883870016037414082ab144a01cc11380df166e02ec09f80d1024e028c15084ea81bf041c024800b0a7e12949128b1c813326cc1f88097a01e4092049c0930016025c4d98b470bee048c7fa82ed007a131459b409780164612049c00b168e2d042ab80488017002c04988cd012e002c04c80df004e256206fc0990016255c04988cd04de00f42fb85cd01be254c1f882ad12b63a841c1835d1259037e0058093119a09bc01e82ad074a256c7a5892d073240544a340998016255c04988cd04de00f44aa809912b23acc156895312b60e1c24740998016255404988cd04de00f42fb85cd0132254c15683f1070e3a844ad4099801609bc01e8509012623343b3876908020ab44ad90b50b2e02cc48540938126009c00589550132024c09b826f007a0a7417b829f121613dc7bd824511ee08ec7b4850d1a79026600580931d66254c137803d070e255c1f88fae8127002c04980df12b209bc01e809912b6399c0e3873f121637ec14d85488127002c4ac80df04de00f44aa80931bca256a049c40700163afc2c6809281bf002c4ab895904f6242c092826f007a0a6c87288f68017002c013812301ca002c156819902b237bc2a88035080e068c137842d0856041c01e82350d9601a40cd80fd0552006c00e80df0d7e1a3c178818107ca130c2e984770a2e15fa0cdc2350536066a0acc19900160394156826f007a00a411a812303360a6c0ff85cf1bc62bfc0ac8ad883ff2f845ef8fed1605066e24c819b2096127c3f18aa30fca1afa0cdcbe121ca2ac20ccc00b01ca0ab4137803d21662f545e9812321ca378c2838aa882c3103c39f40e581ca009c00540e5801642cc072862302c209bc01e81991dd2401c6f1873f134a37ec14d8fe9132106664ed81c71cce2bec39f829b1bf63fa4554416183362f4a0acc38306b1039600590b3024609bc01e80e513c612645f08e9315620a6c6ff8b0281cb048c00580e5080e473475f90a921fa0562072c26f007a0394014819902c2277c5bd83ef141105861f884310dd21bac6cd8dfb09c63fa40b04199870627047da8b7a81cb2f4c5e8827b15f60a6c8728aa8801703940058199055a2f6c2fc8eb3179e09bc01e820517ae13342e583590e7e0e0c73c8b7921ae04b455541fb81662bf20ccc0e503322f6c5ec812304de00f48728de315560a6c57e4199855a002a072c19901ca188c005826f007a07ec10284cd05a61d141f882ba83f73acc2fc8ded0e7e39e486b81fe83330394005826f007a188c6f28891111e12846f18745160238cc05983e7080240945e940e584de00f40728eb300160ab40cc40e58016041c137803d01ca10046fa82ad05da3adc5be8be10ab62efc52883850e250396005826f007a0ab41ae856717c1002e3ce80e504de00f400584d30cd2372c289829f1555002e0728eb304de00f400589db070e037414f899080170394759826f007a002c0cccbd5070e0a7c06e8ab080170394091800a81bb026c28681b9042a079433c867d0d121aec7d190d6801717fc137803d01ba101c82d8ebf215209147bd829f0b46128c6ed81990a2a046c08980ff020a00c438e8f6101fa0ce4005800d06ea15340fd8aa281bb09bc01e80dd070e0d8206eceb304de00f4441888502023d845db80dd04a601d409686051552128c0fd425397a22ddc25481fb03ff0a7c55441fb813614340dc82150ade079433f871481bb09bc01e83750aba101403a82eb21c2037418940e5824609bc01e80e517b6278c5f08499047e2f546fa8b7d070a14247f9872d0e6a1a2435e870f052a44545df839b1dc62f7c8d584a903f615ba072c12304de00f407289dd17b217dc8728aab053619bc57e40e5824609bc12984011bea0c442738f4b21fa0dd41cd84df01ca25f4270860081cb00f4072918f1779039626f803d0a123fcc39687350d7a1c3c072822903fe43ec88a8bba83ff1424698856903fe341a072c4df0a62039487d8d568aaf0fc405a425384de00f41298387086a1ba43758d9b1bf63fcc271425384de00f45e985090aae3fcc662829b0e6e43c40f88afb0cc6090c64682531c61159e5ea8b7d22b23fca2aec387070a2dda2adc55b0a8214f45dc455b9ff62f6a277c5d520ae13ba2abc03d0a62482c66245499fd223da29ccded12b5144e0919148810b152c0424181830241aa283c29b15f513d609285f90b7d124e24985ec84df3fd4199804912a609bc5ea81230b9e378c57d829b07822aa2137cff504de0ccc0248bcf004e13d4554829b15f6141c8e682791491141e5e885c11cca332227ac33300922f4c2fb82ad13b612560dc860684df3fd4199804912a6048c24a8aa9053e) (q (ReplayFast.packedGroup 6 0x2f4444f88a3098b041c7d4443981f60fec262439f9b360fbc4284271820e385c3f6426593ae0b944e2415d8a3e0572057c295073e184204ec003004a024c1fd80af17c6048c13889ed04ca38ac07482b7235a083c04e8abb00e6046408482770d42054c5864271804a02bc001809307f6041c13b8b0d01f62a2487e8107151232640b48a5a84cb048c0978dbd1b961a5413840af8006009404984c704ca02bc21c44c7804a000c04983fb0caa377221cc0250be2279a132c26504ee00944d588151ada366c37484351cda0e1c56f804715d109960128438815f000c01280931af6099405744c59512054c039914c815f0fec01287a713e602bc10d89cf0de2011c1f789c484e3009413844c18bf246f470244b19d5e0ea62ea83a90b6a169425842dd844e460a071c32d080e090c2c380e301c2112403a91b305b912c62ea80451c410f7e09083de893f0e1c8078434891f1634391446f8ce219a21e6c143073a0daa1d4c3f90b62130c2f2419d80ea133c32083a881f303e40ce432d8b6a370c2374025804a201a181c3ef086505760ae81f4826b0fe42da80fb0fc217846014025826a0092129c5f9079900ce1968032826b0ad431182b0804b009442640af870e10d43758dcb0d6a37ec1294025826a000c05780250bfe17541fc85ad1cbe41642db85e50e56041c1814025a0b619640128c9904ee05a450a42eb90b207e443e40af85d602bc892446f81f63872129ce350b1a14241298610882f0db40a142538e7a3ab41638704826b3d94199800304a611bc84b849f091e16b472f91c107f21c447548ea701d2105c77588d91152217404a83ef1b0a04d224fc333099212840108882893306e455c44719b6a1e6471f446f89620ccc24f846f024611c424c42538006094c4268659080e0ccc25090fd0042450c52442538666094c258848e84a70ccc12984b18bc24492129c02104a609dc57d44a187f216b475f449f80422f4a24cc0211551123e0108bd48877435c7e68512887309dc583440f887200ca1f1cebd0cb6366c3448e0b14f60efc2fc83d5052a081c31643a980ea0ea462e43df909e4522165c5211d4a105c16543b18bae174c28b437f917622f405943618b1a0d1a1adc5cf1f610d6645488ab246d01be03786a08677226c44c9236831b13540c68a82866b0424034811a861310a471e4305a3f22fb2001c00310990be6256864a85ef378c58442eb880e041c8928e1d04d63db472485e70bae1454225844d246d0b4e2f48d8f0bd90aee2e78d6d0202365204cc53d0961000e04c8003056a0a2675982a484a30bac848400384ee000c04c8b0704fa286c6b385050dd5027610d821714b5026604c8eb30132176c20080032166459c1288ff50006086c04e827d14c1027600182b70d2a37ec6e586930d12048c2fb8e311fe60514435809c80b7372c73c805a84a309f452d424d8a4e146206fc2c91389028e1ed83e315110266126800301320ebc15080df07d210cc37486eb04fa366c3448dcb1bf609446b68153014627ca06fc9e717d235b4334827d1b9639e46fd80df14a90936001809905120fa421986e91b360934147c2130de10a264f38ab50242084c102424d9ada265a04cc24d05420a241f484330dd6372c04c80031c6209f40748f7d14c10a26001824d01320a845f4424d8132000c12683e908661bac6e582b50de20a2471880e922d90a26109802e849b041c55a81b583721cbc6544053888a131c0294099800606d415b86951b961a5c7198e3101d237ec2fb8611013202546b3889d11420a247be8a5502d209345f1822d0fe23242126c509013906d61448003036a0fa421986e90d121bac6e58dfb041e0ebc1ae81230bee0a547e88e311c46028c0fb80950766054c31f87f1192506d610783af113e228c10d821717c62954126807302a60d7435f8ba7036a044c5c08bc3094603a417283771e050a2630585da850b0fa4378428381620b941bf87d684e337f44f640eb86fe0f7a001c003216603ac001408f8ab2404404740eb81d60ebc15a884b1ef2150c2a5921304e21edc70e427182861e94152426f8022041421d40eb856a46148e6905b015e09f40fd40af880e068c2ea8e130f2e1b9c00980af010a0bc2057c1072171000e0018807080e1754083920d1e960f94182873080b737ec0514003800603ac02d8807056a212c057912481db07dc147405b8baa016c20386590f2e02cc7b6844d08aa05240a384dd0f85016e1f4840708661ba437a8d9b0d3235b413e82b71302083c1098073132a43440a9805b0d4103ae00180eb160a03bc0768807160a1964529802502d208ec63880e119fd03b65f28df913ca19641418a5281d7000c203905b1136226405989e517ca0ad46b6827d0cd20a9c5298dcb1cf237ec06f4003866a000a057c4071d7e16ac32c84070baa17b41ae8f7e815b105409f4003856a0abc00184070cb243f413b91f11931000e2ea923904e2086c00191d313d1000e2ea9239043609bc090828501d603b489b833b056e02b405786930d2a37ec2608689024217dc86a8a81028a0afc0014285824204bc6e5912a84e3101c32c8797016609f43de426f84a61e6c3cf89e9056e17dc34a80e51b9602747184253880e19643cb80b306ba113422a8149028e1ef426d8186841731e40708d26840b040471741ff809a) (ReplayFast.packedGroup 6 0x131a1facdf5080242cc7a5839507ea259a1d3cf6709ea188c7fa8f4b216646141d385e511a113d63118eb3230a17f218ec31d09e9188e7a580ad018a15f230fc29d12d5186649a86ab12250a0e2ea82828c1f04042e68d951c7518164b5800316b1180e4a78003167d18065aa800312cd17f64dd800311a9005e153822d0d0e18fc00b45fb853a012a2f8c5f905290d4e88c87370da20d4c74545e58b8e17448ab88c88b7316e44d8441f883e48c22edce55118917464d980031199171e4d78003118d170e2cd859107d60b9c7d245bf8b2a16fc28586150e661b6c03980750b860a0451c45c38b9a1aba2dfc5bf09650436286810d1a8e0b2451b40df86ea0e6c2e1850b09d61cb439b86bb13f6037c4e745c389662a941e98a9c8b7f455c55043f586ea0fd21a9c0e906a50fd64b5896f126a0fd44a745bb9fba3cec36684090e6618422dcc9af1372455c4d945b58bee0c8228bc5df0a2d16c613d88c28b5317e4234440d800644e446440e581ca103471745a78a7e1c0206fc9d701be3c722d2c5092321165e31d894e8933461424c89af136626c42f985968b3f1b045744137826e3fa22cbc137223115f62008f6c8a8325b42a0894c8af7000c49b8933126a489c496457787da0c522aec55d07060de458d45678ace1daa2b7cb53000625922b4cb6316fe2e941bb8bc0890b417c2424567800620d220bc2c3058a105a2aecb1f06ee2ce228dc51b1b4d02a61f780a8806f00dc874455b88261c2a2accb4b0006257227cd1e10c65073627c831b21c207322abd13b124105462d2815085df0134474400980120bba2a7ca8b16ca142c5b443d787d60f5a2a4cb2d16820b2458f40ad820e02b2242c48516de0e145c845459192231c16488cc81bf273c06f89de8a87251416489368a4f253409287168a0b248c2ca84c686a315144a6434b936214244dd42df85be23ec49f850f12cd0b7e16f86490a1a250a16fc50b0a9d072e285850f175d00fe6cf834b06a200fc16f8447039513ee27d8608862b172c2f9831483bb09a487a81d10396077224cd18513750f8e74586d30d9a19943998133081a4462057c1231c0a1cfc6e58e791bf602bc099416182c238121a9c4011bb90d1e2828e048213073c31282a8809704241e1804a8447026c2868c52826f3c1c3d7410f95920b245634109821e04dc15940a181421bcc082810904450bde039822f01b50b862878346821f012c0e7810f05ee2c2a087c04b039e043c4f5810705c237bc07084990e5e4002170c04b021e0b8217bceb30551043e75981cf0551012e08782f706a6043c0258e5507c512ae0c5822a87c70f8c14f8bec87c737fc5854353821e012c0018acf16a20d4c2558b4102420f8a255c4ab1cbe03a40018b51024239444fd865b1d590d4e025810f00062d345a88acf06a635fa255c003169e3c2c5a8437b845a029c89e410f9d66043a1a9ce710e7e372c1278e30821f043c72a804a821f012c090810f162e0d4c7b28aed21660e54588871715f10d4e58a8b171ece44d2087c04b021e0dec1a9440b8a62352a1bdcf6700163fd427b837b176a08ec6fa8441171a0b2469c437b9ece37e400543538096043c02581211ece002c07782531d2a0d4c5fa410f8006043c56a8f0b15ad043e0e380031bfe2d72041c083023501be002815500dd01e61bd810e8097012c7598079053e0bda03cc04b1d6601e21fac5cb0952102c17282fe85ef170c55c42e1961609ec5f542538b3a16645fa404b8096094c17b85cf1bc6269c703873f1b960b841fa8b0685c3173c703873f1bf636fc6e58fe707f61fba129c9eb17da2c2c11d86270b2e0b845f5407980062b3c6f18b5080970ac41598079009642cc2008de304a62c4c40c881b0a85094e2f98e670e7e372c6fd861104a60fd67428dee84a7094c2848ff515d101e60258107080209ec03c82811d6e287203cce7d0b2a149a025d0b308020fd458b881f103a012c2a18b14809717dc58885cd1ece002c88283ed24220c840748ae30956012c03c8a1e87eb100413d83f517ea22f445d85438d1e3b8a1fac3f50016167431743f58bee385434483f48a4f3d9c005451f8b2e39f228ccb530a122cc20abc15700a5145e2c685951cde024a283c143017603540d3450580b61cfa0e0c5fd03820a52275c5f3233d079604d850d03c9138e11680a722a50e661cc859e89c3451c06c40178a4a11cc0538016815b02b4744409d813a4862177c36b05dd133605084cc834307843da40f181e2068226ec0270dc9134e13080e0800709fc00144c78016247207cc3fb01f112967bd85430a8e47940a18dce86330ddc88d42e7857e0b9a15ec5d70631060e1f784a4813b177c90a40778956060a012cdb504d638fa001c003004a01dc04e425397e2378c586420d8156083203bcf6700ed027604990b300ef131c04e802500060ad415e8021024601dc26989df020e385c12986e517760de426e82a1155a07140dc8213193614442bb8ca089bb0af4012800304ee2bfa269c2b51aee0b445ef86e517750af604e82b5004a201c158878707f6377407480f51c62372c375843307de43041ae885484a7000c091802517be397412982bd086501de091800300420ccc0128bdd04ee17dc57f8e9304fa2ab4526815300ee016c5bd86eb007513361d18da2898f0ad41578003004a))) (q (q (ReplayFast.packedGroup 6 0x24444838913120a455c48740b79d6602da067c911097a25aa05bc2a5011f3acc0568311216637d47b3808f016e3fd406f829b00160b7c0678395026e149c4b241378b2a04dc8ab8f39125504de498894b05920c7c1bb85f7026d033e05b8f6701be002c7fa90b305360b7c2988df5015a187c4b3893522a20fb41c284a9019e44444a740cf870a3ff41cd8413019e350c6ed8d9881bf461404740cf89520e146a08d4e811f02b40478423087a0eac1cd85ff054210bc6b1860b0c923fd41aa8510811f3d9c05b80ad011e17546c891731dc6104c31985370ae637d41cd80cf119a235446888c70e02232a067cee3073637d47fa83ff015a45cc2ea8d91082618cc2b984ef1bb60ab4153805d0636155422384db044e054c067408f9ece02dc056808f1bea037c46688d511a623448ab88c681bf37d47b382ad01be248c49284c71242455c48b40df85da037c13f8957126615bc2d3894c81bf25ac4b385971269023e7b380b7015a3fd47ea83a5011e233446a88d31196231c2a28595063e0ddc3d780670c1a1b3c25185370d720d0428083ab0af1023e05682ad054e39cc77f822d082610541ed83dd0c6604fc0478f87195232640fb8cac816f02b47fa87610ec602dc1ff8d9122e63b8c20984a31e0a24fc06f88c91bea0e6c4948939024a0a0a06fcd9108263de429b8de112863b8c1ba82ad1232086c2b6870d1bf6455471140b79d663fd44a0894304fe246414d88f31ece00f42ca829b1ece3fd466490f51b6633140ee823505bd02b6216817500960d1417982b101be3d9c0058ff502ea3b8c1ba80b706a20a6c17091cf073614c405682c902c643dc6a5416385920fac5e6802f01360c02056c0df1dc60e6c8e782b105363d9c005834507d63fd41ba80b706a202b44e98bb515422ebc5cc85f7039604041a9858d04d6184c7be81130e6e290c02f86ad02c50d4e72485e70b923dc4251805f1ead0d160ba842d00960ac406f8ff502ea3b8c1ba80b706a202b414d84b31bea0e6c5b58b8d13922dd404d850f02420c3e2fb869082eb02dc1a880df05623fd44a2896f1dc63d9c1ba800b02ea24542ce830f126e150c19f86cf0d72473c1cd89691e3e2542187c0b705620d444b78f67001605d448a859d1fea251405688d708020e4c4b489510a123ce20bac2b101be3d9c00580b706a225bc7fa894505362404287817505c2150c8e7840a82eb037c77183ff061d02de2168175016e012a180c467060102de05b81751bea0d4406f82b11fea0a6c20f82e100160d4c7f881211dc60dd4259809b239e0e6c1a285f30a1e1a446f28b70868b2e1c5b9850d063e17e41a2435381be3b8c1ba82b1083e002c7fa8df505c20a6c05b817506a202b41a982c9239e14c41b08fa11a950d864f7802f0602143404d836086a7271c09191cf0736270c38b89be816f05d4216804b06a602dc1b8835101be0ac47fa829b083e002c1f58ee309ea0e6c2f98fa51cce0b9439f8b9309ca2a6227acbad0736173c08085f91c1a2e5a1a9c37102ea02b41588ff5085a2734025829b06ce263a05bc37102ea37d41a882b101be3fd42168b6516d23b8c025839b05362d7c54580b70c510d466f080de82eb37d405680df05623fd41b88ee31ece3784005817509ea0d4c1a88ff501be0ac40568df506e23b8c6f0817509ea3d9c00582c905360b8429882df1a950d4e0ba8f6700163b8c1ba8de111aa0e6c4a7835305be173c080822907ad13d61ba893512620e6c2f985a50a3a24aa1a8c39b06a2243c43c890882eb3b8c1ba8de1125223244a185f3073605d449c430fa46a09ac2f385e9061e3dc2200cf1501bd02b605680de87a717dc91d40ad9dc6154406280ac876b211c424923686e3473c06f41f392ce07cc46a4353929e24d44b391510a760ed2170ca850e4a179a09bcf090681037e216813706e217ec09b842d01be012a144c09b05c1037e85983d31fea04dc1b88f67001637d4144829b06a6037c1fac5650015037e3c98f671bea2e2c42a8b8508023d2c05980de86a72fd45c48649072a0b2409185f901360d4c5e543d39fea0a245d98371026e10b4025829b153a42cc1b38baa86e33acc09b800305123fd45988b5b16b2000c85983951bea15bc59e83d316450d4e1bb8f990d660d0a144ceb3085a04dc0258ff505120d4c14d837107ea42cc87b90f88933032c62943f59ece002c90880e92166044c2df8bae86e33d9c0058df50c922e345da82c921661104298872117e50d4e144813700063fd41b88b5d1ece2d248598df516ae455c593428985123d9c0059227026e0a24216804b05361c7c3244289826e3fd4144835321660e9e7b3809286a717cc00183af06a637d424c4289826e000c1448f67168d0a2609b8003108621147fa83af1e9637d424c86670af904de7fa813705120e9a1dac2e50df90e9e759894112d624444b68df51ece24cc4ab835185920fac2ce8fdb07690a267598f67051204dc7fa800b1bea0d444a2896f126e455c859896886a337d400584f512861864859896685130a2409bcff5026e0d4414d861f128223f46fa8f670a1e24cc4ab82c9074e234c09290e511f90e9e176894d06ee0b942a086fc86a304dc7fa896d12823acc30290b3072a0d442b741379fea0e9c14e829b07ea37d47b382b5098e13d44a28901026e24da27ac2b5244e) (ReplayFast.packedGroup 6 0x85468982cf1a6500b60e78009054d003e2c6802d0ce50026033829b001200bc00788f911fa17dc03bc14100ed03362fb83f1016a23cc6eb808f8b1a1654086400f8536003c04782ad132d023e14d808f00aa3b62047c00f0536019c047829b0bee3be477d80a30a2e002c21282ad08f5023e1568992801f0a6c033800f156a03c404782351efa044c656865f20f20b5a047c29b00ce003c55a80f115763c447be81131526137c6c9805f07de39b41c48cb9016a1bb454e86a907221c1c552400f8536003c03bcf7d1db1003e07480fb2422002a004c009001e01dc15689f280ef0024007896b00ce2fa4028ce3b0202366c16a86e901d23c441818b88801f0024028800f055a2352007c2b900ce25841f881010b9a0a6c14088e91efa01cc1338da90d420364068800f1e7a0dd40f48431126a0e443748a07129d015611a829b1efa01cc1338da90d420364068800f074607a2028c05100aa048c1f882b900ee3df403980e904ce36a492180d9012a0dd46c3407780ce0ab406f40559cf60142029c0f11e223df403b8eb480a3002414d8067114a229c02a823500a23df403985f504c209ac1338f710d42162c029816b1ba50156033800917ca0ab44f482b900ce01447be807300ce040414d82671b521a8492180d9001e3cf40f4839117060f2c5e240518502295a004c29b00ce014402a877312be023c4b282ad11a6049408a823524021a346e68e03015602c4004894c811f1dd43b991a10e6e38cc7368933080a045403a8f3d230e16cc00f800b21c241b41c0894c80ab01540288067046a0ab406685f721ae1a34331843b1fa2273c04a83a302b601343f8808e80130e742a591330012035a078c0e901f63e7c4fc800a80ab014402a80cb08f20ab44f640cb8bee048c749830b175604043a082d5201604da02ac05100ce2f8c156830b13cd014607880510536019c2fb8163028208d41568f7d0226013483c86a304d2097c844907d20fe01f4241902d0b06002c065859500aa0a3434d416380ce0ab44678125046a48043468dcd0502380c47180ab016201cc1e4414181d203ec6fb800a826f16340748e83001503c602880cd0536019c0918235055a015400583fb00ca43f40fd80f10d4501562fb805522310436016800a80a30ab402885f7019a019c086800b00ca037a086c0671bee03ae0748f7d01bf0a040fd4051855a0334033805113c9033e0dc8211206a05e467a405185720a6c033850b019e002c07d83fb00ca1a942d98f1101e2013426f8051032a064c10e817122b634b2067c50b075e165490880e91e223df40ca804d09be08746968f471a5d03362fb8494815b142c051d1a313fd023e1088ed680cf019c18880ac80cf3acc051808f1ece002c6fa80ad055a42cc7fa80cd019e03ac1ca8f4b09ce0dd406f806716262e245e582f914c1037e02289ed161a43745c28bc701de0fac19f810105ca48fc3648ff90da9019e7a58375015a028c273839501d63fd404790b3019a033c7b3800b1bea0ab428480671356271407785ba80cf037c6ff8adf14362bd4256806681d73fd4056808f2166028c06680cf1ece002c6fa82ad072a03ac08690dd13de2e1c0ba8bc8821b03ac85980a31bea02b427384df072a3fd404780cd019e3d9c2e0800b055a01dc08682291ab602742cc911f15c2173408083d6821b42cc7fa85310c9214346ab40eb819a3d9c2e080a31ece1e0c00540cf9ece002c6fa82ad019e2ba45d88bab139e2d9c36080ef07d60ee436483950d7a03ac5ca40cf9ece17046fa84e709be28c40678a41050e2baa067c0cf1ab50336051808f1ece002c6fa90b31fea0a6c0a080cd1e960dd422084e7026e03741fa8b84819b0504051829b011e3d9c0058ff51bea02b415690b3072a3d2c1ba844109ce033409b810d0502297209bc4df0966364c763410d8b2a026c09b850f051204841878b70819b42cc0518df51fea023c14d814109ce137c7b384411e9614c400581630c92088c03b80cd0219058e0518f4b0536023c7b3800b0b2a455c2848d5f096609ac04d8499022505060518df5015a0ab48598ff502822eac4e78b67072a04041e58b948283028c7b3800b1bea02b415690b31fea0fb41ca8141139a2eb45b28b9305ca173408086d50d920a0474591411479050605180ad072a37d41568ff5028227445b480f3172d05060518f6700160fb414d8ff51bea42cc2ca81410a9e12a42e685b4828342cc7fa80a3053614c46fa8f671abe09ac7a88f7d1462355a09bc9c313de165414440a39d66028a05bcad1223a2b4a051c2a51d6602dc859808f015a3fd474483951bea3d2c7b3841306ea028c8b98f7902821fcc34f826b1ef9028e0018b531662181428c8b3d1646024c18f82e505920fac3808f3b0d4e14dc07484ad0c66028c51540b7a30a177c859808f074e177c859808f00063fd41d786231bea3acc05b85fc81bf04942ce871715e9033e01e85950b3d02de2dc89b6811f023c0568ff5008a02dc7b380cf08460a7c013842f1bc23ff41aa8621201215542228fe4819f02dc7b3808f015a01147fa80cf07fe17548e78f791dc60e6c3f981410bda17146ed819a819f3d9c0058df5055a0e5485980df026e058c0e580cf0b32455c2548067129d072e468896521ba252c0bac5cd020211920b1c27b126504de13d894081bf)) (q (ReplayFast.packedGroup 6 0xdd418e8bc8821b003c14d802f0012041c0868bf30e5e0ae48cd410d821a003c14d802f0196259c38f8bee821b003c0048407021a03641bf410d880e003c45888af0165036600780cb853600bc6f6853d0372085439f87431cf21a040df40859c2e141c73f40259da639b2007c009001e00940428e050e8a38cc00182b51cee15bc1968d6712a9021600780090982009203dc1070cb2385c8394025800600944b480770006021446b4077800601da015c00311ae36c44b64025800609fc4b6400f801e00940158e050e8a38cc1968d67001500ae004802b00f627c4092900b065a002a03dc29b065a002c03d8189120101ee09181892016266a015c009005601de3bd877d246d00ae196848d001500960078009004a01dc125802b12423ba44db402b8056176a03bc9bd024a0cb4016d00b16910096004800f076a00947028745065a38cc6b38b42804b0ed42fb802d1cce173c39f8745180a37ec71989171fe6246401284c702ba41b2016c24b0057381439f8dfb2322048c73c85f109d21d147198dcb1bca05842fb8257026204bc6b3838100f600ac4bd86d90ca60c8a007c00f001200b414d80771cee02b4702873f0e8a37ec6e691a112ca35b44f640ad932e3ba447e4077853601dc0568fb513e102b614d85f7015a02d67da899a80ef25b456180cb13e900b6004800f002e399c3a28dcd1cee248c6b689b8802f2d6c7da89bc801f002400b829b005a003c03b85cf1cee036203bca5f05022fc2007c5f7018211ac007402d805a01dc2e78e050e7e37ec14d85f7016a036655d922d12c901de2fb8bf102823df2016c29b0bee00b42e78e05180a1cfc6fd91a1053601dc05ad11902d6002a03bc35d152500b62fb822f005a036403b402d92da11e45614017801200b400b85f7001202d42e78c0506ba448459140b596b60a0451740178012005c016c56f1cee2d5a00bc2a70012005c73a83e71ee9005e0a98b5b07e202d459a80730329003e8d0872d1c1638144b6828111d5002600b800f00ce0434004400f801e00b400b80090006019c3b5876d0dcd00b6016801700120ad403382a70ab20474001806711c608844678125040904760018067119e0ad42ac8153020217dc00180670b4238ec303820f0cd206dc6fd8ff3127a029c7fb81f4805b003c00b80090006019c3b5876d246d003e00b80090006003c033895e802f005c0048003005a47343c386e704fa1d3a016c009056a0a9c0048003056a00b400b811d11aa180400187471c7625646cd85e10dd248244a1411d823a000c15a8263010a083c2ab84390e8e255208ec003056a234420685e104360a142e840858bee0f42016c0170baa066c6f7401780120ad40078605000600b447e85f7002e234c1318125041e085c473843912ae016e13a8d66802f000c15a835d02d624cc4ab83ef002e1ba437586ed0dea1af435a86a90d3237f42b782db045a02144a0894d0592122200bc3ef086239b41c1856f05b62502004c0170012392c134826b0536016c3c386e7087e42a42ea8f8d210a0ab403382351c3a020407f811d0276033c3a7413b824604ec23787b2823b033c0fd405b802e0a6c0048e4b04d209ac12290a90baa101c7be8f1105a61a7c8ad84f9057204740404017801e019c02d8017169a20d441b86e6802f016c0bc85d51c920cb4709826b1bde1e1c37387890eb60404410807f141202a41ba8017104905e60078b59124605e44dc81231c7619a46e581311b361ba46fd810105aa03a42fb84330e8210d46b3861107ce16345a2833d1c822cc20bcc02d0556003c5ac805b02f2048c2fb80fb168a03a4042835d05b62cf45918b311f321ca20bccf7d145605a4420883f010a0d740b58113167a2c8c5a282db0cce41e41be8b31088234020b1c38b0a7e2ce209ac26b04d2044c64681a502f2326203fc3e920e1016e157805b0f2e019c03f8835246d01fe02d879700fe210c91b407f8382016c3cb81070baa04d403f83e902c648dc1ae844d08aa136a0e0c65900b5066e1358e4882c7101c2f5858d238501fe417923680b7003c0338b4d005a2d64155892302d62d1402d8a2b16a60fa405a85f7024620f46b391c30dd21bac376859b0b221a241e98dcb0d520a540e0807f1c6203a41d981631b562c8a02dc15300b5065611380a70b0906266f891a082eb3ccc0104163871212b417382fa82bb0e04735891a828b0e0429f8188823b0ae40e8405b9ace016c375400f84fe003a030d01103e9003e00785df0012019c01682ab00c22d3a081c3a3002d01860338061136a1d042ca8b410502289c113843880c3019c0b58b41242203a41408f7d144d003e13f800f0bbe0024492812307e210cc3758dcb025e03a47be82811459003e13f85df0012040c0078fb51189003e08185df001200b415589ff0dd6372c37486890bbe092c2fb81231f6a3be477d81631c623f4408e8145052a028c4d987890f1616342c7800f0b260254015823912f606dc27485011cde0d2c2c58651082226dc2218061045a057424584628207177c00481030bee375c282816b820e1a92081c9ff0dd2058c3758dcb1c62048c098802b0d123be42c9858f0bee028c77d83f1049617340a2811d052a08f44bd84e900f61944221863505d2040c36a4163857e0f4a09bcb4f021b000c4b040df87461b8206cc50b0372) (ReplayFast.packedGroup 6 0x1ec0048d7b053a0a841558049165e2d0c03ec9f90a250126004829d05420aac01f81231af601ec0438ee900fa416c3a3804880fb2cd403e8b48810f26dc4d885d100fb0e1c3ed407b801235ec19980211ace1ba46cd8e3b024600246bd83330042359c3758dcb025e03a403d803f053a26e401f8009053a3df4140897480f7002414e905b1af60ccc010803f1ace01ec3748fa7137901ee0048d7b06661fd40104077899e3b7a01fc009053a35ec1ae807f00ee048c08382a1055610cc3758dcb0a2604c4097809501d238747be803f16620a04511403f885214841d19145007e36841e7407780120a746bd835d00fe048c21986eb1b9604c409780e91efa002414e810705420aac11b872f24a101561ba8b3b01760c94069806d1f1100f626389211246245c10a84a9232a0514286891b123202ec192821509520e2473686ed0dde1c3c778853706e60f6417185cd05fd00b610a853f1de1005e0dc856f1646005c1c48e6d16621ba434486bd21ae10240c08b3d0722346a00bc38701b9003e08f8fde8013019c0168017026e005c0338009005a2fb42fc829b005e258486b8e790e7e1a346e681b9001e08d406089e91c0629ec1ea803d040218b201ecc9b01b2022c8439243211100b600482b3005a005c00480cb001200b400b803d17ea005c004800f00aa014e1408a64807b00240168017117a22ec91b402d805a0ad400b85f9007a394c2fe403d805a000c00b82b5054e1de43bb800f001201ec1ae816b045a0b6c35f86050af6250c2308602805b01dc01e8017005a39dc302402d802e0a6c01783c3005900f600b803d005e0a6c043403d80a6003a016ce7712d5005e01680670012005c04c8077005a0024033801716a200b40338009002e00f45f5800f00aa0a0452c403d802e019c0048359005b00b400b8067007a01f48ae895e80fb019c00b803d000601f472a89b480fb01f40338017005a257c913816b12a501f601e8017005a019c001816b021900f60078017005a00f403bc009056500f61ae816b00aa002c0c483c300ce257c497817911c500b6004802d00ce005c01e811d1caa233a02dc76d000620da01ec4070a0e159c059402d802e003c20381a30536057c0048067046a015419a815302e20acc0408507020e48dc39780cf0f7900ae72485e709860af200bc009007a00b400b802b02d6005c016803d0bee0024001896d1f6e256a00bc00900fa00b401e801700fa002401e802d02d62d6c77d8b48805b00f4007800900ee00b400188d700b6256c07d85e1033a251471d8937070605ea02dc263024a17dc02d402d80fa002401e892700ee26f4007802d01f617840ce8b35020202a4593402d80ee00f4004807d137a04940164077807a002403b8407007a01f40048847109202ca01ec08f000635dc01e80ad1cee234a056c07d007a023c6bb8003001e38143a28e331ace174407d85e1033a232412b8383118d00f6056808f00fa003c004835d02d6141c00185f7054e040c2bd822d07de02d42e592271d420e0c01e40b58ee6250435f85a9129902b6047807ba446101c7b6800304fa01ea047c07d015a023c6bb88c4815b01f470c808f015a39dc4dc40ad811e386403e800f068e39d413383ef033a171a047c07d06ba05ac03f8e7480fb057414d800f0012030403e8901133603c47ca80b51586054c7c68e49026a197a03ec29b0bee045411a813b015a172c1f881411efa3c4432f8195095e0c842bb858d011e002c03e86a5059a041487f419591e238644c6413b853604ea060c15d0536030400741898536030602a80c082f312bc2bb416182de1a8a0afc26904ce179c6e1907f1ee5057600482b3039e041c0da413b80ce04ec0a984d120fe0694351804c82a741ac14c85e68277101c7b890830225014e0838e1d04d6014a06cc1cf19360b3c3a540538372073c6e185e71ec61cbc25c816f1c0a33dc8f7873e801f014c033800f001203645a7830517c90366033800f00a6258414d802f17ca00241b38bec80a70024033800f00a603642fb800900ce003c0298be705362ae4235896281b32d4404cc00312c5014e007809900a6395406c411d9e16036603389b50006233a04cc00f00ce0a6c06c8ab3023a2f8c7388e7d0e7e023c6fd8098823b019c06c800f00a627941968bcf00ce0a6c559895d0b9e049444b85f31c0a379c39f8dcb1cf237ec36c85f11fd246440dd81bd03b6170c0998f1316fd0366029800f0536019c08e80d911f1047614d806701b23c2c4c940d989d61cec3964053801e019c06c855900ce003c06c829b1566257419d8052821b2d049138b4c81b30024158800f053605ac00580d90be6019c0af91a122322ad206cc00f1bde03a414d80671bda1cfc6e58dfb234238c447c40999fd22e92029c71f17c5003e004800f00a6032c04c8053001e036400181f281b317f4774892481330024029800f0132032e5ae800312dd0266029800f0c02003c02980cb0bf2026449240cb8006032c5ac835d23d62c92065c003010f210c422923680a7003c004810d010e032c4b78bf517e6014c4fb40cb821a003c06c89671dd227ba043c10d001e0024196800b07d2021c4b78bf313ee040416a820301d20e247888b8c810f0cb400583e9021a003c065896713de048c2fc85cf010e04041d082bb0cd2080c1ab82e30db2)))) (q (q (ReplayFast.packedGroup 6 0x182416d842b1fdd014e13d8af7162e41945704035a1864844015cadf162a462c57a40258dd2382c702805317e90046004802b004a041c70b850700220ae4012809100ea137c83c8009006a02fc05781df032502460608229001200d404880be818300940048507006a02fc0838e1706ba046c08984df07f606143db800502d902fe50c8de314bd00d628381071c2e00240158025006a00469128073045e3df40d880050d42010434e8445053e059a002c005002214d201ac035015f0a7c0154035857200d2048c009022645d4083811b07f600941ae84df015e03f40088090815f0014048c16d030d00d6012835d09be002401a907903be064c0d78367143e09ec53140358012044c8ba87df015a197a015c009004a00ac01a8086810b041c0938ed1027e090c05d84510b1209ba01ac22900e601d426f806902da01b428381071c2e00d40888085028e07bc0b2913f0cce111422480d70bba02ec137408581c203a4039807509be01a40b68193009e03d42e081970481013e03981071c2e02440424035820e045c1fd800b0b8200d41398ed1227d00d60c9825b143e28749138a1a8057041c1ae811b02260f9c1fd80e901c2002c0158011010e08a401a86a103de036c1ba84310dd21bac70584b5239643746f68253220e2c5201ac5c109be05b40c28241032e07bc06d83751dba06b4530402b8b82038407480fd000a01040cb808704521a843ef8240804b009414e802a804b00d40048024806b37bc1258551006a03a420381072492385c19a90fd009e04fc0938085227e113422a8515057202ba048d08101221f3a027c407020e492487e83350a0e385c6f78551006a03a4061804f01ea1bcc89f844d08aa1454057c19321021f3c04380918bee02ba015c407020e37bc2a880350056492470b8335053e05cc1af81c5012204fc20d812701fa16b42db85150bcd024606180bf0d461ecc32f40258aa2041c1ae8091027e049c042881d0ffe00944084091820e141c70b835d0176013c379881d0ffe462c402404f8aa202fc06280bb0a0e041c70b835d249237bc01a8407085a1edc07e804f0196024421580c1069e0a4418385e68183101c23f80c08197101c22885d304dd02463db80bf0186032c06784fb01221072067c08706be07d2065c47f09e2182420e8331018303042eb819e8183093404340b98a4608b41d180a70ab60962019c39d01720f840858032817302ec70b840e807b078401e40b5845a037a059c4850ad102b6004810881330024025408f9af60d22045c5d302a1021e00482a880fb0024151407b80120a9203bc00903d50126125825c807f092c2b1403d8f820682015c5d71d85003e11684728013003c004803f007a019c82d895f053a4572007c03f00ce00f40048049127a003c467812500ee258c2fc82a111f20a742b3805b037217c43468e790dba1cfc18f8e711292257c1ce85af0055003e004803f00ce00f44b18049127a0a8447c829d0ace016c083835d246e24bc4af85cb0b520f04007894880ef019c004803d007e0a7448f8963054223e403b85588093019c004803d053a159c03d848100120a74033803d007e247c15088f90426258c03d804923ba257a03dc00900ce00f414e855900ce002414e803d007e247c15088f900ee258c82d827f12bd00e6192839101723a7409481270072007a03bc21f0c8900fe004829d0542000c155803d00ce01ec59685130cc21ae432d86891b36026c03b8d7b024606e42f88b5109ba2ce401f835d092226d201fcb39165a152401f407b80ee00242148521099a0a840e280770012148414e800305421444155407780ee019c004829d007a000c15082ab06ba26d403d83df165901ee01e8009053a019c001807706ba26d42ac812305420aac0dc821500f6391c29b816280f702ac0588d7d167101de0338009053a00f42ac800300ee416c5a68b1f095235ec5a083ed05420aac0dc821500f62cb4214807d136a03cc59c8325072238ec307866d05c61a04796836d0a6e083203ec1070e5e195c651407b8a26079433d866080ef019c004829d007a156400182a105560d9c5a8403f8aba0d0a01ec009054200f401f8d7b20b609fc00188fd12ae0fa4147403f807e00f40018009054201ec03b8e7722f101de001807680f700246bd803f007a000c15b86971c66359c727895680ef084c47e403f801200f4001803f1f260a846bd8edf00f6057c15b820f031623ac3fa88e0807f00246bd803d00060a8401f895507d201dc378403f807e00246bd803d1bfa00f400186971c66359c4ff8956807f002482d8d7b007a0a840018077007e0ada03dc6930d2e382c7198d671c0a256a03bc0030426086c47d403f8d261a5c7058e331ace14e44aa403d80120a7401f875b1af6131c01e807709ba246c03d88c5024a040482083790902246203dc009053a00fc01e807709ba246c3ad875d05420aac083835d09021cbc48b8511123207e429b851a807b002401f8d7b098e0fa414e84330dd2366c01e8e3b118900f6004807720b635ec01f829d05420aac1ae803c80ef002414e803f1af6131c1f4901f124d01266bd85af1dbe01dc165403f809200fc004829d05420aac03d8d7b010e3ba403e84dd20b6022c2898dcb0dd6359c20c408b96622ca425389fe80fb2d2403e8b34810f26c403e85d08093) (q (ReplayFast.packedGroup 6 0x26145418183138d013601b8021002e36e40228f790a6e1754016804d0f0e3c640238e1305d621ba026c021002e36e402290a9048a376c0264037802e00b42fb8123004236e40228f790baa0fe4007804f1c9642a4122858d1bb6388c02e872d0d121af414a81b7006e1e1c78c80471c2615d43c8879504121e3201bc02102fe00da027c02107f241dc71191c304621cb2023c3a91c9500e6053852507461a1c05a837b02b60da4030402d80720fc44fe8039001e00b4020c009008100b601083fb00720fc40164039885a003c01080170072013c02c8053116a011c5c4839f1c75014e01083fb084a014a02cc0210072005c216800f009e17bc3d383a3001226ac13c89830142056a027cdb907e603e472590a9239a43a42ba84aa8073005c01c8021001e013c45a89f317de011c4298b88809f00841fd8425009e014e238802d07de014c02acdff15bd014e3358e6e809f17dc0108425001e27b43d38047138a0fbc73683890dd21bac37686bd1bf61aa471191a10c2216344cb850124aa029c11482c72226275c13282fd05f6017c2af8f2b01a100e60108db9008a17548548ddb1c96003c21280231ef21c4401c804d8a2a371c08940398b1a008407c8711084a003c01b87ab0a2a011c37b80a11e521a7c0958089248500de091800f085a23bc711921f0e6e38cc7368037150601340b282b902c100de865899e805b470c2478f0c8057011401382350baa0fcc2038e4b215247347098f190a8e15c42b9826f005900860108747001500860108027001200ac00583e9001e00dc01c804184f626b201cc00f07d200dc21680eb242100de4d590c313e500ae0108009005500b62038335010e0094864806109c100ae007842d002e0fcc2a38e4b215247342ba802502c2009c115402584da00dc089402180161d1c00b8009008a002c1f4800f004226a486189ef04f627b47258407048a42a40128f7880430024010802b0016003c14f802d057203bc13d823b132e0854105402d801e02b44c4402b8246002c007809d005627cc4d680ef050e1dfc76e8985012a0dd417b402b87d2003c8618e230e6e38cc36884311cda47241ba8381133e0b1c12889a28043005c00480451c96101c12290a91ef20084012c0451bb6145414f83350226046c81c847d0dbe0ae430d85f5020a020481481d68043005c0228ddb0b8a117c22b845d0aaa145419a811b0572021c08290c906c9005e00782b28027114c22c855306d5003e1ae801307e2005c0078003004a00cc01580210292052c3fd8821104a20a487686e90d7a0a1c3d88233041100ae00b80250026003c00180210ff60a1c3d8807309c601f2010c017004a00cc0a184c5004100960b5802186ba008400b80090026003c001916500660fc40078003005a009487686e90dd6013c35e86b5096a01cc7558ac7021e08cc18c402580064632010c041002d004e1ae81071c2e005c0078003004205ac0198143002620fc3794013802e003c010816b0066050c0838c0b07f6038c00984b10055004e001801308aa1fec1788de3078a17544234021802e003c0018009004a00845918b4501de3cdc01c8b308043005c0198143001e000c03f84070082014c02a8175163a008459b84311bc61ba45a486bd22be0fca02ac407002e00cc0a1800f0006430c02a805901c201a479b8b251bc63ac4593406980062ccc6f18eb116690166042827080ab208479b882480a7000c07480ef010a20bc1384041801e00e616d807c804b005c0048033001e041c0018ad30ffa1fec5638407159641543748e0b1c0a2b5c2ea83f300820f9200bc35d004a003c0838e170012000c568883b1072005c091807b0de6003c0018b210bbe024c25b877f01de2cbc04a8edd08520152012c35d004900b6001827b1595009600480170bbe0094039802d01260fec7b6402d802e0024012800f00f60fc42ef8003075e014c21886e90dd61bbc35e8e0b096a1c3c75587fd0ff602dc5638e0515ae17fc7be80e9076e0b1c087842900722b2c172853f005a458471c4053801e000c1ba8b3b16320e2405d832506de0664411882107b20102012c1070bbe003c00184df004a014c04983fb1bba0cd4070910f0fa9014e001800f009e39b4890404f80061bac25a8eab141900965108a291641005e0078003004a013c5a9801715a6003c0018841107e041c70b812306ba1bcc591807f168a39b407786e90dd63cdc34486bd1b9612d45988e1502660edc2048095058e06041848b3c802f013c0078003004a041c1ae82a105561cbc00b404f804a00ac2ff80348083041c70b849b00b204fc0938e7f04e240a43c2836301a500d608392490baa101c1ae85ed1bb60b4a015c00f0561009603d800f855a003c0048011046a01cc01a400f8022009c216800f06ba0024019802b0a0e041c70b804113fe00947f68efb103a1bcc0054041962a09e4531402b9cee378c015400f846a009c083855100124924007401b80d20fec379811708aa117c17885dd0f41003e83c806906ba00cc28384071bde0d7c0d180e90d46021c178804f0f42006c09380f50762199c007857f0856191a01ac011004e041c089811b07f61e14350804101fa049c09f80ab003a18c46cb800b01d20f9c6c58551002210b435f809102e645f416d803500a62e2479b8bb081231114227845102ce) (ReplayFast.packedGroup 6 0x5642b584370a02005c19c8227072e1d44256875e806700b4009802d018e069a017c03300ce00bc02d88490eba21140078e190f1500ce033802d005e112c22c852b00b6050c00187710ec61df43bc83871e4a17cc1cb875f07de3f82017c44b005a11642958067217a1e5c07f8033000600bc3b887630ef2086c2848d328067016c41d88270eba127c3c5402f841e00b400187710ec61de4072874c805b1e1c28382b2804b001422c844b208e14cc012402b85720092000c005002e005400e8019001a422c000845908961e1c2968cc4804b001400b800d0896075c0048166803700140434017802e006c0158098802f006c00182ab004a005c01084a1006d00ae0048067004a006c00182ab0baa01145388f79207208ec20390a909ee028468b805d057233fc01f81f70415009604380250012182c3248ab504f629c2012c0090036003c012802b04f62622015c01b1cf6009600d80030556003c4cb802d0036000c15580210012023c53a90370091006e3aa875300fa00cc47d802500360ab47258245005623044788101079623d403180868037006c478802b804a01d47b881130d96100c19a8a8300d2370c32f81711fc605a4049401b803623e448085cf006647a447d401b804a00cc47d8f67096637847b28ee3003637d4479853105be0e6c1648d4b11ea2a1416c802b09da2402012c03311f623f401788f90c9212cc01291571fea23ca017c8fd007600e4017403b80fa0a7413d88ec807301f401988fb04f60334476403380fa009c043402b8c9201e429d8701003500967b3801b80160aac00188f680231fec0018756800b0a6c002801100e63dc47c6801b004a019c0258052804b0014008807309c6009c0128f711f1a04b400d8041122624444828915120e0fc42e585f321b100960028027008200440398f711f1a04b4271801b007600944b5893512860fc42e590da804b0014013801100e63dc47c684e3025a0104033801b007601640128005002201cc7b88f8d003604b41148d971efa03a40408043098a002a012c1c70075006e002801100e63dc47c682291b2e138c7be80270f0e0114319815700de134c8c485c1077a0eec07a833505ba4144046401180360014033802700222c2413c8a56802300440028095045200e4012801b00ce011c406880f142e2b9c01581930bee0acc58584cf00662b6c2348af0808f001411480390036019c02382ad00660d7413c8a59147628d42368a44808f001400d8067004e09e40ff401b800a0044033802704520094020804700c1004600d804d00960042026c005004e0ab4033805f0122006e0088005004e0102008c06700a600440968005009a0fec00d82b2809b0014013812d0452002c02680a705b60d3434387f100be01b431f8307032500460028027055a004402f401b8066041c2838f6d1c2e006a01dc96f122a25b449b89451d22360c01d404d875e013c026808b120a24447a18906809b0a1c028893307062502008c2790b01001614f80050012019c008804d17da2584584842117c9013600880050132004402a80050012019c4b1890d0ed61db470280850e7e02b46fd807e802301540028011009a25bc4b385f90b9e0d746028934809b0014033805500220024026809d0be602a41ae8904809b0014033805500220024114835d009a196413c8060809b17dc02680571d3e21a44b24055800a0aca023c6a320f21f7a002c009008a08a40028f79080e091472590a9055a0cd405085150226046c1f081050e3a011c34f80252262073418984ef072e07d40a1855508b64322023c4070236041408983350012019c26a914f03e207bc0aa836501b6034407e83ad065202f2002c12d001208a40238f7d00e6440c05781ef013e1a8400a8004808f002403382ad00be024400480670452010402a827b0eb2011a02ac05512c902be0968009008a08a403992431ee218cc7c38c071bb606ca056cdef01ea48ba054c869121d015602a82ee81470e5c1fb40478082244c488890f11861d5c08081250b9a04b44828e6d0e4e1ba42ca82811b36002c177813907f6011a050c5d70925027648a800f1615025637d816e8127303c0c88cd081230a0413c8b068117244c0108b08811312fc8dd40438b9e02247988e110e7e244449984b50b3a010a044c91504f625b2042c51f12bd02062d888d280ff3eb400540698bae100c8da4061801208ac6f780e101d20ab420388e911d6236c2e78f31047643f439f820b19fe39e40764025880e00942f385e90fd63dc202fc1ff00820bba02cc76d0eea3fb43bc4057925e3fb4499405582d2086467e84f3093a015c6898d35040e317a029c4971219014637f896a809f236c47188e711be12dc46e404d922a3fb44b64041805200dc007804d008227ca026ce7b005b00a401b8050805300242fb804d005a003c0148fed014627fc4d086e90dd6372c7e8833707a500a6004804d006e00b401083fb001e26ac4e785f7024608fc74989ed132e00a411a89c507de00ec1c18f0d23861ba437580f701d2163412a86891b9614047be83c7052e3f441b480e6809b002401b802d1f6a37fc2fb812115d23a4c0808a75015204b402a40479efa01cc055833501ea0b7201bc02d0042003c00b8db9008a17547bc8537006e01344e887ab0f5a26b41228047011615344f789d904f2))) (q (q (ReplayFast.packedGroup 6 0xac0248028806f00dc0398f70806f00640398a83080e17a4148905900121e142038f6d002e001c350400f84f6003a018c0050062000200dc01b002500c613b827b1245008e0048011006e008c0184029844a00e40f18028807330cc62681d9187900be2038088805333540ed8c32803b1fac2f64015801a0ac2003c02f003a01040038009008e000401e861b0076478c00a401d805214040048047000200f4243803b0039003e491800f169900a6020800703ce0024023803d000200e40f08028807300fc00040299892093c60f401b8012161a00bc005055d004e2b080008017006401c80010012186c12440018012019c000800d00150006006801700020024481801b15a6004c8b783be80270004004890300f600b400d8ad300522b5c1f880b1159613740218013012e2b22014c0010012012a00dc001001a002400d802915ae012e77489028053006c000800d0012175401480191ef6240c6de8407242603a4050828b0c9a0b4a014c001001a002403d85d500223dec6e884c9005214dc5658ac903f22b1a00bc017001e000400489028037005c007800100120034481400184fe002400189110002000c004865904fa236a000c009002e0494000912f0025000600b80090006049415a807b005a09fc4888001003638b448a401b800600448f284c912120b4448340018036000c008821711b600043458907073a0b444844017801a00244ce80031185001600280168003000400b4049839e46da018c1cf0061011e0e781fc808714a400b4041839e493a01fc1cf1a6d00f60e78fe28077073c37c403983e2005a01bc1ed002d00ce0e18016805f073c043402d839e01f2015c227002d000600080b88053000425d4027800211da012c0011b9d007e000801e8047000406480a5010500862ec8196803b0074010824f007a31ca010c6c31875007632181d503b6093c6214015803a093c00a401d9a4a311c0e98d14802b190c63a4011801a00443fd80150eb6051c0a6800f0f12040416a80e90ac1006e29180168033003403d4011801a09dc008401580ce159c006c00d0035004e00980671609004e009800d0082243a009cad10006243a005c00b159d00360028625002d002e001890c8003005400980011d661db400584270fee1df473b800c802b002c000842700261fdc0068d7b002a006413d881e802b002c0008d7b002a003c3c0800c8033005423a800c802b00340058001084e004c3fb8eb31156172c002922d002d004e00091850032000c3c5800f1d66016a000c01d000600541618143058a4664009800d001600043be8e770bc6016a00ec01501aa02ac1e685370586050c16291990a0e004c006884510921e2c7aa87451b9a0efc3ae4015802a004c006800108b2114c225852b0042135c00e8823108a209c500883a803b000c2258021002a116429587710ef21d8c284801c8043002c00080a302850076006800108a6112c26b818f1aad005600085ef0015004e00a8013000a005c22c844b0a66411c03388a70eda219c2879016802b004c002800b02860b0422c82c3089610942658f670a5a1db41c7809880270034020827b05021d643a88065001500360008015116e1dd400680130052228a00ac001002a3acc45140158016109c0008775001a003c3fb87a9117246fc1ad83750a6e0daa005c00b00270e540a1400d80021dd400188408017002c009807a801700343b6800d000a005c00a800b003a142c3b8401d800a11642258013001614b422e80010896004c2de8d5f0012202a005c015001a00043c383cd0a6e141c00e800b0efa1dd43a683e9061a3e9418a90a705ea1d7a00ec0050f9a08d40098024802b00340098778801b001400b80130042229c00088a30a06002c22e844b0b7a003400e800901fa203c0b38eab01de1b3463683e30e66078c30a4013800200ac01680030026228c0108840802700b4001802b00460054009805b0f1621244ff81210dd2366c315813d107602ac06a4013805a00ac00a8005002e00840138013113600040a1845908a6112c1c8839710ce14bc82384d702fa143404d8c50805b00ac00a80010efa1dd473b876c805700543c983990285008e28380158046005400cc75d000209fc3ba40158f1e0ab4011800d003a006400a8de90e9a1d1c3b640238046001400b87f70f0e0084211889b042a1f1a011c0030bfe050c01588270852008c1c6843c8047016c00780228057000c41987871076000442083ed028600ac016805b070e003c43d402d88460ff2015c83b0002210416084530896135c8808822800300bc0028001208e00b422c844b0a5e00640e4802a800300bc016814308b2114c1c8836b0aa6000421487f6805f00b40a1802f072200cc7a2814e8067050c017839106d600b422c8453082e154c05582c30332016c019883b0eba1e2c85e909301fe208c1c484d88067016c0a1802f072200b420b82c30582000c3b8821b0066030c65d829307121d7a019c05b1a560e243ee402f805a050c160806700b600bc3058033006e000c3b887630eca0e1c10d8d291a560b241cb875e806f00bc033805b005a00da019c02f00ce016c0168033006f20ec413875d070e003c3c582c120b220cc1f48a0880670b1416181432092083c305802d0582000c3b887630eca0e1c83686ef0e1e00cc2ea8da70a6e) (ReplayFast.packedGroup 3 0x174c00587e70041002e000800902321fac1218316800f101c0008023000e179c6e181190356096a003c01900460034003802d002e002c038806b005e101c00480110c3a009430b85ab0b46006c768801f02520cbc01984ff0026009c00e401b8012090a003c01b004600040048f73020e041400b8247000e158200dc00d0046006c9098f72805300b400b401b80ee006c011c02900460062014c0370002002472485e70ba606a40104023804616b400486310cb205da011c61d0c2e00bc0048011004a008c193841c8047063401b861d0b5a101c30b80230b56186c017800900220094033841d09fa0cac11983ad0166)) (q (ReplayFast.packedGroup 1 0x400480050016019c0018007001d002e00b8009801a00b2003c015001a001c0048011008a006401484a50069001e00384070012000472485e71b86) (ReplayFast.packedGroup 0 0xe000400480308003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25245 : (runProg 6 (evenMask 217) (s25245,get4 s25245 0) p25245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h46 h64 h72 h76 h78 h80 h87 h92 h93 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u31 := (R u29 (R u27 (R u23 Z1583 23) 27) 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u28 := (R (R (R (R (R Z7361 u16 16) u64 64) u80 80) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u128 128)
  have u95 := (R (R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80) u128 128)
  have good : Claims4 f s25245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4436,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u23 Z1158 23),Z5321,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z221 65),Z4672,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R u27 Z1422 27) 28),Z5468,(R u28 (R u27 Z1422 27) 28),(R u28 (R u27 Z1422 27) 28)⟩,⟨(R u113 Z2554 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5101 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1863,Z5641,Z1863,Z1863⟩,⟨Z2734,Z7546,Z2734,Z2734⟩,Z3799⟩,⟨⟨Z995,Z5204,Z995,Z995⟩,⟨Z2057,Z5808,Z2057,Z2057⟩,(R Z2891 u128 128),Z4192⟩⟩,⟨⟨⟨Z35,Z4554,Z35,Z35⟩,⟨Z1219,Z5373,Z1219,Z1219⟩,⟨(R u109 Z2357 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u72 Z277 72),Z4699,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u94 Z1563 94),Z5487,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u113 Z2617 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3639⟩,⟨⟨(R u45 Z622 45),(R Z5153 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 Z1904 45),Z5757,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2774,Z7628,Z2774,Z2774⟩,Z3859⟩,⟨⟨Z1018,Z5239,Z1018,Z1018⟩,⟨(R u72 Z2090 72),Z5826,(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2971,Z4236⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4580,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1301 u91 91) u93 93),Z5395,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u49 Z2490 49),Z6969,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨(R u72 Z382 72),(R Z5058 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5506,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2664,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),Z2664,Z2664⟩,Z3683⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5169 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1964 u46 46),Z5774,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u23 Z2807 23),Z7818,(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3883⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5279,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R Z2202 u105 105),Z5843,(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z2995,Z4296⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4624,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u94 Z1339 94),Z5415,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u113 Z2520 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3455⟩,⟨⟨(R u65 Z440 65),(R Z5082 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1782,Z5623,Z1782,Z1782⟩,⟨Z2680,(R (R Z7433 u64 64) u128 128),Z2680,Z2680⟩,Z3735⟩,⟨⟨Z931,(R Z5185 u78 78),Z931,Z931⟩,⟨(R Z2021 u47 47),Z5790,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2844,(R Z4158 u78 78)⟩,⟨⟨Z1111,Z5301,Z1111,Z1111⟩,⟨(R u107 Z2239 107),Z5862,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u28 Z3067 28),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1167 23),Z5325,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 Z2309 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u65 Z231 65),Z4680,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u28 Z1431 28),Z5472,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u113 Z2558 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5120 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1877,Z5645,Z1877,Z1877⟩,⟨Z2748,(R (R Z7565 u64 64) u128 128),Z2748,Z2748⟩,Z3817⟩,⟨⟨Z999,Z5209,Z999,Z999⟩,⟨Z2066,Z5814,Z2066,Z2066⟩,(R u113 Z2934 113),Z4214⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4562,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z1241 72),Z5378,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2363 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R Z298 u78 78),Z4706,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 (R (R Z1570 u78 78) u93 93) 94),Z5494,(R u94 (R (R Z1570 u78 78) u93 93) 94),(R u94 (R (R Z1570 u78 78) u93 93) 94)⟩,⟨Z2645,(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),Z2645,Z2645⟩,Z3654⟩,⟨⟨(R u109 Z659 109),(R Z5157 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1925 109),Z5761,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2780,(R (R Z7672 u64 64) u128 128),Z2780,Z2780⟩,Z3866⟩,⟨⟨Z1028,Z5243,Z1028,Z1028⟩,⟨(R u72 Z2094 72),Z5830,(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2979,Z4244⟩⟩,⟨⟨⟨Z88,Z4588,Z88,Z88⟩,⟨(R (R Z1306 u91 91) u93 93),Z5403,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u113 Z2508 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨(R u72 Z391 72),(R Z5065 u78 78),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1742,Z5609,Z1742,Z1742⟩,⟨Z2668,(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),Z2668,Z2668⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1987,Z5778,Z1987,Z1987⟩,⟨Z2819,(R (R Z7826 u64 64) u128 128),Z2819,Z2819⟩,Z3962⟩,⟨⟨(R Z1091 u87 87),Z5284,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2206 u105 105),Z5848,(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z2999,Z4304⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4636,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u94 Z1351 94),Z5434,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨Z459,(R Z5086 u78 78),Z459,Z459⟩,⟨(R u43 Z1804 43),Z5629,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2688 49),Z7475,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3758⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z5189 u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2041,Z5794,Z2041,Z2041⟩,(R Z2861 u64 64),(R Z4168 u78 78)⟩,⟨⟨(R u94 Z1129 94),Z5305,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u43 Z2243 43),Z5866,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3101 u92 92) u128 128),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1202 23),Z5344,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 Z2315 109),Z6824,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z239 65),Z4688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),Z5477,(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,⟨Z2600,(R (R Z7308 u16 16) u80 80),Z2600,Z2600⟩,Z3613⟩,⟨⟨(R u76 Z606 76),(R Z5124 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1884,Z5649,Z1884,Z1884⟩,⟨Z2756,Z7576,Z2756,Z2756⟩,Z3830⟩,⟨⟨(R u28 Z1003 28),Z5216,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u72 Z2079 72),Z5818,(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2952,Z4222⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4567,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1245,Z5382,Z1245,Z1245⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6934,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,(R u95 Z3252 95)⟩,⟨⟨(R u23 Z320 23),Z4716,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u95 (R (R (R Z1620 u87 87) u91 91) u93 93) 95),Z5498,(R u95 (R (R (R Z1620 u87 87) u91 91) u93 93) 95),(R u95 (R (R (R Z1620 u87 87) u91 91) u93 93) 95)⟩,⟨Z2651,(R (R Z7351 u16 16) u80 80),Z2651,Z2651⟩,Z3670⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5161 u78 78),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1939,Z5765,Z1939,Z1939⟩,⟨Z2784,(R (R Z7681 u64 64) u128 128),Z2784,Z2784⟩,Z3875⟩,⟨⟨(R Z1039 u92 92),Z5269,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2171,Z5835,Z2171,Z2171⟩,Z2986,Z4274⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4604,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1311 28),Z5407,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u113 Z2512 113),Z7027,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3412⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5069 u78 78),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1768,Z5613,Z1768,Z1768⟩,⟨Z2672,(R (R Z7410 u64 64) u128 128),Z2672,Z2672⟩,Z3713⟩,⟨⟨Z906,(R Z5177 u78 78),Z906,Z906⟩,⟨Z1993,Z5782,Z1993,Z1993⟩,⟨Z2834,(R (R Z7836 u64 64) u128 128),Z2834,Z2834⟩,(R Z4128 u78 78)⟩,⟨⟨Z1096,Z5290,Z1096,Z1096⟩,⟨(R u43 Z2222 43),Z5854,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 (R u27 Z3019 27) 43),Z4312⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4644,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 (R u27 Z1362 27) 28),Z5438,(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,⟨(R u49 Z2529 49),(R (R Z7214 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R Z483 u12 12),(R Z5093 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩,⟨⟨(R Z985 u87 87),Z5193,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z2047 u111 111),Z5798,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2867,(R Z4176 u78 78)⟩,⟨⟨(R u94 Z1139 94),Z5309,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u43 Z2248 43),Z5870,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3105,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4462,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1208 23),Z5348,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u109 Z2326 109),Z6904,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u94 Z3193 94)⟩,⟨⟨Z264,Z4694,Z264,Z264⟩,⟨(R (R u29 Z1492 29) u31 31),Z5481,(R (R u29 Z1492 29) u31 31),(R (R u29 Z1492 29) u31 31)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z5149 u78 78),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1888,Z5753,Z1888,Z1888⟩,⟨Z2770,Z7619,Z2770,Z2770⟩,Z3847⟩,⟨⟨(R u28 Z1007 28),Z5220,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,Z2962,Z4232⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z5389,Z1254,Z1254⟩,⟨(R (R Z2483 u80 80) u111 111),Z6959,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3322⟩,⟨⟨(R u72 Z333 72),Z4728,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u95 (R u94 Z1653 94) 95),Z5502,(R u95 (R u94 Z1653 94) 95),(R u95 (R u94 Z1653 94) 95)⟩,⟨Z2659,(R (R Z7383 u16 16) u80 80),Z2659,Z2659⟩,Z3675⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5165 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1955,Z5769,Z1955,Z1955⟩,⟨(R u23 Z2794 23),(R (R Z7717 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩,Z3879⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5274,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R (R Z2178 u41 41) u46 46),Z5839,(R (R Z2178 u41 41) u46 46),(R (R Z2178 u41 41) u46 46)⟩,Z2990,Z4290⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1322 28),Z5411,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u113 Z2516 113),Z7070,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3420⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R Z5073 u78 78),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1778,Z5619,Z1778,Z1778⟩,⟨Z2676,(R (R Z7422 u64 64) u128 128),Z2676,Z2676⟩,Z3719⟩,⟨⟨Z923,(R Z5181 u78 78),Z923,Z923⟩,⟨Z2012,Z5786,Z2012,Z2012⟩,⟨(R Z2838 u87 87),(R (R Z7847 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4140 u78 78)⟩,⟨⟨Z1102,Z5296,Z1102,Z1102⟩,⟨(R u107 Z2228 107),Z5858,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107),Z4332⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4660,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 (R u27 Z1415 27) 28),Z5442,(R u28 (R u27 Z1415 27) 28),(R u28 (R u27 Z1415 27) 28)⟩,⟨(R u113 Z2550 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527⟩,⟨⟨(R u76 Z500 76),(R Z5097 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1853,Z5637,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z7506,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3769⟩,⟨⟨(R u28 Z991 28),Z5200,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2051,Z5803,Z2051,Z2051⟩,(R Z2887 u128 128),(R Z4184 u78 78)⟩,⟨⟨(R u23 Z1151 23),Z5314,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2271 107),Z6735,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 (R u29 Z3121 29) 45),Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4438,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1160 23),Z5322,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2276 107),Z6779,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u65 Z225 65),Z4674,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1424 28),Z5469,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2555 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3546⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z5117 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1866,Z5642,Z1866,Z1866⟩,⟨Z2736,(R (R Z7556 u64 64) u128 128),Z2736,Z2736⟩,Z3800⟩,⟨⟨Z996,Z5205,Z996,Z996⟩,⟨Z2060,Z5809,Z2060,Z2060⟩,(R Z2892 u128 128),Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4556,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1227 u8 8),Z5374,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2358 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3211⟩,⟨⟨(R u72 Z285 72),Z4700,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),Z5488,(R u94 (R (R Z1566 u78 78) u93 93) 94),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,⟨Z2628,(R (R Z7327 u16 16) u80 80),Z2628,Z2628⟩,Z3641⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5154 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1913,Z5758,Z1913,Z1913⟩,⟨Z2775,(R (R Z7629 u64 64) u128 128),Z2775,Z2775⟩,Z3860⟩,⟨⟨Z1019,Z5240,Z1019,Z1019⟩,⟨(R u72 Z2091 72),Z5827,(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2973,Z4238⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4582,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1302 u91 91) u93 93),Z5396,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u49 Z2505 49),Z6971,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3328⟩,⟨⟨(R u72 Z385 72),(R Z5060 u78 78),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5507,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2665,(R (R Z7393 u16 16) u80 80),Z2665,Z2665⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5170 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1965 u46 46),Z5775,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2815,Z7819,Z2815,Z2815⟩,Z3884⟩,⟨⟨Z1078,Z5281,Z1078,Z1078⟩,⟨(R Z2203 u105 105),Z5844,(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z2996,Z4298⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4626,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u94 Z1340 94),Z5416,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u113 Z2521 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩,⟨⟨(R u65 Z446 65),(R Z5083 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1784,Z5624,Z1784,Z1784⟩,⟨Z2681,Z7442,Z2681,Z2681⟩,Z3739⟩,⟨⟨Z932,(R Z5186 u78 78),Z932,Z932⟩,⟨Z2028,Z5791,Z2028,Z2028⟩,Z2850,(R Z4160 u78 78)⟩,⟨⟨Z1114,Z5302,Z1114,Z1114⟩,⟨(R u107 Z2240 107),Z5863,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3073 u64 64),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u23 Z1170 23) u31 31),Z5326,(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨(R u45 Z2310 45),Z6794,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩,⟨⟨(R u65 Z232 65),Z4682,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5473,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨Z2575,(R (R Z7303 u16 16) u80 80),Z2575,Z2575⟩,Z3591⟩,⟨⟨(R u107 Z551 107),(R Z5121 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1879,Z5646,Z1879,Z1879⟩,⟨Z2749,Z7567,Z2749,Z2749⟩,Z3823⟩,⟨⟨(R u28 Z1000 28),Z5212,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2076,Z5815,Z2076,Z2076⟩,(R Z2942 u105 105),Z4216⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1242,Z5379,Z1242,Z1242⟩,⟨(R Z2381 u78 78),(R (R Z6927 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R (R (R Z3236 u31 31) u47 47) u64 64)⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5495,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨Z2646,(R (R Z7339 u16 16) u80 80),Z2646,Z2646⟩,Z3656⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5158 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u109 Z1930 109),Z5762,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2781,(R (R Z7677 u64 64) u128 128),Z2781,Z2781⟩,Z3868⟩,⟨⟨Z1031,Z5244,Z1031,Z1031⟩,⟨(R u72 Z2095 72),Z5832,(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2983,Z4246⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4592,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5404,Z1307,Z1307⟩,⟨(R u113 Z2509 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨(R u72 Z392 72),(R Z5066 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨Z2669,Z7399,Z2669,Z2669⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1990,Z5779,Z1990,Z1990⟩,⟨Z2821,(R (R Z7829 u64 64) u128 128),Z2821,Z2821⟩,(R Z4122 u78 78)⟩,⟨⟨(R Z1093 u93 93),Z5286,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u43 Z2212 43),Z5850,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3005 43),Z4306⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4639,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u94 Z1352 94),Z5435,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u49 Z2525 49),Z7191,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩,⟨⟨Z466,(R Z5087 u78 78),Z466,Z466⟩,⟨(R u107 Z1815 107),Z5630,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2700 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3759⟩,⟨⟨Z972,(R Z5190 u78 78),Z972,Z972⟩,⟨(R Z2043 u111 111),Z5795,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2864 u64 64),(R Z4170 u78 78)⟩,⟨⟨(R u94 Z1132 94),Z5306,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u43 Z2244 43),Z5867,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3102 u92 92),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1203 23),Z5345,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 Z2316 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z244,Z4690,Z244,Z244⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),Z5478,(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R u113 Z2602 113),(R (R Z7313 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z5125 u78 78),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1885,Z5650,Z1885,Z1885⟩,⟨Z2762,(R (R Z7577 u64 64) u128 128),Z2762,Z2762⟩,Z3831⟩,⟨⟨(R u28 Z1004 28),Z5217,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2080,Z5819,Z2080,Z2080⟩,Z2957,Z4224⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1246 72),Z5384,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6940,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u72 Z328 72),Z4720,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u95 (R (R (R Z1624 u87 87) u91 91) u93 93) 95),Z5499,(R u95 (R (R (R Z1624 u87 87) u91 91) u93 93) 95),(R u95 (R (R (R Z1624 u87 87) u91 91) u93 93) 95)⟩,⟨Z2652,(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),Z2652,Z2652⟩,Z3671⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5162 u78 78),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1943,Z5766,Z1943,Z1943⟩,⟨Z2785,(R (R Z7684 u64 64) u128 128),Z2785,Z2785⟩,Z3876⟩,⟨⟨(R Z1040 u92 92),Z5271,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2175,Z5836,Z2175,Z2175⟩,Z2987,Z4276⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,Z5408,Z1315,Z1315⟩,⟨(R u113 Z2513 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3415⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5070 u78 78),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1772,Z5614,Z1772,Z1772⟩,⟨Z2673,Z7411,Z2673,Z2673⟩,Z3715⟩,⟨⟨Z920,(R Z5178 u78 78),Z920,Z920⟩,⟨Z1994,Z5783,Z1994,Z1994⟩,⟨(R Z2835 u87 87),(R (R Z7839 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4130 u78 78)⟩,⟨⟨Z1098,Z5291,Z1098,Z1098⟩,⟨(R u43 Z2223 43),Z5855,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3028 107),Z4318⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z4648,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u28 (R u27 Z1363 27) 28),Z5439,(R u28 (R u27 Z1363 27) 28),(R u28 (R u27 Z1363 27) 28)⟩,⟨(R u49 Z2530 49),Z7215,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R u76 Z488 76),(R Z5094 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1837,Z5634,Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5195,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z2048 u111 111),Z5800,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2872,(R Z4178 u78 78)⟩,⟨⟨(R u94 Z1141 94),Z5310,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2250 43),Z5871,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u45 Z3108 45),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1210 23),Z5349,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 Z2327 109),Z6905,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u94 Z3202 94)⟩,⟨⟨Z267,Z4696,Z267,Z267⟩,⟨(R u94 Z1556 94),Z5482,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u113 Z2613 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z5150 u78 78),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1889,Z5754,Z1889,Z1889⟩,⟨Z2771,(R (R Z7622 u64 64) u128 128),Z2771,Z2771⟩,Z3848⟩,⟨⟨Z1008,Z5221,Z1008,Z1008⟩,⟨(R u72 Z2084 72),Z5823,(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2963,Z4233⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4576,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5392,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z6960,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3324⟩,⟨⟨(R u72 Z335 72),Z4730,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1678,Z5503,Z1678,Z1678⟩,⟨Z2661,(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),Z2661,Z2661⟩,Z3677⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z5166 u78 78),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1956,Z5770,Z1956,Z1956⟩,⟨Z2795,(R (R Z7726 u64 64) u128 128),Z2795,Z2795⟩,Z3880⟩,⟨⟨(R u29 Z1050 29),Z5275,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2197,Z5840,Z2197,Z2197⟩,Z2991,Z4293⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1323 28),Z5412,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2517 113),Z7082,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z5075 u78 78),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1779,Z5620,Z1779,Z1779⟩,⟨Z2677,Z7428,Z2677,Z2677⟩,Z3721⟩,⟨⟨Z924,(R Z5182 u78 78),Z924,Z924⟩,⟨(R Z2017 u47 47),Z5787,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2839 u87 87),(R (R Z7848 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4150 u78 78)⟩,⟨⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u107 Z2229 107),Z5859,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107),Z4334⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4664,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 (R u27 Z1417 27) 28),Z5464,(R u28 (R u27 Z1417 27) 28),(R u28 (R u27 Z1417 27) 28)⟩,⟨(R u113 Z2551 113),Z7246,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩,⟨⟨(R u76 Z501 76),(R Z5098 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1858,Z5638,Z1858,Z1858⟩,⟨(R u113 Z2725 113),Z7507,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3773⟩,⟨⟨Z992,Z5201,Z992,Z992⟩,⟨Z2052,Z5804,Z2052,Z2052⟩,(R Z2888 u128 128),(R Z4186 u78 78)⟩,⟨⟨(R u23 Z1152 23),Z5317,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6747 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u45 (R u29 Z3124 29) 45),Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4442,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1161 23),Z5323,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6781,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z226 65),Z4676,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1426 28),Z5470,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u113 Z2556 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3547⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5118 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1869,Z5643,Z1869,Z1869⟩,⟨Z2745,Z7558,Z2745,Z2745⟩,Z3811⟩,⟨⟨(R u28 Z997 28),Z5206,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2061,Z5811,Z2061,Z2061⟩,(R u49 Z2902 49),Z4202⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4558,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1238,Z5376,Z1238,Z1238⟩,⟨(R u109 Z2360 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u72 Z286 72),Z4702,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),Z5491,(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,⟨Z2634,(R (R Z7328 u16 16) u80 80),Z2634,Z2634⟩,Z3652⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5155 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 Z1918 109),Z5759,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2776,Z7639,Z2776,Z2776⟩,Z3861⟩,⟨⟨Z1025,Z5241,Z1025,Z1025⟩,⟨Z2092,Z5828,Z2092,Z2092⟩,Z2975,Z4240⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4584,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1304 u91 91),Z5398,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u113 Z2506 113),Z6978,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R u72 Z386 72),(R Z5063 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5508,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2666,(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),Z2666,Z2666⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5171 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1967 u46 46),Z5776,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2816,(R (R Z7822 u64 64) u128 128),Z2816,Z2816⟩,Z3885⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5282,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z2204 u105 105),Z5845,(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z2997,Z4300⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4628,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1342,Z5417,Z1342,Z1342⟩,⟨Z2522,(R (R Z7175 u16 16) u80 80),Z2522,Z2522⟩,Z3458⟩,⟨⟨(R u65 Z449 65),(R Z5084 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u43 Z1789 43),Z5626,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3741⟩,⟨⟨Z933,(R Z5187 u78 78),Z933,Z933⟩,⟨Z2032,Z5792,Z2032,Z2032⟩,Z2853,(R Z4164 u78 78)⟩,⟨⟨(R Z1119 u30 30),Z5303,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5864,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R Z3099 u128 128),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4450,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u23 Z1172 23) u31 31),Z5342,(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨(R u45 Z2311 45),Z6801,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4684,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1483 29),Z5474,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2578 49),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3595⟩,⟨⟨(R u107 Z556 107),(R Z5122 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1880,Z5647,Z1880,Z1880⟩,⟨Z2750,Z7574,Z2750,Z2750⟩,Z3827⟩,⟨⟨Z1001,Z5213,Z1001,Z1001⟩,⟨Z2077,Z5816,Z2077,Z2077⟩,Z2946,Z4218⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4565,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1243 72),Z5380,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2435,(R (R Z6928 u16 16) u80 80),Z2435,Z2435⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u23 Z314 23),Z4712,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u95 Z1608 95),Z5496,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨Z2647,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),Z2647,Z2647⟩,Z3658⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5159 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u109 Z1931 109),Z5763,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2782,Z7678,Z2782,Z2782⟩,Z3873⟩,⟨⟨(R Z1036 u92 92),Z5245,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2096,Z5833,Z2096,Z2096⟩,Z2984,Z4248⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4596,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 Z1309 28),Z5405,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u113 Z2510 113),Z7023,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨(R u72 Z395 72),(R Z5067 u78 78),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨Z2670,Z7405,Z2670,Z2670⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1991,Z5780,Z1991,Z1991⟩,⟨Z2827,(R (R Z7831 u64 64) u128 128),Z2827,Z2827⟩,(R Z4124 u78 78)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5288,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u43 Z2213 43),Z5852,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 (R u27 Z3009 27) 43),Z4308⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4640,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1353,Z5436,Z1353,Z1353⟩,⟨(R u49 Z2527 49),Z7200,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨Z477,(R Z5089 u78 78),Z477,Z477⟩,⟨(R u107 Z1819 107),Z5631,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2708 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5191 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z2044 u111 111),Z5796,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2865 u64 64),(R Z4172 u78 78)⟩,⟨⟨(R u94 Z1135 94),Z5307,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u43 Z2245 43),Z5868,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3103 u92 92) u128 128),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1205 23),Z5346,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 Z2317 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z247,Z4692,Z247,Z247⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),Z5479,(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R u113 Z2603 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z5126 u78 78),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1886,Z5651,Z1886,Z1886⟩,⟨Z2763,Z7584,Z2763,Z2763⟩,Z3832⟩,⟨⟨Z1005,Z5218,Z1005,Z1005⟩,⟨Z2081,Z5820,Z2081,Z2081⟩,Z2958,Z4226⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1247 72),Z5385,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6942,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3317⟩,⟨⟨(R u72 Z330 72),Z4722,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1625,Z5500,Z1625,Z1625⟩,⟨Z2653,(R (R Z7379 u16 16) u80 80),Z2653,Z2653⟩,Z3672⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z5163 u78 78),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨Z1947,Z5767,Z1947,Z1947⟩,⟨Z2786,(R (R Z7686 u64 64) u128 128),Z2786,Z2786⟩,Z3877⟩,⟨⟨(R Z1041 u92 92),Z5272,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R Z2176 u41 41) u46 46),Z5837,(R (R Z2176 u41 41) u46 46),(R (R Z2176 u41 41) u46 46)⟩,Z2988,Z4280⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4610,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,Z5409,Z1317,Z1317⟩,⟨(R u113 Z2514 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3417⟩,⟨⟨(R u72 Z402 72),(R Z5071 u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1774,Z5615,Z1774,Z1774⟩,⟨Z2674,Z7417,Z2674,Z2674⟩,Z3716⟩,⟨⟨Z921,(R Z5179 u78 78),Z921,Z921⟩,⟨Z1995,Z5784,Z1995,Z1995⟩,⟨(R Z2836 u87 87),(R (R Z7841 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4132 u78 78)⟩,⟨⟨Z1099,Z5292,Z1099,Z1099⟩,⟨(R u43 Z2224 43),Z5856,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3031 107),Z4320⟩⟩,⟨⟨⟨(R u76 (R u72 Z185 72) 76),Z4652,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u28 (R u27 Z1364 27) 28),Z5440,(R u28 (R u27 Z1364 27) 28),(R u28 (R u27 Z1364 27) 28)⟩,⟨(R u49 Z2532 49),Z7223,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩,⟨⟨(R u76 Z489 76),(R Z5095 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1843,Z5635,Z1843,Z1843⟩,⟨(R u113 Z2718 113),Z7489,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3764⟩,⟨⟨Z989,Z5198,Z989,Z989⟩,⟨Z2049,Z5801,Z2049,Z2049⟩,Z2873,(R Z4180 u78 78)⟩,⟨⟨Z1144,Z5311,Z1144,Z1144⟩,⟨(R u107 Z2269 107),Z5872,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3113 45),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4466,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1214,Z5350,Z1214,Z1214⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z6913,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z270 u8 8),Z4697,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u94 Z1558 94),Z5485,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u113 Z2614 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z5151 u78 78),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1890,Z5755,Z1890,Z1890⟩,⟨Z2772,Z7624,Z2772,Z2772⟩,Z3849⟩,⟨⟨(R u28 Z1009 28),Z5237,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u72 Z2085 72),Z5824,(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2965,Z4234⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5393,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),Z6965,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3325⟩,⟨⟨(R Z352 u87 87),Z4732,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5504,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2662,(R (R Z7388 u16 16) u80 80),Z2662,Z2662⟩,Z3680⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z5167 u78 78),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1959,Z5771,Z1959,Z1959⟩,⟨(R u23 Z2796 23),(R (R Z7729 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3881⟩,⟨⟨(R u29 Z1051 29),Z5276,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2200,Z5841,Z2200,Z2200⟩,Z2993,Z4294⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5413,Z1327,Z1327⟩,⟨(R u113 Z2518 113),Z7102,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩,⟨⟨(R u1 Z414 1),(R Z5079 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1780,Z5621,Z1780,Z1780⟩,⟨Z2678,Z7429,Z2678,Z2678⟩,Z3722⟩,⟨⟨Z927,(R Z5183 u78 78),Z927,Z927⟩,⟨(R Z2018 u47 47),Z5788,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2840,(R (R Z7850 u64 64) u128 128),Z2840,Z2840⟩,(R Z4152 u78 78)⟩,⟨⟨Z1107,Z5299,Z1107,Z1107⟩,⟨(R u107 Z2230 107),Z5860,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3047 u91 91),Z4336⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4666,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 (R u27 Z1418 27) 28),Z5465,(R u28 (R u27 Z1418 27) 28),(R u28 (R u27 Z1418 27) 28)⟩,⟨(R u113 Z2552 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3533⟩,⟨⟨(R Z510 u78 78),(R Z5099 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1859,Z5639,Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3789⟩,⟨⟨Z993,Z5202,Z993,Z993⟩,⟨Z2054,Z5806,Z2054,Z2054⟩,Z2889,(R Z4188 u78 78)⟩,⟨⟨(R u23 Z1154 23),Z5318,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2273 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 (R u29 Z3125 29) 45),Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4444,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1164 23),Z5324,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6788,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z227 65),Z4678,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1428 28),Z5471,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u113 Z2557 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3587⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z5119 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1875,Z5644,Z1875,Z1875⟩,⟨Z2747,(R (R Z7560 u64 64) u128 128),Z2747,Z2747⟩,Z3813⟩,⟨⟨(R u28 Z998 28),Z5207,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2063,Z5812,Z2063,Z2063⟩,(R u113 Z2928 113),Z4204⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z1239 72),Z5377,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2361 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u72 Z289 72),Z4704,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),Z5492,(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨Z2635,(R (R Z7330 u16 16) u80 80),Z2635,Z2635⟩,Z3653⟩,⟨⟨(R u109 Z657 109),(R Z5156 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1924 109),Z5760,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R (R Z7642 u64 64) u128 128),Z2779,Z2779⟩,Z3863⟩,⟨⟨Z1027,Z5242,Z1027,Z1027⟩,⟨(R u72 Z2093 72),Z5829,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2976,Z4242⟩⟩,⟨⟨⟨Z87,Z4586,Z87,Z87⟩,⟨(R Z1305 u93 93),Z5401,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u113 Z2507 113),Z6988,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨(R u72 Z389 72),(R Z5064 u78 78),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1731,Z5608,Z1731,Z1731⟩,⟨Z2667,(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),Z2667,Z2667⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1969 u46 46),Z5777,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2818,Z7823,Z2818,Z2818⟩,Z3886⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5283,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z2205 u105 105),Z5847,(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z2998,Z4302⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4632,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u94 Z1350 94),Z5433,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u49 Z2523 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩,⟨⟨(R Z455 u105 105),(R Z5085 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u43 Z1792 43),Z5627,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2687 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3756⟩,⟨⟨Z934,(R Z5188 u78 78),Z934,Z934⟩,⟨Z2038,Z5793,Z2038,Z2038⟩,Z2856,(R Z4166 u78 78)⟩,⟨⟨(R u94 Z1126 94),Z5304,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,(R (R Z3100 u92 92) u128 128),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z5343,Z1201,Z1201⟩,⟨(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R Z6805 u64 64) u128 128),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z237 65),Z4686,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),Z5475,(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,⟨(R u49 Z2579 49),(R (R Z7307 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3596⟩,⟨⟨(R u76 Z593 76),(R Z5123 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1882,Z5648,Z1882,Z1882⟩,⟨Z2754,Z7575,Z2754,Z2754⟩,Z3829⟩,⟨⟨Z1002,Z5214,Z1002,Z1002⟩,⟨Z2078,Z5817,Z2078,Z2078⟩,Z2947,Z4220⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4566,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u72 Z1244 72),Z5381,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6933,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,(R u95 Z3250 95)⟩,⟨⟨(R u23 Z317 23),Z4714,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u95 (R (R (R Z1619 u87 87) u91 91) u93 93) 95),Z5497,(R u95 (R (R (R Z1619 u87 87) u91 91) u93 93) 95),(R u95 (R (R (R Z1619 u87 87) u91 91) u93 93) 95)⟩,⟨Z2648,(R (R Z7349 u16 16) u80 80),Z2648,Z2648⟩,Z3665⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z5160 u78 78),(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u109 Z1936 109),Z5764,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2783,Z7680,Z2783,Z2783⟩,Z3874⟩,⟨⟨(R Z1037 u92 92),Z5268,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2155,Z5834,Z2155,Z2155⟩,Z2985,Z4252⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4600,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1310 28),Z5406,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u113 Z2511 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨(R u72 Z398 72),(R Z5068 u78 78),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨Z2671,Z7406,Z2671,Z2671⟩,Z3712⟩,⟨⟨Z905,(R Z5176 u78 78),Z905,Z905⟩,⟨Z1992,Z5781,Z1992,Z1992⟩,⟨Z2830,Z7833,Z2830,Z2830⟩,(R Z4126 u78 78)⟩,⟨⟨Z1095,Z5289,Z1095,Z1095⟩,⟨(R u43 Z2214 43),Z5853,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 (R u27 Z3018 27) 43),Z4310⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4642,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1357 u92 92),Z5437,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u49 Z2528 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨Z478,(R Z5092 u78 78),Z478,Z478⟩,⟨(R u107 Z1828 107),Z5632,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3761⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5192 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z2046 u111 111),Z5797,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2866 u64 64),(R Z4174 u78 78)⟩,⟨⟨(R u94 Z1138 94),Z5308,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u43 Z2247 43),Z5869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3104 u92 92) u128 128),Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1206 23),Z5347,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 Z2325 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u94 Z3191 94)⟩,⟨⟨Z255,Z4693,Z255,Z255⟩,⟨(R (R u29 Z1491 29) u30 30),Z5480,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u113 Z2604 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3618⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R Z5148 u78 78),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1887,Z5652,Z1887,Z1887⟩,⟨Z2764,(R (R Z7587 u64 64) u128 128),Z2764,Z2764⟩,Z3842⟩,⟨⟨(R u28 Z1006 28),Z5219,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u72 Z2082 72),Z5821,(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2959,Z4228⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1249 u87 87),Z5388,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3321⟩,⟨⟨(R u72 Z331 72),Z4724,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z5501,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨Z2654,(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),Z2654,Z2654⟩,Z3674⟩,⟨⟨Z724,(R Z5164 u78 78),Z724,Z724⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨Z2787,(R (R Z7687 u64 64) u128 128),Z2787,Z2787⟩,Z3878⟩,⟨⟨Z1042,Z5273,Z1042,Z1042⟩,⟨(R (R Z2177 u41 41) u46 46),Z5838,(R (R Z2177 u41 41) u46 46),(R (R Z2177 u41 41) u46 46)⟩,Z2989,Z4284⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4612,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1321 28),Z5410,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u113 Z2515 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3418⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R Z5072 u78 78),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1775,Z5616,Z1775,Z1775⟩,⟨Z2675,Z7419,Z2675,Z2675⟩,Z3718⟩,⟨⟨Z922,(R Z5180 u78 78),Z922,Z922⟩,⟨Z2002,Z5785,Z2002,Z2002⟩,⟨(R Z2837 u87 87),(R (R Z7845 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4138 u78 78)⟩,⟨⟨Z1101,Z5295,Z1101,Z1101⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z5857,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u107 Z3033 107),Z4330⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4656,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 (R u27 Z1414 27) 28),Z5441,(R u28 (R u27 Z1414 27) 28),(R u28 (R u27 Z1414 27) 28)⟩,⟨(R u113 Z2549 113),Z7234,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨(R u76 Z499 76),(R Z5096 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1849,Z5636,Z1849,Z1849⟩,⟨(R u113 Z2719 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩,⟨⟨Z990,Z5199,Z990,Z990⟩,⟨Z2050,Z5802,Z2050,Z2050⟩,Z2882,(R Z4182 u78 78)⟩,⟨⟨(R u23 Z1149 23),Z5312,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u107 Z2270 107),(R (R Z6715 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 (R u29 Z3115 29) 45),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4468,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1216,Z5351,Z1216,Z1216⟩,⟨(R u109 Z2356 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u94 Z3204 94)⟩,⟨⟨(R u72 Z276 72),Z4698,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u94 Z1560 94),Z5486,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u113 Z2616 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3637⟩,⟨⟨Z618,(R Z5152 u78 78),Z618,Z618⟩,⟨(R u45 Z1892 45),Z5756,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2773,(R (R Z7626 u64 64) u128 128),Z2773,Z2773⟩,Z3854⟩,⟨⟨Z1016,Z5238,Z1016,Z1016⟩,⟨(R u72 Z2088 72),Z5825,(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2970,Z4235⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5394,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z6967,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3326⟩,⟨⟨(R u72 Z380 72),(R Z5057 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5505,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2663,(R (R Z7390 u16 16) u80 80),Z2663,Z2663⟩,Z3682⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5168 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,⟨(R u23 Z2797 23),(R (R Z7732 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3882⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5278,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z2201,Z5842,Z2201,Z2201⟩,Z2994,Z4295⟩⟩,⟨⟨⟨Z141,Z4620,Z141,Z141⟩,⟨(R u94 Z1338 94),Z5414,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u113 Z2519 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩,⟨⟨(R u65 Z437 65),(R Z5080 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1781,Z5622,Z1781,Z1781⟩,⟨Z2679,Z7430,Z2679,Z2679⟩,Z3733⟩,⟨⟨Z930,(R Z5184 u78 78),Z930,Z930⟩,⟨(R Z2020 u47 47),Z5789,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2841,(R (R Z7851 u64 64) u128 128),Z2841,Z2841⟩,(R Z4156 u78 78)⟩,⟨⟨Z1108,Z5300,Z1108,Z1108⟩,⟨(R u107 Z2238 107),Z5861,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3052,Z4340⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4668,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 (R u27 Z1420 27) 28),Z5467,(R u28 (R u27 Z1420 27) 28),(R u28 (R u27 Z1420 27) 28)⟩,⟨(R u113 Z2553 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3534⟩,⟨⟨Z512,(R Z5100 u78 78),Z512,Z512⟩,⟨Z1862,Z5640,Z1862,Z1862⟩,⟨Z2731,(R (R Z7521 u64 64) u128 128),Z2731,Z2731⟩,Z3794⟩,⟨⟨(R u28 Z994 28),Z5203,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2055,Z5807,Z2055,Z2055⟩,(R Z2890 u128 128),Z4190⟩,⟨⟨(R u23 Z1155 23),Z5319,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2274 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3134 109),Z4434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25245 ok25245)
