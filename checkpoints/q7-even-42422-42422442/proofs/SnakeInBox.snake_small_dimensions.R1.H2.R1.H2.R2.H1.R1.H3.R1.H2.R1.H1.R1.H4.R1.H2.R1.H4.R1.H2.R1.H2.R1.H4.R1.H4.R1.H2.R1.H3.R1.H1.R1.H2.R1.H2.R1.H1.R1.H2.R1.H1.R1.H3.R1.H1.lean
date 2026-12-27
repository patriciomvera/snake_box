import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 8560136017098110894116) (lf 57349)) (node (lf 88255274378863047984037892) (lf 774698305845559312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650863194270) (lf 131948912148526) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241477) (lf 7231871351402665394188) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 828760199379959850) (lf 79791760605864921497911300)) (node (lf 128654404575394) (lf 8855148807692109463576) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668906181) (lf 1008911876090331200) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 8560027918612425900046) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 1008913529116033048) (lf 1153052358302613552) (lf 113810124955787)) (node (lf 61026049810471) (lf 774706002426953758) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750363153) (lf 122607895887910) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314353) (lf 1153025968144105492) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546503) (lf 17046683683) (lf 1153049060707205182) (lf 10671546503)) (node (lf 1387141673934684180) (lf 7379562412976084877352) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 679963) (lf 7674638242969750470664) (lf 679963) (lf 679963)) (node (lf 141304358887615) (lf 15973417070) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3506497) (lf 1153049058962374692) (lf 1335443)) (node (lf 127004935774343) (lf 7379517363785671557136) (lf 127004935774343) (lf 127004935774343)) (node (lf 141300197728441) (lf 139650191573046) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 7231916387398939181068) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454313395251101828) (lf 3375481) (lf 1153024870108856362) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 900803493190025240) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 8855446071655795523656) (lf 13893197963) (lf 13893197963)) (node (lf 69826438094895) (lf 7231970431693979353102) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361882121) (lf 107212987891742) (lf 1153052358436831282) (lf 44531361882121)) (node (lf 62125695688721) (lf 9371765731446508404766) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080978823360086160) (lf 1099005867393450088) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 131952334995532) (lf 1153051262549065832) (lf 119309428007061)) (node (lf 135802102669479) (lf 11543101484) (lf 135802102669479) (lf 135802102669479)) (node (lf 1040479) (lf 1153024867827154952) (lf 1040479) (lf 1040479)) (node (lf 141303352131776) (lf 127557308317776) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 9002803832771928522790) (lf 13221568645)) (node (lf 57727112224777) (lf 7600923328666862616592) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940561512599404548) (lf 109964048269376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404873) (lf 140749837533196) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 3359103) (lf 9003083058147849257002) (lf 13624500363)) (node (lf 130303739125925) (lf 139648178307096) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 9372026976508780085344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 103364025614356) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114910844559497) (lf 900827139401121836) (lf 1062963873617641552) (lf 114910844559497)) (node (lf 132503030833321) (lf 900806791993557022) (lf 132503030833321) (lf 132503030833321)) (node (lf 729111) (lf 96766150443016) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 97867943788586) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094669) (lf 7084234350616960499728) (lf 10403094669) (lf 10403094669)) (node (lf 106115288604825) (lf 8265042159511796252716) (lf 106115288604825) (lf 106115288604825)) (node (lf 1153045214564909264) (lf 6936615359831718608908) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293453) (lf 6494019616045590200356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1153025969352065062) (lf 13355786375)) (node (lf 128104447385737) (lf 8855364976076177129488) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120437257) (lf 123159127523406) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 1153051256375050252) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 878307490117713936) (lf 8560136023695180660784) (lf 11610988677)) (node (lf 8707655931444491223180) (lf 83570937397272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 14966636582) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107241) (lf 828755799856988180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876947) (lf 12885426211) (lf 8560172059089269456956) (lf 10268876947)) (node (lf 63225610002451) (lf 94569274638376) (lf 63225610002451) (lf 63225610002451)) (node (lf 1777753) (lf 6494001586253917896712) (lf 1777753) (lf 1777753)) (node (lf 7852630077) (lf 129754184122416) (lf 7852630077) (lf 7852630077))) (node (node (lf 105014031999119) (lf 8264852992934283558928) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 1144014369366392878) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 8707655926492527198244) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1153024869706203172) (lf 1106053)) (node (lf 1026915284316102818) (lf 9371720687753653223440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1441187619047702576) (lf 113257751363630) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 6494019602851450667020) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499207) (lf 3162479) (lf 846777896424407082) (lf 110510650499207)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 8265069192104676802624) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080994218402152620) (lf 828755799454334990) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927820697673220230) (lf 1144021517937393688) (lf 1044936280565940274) (lf 927820697673220230)) (node (lf 34637770711055) (lf 9371720695450234617886) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 1004407182319927344) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818464107210014896) (lf 1153051256911921172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253401) (lf 900827140743299136) (lf 8707800059272789360708) (lf 1253401)) (node (lf 11437260579116744491030) (lf 9371810772940340330536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608356753915930) (lf 1153019370268934152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445881521099197104318) (lf 107764756545596) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1153052357497307172) (lf 1409359877)) (node (lf 1035920284480454790) (lf 819734305072136208) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9445602264933595545776) (lf 900819986133090358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15503777959) (lf 1153018271025725452) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3473785) (lf 1153025969620500522) (lf 1138699)) (node (lf 59926672416781) (lf 1143997876691910680) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 1144024264971583560) (lf 59928820162629) (lf 59928820162629)) (node (lf 110621361578709332567638062) (lf 8781496933888400261134) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 82209907429028706310520840) (lf 819747502097350696) (lf 1044938479991849020) (lf 82209907429028706310520840)) (node (lf 35737416605713) (lf 113260301500446) (lf 35737416605713) (lf 35737416605713)) (node (lf 942163) (lf 828739306377019400) (lf 942163) (lf 942163)) (node (lf 958565) (lf 17181212708) (lf 958565) (lf 958565))) (node (node (lf 972878684850667668) (lf 139648916504652) (lf 1153052362329145452) (lf 972878684850667668)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 2089183) (lf 1153029265873731592) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 130857453863016) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 1153019372282200102) (lf 11074183301)) (node (lf 92919941079177) (lf 9371810759746200797200) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789159081) (lf 8560136003903971360780) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 8707664940288851722288) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 8265006119719660945432) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967755) (lf 1004399483054063624) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 130851816718356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936845489248256140) (lf 1335342) (lf 1071984267011932264) (lf 936845489248256140)) (node (lf 106114751733905) (lf 9371846796239801221150) (lf 106114751733905) (lf 106114751733905)) (node (lf 974871) (lf 127552476479496) (lf 974871) (lf 974871)) (node (lf 13872496543863466164312) (lf 127554758180906) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10335977612) (lf 8264825971336519286800) (lf 10335977612) (lf 10335977612)) (node (lf 101717040758936) (lf 927836086473424940) (lf 101717040758936) (lf 101717040758936)) (node (lf 1892581) (lf 828743704692031500) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 7010528450110397169700) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 9003056034351061729318) (lf 11208417415)) (node (lf 128105521160329) (lf 9371954874934276915216) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877828) (lf 131956428636256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 91268994875406) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 79172890812432) (lf 9002866888664269963312) (lf 25840603766799)) (node (lf 26941189349415) (lf 8855446045267516456984) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434569) (lf 14966734898) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363561) (lf 1153018271562596372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876933) (lf 13423108168) (lf 8707800054874742849596) (lf 10268876933)) (node (lf 1089971177395601554) (lf 864783491727212584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901705) (lf 1153012773199069192) (lf 8120901705) (lf 8120901705)) (node (lf 1711434935858593852) (lf 12349489202) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 999903581552427150) (lf 756683905322778640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 13825065006) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876069) (lf 17181016076) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 6936777502612443775012) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 8560172045895129923620) (lf 1597573)) (node (lf 1368103) (lf 900799095143514128) (lf 1368103) (lf 1368103)) (node (lf 175926223011888) (lf 139646433427502) (lf 175926223011888) (lf 175926223011888)) (node (lf 9003074085041038983332) (lf 7231889365801174908940) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92918464454789) (lf 3375473) (lf 1098979475557613610) (lf 92918464454789)) (node (lf 59926672416811) (lf 94568200896536) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 9371954901322555981888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957302001836) (lf 828759097989267470) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1187857) (lf 10603749406) (lf 9002857882564526833714) (lf 1187857)) (node (lf 1450033) (lf 86866519244830) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 140752455090226) (lf 123709085573265) (lf 123709085573265)) (node (lf 1990771) (lf 93469494558756) (lf 1990771) (lf 1990771))) (node (node (lf 10330573011789929414664) (lf 1080971125838446656) (lf 1153052359644790852) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 900812292504485928) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 1044936277747367944) (lf 1663131) (lf 1663131)) (node (lf 141304358904001) (lf 130854501072956) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 6936741474914936373286) (lf 2483134469)) (node (lf 26940786663461) (lf 9664299024) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620096901296) (lf 100063611813942) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500738633) (lf 1153019370537369612) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3219847) (lf 8707800044979138199594) (lf 9597722763)) (node (lf 59927477723149) (lf 9371765728147973521432) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 1080987063388209228) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 9003083042754686468110) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97316511015053) (lf 1144006675268616232) (lf 140750240546878) (lf 97316511015053)) (node (lf 62126769446953) (lf 139648580960286) (lf 62126769446953) (lf 62126769446953)) (node (lf 16376332484) (lf 6936615357632695353352) (lf 16376332484) (lf 16376332484)) (node (lf 8523817079) (lf 12349390886) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 1144037463741677664) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 11543347244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12986944728738600517712) (lf 9003056017858387312648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 17181802604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1044936279760633894) (lf 1105927)) (node (lf 128104984289447) (lf 900799098364952592) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503794375) (lf 123158724870216) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110232232) (lf 1153025967607234572) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797121270128132100) (lf 878285499884830736) (lf 882806693846089776) (lf 9887797121270128132100)) (node (lf 130304812916909) (lf 900803493458673688) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532717199) (lf 14966423564) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 6493992585651732906004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10134659219) (lf 10939727918) (lf 1099008063799459948) (lf 10134659219)) (node (lf 864788446778294416) (lf 86869472280606) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023641) (lf 6272631650169745866760) (lf 2023641) (lf 2023641)) (node (lf 1693419988130267224) (lf 17181261866) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12617678988) (lf 6198817656675055681552) (lf 12617678988) (lf 12617678988)) (node (lf 4362575917) (lf 1144008871808434220) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 93467883945996) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 8781415881189735350308) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 1153055656166457382) (lf 13745036271621)) (node (lf 8560118009301034123400) (lf 6346391613663047041048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 139654083887216) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 103363622961166) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 878288798956634136) (lf 8560226095687728234544) (lf 43433863667727)) (node (lf 34637904994343) (lf 1143997876692516888) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434513) (lf 13959323728) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507191877809) (lf 1153019371074240532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691192343) (lf 15033720928) (lf 8781695117560772362300) (lf 3691192343)) (node (lf 7852236851) (lf 100066832859176) (lf 7852236851) (lf 7852236851)) (node (lf 1777865) (lf 7231889363602151653384) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902398014) (lf 134152364916786) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 352291) (lf 756683907336044560) (lf 352291) (lf 352291)) (node (lf 69823216607263) (lf 17046683694) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 6936714439023520940044) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 846777896021753892) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 8781587017975575740452) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 79172890640400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 113261912113206) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 1153014972490792972) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261177481) (lf 3482023) (lf 7674692304856976687146) (lf 110512261177481)) (node (lf 33538124898317) (lf 774702706844860440) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 1008916274136842312) (lf 1663051) (lf 1663051)) (node (lf 62129856700463) (lf 882806691564388366) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854089) (lf 107212987531294) (lf 8781695112063214223410) (lf 26939175854089)) (node (lf 35737416622121) (lf 86869472034846) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178546321) (lf 129757338861676) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662515) (lf 103365099356196) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 1153051260938453072) (lf 101715094462613)) (node (lf 135802102669491) (lf 92367030419496) (lf 135802102669491) (lf 135802102669491)) (node (lf 794717) (lf 7674692286165279014920) (lf 794717) (lf 794717)) (node (lf 141304291786944) (lf 129755123646526) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 4630814725) (lf 3490121) (lf 6567833615037838524454) (lf 4630814725)) (node (lf 57727649128487) (lf 9664659472) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 8855446061760190873654) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 1044936278015803404) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403045515) (lf 3441021) (lf 1153049059365027882) (lf 10403045515)) (node (lf 97318390292621) (lf 113259898847256) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 139646433427532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788374758) (lf 93468420816916) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114910844559503) (lf 11544059948) (lf 1071964475802632260) (lf 114910844559503)) (node (lf 91882494582086001678942224) (lf 8265006123018195828766) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16376168596) (lf 1153002877594271752) (lf 16376168596) (lf 16376168596)) (node (lf 8523800679) (lf 130853024677926) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269907) (lf 6346364587667236257808) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 11543707692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909264) (lf 1153055654153191432) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 7674692302657953431590) (lf 2617434119)) (node (lf 97318121808009) (lf 1080943082922934288) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 15033172044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 8781695091172493295628) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 819744752043212816) (lf 1098979475960266800) (lf 11610988683)) (node (lf 130303739076749) (lf 9371846792941266337816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 14966489108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 8707601874500905631764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 1080963977066709046) (lf 7231979464182001549372) (lf 12013756563)) (node (lf 1080969475564830864) (lf 9371954882630858309662) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2023623) (lf 7231862342004387381256) (lf 2023623) (lf 2023623)) (node (lf 1007723) (lf 104465416306736) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399822) (lf 86871082516496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 9372026947921477763116) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 103363488743436) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 828759099465662500) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3228009) (lf 8560081977201117233194) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 7379409281792660979736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194605) (lf 130851414065166) (lf 7584194605) (lf 7584194605))) (node (node (lf 113809185431691) (lf 13087473688) (lf 1153049059767681072) (lf 113809185431691)) (node (lf 61027123601455) (lf 8264898036627138740254) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192781) (lf 122607895871524) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 1098979474081218580) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 983075) (lf 1153051259596275772) (lf 10268893319)) (node (lf 4093943829) (lf 123156577386536) (lf 4093943829) (lf 4093943829)) (node (lf 14564270233) (lf 1153014972222357512) (lf 14564270233) (lf 14564270233)) (node (lf 141304358985975) (lf 13154844740) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1400995) (lf 9371702673355143708688) (lf 1400995) (lf 1400995)) (node (lf 140200686117023) (lf 105561169854510) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564517) (lf 1153011673955860492) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1098979475154960420) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 8707709969688055742500) (lf 90117)) (node (lf 95119098552453) (lf 7600833256674315042832) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 8053686318) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 8560090984400371990570) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 711652312061558808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502109321) (lf 1080969471202000960) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 8707601871202370748430) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955783) (lf 89620399194136) (lf 1153055656837546032) (lf 113810124955783)) (node (lf 34637770743823) (lf 7600833264370896437278) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843385361) (lf 140752454991910) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789224625) (lf 1153035863748902932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282224791) (lf 17046986878) (lf 9003083069142965534782) (lf 12282224791)) (node (lf 1387172460931350548) (lf 8265006128515753967656) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1007691) (lf 8560081958509419560968) (lf 1007691) (lf 1007691)) (node (lf 140204578824383) (lf 16376070260) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 8781713118765142343716) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 819734302119346192) (lf 127005875298439) (lf 127005875298439)) (node (lf 141300197728433) (lf 864791189114060854) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040911047) (lf 8560081960708442816524) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 8560145027595900534826) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 83567984361496) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 9371954905720602493000) (lf 15772246155) (lf 15772246155)) (node (lf 110621361578709332567834702) (lf 7674692289463813898254) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 44533509398541) (lf 1144003926154002462) (lf 1153055656971763762) (lf 44533509398541)) (node (lf 35737416605737) (lf 105563719991326) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898670224) (lf 140753462091886) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121131123) (lf 129753378816036) (lf 8121131123) (lf 8121131123))) (node (node (lf 119309428007049) (lf 8053686307) (lf 9003083092232709718120) (lf 119309428007049)) (node (lf 105015642841255) (lf 927836086473179180) (lf 105015642841255) (lf 105015642841255)) (node (lf 778271) (lf 8781505937789120135176) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 1153018272770555942) (lf 10000375941)) (node (lf 57727649128457) (lf 8265006115321614434320) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369576645) (lf 12885524544) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 7010609501709550452748) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1153055656434892842) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 7379562404179991855128) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1144037459111116896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385))) (node (node (lf 792713258540826760) (lf 927836092177694764) (lf 1071971072872398928) (lf 792713258540826760)) (node (lf 106114751766673) (lf 7600959365160463040542) (lf 106114751766673) (lf 106114751766673)) (node (lf 778263) (lf 12349145096) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 12349423658) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684845205) (lf 7379382255796850196496) (lf 12684845205) (lf 12684845205)) (node (lf 864792845495894168) (lf 8855337969871575646252) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876645) (lf 1152999579327774732) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 6567806592340562624548) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 8560172046994641551398) (lf 10134610055)) (node (lf 101716705222793) (lf 927820696129224720) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259970569) (lf 131955220676686) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1153055654421626892) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 900827137522073616) (lf 8707709976285125509168) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1143997876692156440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 14966669354) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363565) (lf 8707628896098669903892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220755) (lf 12886237248) (lf 8781532987974186729532) (lf 1220755)) (node (lf 133602945163411) (lf 774711502937882664) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288969) (lf 828753600028393480) (lf 6510288969) (lf 6510288969)) (node (lf 1711434936395595868) (lf 130853695766576) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 999886538786652302) (lf 8855148803294062952464) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956087) (lf 12885426222) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 9002803831672416895012) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 8707718976887310499876) (lf 1138821)) (node (lf 8412490009117514285188) (lf 819734300642885648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028284) (lf 1080987063388209198) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547845) (lf 6567806579146423091212) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325703) (lf 3211631) (lf 882806693443436586) (lf 92919001325703)) (node (lf 26941055131685) (lf 7084306412609045069848) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 927847084408291392) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218402152620) (lf 6936741461720796839950) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 927828394321764490) (lf 774708756708950046) (lf 1062950679075455026) (lf 927828394321764490)) (node (lf 61027123585063) (lf 10603577374) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595529) (lf 1044957720908464176) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 1153052356423565332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1261021641035644936) (lf 105564055633984) (lf 1153035866970128452) (lf 1261021641035644936)) (node (lf 11437512784544503578662) (lf 900812289551695912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056415) (lf 846777894142705672) (lf 2056415) (lf 2056415)) (node (lf 9445881518900173848766) (lf 114361826410556) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 1153055656032239652) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 9371765723749927010320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 900819989085880374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 828760197366693900) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3506553) (lf 7674728333653995716650) (lf 1006739467)) (node (lf 33538124849165) (lf 100065759117336) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 1008919572671742028) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332299202606) (lf 1153024868229808142) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10035389090457605750796) (lf 11274616867) (lf 1062952878501363772) (lf 10035389090457605750796)) (node (lf 62126769446957) (lf 123155906297886) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564237461) (lf 6936606350433440595976) (lf 14564237461) (lf 14564237461)) (node (lf 16443654372) (lf 93469628776486) (lf 16443654372) (lf 16443654372))) (node (node (lf 7969822186296669536392) (lf 1080987066810892384) (lf 1153055660864077932) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 819749695282135084) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826975) (lf 8707800026287440527368) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 17181769832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 846777896155971622) (lf 13221666949)) (node (lf 128104447402149) (lf 900799095412162576) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 12885884992) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 8707709956493916209164) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 8781451916583824146480) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 8855301930079440338968) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 122607895642120) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 134150351650836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936845489248256136) (lf 1597486) (lf 1099005864776204392) (lf 936845489248256136)) (node (lf 132504104607913) (lf 927828389892030494) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038938879508502) (lf 129751499767816) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693419988264583272) (lf 129753781469226) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12617728148) (lf 8855121781696298680336) (lf 12617728148) (lf 12617728148)) (node (lf 864792845495894168) (lf 1008900880974053420) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925349) (lf 8707529812508821061644) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 7674611236765148987428) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1153049059096592422) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 1080943083460100112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 15033368672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 96766553096206) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 107212048367632) (lf 1153025970023153712) (lf 43432789811215)) (node (lf 34637904994347) (lf 1008889887468552216) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523123217) (lf 1827000) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192074417) (lf 828760197903564820) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220741) (lf 13423370312) (lf 8781587031169715273788) (lf 1220741)) (node (lf 133052920774802) (lf 900812289283047464) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973286937) (lf 6494019600652427411464) (lf 5973286937) (lf 5973286937)) (node (lf 1711431637323710524) (lf 103366038880306) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8191210140077751713934) (lf 92368640737296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 15033172014) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 6272631652368769122316) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 8707664933691781955620) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1153029267752779812) (lf 1138823)) (node (lf 30239724216359) (lf 927820693310390288) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421881) (lf 105565330604086) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 8560054939110678544396) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3408241) (lf 140749837778986) (lf 110510650499205)) (node (lf 33538124898341) (lf 774702703892070424) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 1080969471739166784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 6936768483318561112078) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 13087522846) (lf 1153024870645727282) (lf 9346855575561)) (node (lf 26941189365801) (lf 927828389891784734) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178595473) (lf 122608298688574) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395719213236274) (lf 96768029491236) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1261056275853262856) (lf 105564055994432) (lf 8707908152260916215888) (lf 1261056275853262856)) (node (lf 105015777091763) (lf 9371846801737359360040) (lf 105015777091763) (lf 105015777091763)) (node (lf 2056347) (lf 1062950676256882696) (lf 2056347) (lf 2056347)) (node (lf 141304358772929) (lf 134153036005436) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 8707628905994274553894) (lf 4630618117)) (node (lf 22542605918217) (lf 113259361976336) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 1144014369366573110) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 846777894411141132) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3375485) (lf 1153035865225297962) (lf 10403029131)) (node (lf 90673421238059478307602444) (lf 105563317338136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 1144037459110920268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192058063) (lf 1153055654555844622) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059469) (lf 94568939110444) (lf 936856486981271620) (lf 114908697059469)) (node (lf 62125695639569) (lf 7379562407478526738462) (lf 62125695639569) (lf 62125695639569)) (node (lf 14497120404) (lf 1152999579059339272) (lf 14497120404) (lf 14497120404)) (node (lf 8121147495) (lf 103365233573926) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595987) (lf 131952335061104) (lf 2080595987) (lf 2080595987)) (node (lf 9076653869361651925142) (lf 113261241024556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 1153049057083326472) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 17181818990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1071957877524906022) (lf 1006706695)) (node (lf 101716168335497) (lf 9371846788543219826704) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490512007) (lf 131954818023496) (lf 13490512007) (lf 13490512007)) (node (lf 1080992018976014504) (lf 8560172032700990390284) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887797121270329483268) (lf 878288798419763216) (lf 1044936280431722544) (lf 9887797121270329483268)) (node (lf 130304007577741) (lf 7600959361861928157208) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1004392886252634124) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 6567779561946705330196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 12215148598) (lf 140753327554668) (lf 10403094675)) (node (lf 1080969475564863656) (lf 8265069173412979130398) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777815) (lf 6493992579054663139336) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 97868346441776) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 8265069181109560524844) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 96766418878476) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 9002776810074652622884) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666164741) (lf 3342691) (lf 6567833617236861780010) (lf 22541666164741)) (node (lf 8560118009301034107016) (lf 711652307095502872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 17046683768) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 114358739402766) (lf 7315742797) (lf 7315742797))) (node (node (lf 81604190059559036492267526) (lf 774708756306296856) (lf 1153035865627951152) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 756691601904173086) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 15839518828) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 846777894948012052) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691241495) (lf 15033983072) (lf 1153049060572987452) (lf 3691241495)) (node (lf 3422855189) (lf 9371765736944066543656) (lf 3422855189) (lf 3422855189)) (node (lf 1777817) (lf 7674611221371986198536) (lf 1777817) (lf 1777817)) (node (lf 14093884496544365527102) (lf 17181327410) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 417827) (lf 8264898028930557345808) (lf 417827) (lf 417827)) (node (lf 11732696719070564040734) (lf 900825483422728238) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 1044936279626416164) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1153035864822644772) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1143993478645399568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 123157516910646) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 6567833600744187363340) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261243017) (lf 3506545) (lf 8560136020396645777450) (lf 110512261243017)) (node (lf 59927477723179) (lf 9371720692151699734552) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 1080973869248512072) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324303) (lf 1044936278150021134) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 9003056040948131495986) (lf 44531361898505)) (node (lf 26941189333009) (lf 100066161770526) (lf 26941189333009) (lf 26941189333009)) (node (lf 132506252353681) (lf 134155385372788) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 104464611000356) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 1153052360450097232) (lf 101715094462601)) (node (lf 105015777091751) (lf 1008898683561574440) (lf 105015777091751) (lf 105015777091751)) (node (lf 761933) (lf 8560136001704948105224) (lf 761933) (lf 761933)) (node (lf 141304291655872) (lf 17181425726) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 828759099599880230) (lf 9463472261)) (node (lf 57727112241161) (lf 139647641436176) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1008906380142968886) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 1062950676525318156) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3473789) (lf 8781713122063677227050) (lf 11476787339)) (node (lf 130304007577771) (lf 123155503644696) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 8855446074954330406990) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 96766955749396) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316510998665) (lf 11543273516) (lf 1098986073566904388) (lf 97316510998665)) (node (lf 91882494649641645356941328) (lf 8855301933377975222302) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 729171) (lf 90169080578056) (lf 729171) (lf 729171)) (node (lf 8523800631) (lf 134151559610406) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 684626311284719632) (lf 1269899) (lf 1269899)) (node (lf 106115288719529) (lf 139649520484396) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709958062288) (lf 78074720927756) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178765) (lf 6936723459416915230756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 8560136018197622521894) (lf 9597689991)) (node (lf 128104984289445) (lf 79172890886160) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 16107044940) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 9003056020057410568204) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940485) (lf 10939924496) (lf 140749837828144) (lf 9731940485)) (node (lf 130304812884109) (lf 927825091357147160) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 122607895740436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510795824) (lf 9002749779680795328532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 801725406134829203) (lf 1080971125167358006) (lf 8707718990081450033212) (lf 801725406134829203)) (node (lf 8855301943827363070096) (lf 1080950780041494558) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1630359) (lf 8560027915313891016712) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 107763951239216) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960982613777367054) (lf 7084261372214724771856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12886450348) (lf 12214255662) (lf 12886450348) (lf 12886450348)) (node (lf 1990891) (lf 104463000387596) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 6936768495413189017636) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926016521) (lf 3309929) (lf 8707655929791062081578) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 711652309108768792) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147913) (lf 900825486644019264) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 17181032462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 864780748853870616) (lf 9003074054247129382960) (lf 87420906365063)) (node (lf 61026184060943) (lf 8855193846986918133790) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 1004407181514620964) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347121) (lf 140749837598740) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282175639) (lf 1335416) (lf 1153052359107919932) (lf 12282175639)) (node (lf 7852236837) (lf 131952670539816) (lf 7852236837) (lf 7852236837)) (node (lf 761931) (lf 828759097586614280) (lf 761931) (lf 761931)) (node (lf 141304358985967) (lf 13960151120) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1466531) (lf 774698303832293392) (lf 1466531) (lf 1466531)) (node (lf 140200551833759) (lf 109956263641134) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778560549) (lf 6567788564747913576460) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 140749837729828) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 8781496945983028166692) (lf 90119)) (node (lf 125905692598437) (lf 8855211853688846254096) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796011678) (lf 139646433067054) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443613413) (lf 9002758782482003574796) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 3309933) (lf 8707664936990316838954) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 9371657641756916432920) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 105561169952832) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 828753600431046670) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 711647915559436422) (lf 107212585238552) (lf 846777896961278002) (lf 711647915559436422)) (node (lf 61027123585067) (lf 8855211861385427648542) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192721) (lf 140752455024682) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419117745) (lf 8707908119275567382548) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282159239) (lf 17046683715) (lf 1153052359242137662) (lf 12282159239)) (node (lf 1499191) (lf 8855301938875533361192) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 8781442887394336833544) (lf 614427) (lf 614427)) (node (lf 9445881521099734106334) (lf 2097336) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9003074047650059616292) (lf 1089541)) (node (lf 819747502366670982) (lf 7600878292670588829712) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197695665) (lf 8265006136212335362102) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 8707655913298387664908) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399558) (lf 3424633) (lf 8707718980185845383210) (lf 7379454317793767399558)) (node (lf 33538393350157) (lf 1080947480969199640) (lf 33538393350157) (lf 33538393350157)) (node (lf 1053955576127045770) (lf 1080973869785677896) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361578709332567834670) (lf 8560136005003482988558) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44533509398537) (lf 1144021518340046878) (lf 855787295641944124) (lf 44533509398537)) (node (lf 26941055115281) (lf 109961766567966) (lf 26941055115281) (lf 26941055115281)) (node (lf 1080987069898621072) (lf 140753864745076) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958579) (lf 130852890460196) (lf 958579) (lf 958579))) (node (node (lf 828746454143238280) (lf 8053686339) (lf 1153052362060709992) (lf 828746454143238280)) (node (lf 105015642841239) (lf 1080958476085477420) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843423) (lf 1153025967338799112) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 17181573200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 8560090982201348735014) (lf 11074117765)) (node (lf 97318121824421) (lf 8855301925681393827856) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495621) (lf 113262583201856) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388489) (lf 7231970430594467725324) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3408255) (lf 828760199782613040) (lf 1155085)) (node (lf 130304812884139) (lf 864774696439644184) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929432590) (lf 1144046255204139120) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 114359142055956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936828446616682632) (lf 1080958479508570156) (lf 140751448506448) (lf 936828446616682632)) (node (lf 132504104607917) (lf 8855337962174994251806) (lf 132504104607917) (lf 132504104607917)) (node (lf 974919) (lf 103363220307976) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 103365502009386) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684845197) (lf 684626313297985552) (lf 12684845197) (lf 12684845197)) (node (lf 105565532897448) (lf 900814491527741484) (lf 105565532897448) (lf 105565532897448)) (node (lf 876647) (lf 6051198665889813790732) (lf 876647) (lf 876647)) (node (lf 3326223) (lf 828755800930730020) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 1153029267886997542) (lf 11208351879)) (node (lf 128105521225897) (lf 8855446040869469945872) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874249) (lf 13825409102) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 81373390077966) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 8781496952580097933360) (lf 1171471)) (node (lf 8707709974640019669132) (lf 927825094175735832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 11811840048) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107217) (lf 828759098391920660) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876933) (lf 12885450816) (lf 1153029269363392572) (lf 10268876933)) (node (lf 100067571941522) (lf 819747494782418984) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120967257) (lf 6936723444023752441864) (lf 8120967257) (lf 8120967257)) (node (lf 1711434936395595836) (lf 134152230699056) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 999903581552459926) (lf 711647914015047696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356146207) (lf 13422362670) (lf 35738356146207) (lf 35738356146207)) (node (lf 1597603) (lf 130851279847436) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 1153018272636338212) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1153025969217847332) (lf 1204357)) (node (lf 1026913085091496068) (lf 9664053264) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702576) (lf 1144037459110920238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 828755799320117260) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 3244399) (lf 1044936280029069354) (lf 110511187370119)) (node (lf 33538393350187) (lf 9371702677753190219800) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 9371873836529263165504) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957302050988) (lf 8560054940210190172174) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 927828394321764486) (lf 10603487262) (lf 1098979476094484530) (lf 927828394321764486)) (node (lf 61026049777679) (lf 864777994169073694) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 140752455073840) (lf 114912858284177) (lf 114912858284177)) (node (lf 9445818464106941382832) (lf 1153055654958497812) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10330573011789929414664) (lf 107215269232704) (lf 8707908145663846449220) (lf 10330573011789929414664)) (node (lf 11437512784544503578646) (lf 7600959370658021179432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826971) (lf 882806691161735176) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 127555966140476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 6567806593440074252326) (lf 4630585349)) (node (lf 1035927981061849222) (lf 105562780467216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151792) (lf 927841584031563830) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1908841) (lf 8560090967907697573900) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3539321) (lf 8560172049193664806954) (lf 2885787659)) (node (lf 59927477723173) (lf 8855256894083166552088) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 1080977167783411788) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 8560145012202737745934) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389090457605750792) (lf 11275624488) (lf 1098981675520393276) (lf 10035389090457605750792)) (node (lf 62125695672337) (lf 131951999451166) (lf 62125695672337) (lf 62125695672337)) (node (lf 16443449493) (lf 1152998479547695112) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 96768163708966) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 1080987068958376032) (lf 1153055660998295662) (lf 972878684850667656)) (node (lf 135802505322663) (lf 105564659515436) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1153035862943596552) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 130857722298476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 882806693175001126) (lf 13221798021)) (node (lf 101716705222823) (lf 8265042144118633463824) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302198343) (lf 139650862661696) (lf 5302198343) (lf 5302198343)) (node (lf 1080992019110461608) (lf 8781496932788888633356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 1153019372953288752) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 864774699392434200) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 1044957718224109576) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913457) (lf 17181081620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 936845489248239752) (lf 131952334995502) (lf 140753059119208) (lf 936845489248239752)) (node (lf 132503030800529) (lf 1008893184392658974) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827033) (lf 17180983304) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583256) (lf 130853293113386) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12617728140) (lf 684626316250775568) (lf 12617728140) (lf 12617728140)) (node (lf 105565532782744) (lf 1080958476085723180) (lf 105565532782744) (lf 105565532782744)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 8560054952304818077732) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 1153051258119880742) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 9372026932528314974224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 139653010145376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 97866064740366) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863553039) (lf 1144003925214478352) (lf 8560172052492199690288) (lf 43433863553039)) (node (lf 26941189349391) (lf 1080947481506611224) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 14966833214) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363537) (lf 6936777493816350752788) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 1597516) (lf 1153035866433257532) (lf 1237015)) (node (lf 4094058533) (lf 1008898681950552104) (lf 4094058533) (lf 4094058533)) (node (lf 8120901657) (lf 6936741458422261956616) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 114361155321906) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 7084306408210998558736) (lf 303139) (lf 303139)) (node (lf 69823216672815) (lf 16107044910) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 6493992581253686394892) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 9002812838871671652388) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8560226089090658467876) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1008885487811018768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691421873) (lf 109963377180726) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 8707628891700623392780) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001391241) (lf 3441009) (lf 7010609518202224869418) (lf 92919001391241)) (node (lf 24741897609229) (lf 7600833261072361553944) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1144019866925072448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574799) (lf 1153018271159943182) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854093) (lf 878307491057238046) (lf 1153025970157371442) (lf 26939175854093)) (node (lf 35737416622125) (lf 1008893184392413214) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353737) (lf 127558315606120) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 97867541135396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275853246472) (lf 109964249628744) (lf 9003056057440805912656) (lf 1261056275853246472)) (node (lf 101717107957927) (lf 1008898681950797864) (lf 101717107957927) (lf 101717107957927)) (node (lf 137453853294746) (lf 140749837500424) (lf 137453853294746) (lf 137453853294746)) (node (lf 141303419248833) (lf 17181409340) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 9002776811174164250662) (lf 2483200005)) (node (lf 57727112241189) (lf 123154966773776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 927841586850152502) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 882806691430170636) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3391869) (lf 8707908131370195288106) (lf 11476770955)) (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 131949449314380) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735759) (lf 90169885884436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015049) (lf 819749701120606252) (lf 1044942878038360132) (lf 97316511015049)) (node (lf 62126769446929) (lf 864777994974527518) (lf 62126769446929) (lf 62126769446929)) (node (lf 16376332436) (lf 81372987424776) (lf 16376332436) (lf 16376332436)) (node (lf 8121147447) (lf 107763280150566) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595979) (lf 1144046257687216240) (lf 2080595979) (lf 2080595979)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348688) (lf 1153051256106614792) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 17181868148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 140749837746214) (lf 2617319431)) (node (lf 128105521160359) (lf 927820693310636048) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503843527) (lf 13422755912) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 9002893890470824935436) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 774708755769425936) (lf 1062950678941237296) (lf 9731940491)) (node (lf 103915460010125) (lf 8855337958876459368472) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 122607895674892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 828752501322055700) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013707411) (lf 13087719478) (lf 140753461772398) (lf 12013707411)) (node (lf 1080961228892078224) (lf 927828392710619166) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1827015) (lf 828752500516749320) (lf 1827015) (lf 1827015)) (node (lf 1040507) (lf 12349472816) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 711647909048991760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8855364991469339918380) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 97865930522636) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 1153014974101405732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852209157) (lf 3178857) (lf 828759099868315690) (lf 40133852209157)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 900825483691229248) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 127552879132686) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 878296495538143256) (lf 8707908134668730171440) (lf 81605370723237347941498886)) (node (lf 61026184060967) (lf 92369580261406) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418185) (lf 2097375) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 882806691967041556) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 16107462768) (lf 8781713131959281877052) (lf 10268893331)) (node (lf 7852154917) (lf 105564391079976) (lf 7852154917) (lf 7852154917)) (node (lf 15101272265) (lf 8707628889501600137224) (lf 15101272265) (lf 15101272265)) (node (lf 14093884494345342271550) (lf 12617973820) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351843) (lf 8855193839290336739344) (lf 1351843) (lf 1351843)) (node (lf 106115691372703) (lf 105558217064494) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 1062950678135930916) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 8707908128071660404772) (lf 1335435)) (node (lf 100616656707719) (lf 100065222246416) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744817) (lf 131953610063926) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 828759097855049740) (lf 16577798375) (lf 16577798375))) (node (node (lf 6198790635083801870468) (lf 3359091) (lf 8707709972986590625834) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 10200924184) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181279307) (lf 1144024264971223112) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324271) (lf 1062950676659535886) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44533509398543) (lf 1080953531370700830) (lf 1153049059901898802) (lf 44533509398543)) (node (lf 35737416622097) (lf 7084369466302363254814) (lf 35737416622097) (lf 35737416622097)) (node (lf 1080987069898670280) (lf 1044957721847988286) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846315699) (lf 107763145932836) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 109964249989192) (lf 1153055658985029712) (lf 101715094446217)) (node (lf 105015777091735) (lf 1080956277599633448) (lf 105015777091735) (lf 105015777091735)) (node (lf 794719) (lf 8707709954294892953608) (lf 794719) (lf 794719)) (node (lf 1157564758318907584) (lf 127556503011396) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 6936768496512700645414) (lf 10000343173)) (node (lf 26940786647049) (lf 7379562399781945344016) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 9372026953419035902006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 1071957875780075532) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3506557) (lf 9003074050948594499626) (lf 13624270987)) (node (lf 103915460059301) (lf 131951596797976) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806735) (lf 1080977168320561230) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374734) (lf 97866467393556) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697043081) (lf 13087637548) (lf 140750643200068) (lf 114908697043081)) (node (lf 106114751766697) (lf 864777997927317534) (lf 106114751766697) (lf 106114751766697)) (node (lf 729159) (lf 91268592222216) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 17181229094) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 6715299469142098378768) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 900814488574951468) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668568) (lf 6567680478356856487948) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 8781496947082539794470) (lf 10134560903)) (node (lf 101716168319113) (lf 1143993478645645328) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 983116) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1153049057351761932) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 13087408144) (lf 7231970450385677025328) (lf 95117487743109)) (node (lf 6936768500368374268044) (lf 1008889885857775640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 140752454844436) (lf 1712209) (lf 1712209)) (node (lf 13577312605488242360368) (lf 1153011674492731412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 100066497855542) (lf 1153025970828460092) (lf 1220629)) (node (lf 1466419) (lf 9372026940224896368670) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 8707601867903835865096) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 114361021104176) (lf 17114816747) (lf 17114816747))) (node (node (lf 86441664369572064459407374) (lf 7379409277394614468624) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 1008906378532012078) (lf 1564735) (lf 1564735)) (node (lf 1925315) (lf 107761535320076) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 7674638258362913259556) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3342697) (lf 9002803834970951778346) (lf 40134926082057)) (node (lf 129204227498123) (lf 7600770210677578252312) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693645) (lf 6272631653468280750094) (lf 7315693645) (lf 7315693645))) (node (node (lf 113809185431687) (lf 878307490654584856) (lf 1153051258790969392) (lf 113809185431687)) (node (lf 34637770743847) (lf 94568603549726) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843418129) (lf 1044957720103157796) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 9002857866071852417044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546515) (lf 983107) (lf 1153055657642852412) (lf 10671546515)) (node (lf 7852236821) (lf 11275272232) (lf 7852236821) (lf 7852236821)) (node (lf 1007709) (lf 6936768480020026228744) (lf 1007709) (lf 1007709)) (node (lf 141304358985919) (lf 15570763880) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 105565935550622) (lf 1008916274136809518) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906709733) (lf 828753600296828940) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 7010609514903689986084) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 9002857874867945439268) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 774698308798349328) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1581121) (lf 1008919572671741998) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1153012773467504652) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 3342701) (lf 1153019372550635562) (lf 92918464454791)) (node (lf 128654337392778) (lf 756688303369289752) (lf 128654337392778) (lf 128654337392778)) (node (lf 128107668971721) (lf 1144019866924712000) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302051044) (lf 6936723447322287325198) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7600770206283894702214) (lf 1144003925751349272) (lf 882806693980307506) (lf 7600770206283894702214)) (node (lf 61026049810447) (lf 774706005379743774) (lf 61026049810447) (lf 61026049810447)) (node (lf 101553901283135817486237712) (lf 122607895969840) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014928) (lf 1153049057888632852) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6715326495144419672198) (lf 17047249022) (lf 1153055657777070142) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 864783495485456424) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 1153018270757289992) (lf 1007643) (lf 1007643)) (node (lf 9445881521099733975230) (lf 104466221613116) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3178821) (lf 1153051257985663012) (lf 872488965)) (node (lf 1035927981128999074) (lf 8264961079325340647440) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 869299194305118384) (lf 9371810780636921724982) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781927) (lf 9002803818478277361676) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 9002866885365735079978) (lf 7379454317793767399556)) (node (lf 59927477755949) (lf 83570937151512) (lf 59927477755949) (lf 59927477755949)) (node (lf 42336231399437) (lf 9372026963314640552008) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 8707709957593427836942) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10035389073414974177288) (lf 92369915854888) (lf 936852088934760508) (lf 10035389073414974177288)) (node (lf 62125695672361) (lf 10603823134) (lf 62125695672361) (lf 62125695672361)) (node (lf 680003) (lf 76974940848136) (lf 680003) (lf 680003)) (node (lf 991349) (lf 134151425392676) (lf 991349) (lf 991349))) (node (node (lf 972861642219094152) (lf 13087211596) (lf 1153055660595642472) (lf 972861642219094152)) (node (lf 135802505322675) (lf 94566053429292) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827023) (lf 8707745983091911983112) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 8781451911086266007590) (lf 13221601413)) (node (lf 101716168335525) (lf 864770301345923088) (lf 101716168335525) (lf 101716168335525)) (node (lf 15369543813) (lf 123158187999296) (lf 15369543813) (lf 15369543813)) (node (lf 132506789388457) (lf 7674692288364302270476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217707533) (lf 3441023) (lf 8560090987698906873904) (lf 42334217707533)) (node (lf 130303739125901) (lf 7600923333064909127704) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 1004392885984198664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7674638247921714299016) (lf 1080971124496269356) (lf 1062977067757174888) (lf 7674638247921714299016)) (node (lf 132503030833297) (lf 900806794946347038) (lf 132503030833297) (lf 132503030833297)) (node (lf 581655) (lf 114358336749576) (lf 581655) (lf 581655)) (node (lf 1144050111280365750) (lf 107763548586026) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12684796045) (lf 7600743184681767469072) (lf 12684796045) (lf 12684796045)) (node (lf 105565532897432) (lf 9371846803936382615596) (lf 105565532897432) (lf 105565532897432)) (node (lf 106994141370981130044981282) (lf 6493920523659648335884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 6936741473815424745508) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1153035864956862502) (lf 13355835527)) (node (lf 128104984289417) (lf 1008885489422041104) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745161) (lf 139651802185806) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 90169483231246) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204103) (lf 79172890550288) (lf 1153024870511509552) (lf 17043571204103)) (node (lf 8707709976289488437388) (lf 9371873814539030609944) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412361) (lf 14966718512) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 8707655917696434176020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253525) (lf 13087801408) (lf 8560226102284798001212) (lf 1253525)) (node (lf 133053122240674) (lf 11274666024) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510288921) (lf 8560036922513145774088) (lf 6510288921) (lf 6510288921)) (node (lf 1711434936395464764) (lf 17181311024) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 999903581552459918) (lf 9371657637358869921808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956079) (lf 622638) (lf 69823350956079) (lf 69823350956079)) (node (lf 8929278100447367282850) (lf 134149814779916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 828760198977306660) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7674728330355460833316) (lf 1335429)) (node (lf 1026915284114751620) (lf 864770297587679248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223028272) (lf 131949449314350) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 6936741460621285212172) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 3342703) (lf 1062950678538584106) (lf 84122371432581)) (node (lf 26941055131661) (lf 774702701878804504) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 1008911877701107776) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307833233580) (lf 8707628892800135020558) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 927828394254614662) (lf 10940039198) (lf 140749837844530) (lf 927828394254614662)) (node (lf 61027123585039) (lf 900806791724908574) (lf 61027123585039) (lf 61027123585039)) (node (lf 132506252353743) (lf 1044957721042681906) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818463007429755056) (lf 91270471270436) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1261056275853262868) (lf 1008913531800387648) (lf 9003074065242245660740) (lf 1261056275853262868)) (node (lf 11437512780695877238806) (lf 8265042157312772997160) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2056395) (lf 936849886690279432) (lf 2056395) (lf 2056395)) (node (lf 141304358904033) (lf 129754989428796) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 828755801064947750) (lf 1409392645)) (node (lf 1384489) (lf 109960827043856) (lf 1384489) (lf 1384489)) (node (lf 1153027620231119024) (lf 1008906378532192310) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642341) (lf 8781451896792614846476) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885804043) (lf 3187075) (lf 1153029268155433002) (lf 2885804043)) (node (lf 59926403915789) (lf 819738703118647320) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1144027563506122828) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090831) (lf 1153035863346249742) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 79724190736521) (lf 864783498371137576) (lf 140750106329148) (lf 79724190736521)) (node (lf 35737416572945) (lf 10604183582) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443285653) (lf 78074452492296) (lf 16443285653) (lf 16443285653)) (node (lf 8121147507) (lf 97867675353126) (lf 8121147507) (lf 8121147507))) (node (node (lf 972878684850651272) (lf 123158389522528) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7010591510958326464662) (lf 109962706092076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517712) (lf 8707908112678497615880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 134156257230956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3539279) (lf 936849888703545382) (lf 7231862348606289805445)) (node (lf 97318121824393) (lf 8855337954478412857360) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893181639) (lf 13422395464) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 1153024868095590412) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270329483274) (lf 734170311808974864) (lf 846777896827060272) (lf 9887797121270329483274)) (node (lf 103915728511117) (lf 9371810764144247308312) (lf 103915728511117) (lf 103915728511117)) (node (lf 113813078204559) (lf 140752454746120) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856716849) (lf 6272631656766815633428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 131954482479150) (lf 1071986466035187820) (lf 3422724115)) (node (lf 132504104607889) (lf 1080950779504328734) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777863) (lf 6125057697579801018376) (lf 1777863) (lf 1777863)) (node (lf 1693419988264484952) (lf 134151828045866) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 103364428988556) (lf 9371630615761105649680) (lf 103364428988556) (lf 103364428988556)) (node (lf 1548349) (lf 94566053675052) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 91268860657676) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8707628904894762926116) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3228003) (lf 9003083055948826001446) (lf 1122313)) (node (lf 8560081976655523119240) (lf 1143993478646005776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 16107110512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 12349194254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603750407) (lf 734173610880778264) (lf 1153029268558086192) (lf 25840603750407)) (node (lf 61026184060971) (lf 9372026936926361485336) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412305) (lf 13154017348) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419363505) (lf 9002812830075578630164) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080579607) (lf 13826023502) (lf 8707908141265799938108) (lf 2080579607)) (node (lf 4094058517) (lf 92367030173736) (lf 4094058517) (lf 4094058517)) (node (lf 1843417) (lf 7010528434717234380808) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902529118) (lf 129754318340146) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 319523) (lf 7379454313390888255504) (lf 319523) (lf 319523)) (node (lf 69823216672799) (lf 983086) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 828752500785184780) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 1153019372147982372) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3244351) (lf 8707800041680603316260) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 1080943082922688528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744829) (lf 12214435894) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274535) (lf 9002776796880513089548) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187435657) (lf 3457393) (lf 7231970447087142141994) (lf 110511187435657)) (node (lf 59926403964965) (lf 8855211858086892765208) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 927851479636213832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826572574767) (lf 8781451897892126474254) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44531361898509) (lf 900827138461597726) (lf 1153035865762168882) (lf 44531361898509)) (node (lf 26941189365777) (lf 1080950779504082974) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085524113) (lf 129754720993363) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 12349374500) (lf 16846332147) (lf 16846332147))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 1153049061915164752) (lf 84122774184073)) (node (lf 101717107957911) (lf 1080956277062467624) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 7231970428395444469768) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786976) (lf 127556100358206) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 1153014974235623462) (lf 4630683653)) (node (lf 26940786663433) (lf 131951059927056) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 9371873831031705026614) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 936849886958714892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 3416479) (lf 9003056036550084984874) (lf 13624254603)) (node (lf 103915728511147) (lf 10201169944) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947084) (lf 1144046255204073548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017742) (lf 91269397528596) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697059465) (lf 11543085091) (lf 1062957276547874884) (lf 114908697059465)) (node (lf 91880723694654925561987088) (lf 7600923336363444011038) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134154915709076) (lf 6936642379230459625480) (lf 134154915709076) (lf 134154915709076)) (node (lf 8523800691) (lf 129753513033766) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302683) (lf 5829855753602429288464) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 131952938975276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315920) (lf 1153052355618258952) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 6494001601647080685604) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 7231970444888118886438) (lf 2617368583)) (node (lf 101716705222821) (lf 1008885487811264528) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893165191) (lf 139651399532616) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 1153029266142167052) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 878296495001272336) (lf 1071957878195994672) (lf 95117487743115)) (node (lf 130304812884133) (lf 900803496411463704) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 140752454778892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 6936714443421567451156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 1008913531129298998) (lf 140753864425588) (lf 12013723795)) (node (lf 1080969475564863632) (lf 8855446048566051340318) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1826967) (lf 6936714436824497684488) (lf 1826967) (lf 1826967)) (node (lf 1007731) (lf 103365904662576) (lf 1007731) (lf 1007731))) (node (node (lf 10551960982613777399830) (lf 6715326490739862650896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499757) (lf 1080958476622889004) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 12349177868) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 6567833613938326896676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 6936768498711723900970) (lf 22541666230281)) (node (lf 25841543503883) (lf 7084261376612771282968) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194637) (lf 129751902421006) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365067) (lf 10939990040) (lf 9003056039848619868208) (lf 87420906365067)) (node (lf 34637904994319) (lf 7379454321087469649950) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388905489) (lf 1004399484933111844) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856689) (lf 1062950677062189076) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671562903) (lf 16107724912) (lf 9003074060844199149628) (lf 10671562903)) (node (lf 7852154901) (lf 11274911784) (lf 7852154901) (lf 7852154901)) (node (lf 15101272217) (lf 8781415865796572561416) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 12752191550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 756683910288834576) (lf 1368227) (lf 1368227)) (node (lf 140200686117047) (lf 927847081589604398) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693605) (lf 9002749775282748817420) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 1071957877390688292) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 8781695104366632828964) (lf 1597579)) (node (lf 127005875314855) (lf 7084369458605781860368) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557171377) (lf 12214796342) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257863) (lf 6936768482219049484300) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 8781496949281563050026) (lf 7379382255801213173892)) (node (lf 33538393350181) (lf 864774695634190360) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 8855365006862502707272) (lf 15772278987) (lf 15772278987)) (node (lf 69826438291535) (lf 140749837549582) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 26939175837705) (lf 1080971123556745246) (lf 1153051258925187122) (lf 26939175837705)) (node (lf 62126769446959) (lf 819742001653530654) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322158224) (lf 140752455188542) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1126035163149394098) (lf 114360215797796) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 119307280490633) (lf 123158389325900) (lf 9003074085033454960744) (lf 119307280490633)) (node (lf 101717107859607) (lf 9372026945722454507560) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 8781496930589865377800) (lf 778319) (lf 778319)) (node (lf 1157564758318907584) (lf 17181474884) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 57727649128485) (lf 864770298393133072) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940559313576148996) (lf 1144014369366933558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751456828358694338600) (lf 1098979473544347660) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3539325) (lf 1153051258388316202) (lf 11476885643)) (node (lf 95119232770189) (lf 10201530392) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1144027563506466894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341966) (lf 12349243412) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114910844559501) (lf 900814494413422636) (lf 1044949475108126800) (lf 114910844559501)) (node (lf 97318390276241) (lf 9371810767442782191646) (lf 97318390276241) (lf 97318390276241)) (node (lf 974937) (lf 93467615510536) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 96768432144426) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 83572547584016) (lf 10671579275) (lf 10671579275)) (node (lf 101717107875993) (lf 7600959372857044434988) (lf 101717107875993) (lf 101717107875993)) (node (lf 140752589668560) (lf 828740406157099020) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1153024869840420902) (lf 11208302727)) (node (lf 128105521160357) (lf 8265069165716397735952) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 17046683724) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 9003074034455920082956) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611021453) (lf 864780748316999696) (lf 7674692308155511570480) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 1080947480969445400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 14966620196) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577312604388730732592) (lf 6494019607249497178132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268876947) (lf 107214598504502) (lf 7674728343549600366652) (lf 10268876947)) (node (lf 7717969971) (lf 1144001175227400222) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568620961942) (lf 1153011673687425032) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 139654823035114) (lf 127555160834096) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 105014032031887) (lf 7600770206279531741200) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356211759) (lf 100063611633710) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925283) (lf 114358605185036) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 8560081973902582349860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 1153018273038991402) (lf 79790579942186610048679940)) (node (lf 94569476931722) (lf 8264852997332330070040) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912455598217) (lf 927847081589702720) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 6936714440123032567822) (lf 7315497005) (lf 7315497005))) (node (node (lf 113810124972175) (lf 107212584878104) (lf 9003083061446384140336) (lf 113810124972175)) (node (lf 25841409253391) (lf 7379472335485979164702) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192777) (lf 140752454975524) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 1153024868632461332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159251) (lf 1597560) (lf 1153035866567475262) (lf 12282159251)) (node (lf 7852040213) (lf 139649252048936) (lf 7852040213) (lf 7852040213)) (node (lf 761883) (lf 7010555456314998652936) (lf 761883) (lf 761883)) (node (lf 141304358953151) (lf 15839199340) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3020234789) (lf 7379472327789397770256) (lf 3020234789) (lf 3020234789)) (node (lf 139650863194294) (lf 113254932774958) (lf 139650863194294) (lf 139650863194294)) (node (lf 16443580645) (lf 6936723446222775697420) (lf 16443580645) (lf 16443580645)) (node (lf 3244331) (lf 7674692301558441803812) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p32703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c2df532f823e3d9a996c569265718cc3a75329836e4bb22d7c56309fe16ba993c50100f2351a992c0b300454c8e28984d8a6431514236531f8eaa4b6298ec07903194c3e3aa930f237d4c6e96a816f10d2075c3f3c8250fcd4c661bd8feea62f1f841c68815914e205298ac18f26272184988c8a70fad4c3e8e692d8a56b4ad40eb47df9036208446188670fbe21940eb857f0b654b461f192d125b94ac695888c0a61b206c204530b87a6102a984c6b509a54c1e2d483f90f0e164c0f253058b520fe48e052efa5de1f7a981c4cd0d754c063ae875b0bcd4b963ad871e8fcb1f94972840ca5ff0c1c87252fd9ec63cfc1808f2ca5f7219c43252f982ce14d297bc15506c9474e8e9818e814f114c2af40a5814a002405352f5863e103a979c6ad0d62179a978c1ad0162016c0af52c38b424b0a977c8c310b94bb62d583f503060792961c5b310ba230c3ef88c125854b362d092cc8ca7060432952eb837e03dc0f152e988164b9e43292e590ce2082971c3d3255d4b8642e92df9186230296ec5a10e760f8c3b852db82ce072a96cc5a10e760fbc3b852d78afe1d9a96ac5670b654b4e3b892d19182230c40d840aa59f0fa42d192cd8b324abc96288b50a7e22dc42f85b282bf05940af8022a597060c8e052c98b4a16f28efd1df0ecd4b1e45b88b4906722dc41952c58b421d549578771116a22dc46252c383ae15243b852c182ee06a295fc7670b66477e8ef88b4a57b03ac09652bb90ce1f9295cc74d256f219443388aaa56b102c959c7df2563230c40d52af8eaa1d9a956c5a50d21080601c8200a55715c429952a98ada064a953c0b5240d1fce04087f3115e1ed2313c6290c4e157a952c7430f0d498e0fb862924c54a060fb83c50742157c31492809adf176c2ef8d6ea547177c2e9805f04514a8645587db90ce1f6a94fc5fd0c994a762ff864ca5371804239864ea53317f4345428583f202d41618284a52f198c05a82c705094a56302868ea52702fc2ca52918cc60a02947c5db0d114a3637b85fd0c420944326528b88460f6a443c1fb110d4a2632d8307015e09e2943c62104a2493a942c10500c6157a941c0af05fe09e2940c06b045149fe05d8282a4fb10cc2578440a4f71fec3f4527983f61c641b4482d90b620b293bc111019149d692187e8a4e70ae405a827ea4e318742f3526f88a6008a936c0ad01a110fe219843ea4d707ec00a8368a4d302ac08a80c8a4cf17fc91a52658ae2157a931c06b045521e644f8878a4c31974344525f88b648aa3dec8b10f794976301922ea4b7230c45052598ffe1e9c6d147a38f46001a92bc66b0b2946ce0fa91b28fbb064c3d9c7b30fb908360fa860304194956304925383ea0832928c06b0abd081e0fa804505aa081a923c65903e202b42579246a49f0194114524d8f7a22c4404524b844a089c00985d3050d4926306820983ea0822923d20504f1491601980ad095e4874340520383ea480a443c15524291eb63d68886a48722bc3f947f783ea0134307820c8f4f1e9c3fb48738b8e1eb443952418d0e48fe32f86610b2948f63f988af100d48ee2f380230446179c0118745247306141db5237900e0ce291ac7190e5548ce3fa87fd91621ff2911c24503ea48cc10585c90b96488a919c009001608a42e98282a463198c141420f83ea002c107522f83ea083a916c7fb0f7548ae21a804d0c1e1122914c7810f3d489e0fa860304111fee45787faa44b198c34552238452004c14152218aa60eda90fd1e3039d4876068921b910a1f0642d87c0a43315c429a52178f7e20ae44f882aa42b1c641b55213815a0a74068521184ae483e0fa8206a41b07d4026860f0415220e44187ed913e1fb2905c66d01820a12904c7bb01a121be3d3886f0b8d481e3348282a40b1a0443fc7fb115e21fa901c36506ce00342e6820e8d2315bc2dd468d8d1a172c3484da383e2015c17f82189b0b1f1c6bfc8c30fbd0436300864a8217042c009810c9aef07ec6b7c1b906d52d8e02a8617043118de5b18637178935ae6b58d6f1afe0c146c24d6f85de0bac6d14d6b9ad635dc17c8d6ea40309c413586030c9547fe2a691fd837603042ca51fb8a9a02e405e8594a3f302ec3318286a3ef103c41bc8a5114e207a3d8c34701be05223d7c8a911561ebc3d888370fb611b42a38190a3eb22a48f9c899106d47c62d285750a2e16ea8f7ca79150218cc541465381f6479a328c6530b9219428f6c70506b147ae2d2856f0abd47a611c82311ab5479e0db81e2a3af169c8eb4473890211cc2af51c7a38e07ac24bc1bf0045124624b854f092129f60fa860f041d199e0748a7c8ccb199c3328594a3cb1c543954a7d94e603b453e51e3837206ec01151e18af206b28efc8b710bd477624d84b2a3b73c7412b8f5aa3b3373412b8dd28ef316a42af87790b2921363d8884c8a8715242a18770a3af113c26c51d58e3a0daa35fc669050d1af635f85d30d79474e3ef88c30fa547463a18400a39f1dc48e6c7e510ce232a0d7c66d0b2906960d785530349472e05f828490a320a44588850a393185432d86a6a38f05f40de81eaa38b17fc32551c38ada1d328e0c1b703c946fe0b981d6a37b167428285670b6d46ee2cb859d09f646e62b385ae816702cc8dbc0b70b2946d62ef85cb2367012410751b182aa0da28d7c1ed0401) (ReplayFast.packedGroup 6 0x48e2984d3230e914a464369291261210ec3908538a5d74bac0c94a7d809a29f2975d31125d54dce95b85b6a647151423453098c661d42975c8610b6d4a4641a886d0c6611a42a2874ea517126c25f5283809611223d2c7a50f7d49f601e80410a65492e0c2924780c2157a0bfc17f004547a62cf93c2a38f16649d64b6389d64dca3efc59d0fbd1ebe2b587ae918716ac8e348b78e764dfa458c29d248d22be0228a7c914f0df497548a58a164c22191c32326f9227e2d39322840317ec100489d83f2492a44cc1f92521223e0f79282911317d493e488185a24a2a43ec23723d1219e11d8b6283b3168c0ec421583de08522dbc59d0b6d08660f78218842f07bc10b427983e209e213dc1f104f510f6219843c888310cc22044c18b3e13022dac59d0b691dc62d0877083bb168c0ee41d58b4607520edc5a303b51dce2d087728edf16843b747778b421dda263c59f098d13162cf84c4897f167c25f44c38b3e130a3e7c8670f9d20e643388388f4b227c3d247ab91621eaa414c8b110511fae45887ea90e322c44404841913221023e6c8990f9921b645388a4901f229c407483d916e20f2402c8b710091c4e46187128b13230c2c448199032223a42dc81910f920be40c882e90ab216c42a47b790b61eda2e3c8af0b8d1e8e45787a290d722bc44447c3915e1f0a389c89d0e25171e43585c690b321c42e347ab90da171a2c4c8590b11001e3d580068f4b1e94003421b83de086a2d7c59d0b5d4f7e2ff872aa7bb05cc0ebc5a303ad4f6e2b385b18b3a16c29ecc01b06d54f5e38c8157072e0da29eac1b727a705dc0f247758b421dd29e8c73523854e6e2bc939aa5ef07ec97b528983e24a2293fc1f924fd493e0fb924ea54f07e495346538b56194a8f3c5ab23cd47e60fc91f8a42b07ec90a51d583f6475235fc1f90d7d472e0fc91ca841707d4105422b83ee08aa116c1f7045909fe0fc827e8b7f16942df45bb8b4a16ea114c1f70451089e0fb8226844b07dc11244a588721292224c435089113562d384d48b8316942e04459886e1162143c1f9050d0a060fc8280850707e414144d78b4e135a269c5a709a513662d384d889b7169c26d478d8b521e323c2c5a90f091e262d4878886d707ec1b5436983f60da21b2c1fb06c90d9e0fd8366a36307ec8d841e98b5607a20f1c5ab03c507962d581e483cf16ac0f347878b521e1a3c5c5a90f154b9639e92e4a52f07e494b528783ee4a1a905c1f92415488e15a922282bf008c0af93cf82ea069a998c5a526614f362d285750a2a16ea348c5a50a361a422dec5a50b794f2e0ae81c883d716ac0f551c18b5647029e4c68d278f19dc7bf53c58b56194c06a812f004605f48f3519989f219dc8cc53c383aa161426053c1889e143424a4831906211aa8dcc5670b3a064c98991b88fbb1f7443453bf90ae1d32965c5a907f64b2a9dec5990eaa1cc49d6439182e20e429ddc0db02d607229dcc1cb039a05ac0b193b781aa008a9dac5a7089e157a975c37f1fe14b562d592eaa3bb22f4421c8671085219622691dd08d620ce419883c8faf167496a886510c2219c45388ab0fae4e429d9c43b0e4214c207dc0f701f6008a9c8c56d00fa18e49c845b38b3a16ca9d6c56527594ec639a874ca75f064c950874ea75b22d43b353ab91461d229d4c5a302de075a41bc83708114e9e0ae818aa74b4c440c952b1a562103a9d1c15d0a6920d64538834a7434c4c0c5539f8fae229c40f840aa73b14fc9695391a722064a9cdc177012e069a5e5c4df1795230646185a111821dc29ccd2b70e9d4e5e988818aa5874b0c2a0853f239d4dce03d9372a72b1cd43a752a58b560fec9524831908a20c29c9c49b096d4d4e2d19352a72315243a75373a6e604b441a88a70f954e3e31a863917854e36226846ca7171b7c9c4c8a5114e22523d4c00710b61ea298dc5a32635481e0fc9206a70f05bc0c7538580ee064a8dfc5a307de46fa9c1c1a5034e05ec1e25309889e4c22412d1f30fb11f4641287d0a703062c98887ca908b230c422537d86620cbc50252318b421cc49be419583f248c20c5c1950a82062a9bfc3ed26d14df634b86dd0eea4dee96f8890a6f3204c40d5377831e4dd6988881ea6e718e42b4807b089a13ac236537190d24dbe4118410a6db0f8c20548979132225a9b5c31907ce103a9b4c21307214d9e28591d6a56b168c95a48b58e9a0ec61d888b4a6cb4b1c40e51cf8b42473a9b1c727269315b49a452d38b424b4a9b0c7550e4e4afa9afc4990b294d0e9a1874ca66716742cc8755266516f62b785bca6bb15b40b7872726914d6e950874c876322dc45143af875e15741d85359877a4d529abc79108554c869908748a39f473c0eb535582ce05ec2b981a8a6a7075c959d2b3081d4d46958840ca69f16943ca9330a69b478c0e44085811e0214011534b8b5606dc0f1865301ee04dc0af81a6a57f16742b28599257d4d260c792a123854d1e01d80e29027230c40952f1836e16ac0bb85772382479c2de84170836073497881caa4b7496c4094857a5be22822a5c8c310ae152a9a2c73d0e82179a9a1c37d031d4d06973840ea67f161c96c45b98b4a14542ba85b8a67b0db478b4823904a208a99dc31d081d4ce6464884b9132212a99bc07903254c3e2d183ef261d4cd6393874ca6671dc497085b2a663)) (q (ReplayFast.packedGroup 6 0x520e24d8695096e520c3b7557f8e3255f6302872aaaf71cac3058532aaf31d5442bc74d10ae1dbaabbc627045955d62ad818109aa55ce2508022aae3194c9dc556f8cc21292ab6c571092955ae1798f38aad31e441fc842caacf010c0238532a7eb05ac9fa5565836e073207dd53901f5558e8f193b881f703ec24bd53903d2079c0c08496aac34d143c5555fa38254e40db85530302079c0e485330162011c011555d837606e4048c091010e008aa80c0452a01556e0588108aab3142c35a870caaaf29f413754bf8ec6031ca37449d896e12e424e94bf087d55562b385b2aaa705240a593c581b64f12aa8c0990295553e42d87f0aa9b08b4137554b88ae03f426a55498be246bc93a8218aa8f13e455b551981325462a90c3651ed73daca90837306de3c627b5cebd1ed60de478a55458b66218443693112685550e39d9332a76f036c9db554186e20e32a9fc67f2a7554f6a45843ca6ff06f49bf553b8e9a0ec43b5553982fa4702a9bc1b7039554d695c85b2aa670a841578ee6aa6318f4a97c0810f6e21eaa96c4e12a57126c26153f183024fc2983c793259215442a993068677202419d55298c663eaaa93c1b92a4b12942ca55238372072aa90cec106da3ad2a8fc0df05cd474e0b991d327b954763ae878ca22f467488b83752035546e3f687bea3f30b748fc82e6aa33192428c8490aa27544ca8d951920ee0aac704551b85160a8414f8e0eaa330a4c14a8e1eaa27544c7ed8ded05323f02a89d5131bd60a947e3551785160a8c14f909caa2b0a4c14b90e2aa270a3c1468df0830f05440c355118092543e306922eaa1b5424a85cbdb07e22c6aa84d50707de2c2aa83c3eb07da2cc2a82c16f23a64ea2a81c73b155d53be42b874ea5c34b842d8448782e605c45414477890e11dc2af461f8c3e18742af54ed83e20a2c10054e585260a7c83f5319a9ca53b498c9112a9db0dc41ba9008a9cb40aca72917ca9d353a4a7754cba99616c2a74d4e906e253b2a80c60905b248baa7fc36d1e5153f698a91baa9f716cc43094f990da4cd2a7bc171031d53be7c994ef1ee153d67c3841b1f2950763aa872728394efe3938755277e1dc2a79c74d256e16c2558c7310e6a2ac2a78c56d10da4c443a78549031d527e2b6949ea3631c6c8d854ef86da3c9aa76c37b1e2953a6a748f6aa9d7143c2df54e986ea3c62a73c57f0afa473aa72c36d2245538e21092c8a9c3315c03c8a3aa9bf15d496454dd8ffa2022a6dc3cf039553666dd8d2f023e39aaa6bc44f0a161252a6ac5050b69534e1f081730fbf1f7c20554d181360efc0bd91e0a93f1664393949f0b65533e222816b255553363d6868090ff1a0443f8278a997230442e54c98016027aa63d2c70ecd001e4178006894f129c2c454c586421a5c36e54c38176008aa60c3210259171e30a85c6a97f171c41354bd8eaa5072a5dc21104e152e605a8282a96f46fc42e54b588721652a59c3bb069610a2a58c3f1294d52be35a84d2a95b0c84074812ca95703a45d0541b80f218cca0d54a987d6529e07481daa94b1824a51c045245d5286398874ca93f4adc9e8485990b220b421e549d80ee51c4455949b8fb6064aa4cd2170879515607594550985525e09381d5018a06c40e754958b0a12daa49c0eb03a952461fb93010f0d523e10580090451523611e90daa91720bc3f854898c0e11220dfc1bf0202078aa43c4590abd52160759406a907210c46554818bfe4714a3fc5d50e5551f697d85b2a8f71c5c3955479a4fa51de0b3857327c951d60b39382a8e7113c269408b811605e40d354718c6a1d42a37c583096d4c264368835261150fe33b943f096151b604b81a4a8d71ad43c254698aa215740d35467889a4a2aa32c0fd0045518e22691e8a64301ec31c9320a5df4bbc2d854618e764fb2a2fc17723cd51764258862a8b705dc0d6545989c24a2a0afc17902bd515e34a84c50986151ca2ac58503a9514e3aa86950ede1514262534b82ee4d2aa28c05f04d9513e1fd81e4a89b14cc0e48047267d512e42588c90ee951260238448a88f508c4645445897e4ce43b75415a6225052a21c0b101c5510625b943f8b061d8aa1ed3a5282950ee10f87450c5550e63a183fb0f1950de02d809ea86b1d54a14c731285150ce0b791e981d647a2a18c84b0fc5029e03180a6a85f1d543b7542d831e50ae2a4874ca8531a543b754278b0e1dc299fc0b301c546fe6bf92df267e46faa12c6570bd618f4340887110ed508e42584c2a8431d54a0fc7310edd473607483f103b647343b8541da5b2215c9e8541ba8164a849ca5419807a027aa0bc0bb240d50563f0884923d1504ea0592a127a150061f7940125b150469a28784a81f1cc43b853a38e424e8a268c66509a21292a06c44f09a9502e0b88192a8131cc49995407889a130231dc63b280b1eac43b54038c0a1a220bfc18502fd500646593ffa576076a9fec7550ec54fee6bf81d4a7f3164c3c653f38ca604cc06a80db27e54fde26293390ee5226e25f86d9109b213444d53f581b60742419c469106612c29f9d1e727e305f401153ef8e624fb63aa8770a7d719dc36d53e98ace16da9f3c55323cd4f96299853527c7182c22453e1893613029e1c0e503a94eb62f891aea6ff05f40ad47a98f5221629bec7430f0d117622e854aa64718042245239843a) (ReplayFast.packedGroup 6 0x165405e84d0916b1cc445a92aea98301e4a60567182ee06b496a8084ab5b10d42f085cf2b5959be24d95d0acdb0d0c1ec80df05c5597e21a84370bae173c2b8965ea2574544895837b1fe9547e1a1951eacd709c4b34c6ff02991dae2cd87630ed6160c1e784b7018a0742b33c8c52ccb4b1c3b156638cee520e2719482acc315bc29846b98872177421b85d70a221ae2b2fc48d091e0264326565dab665692b2dc4350bc2173c2b995ad8e5614c27efc75f0b291ae635c84d29f7b1ae426d4d6784b2082a6a7d5ad135921f66a78fdf10fa3ef411e8d66acb315240eb565783fa569415695b2acab594c84782a320e9594e145829721a95946add82deac9f16a421b96478e86591aadbc5732b6d592e289964aac9b387471d82911c19592e21c8437295d40fe28c809c9fbf353c6c18fdf046640fab24c25b2c6d591e0bd855e8d170aec34556459d7a0dd475a53eb81f2128426a4ba389fa4faa501c32d14051d963b2857d0ed5280e33c86da93f727ec5d180e9140527ee07889faa97b2eec5488ba9297a2ee24fdc0eb13f554362be85872635541e004801301c5331eb178cc698f3290c64084f718f134562d485ab2a1a3454a838c20a91f18841228603291d590e13f8281001658f2433c1ef10cd590609d83509993017c04e4cc7998e3322b1fc1f90506177401155ab808a56aab1ec5cb041558e6b1c8cdeac7702d413f563999ce0a2c67156378c060114105563599be33cc1518ce6ac67017c0a256319a0e0aa468c44038736100ab17c621044d58b611f82a116c158ae310839b044d085693a821480ff1fbc3db807eabc302043db87ee99fb0a3caf04ccd8b5216943cd4cc7998e333411e8cfc998f08fc663529f8c42342e379929e999333dc66482411a1522c62fa88b0ac53196413c56278b565814b1383f11645589e2d48c4ca75f05bc9d74cc78486331ab12c625044d58560328224ac0b5814b0a562387e231325fbcbf701d6283ab10c6570d0158562d485ab17e20fa45854d158b5254345f84d018c425852665cd1519f2341c1178231047a3404b0d8ccaac3f017c114561d80be0892b0dc05f2c3318841145617ac261fbab0ac2290032179ab09c7c1019158463aa92c2ac1f0154afb560d8b960a1ab05c24f00be58263128228ac0f16a42d58400ac0b16a42d583e707ca2cc2b01c0550435580632d8278abff1b34afec6150c7957ee02b830d2bed57e61a28796abef186410c550d8b5216aca8655f58162041aaf9c6ed0d7957c605d86beabdf0864af6c63d2307216c3fc50e98c4a493a68acd151a0e08fc67c50c18aee4b2217cc2f921d241f418290fea14f3fe48a5823f21b10e2e1f88afc85f30be48c182ef214d0be617582f921810e261c58549071157ae11f82411af5061e0cb8186819700cc21e9217019557a614595e7805646baaf2c60905821a3aaf1c5f72bbe220e4418680abc302b4aec53038cba18943729302abbf00c48d755dda45611240208272abb711fc91555d98cb60bbc19c94dd04f148f602b923ca49b0ce492680cca47b185c1798339247a0862aebc0ad05d209e2775d5d71dd60de47f355d786de0db476a55d581be0742ae9c6a10ee5574622684e70981573e2bb81a8a38b17548e255cdab9a326c2738cac992f13e427684ff192d573627084f3193d572e32e8686ab93134c26d81370a49571e02e81972b695716359845509a5054e0a980b90045570e2b185b687eb060c1fa81e8a61315a43199308ab832324465884b25f612fc29e85b0ab7f15cc0478169034d025e0b385730a6614d430593bb03920354224809702be069aadece1f1fb60abc87155bb85020a1c05a82e6890b01043008485089156e6331860905821a2a7d6c6350c662e3a7d4cfad1ec61b4c7d448578e62215aadbc1670a654e3e19e83c89ac3225c4314d53869e10b26a7cd53047e08e41218d4e9aa7354c12082351ac13ede9c795b721cd354e7db8d52ab6f3f941558e28a71f4e3c80482a11c9d4e3e14f82a51bf118de5b0938f0c6e2f5aadac03d01455696ada95a51c1e0a5c6f855a5853a5692adace4b20060a5484e55b3ab660a641558fceab6738541498df4ab6308d411c8fdaab5f1b8494f55ad935e18cc4cb55ab8c12082aad4c7d110d1569e6e882931b9956961578fc69fc701149074fd39fa640941488fe29bef37dc81282a91fc53c361ba8f0ca733482c33490c9a3961652842c66905013ede11d8fb69fd7159431a93990b653f5e12c920e9f873f0c7eb90c905163faa7ebc291052e3f5a7e1d08520e60a8c7e155a38c1246caad0d10d1dd60dfc7f3559f8c120822a81c76d1562540aacec727157d566eacd84fb0a0a2b7aacdc9cb09f22712accc769079e5592acbc5650b65130e261857b0b6156560db93bb0ca603ec2099562ab27165c2d855918b2e13e42d8558f82060404011558d8ace140403c85b72626502a003c007087d5016a02863cab1701240268532a9cf08b43a086250f1952de0b987350aca0fbca7393a3a96e16ca9b9c86d26224e8a995c56509fe4dcc995438f83de07cc1c755898ae2535a237c56d0c6601e40c9882508dd561e2b6818ea83715b4a0d53a38ada4e8c9e855818b365602ac2c583097d560e21d846ea7474e8c0c755818eaa19dc2b792ad09ba126ca1a88c5107a4b1c25893b30ec5))) (q (q (ReplayFast.packedGroup 6 0x319ab63d6c72d99524639f85e30baa1e44a4856ed8aca1d32b63c86110da1594a505571955648642b8872102de165c2b285b310c24c44436885d108a35fc50e84fb03261d343a5806f0a8a18b4a6b9433183110a61fb84289983330457e54f983f20b7aa53c6830bcd48862a89220a8a3514404f4a2189e613ec510535787ee4d5aa4ad6c715394ff60748bf09d1f52549d44cc18cfe4ff261ec06f2371293e33f80c7096d25d60b794a692b325d44ac8c4902ce31a44d58735036e5a4c0bb930527aa0f749cd8a4e987313eca654a4f8aca1c9c3a688a111564b7c97d93ef2b2613ec536495992ea256462449998e4e256a4acc95918d226ac39a85651332487ca7c88b893331c9c39a8565036e1d3445592fb2b2613cc27d8999133655c452749ad8e6230f24d5d329183925664ac8ae90ada533c6608727265230e49e888a111464b7c9639329187226ac4d6921f1d1e55941fc8150998326ac4d681b72432072caaf8721079e0fe42cd88b519813a3e66093ef07da302a556c17129f92566393895882a306dc0a891c092b315942cb895902ba2ab439a874d114622ac96392fb2b26137427d8e8eadd703fc8f34e8fa43e55940218a370ca6037c06a868d02c6597c13f80230ba207d42f189450e5619fc747415183ce02c40a84aada6522ab44adc5650b6621844369311285925662b281b703960f3c4ac87350e9a228c963921e92b34ca44ac895b277a557c1fc8c3cadd32184b73c86d276125d6624897518d21594b71921f117a4becac984fb146e059c2b2921f117a4becac984dd2b6e15cc97c965b0c161cac2f18097037206ec0e28085029a107c0d256e5889e4faab71c16703a256dc2b992f92cb64b6c023860b28ee1cacb4085e323c55b86b4091e292eb25d459655358e6254d2b6fc60d0e5525d64ba8c68a4730eec91c56dd89ae136c2278524adb3572ca8e868692eb5b642b2859b0b6621849888975157a05749c34975957a166c2b285b310be4b1c90f886110da25d4393874d0e6231c2b6dc5712769487e1e783d9176e1c9c33f876492eb1d0c1fb816f0b3615942d988612622217c42e8d7f12ea074406d80df243e064c03781cb0362164c0ea878701ca10940a584dd258e20f45db87270cfe1daa90fc4270692483c9c38f7506f23c5a4bac16f0b3615942d98861262225d41dd8a37270a2dea4bac74307ee16a40b7859b0aca16cc430931110da21744228d7f10be28dc4bb89750e4e13ec9c2874d0e96064ca5f8b7b0a8a18b40378079176e48e419e943304e609c46298c63040a080c10f8571243e4c049da80b302fd5b662cd85650b6621844368c1d0e6a4cd2b6bc05f045952fe963883d0b3619fca5f56d5a45614e2b69c4f3149d5b4639096cf8ae64be2b66c5972aa95b2e9c396c9a6265552b63c3f101d2532cb62c58703b15b0e0b394772d8349f40d343b187a61c9cb5183b10e955afe195840ead7b0f8461056bb87a6102c95a881d0b0e5ae696396b787a65ad63938766a5630f9c95893eead671024b58d3650ec9213634c96ad109a1b6ab57c4fd0d325ab44268ba2ad5b1a64a9552b381d20f9495981daad570c8c1948b60ad53126c07581d5286213029c5d38b0e9d5a9e198832b16c14de6207937907195a7e9b28410a68705bc39883e9268635fc96f969ea8df0f441948410918305bc1f488c127de231c465931125764aa408c81da8ee3224444992df107a1dc42be946ea687206c9a1840aad4b058c0b58022a68715b445087d32685230639883e9081e4d4c40d858711815a8e39396a18cee1d92b4fc3e92d3b503c2c393a8ad3735fc96f81d90b0e503a9d7c56d275d45de398859b0eaa1c9c33b8749217b0ec43b14ea78c86191c9804e8fa17a45dc1499024984f1cd43988c269d073a9c74182931d1d549e0dd80d903994f3e21b855e81bb006ca9340d781ae037401141618ae605849e750f5a1ea43e437a90fca1eb1bfc37c90f482bf154c0af56999cc60dd47185697a27a454c2578e409fa73f4cb4b82a3051642f2b4bd0fb052e41f2b4ac5cb0ba6193a6e5c5930391371e6d29181048240326e2cdcb1b8a0a8c6e356938ae659fab48c05b00760282b47c579034e06a404d83c4ad1b15e4adb816708fe069a52fc4fd09f2138c52f474b8e9614fc3a852c58e62166c39383d325895a2e3ba9689a67254aab43d5b725f256fc9f1568582f602541df81acad070f8450e568182f202340d3567fab6e059c97c860b0392559c224567d8e620fa4962540d8a1a5032b3dc6770c6613d424d844d113559e62ba85090b75589e1e98727116957a62a985baa3eb14d4b3a872108761d448fa8468aaa31464aa855e58a2216ec2a7855309aa06062c881e282a306040a880229a0307dc68055e3855e578a91ec239247955e63989578a70b15b49c254138ada504aaebc56d28e150060b994008d17198c34555cdac4e2f8aad7c28f2bad325e64b95ccaa2b198caf2550b847a57a2a84c28b2a2952a60b994a8a817542c3b69508a72b15b49ca47138ada502a294c5290e25186e30d95ae830f01740c34fd7807e3f5ab3bc0bb04fd513e0c1944e914b16a4452420183da0802939c1f924e522260198888aceb15bc29952c38eaa0fa4961557389b2135c22b957288531e4421447418e821cf498092f30f1159ce22684be89a3) (ReplayFast.packedGroup 6 0x10841398b9f0cee1d9445e88b9108621b498484b109362b4caeb8b8c973f0f3c2cd921f117221b455e856d116a1d2c6538639173d3c16a4b86310d1a101c0e9812d0cee3ec4a4b87970b523c1490c92ab0ae2533c22184350e5651ec2ea85e30bb61c54a5984210836072cab1878d0b22029ca0686ba9e0b101c0e9812d0cee525c318868d0b3652cc21093f51e0a535c3938735176a31441eb85692a753c163288fad241e3c148b783792039535e1dd8c1aa967525c20381d3025a18c49e45497880e074c361833b13331e542de410fab6e15cc97c860b2cb60d3cb71872b0bc6025c0dc81bb038a02140d3814d028605e4289810e86770cec096899916554efe24d84e10d4257043ba49dd8d4203b4a95499994ea05742cb8998825b04b44ee93bea92b1384ac9549187de2c3aa32c0e50f614efe09693bf06755146304922ea77f2aec0ae936382e610a639a9362825b0cec0968429277e2aaa214c959067610a40965411a17a1d32387c0b501c5199e26e814c88534efc21483bb0e1e199c39885650b2e53ea333c5650b2e16cc42f92c727820d145608a890f220fdc3a1878b0d6a354c54e810b137e199c18d8e948e1f15940ae83cf07b2071c20f8421278222f445c92fb101e21b4ac984dd0e4e0e0c3a5862d0e1a1c3c32e868f0c0a440cb168e6281f303e4a324429a77e1594a0884290e62535c99944298aca165c2d9885f258e4f041a28429158150462b2859707b24f04a3e88bca7831c9c5a48a90a77f15940ae96cd10c24c449c3412d95760cec0968958969319fc1eb876486271834929412d82ba0c4c9df93c10f2205bc2b68b49183628d45f583f70e860eec0c780e90f162de43ec86b500ee0c6c3e68c6109ca04b25a4cb4918354f061a78b6318354efe0b7815d18da1cc49b151bb98da0fc45f54bfd8ada31b4587c731277d0c4e1e783d9161e1e44189842f883e3e12189c79117fa10bc0b5879117d6306c5da83bb16f2483c1894bfd87ee306a587c59b0ada46ea19dc33b16562c3c19d8bfca6434864b6a48a58d6a229295cd0a120fe0a7c7ea4cc1a432112429c4bfd95761c9c9e888a11afe2fac5fe8631295228d25fecbfd157615b439a859b176a1c9ca9f4b0f86762cac19d8b0f157530361a78426961f0cec5878958862707fc1898fe4961f15b42cd8c1b161e0d3c60683cf198246ee39388b518d933061e7859b07ee1e443a18787085e1d4c1dd8cc10e4e1d9c45c886d0e963c0e628863916f13036318859b0ada1c9c606834f16c631b2606c8b517fb0f5c5da4b6387ee1e442164b0f961e2d8c1e78bfd07ee1e443a187870ea628d42cd816f0ada1c9c3b388bd0fb6064c03c8c5097fb05bc2b68c6d0e6231447818a3496c72c3c5b18c0d0e6215b45fe8a1507e24efa5fec7550e6205bc2b691cd17fa3c0e03c8eaf8e4e4d6c0c94ca3aaf614d2606c16f0ada328c53484f700f2064c3e987d91afe1f34a4b80e918192d8e1fb87910e861e2ca5986b518a228d45bc8beb18c20c6c0748b62998315c490c92ab088656b4a484b0f82de28d44b992192556110ca488b0e96930fdc3c8874308521e2c8978345210a1b9c849915305362ed2587cc6d0e621d548e68bea86770cec4eec5650b2e1c9c2d9886110da1cd4b7648a5914a55642c7849f0c8a504219dc33b14ea0cec4ac93c10aca165c58d89dd069e2c3c59284f30b62217c96386310e4e33045984b0f8aca165c1fb87910e861e1c2168753079e2c9427985b110be288696396b493bb15942cb872713ba288459884f30e6253ca4eec59707ee1e443a187870f161d4c35a851f13ba13cc2d8919d1e06217ca3d92c70c1a1d9c1bc901a93bb042c4ee8b0f168613ec0768eae944315944ee8b4923761c9c95c433b92b24f0419d85650b2e1c9c5108ab509e616c442f883d258e1dac33f8631152128864ac93c106761c9c55585650b2e2ad427985b110ba217c4308d7f10da20d44df94bf26422a4454483d9068a0eec2148ac10e6252523d5d45104e518c61ec95d4867725649e096cd10be218441e92c710da2884a6d8111069e15942cb87270e9a1d2c39687310e661cbca708981130a315c27987d70c621dac5bf867f0ce60eec3d5833b1ea953861fb87910f0e10b43a99570a9b7256451093c10aca5b34430931102de064c43687270e9a1cb439894e10e4e0fdc3c887870ea6164ca6d92be94435b34430931110da217c963883d02de4f042b28a2103261594393874d0e96305439884f308c630843b587910ce219fc7cf8ba9245646e61ec951e944305bc2cb8a2123725b1e60a807914394f069e08b1b24324aac21a84432d8d4ae639892b8a923524439556c78e4215942cb872b292254d45985571879e4afaa19c86d29414f06a1995712782486495584350886165cb7753c18a320d3c2b2816f2d9a21844369311299e15c490c92ab2b5a1c84221872b28f6178c2ed81930e9601bc316814b029a12549e080b10aaa114c06e8022aae350cc28c92192556110cab88aaaa8d71e44a3555718e425b1c395947b0e2a30843c887851f4a1ad42708c18a867165cab8857124324aac21a844328665bbe39594910aca16cc42e92df15824fbca6bc3f1153950ceb668861262221b442e88451afe05bc39085650e565244b6381930e9a1d2c51d806f0a8a18b427d943329ae)) (q (ReplayFast.packedGroup 6 0x15cc3c896d9299e5a04b7195b70ae64be430581672cb60f64210953f0e5606a42f185572ddb478ca2656d982ce56dca3b96e3008210840d256d582ce56dc1e081a501360104a3b566d8dca1e12b33c0791a9959760249252a84f1d344508d7f25be509c9d453af80ee4ebab16c48b0ca157560588104ab97172c2e6875eab27011c0e7551f82aa0daaa71c5392432074490f9448a6b71cc4a07863529dd18de3198636a51f15b49ad928ea9af5444a5ed22b2cc1525e0b791cca793089411380690c4d4d8e2b7853527c659d29afc47f24fa11228a5d15121b21b4c8a553238382165298cc4191f354a3e2b6816f032149e60608286a463114c93251c58b9a4a3a8cfd20b0b2945de14f9026a25707d40fc82dca04b0db47fc44b987b21a3225ac4b50af612e27d6cc6d07de306a660c5510aa60ed232fd21f198118de1909230894f10c421383f70f2d0be639382f8867711f499142f98cbe0cec33b8fad0ade16f43c984a729c6109417c86371f5e4ab40b59024a23f03a4190812aa04b0c4cabd96512a7e0c4cabd9593039a06ec14195d516c22a445dd86350ada45da31bc33b094e0be433b86371f5d210626585948c6f129c1dd833b05f216f420d84250ade538c95684dd0f26058c0b592790c6e549cabd86770b3654fc42081c105ce091c81287310eaa47141f794110ada2aaa812cf9918423dbc1c38f369083169433b859b039a16549af84a5107e2104b3c886d11761d2c3b186330eaa315a31bd5112af654fcac981cd03760a0caea94bc85f316f420d84250f2605ac33b86c30b365564b3086072b961a1c22486632cf20be48128bf0894f0cec33b93191f5e4c640b585bd0f264ab431b919f223e0cec33b86c322561074189957b09ba16942cd953f094e549c17381c126be165442084a5117659e43b18651014a52cca6b512ba63205ac2de8793255a467c88f842706220c4cabd84dd067619dc2cd953f094e549c14382e526be20f4420889311761b7c3b1863529ad129ea9f957b0a5e166c2d1912b2b261d540e687630362129c459531986761b0caac8f82a33f447c2de87930ade56b4956816302d60cec33b86c303a6599cb308faf0d1a181c19e95270d0e112421385df08fa11fca4b8022a25754fcabd95112b2607340dd82832baa2eea812d1c52b020fc45f44637867619dc0b585a50b7a1e4c8f892ad0a221b0c98c93630ca2409489591f10ca255ec189953f2a3e564c0e681bb0506575431b9146a04b0f640e181c70846483c9e490fb233e397cb169024a79355eca9f8595094a004c05e95b502854d8e19d86c302d64c648f885bd0f264ab433b859b0692447c21383dd238a4d8c895d661245644aa9b1c3492af654fcb3695112b2607340dd82832a262eea98cc68d2ab25974b30511f86760f6436193c89f5b197c0b1816b067619dcb6a96d926c65bb4361911f0d8646ac7d6836b24aa4c6288fd5590626221c8bc911f06da409ab76c6c307b21a347d856d9adaa197c0b1833b0cee1b0c3cb842108365bb49b183c90e861b0c7d78fad2db20dac30494e8a6c705749b156ed8cbe0cec36196d5084205ac33b815d2ab24d8c18988871f1e3dbc1b68f22a6c70eec60d9363157559b6b369527050d5b567c1865f2ccf0cec36186772ccd5ad63318686accf55647bf4d178f2a0d14218433b880e074c19d815d0b7a1e4c3ca8abd0e4e345ab2ec3d923e2112491586072a3d27ee0e9810b22a63a7c33f89faabab19fcb2e55938b4a0704059859501c61444252557b8b96176c39555718bb60a1a68bc16f1a2e31c2aaccfad2af9345e3989348894f44dc68b84a71c754d7e2d280c503824d7c25b553f8e2e1d7c2e5947aaa5728ec1f78a1caa43016c04e51c58eaa4712a7dc3f726f9536e3938f8296e71cd43988b72935b1cd44d654d78eaa2dfaa59d1471fea09046c9549784e208742025493a25a0de47fc4f058baa08a2653d0d5228e1b348a74b9f85721c3a32fc59b173e197c2d2856f0b7a4ab429a96750f261374390843b0c16329ca7181d103960314ab39449036259e42388f050cee12e4a6b883b0eaa35fc5608a3b18ce05bca494f05ab5a525c0e9872b157a178c38a856d23c6157c0c28c7128162c3a653c56f0a6a59d430592ad2b5a1694a4b8ca71e0a07440e59567289211fc238847d2965535e2cd84b923ba1d8aa59c1d10376038c0dc860b292e1cac90a85e30e2a478c2af8069278e52cc1658f6aa96709c43fb887d16f53c16a4b83d91e0a19dc33f8bb69e0b15bc29a9675292e3dfc653c60b1f5a1caa1d3c3a7074a157a32fc40703a604b433b8f05194e525c32f8fb0a81b1d0c3c551c5acce4fba330c2d30d19197e7d6921f0d0e1cac330865f0a6a486429c854d245616546bb93189e0b329c78281cb0372074420d94970f2e101c0e9812d0cee4714a0692190a72512491585cd06d63daaa06d2151d8e3e3c1b78f6e9e0b525c7828796a38b487c343875d2389487e30286070a7147167d6872b2b9614d42a8878c9f5b17342ed86869e0b329c0e89497080e074c09693c9039606e433b8f7f05a60b6421383f72a41329e20381d3025a19dca4b83d90d1a3ec4a4b83d9080e074c096842127912e7ea4b859b1e0a15bc2de92ad0a6a59d48f8879309ba1444390843b0c1648ac3958449238a4fd402083cf0846) (q (ReplayFast.packedGroup 6 0x5cb68f18096adc356dc2b9816725f2596c305872b0bc6533cb708096ae3f05ecb8ac5732d855aee88a8f0106e64032b4dc0850b725bdab3ed22b2e3e1122a18c3e9063a03a4207969b103547de0ed94312e5926f631a874a919f47dc3a648bb8e6a2aaa2dcc72708de22ec46785b9137950f633684a490730cd420845b988de22ec2cd88390b722b041e9967c937b226c55e48d1863a2a72467c83923e222ec23788cf138e1c9c8f888d1139619dc1e9876511662114b5689ba91a347c42dc9730919f20e4a67846f23e2234446785750b3622ec28485bf287a1e648f589bd07c205ccb5d543da3e250f4b98546387d24fba41cc839117611bcb8a8ab50e4e11bca318ab8a90b0f1c7ba54638ad2166c07594851092518cb99c86d28555c5641c88bb08de5c5444d8ad5287a5cbc56c5715917620e4b8a8727066a13dc33b86330dbe225443685690ea15c56237884315794ac618e92b090735c5445d846f2e665c7433b859b156a2ae4ace85690c6620e41e98764ae675c5c4e15715ae2a11bc55e571588de5c5499889beae2b22ec23797152e63273cb97c3e925895cb627284c0a90b13dc24d9484917711bc55948438a1e4ab241cc44d093613d445988bd117621144218839112e130425b938d0dbe0394062806f0622050ab95c68d06ae19dc7b0572986ae4352b93c37d1f05422686782b92111288620592b5103a15fc2c38a20ae4b15bc29a57218a8a4a2a937c43724dd5c7e30382dea88320f49639440909b13f4190884cae370574b3a56f58ade559c9b156a986ae3d8245ac59b11695a7e13283cca76721b441a8751276611a2b32c15d2b0d53ae40f840ea84f15b439883e9284d23061f483e517e122fe06c817e91370cd41e988da88df226c2b795ad08de533c46085b9117e0f4ca75816f2cc953ae19a88dbad3e5a8a45fc5b923e2166c2b688db146e1c9c1e996f50cee0ec4b5196832a7622cc45f91eb0a8a21144118a330822126c27186cd097d230644d846f23e22302a31c847109e4b1c3f396b70b0e0752237c89b02de53aca3196a92e365c2c27e846f17c95c6e51797178c660ec2b54c16f146e5996b858beca8c7226ca7588c10b3605bc3c7943d0b7e1374b32970b17ca05bcb85807925521f4c6bf884528c62fa2b32d6f507ca2832460c16f2cca2304b858bf0accb4d0c51d54eb8ade226cb8a93312e3653ac33b8f7f079a599419f8f61063e5aa431683b0ad533e9c3198be4accb0f6c1e99716a9d75c54998859b2dea0f945f6543d8f1e53aaa08c7430f0947ae3a185a5276a113c284818502fe17048f184a10b2a1dec26945b98f1e16e244dc89b2e3e50f4b9091ea88df11bcb9193fb88761c84b3051eba87a15bcad6859b02de15b43938a2d189213f4b918c4127f631148f5941126921d342c1815d114659d441e843b096147ae2b785090b82113ca6789630b4a1cb439a91eb182606140bf91e3094251cc3bd8594a7f7166c0b7856d01d659942a294110e9a161c9fd88a0accb03ac24d859b2d5213042c39665108d5c8e2b680790c66064c950874aa87b15b43c785bf0b721374287816f145a3104622807901d61134a1e489bae3e4cc444d97218cee3122b8fc56d189a2c3c1f88be2ae3b1444956489ba3e24ab428884dd1892310462286330936113444d869917c55c6eaac85310a6a012ca44571985164022b8bcf951f1e1e3c34657158b7a5c4e956851b0f315c463aa8c4ca6631e3c99847f390ce01543f9570f97ba5c2c51356b1ad62102a036c06d00455c361f283e117b95c2e18e92b2ad3b166cb5d53179afe4b7cb4e51d382de474c9ee836f262d5c2639a856d1036207c409886d26220e349e88377031d5c1e1e7840aad5b138c07896ac80db05fc10e808701fa115c03657058d7e49e40dd8594a7131d2c9c486d8adef0214b7b80852e015c0e2e885e30e555c0662396ff87ca2faab7bc59b2ded5bf614382e0adf7005410e8185242a0ee2b7bd6f7188d5be60228312a8ff1724a3f56f795765bd60b796ba93f70d1c4fd56f3a3c65bbe0bf92309dd73bac7f8910506e63bca4fdc2e10df2053217cc5cf0bc21caa042c2f9010a43044fd96eeade308b422a862509b55bbe0b385770b760694b77847f2b6d5bbeb6c90c0a79f175c2f08747279d3f7e2f085dd08723f7ab76c5cf0bae192aa36c61f0c953ef62eb84370bba10e47de546b8ca23e822ecc5d10bb207dc0fa864b04d9513600480e29f5b136c37684d49b8f02c466ec05b0209043e1db83af0e7e0daa042c2f92dc6021417c810f289a56dc2b992f90c161caca3d87151b8e104c3c38cdc9b8f56dc2b992f90c16596c0b381a5035201042ab81791f59021617c96e305f256dc0b3810f289a15cc97c860b2cb61caca3d85e30e2a025c0dc81bb010a069c0d2815f0826533c3c38dc6a89b56dc2b992f90c16059cb2d87972db216a4a67968113f651b4b718fad87b21caca3d85e32dd927ee21096e2821f0be4b7182f902ce074c08796ef19ba56dc2b992f90c160f64395957b28f61c54347878728d6104c4fd4cdd85f25b8c17c857302ce371cb4094cf2daa56dc97c860b2cb60f64a9f87f70e56178c38c91e3289a33fc66e83731a21371e17c96d52b6e15cc97c860b02ce51dc91596c32dc61cac020817b0baa06947d6864f0826371c5bc56ef82ce) (ReplayFast.packedGroup 6 0x5a8a781c44d09be11aa096d1f32719023e096808f01364ab42b784dd0a2e146c2888f0319062b1463a8c7f0c6615a4226816723e93c0e09685ad01092dce0b983eb26d122ee30386050a611dae3cd8f848ea30644412938c811f04b43b585110a2e137404d808f11762dcc2b7856d02de16e463a8c7f0c6611348fa815d031e1ecc39388ad0ea116e60c485b896e7021464148bb825a146c3b5d2ad0259023e2d6808e825b026c047973118b1023e09696e10ed604b478187270b320f041de95b72d9e15cc45d96e328ee5b64b61922b0c1651fc2c981c50826107c004808f0aba193c115814d0f0e21f426e8b7317d14f06436874891775b84b49476b825a026c39385992b6e5b3c2b996e10c164f8cb438f032892023c9fa817b07b60f1419f814d09ba129e5f48735182504b6253812d156d1cb602d8148894f129c0968c58896319c4b26829d055241d2253c4a7025a1664aaa886110da217c963856d2b0605743188727293e1d343968731176212c41eb942a8963316c60b8c5f069e5382253c12d0136310a096c4b12dee15942cd809b03a604b427c85b110be4b1c3b593c107b20d0c430886d094e1c9c45d874c894f1b0c25383bb15121c9ca38476b8aca166c27c85b110be4b1c41e86772b060574393876a8963026c55996f70aca026cb668861262221746bf885f02de560c0c9815d00de12c45d680df278607241e681b11f0a07543d080e5068e050a258d2c7107a0f5c33f84b0a787037c19f81c9028606c49e1531b8b324c6ab1ec7010f4112c62cd87650ed21c842c18539243210ec62084f30961564e2708c44ab071664b65543f8b3650faaa6c8b90ec94d4e1f0817326a50afe02280b5057e58f414154f3a4361a02a78c3e517b5519e0ae94f086470c8cb5596a713e951969ba8410a86302cc252542b8cf21d929f0c09902991f960328104888b12c49fd8762809f111493e95672b16013a0ebc7e503ad47de26f9466a39f21748fb91cea7bb159463053b386de3dca9b7c6390e954cee99d8c9b0c722e5a99dc6350c662e2a97cc25d040d4acea6796ef2d4947de2bf85b2a36f160c2bd96b698c316642d94c278b322fa62b294f297cf0f9418f93529443165433284a4912b4dbc456409b91820f9404d8be68dbb225436e48c187a61c9c205881f10da28842c4c5412855026e04d88c10b11026e613859b0e4e0f4c2c483dd07ca026c2b285b3257e217442f88610b0e1d4c6bf92c710da0cbc3a6872d0a921e340ea8a0d17da1ad40758be8984f309c6304c7781be0f6a630c4070b361c9c1e9858907ba0f9404d85650b664afc42e885f10c2161c3a98d7f258e21b45a4874d0e5a15243c3878d03aa1e845d086ed28c9309e2d6809a980f166c3b485830961226e21d971a8b473d9c6a6823d1e5116261e987272d3a102c40f85412e6514ee1f2933a889718cc2b4886d27661514996444787ca2a720d5c4e127c1057e2b294d2810b5a6c0d5857702ce56dc2dd85350c164d7c0d3817b0e4210ec04d84dd218202140af96f52cfe07440d883cf088e312462096a3261222e2223c5a30f1e143c613859b2e221d9c45988b910da1d3429d85690b12126c63b415f8aee059cadb85bb0a6a182c9af8435299e15dc0d381790b4a057a04dcc07113606acb4d8577010a318404d95b728ee059c29a967f2d8648ac00480470082111c0e8947f036205b432583cf07b6110c95a968307c2112a221c33f2a99026e630969b035615dc2dd85a50136533cadb81670a6a5a34b2d84430116057ea3d872b0bc6478c0af91b726993186603969b010a0f146308f03ab6e51dc0b38041034931860428c07078a5a6c0d585770b7656dc0b3847f0349301e0d5969b0aee05ecb61969b035615dc2dd817b2d19226eb97889a97bb15a4587489b91365a6c0d590c10aee16ec28a878f2b6e51dc0b3967f2d86011c0d8816d03a25af41e792b491375a6c0d585770b7614540bd96c288a318d43198b808897226c60e432f87a65a8a0d5c727065e5cc4b4d81ab0e6a0f8462885690e9a22844568d7f10464f7420581b1079e564a0d5c1ab25f2112cb9841abad360cbc97c973103560cbc97c969b045e314478184f70ad201ecac141ab88a20c740d58b6c88a306ac5c78b6d0ad247da197d731065e5c3460d81732d3a5cc2225c11108965c345ee970f063a5cea225c5490e6a5c3a197d69b2da25a6c19794d116f10cbe97c9731065e50c43a1969b0af2593c0bd85a9010a25c4adb9265276a110c225845118c24c0407584e5093613044278823081e0f74603878ca3ef0f94b9e92b2980f5c04197840f23ee207c2a0853d180d47de197840f119e207c2a48545180f21b4b8591f70e9618d46034c0b90460f4c2084c0798161ad46035431a86231b2ac9d5b728ee059cac94e959c52361c0898e94ae7b15244675431ae624be4a188beaae77150446751f781d6126c8fb470f857e1c3ab9cc31d065e2db2b9bc289267d560e3a888a92b6e47ccac141ab8ae6059ca3b927d03554be697c8a34835705ec1df81aaae5b15e40b394cf2d0256dc21a972ca5f34be4b9857358e6a54ea97cd69b02ce5a6cb7080852d3656dc2b992f92d0e51dcb49922b0e4251fc0b6817b02f2559c93e93f503620694b8683db078a0cfc0a180e503ba1f84436874b0c5a5532b98c085188d))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6c77e839506e63d4a77ecebb0c4208ac1e496050c9e17fc1bf8f648c3b3b6c30e8efd0742089a77ecedb1d6e3cb4776861d0c9a180c2ff8f0f1ddf0dfc79d4eed8e023cf276dc26504aa3cb2509c11d097a284a76bced71ec655ac73c4ed79dae0bec1868f2c9daf39ac17a8e689da73b4c8888eed06f60db47774ed39da63b5c80383771fd13b5e1b7837d1fd93b4e7698ed706e23b6a776d1111dda0dd477e511186fe0de41b99110af7b045c6e955b39ece39ec08a8de8ab4b5694ad982b1053637aabddc7f910065ee610c800504f15ede7ca8f9b082a3d9a99bc1832bca17062c981ea891f15d42e041538ad64cda049c57924de008c046848e811305340a481cd03a2024c0448152ace3016caad41ad82ee06b4b388137037b06f40f157b59d7e4bdc7b457b3ad9e56dc30581670ae606949af92acad0f15ccb969686af63104c1e357af87260d92bd6c233047a410abd5cecd06e63dca889d1132f563b741b78feeaf570de41b68ef0a227402477f837322255ea66d0846322c95e9e00e800f01c55e963059448af47127c26d577b802a006c08451a98d9a1b4c8d4544b89c6512abb9c7270e6a309a663ccc7279147d639391f4ad831c9c61355a9aee64606ad4812aa0c35dec78b4749803e007400995628b5f159431985af256e1d226d2d0eb20c208e411b823123023694bc2900c82d315cc0b496c0af431c641b3579f9ec61e047b3579d80a6009c0898080af3717ac30b84650da218f2bccc5ef10ce10f441487f4af2f20a421f57959e320a2c7a251f9a3f2012492a925305c6172cba9c0bb050d56f6ade9752af2715042a3846ca21b19ac1415025a21a409489657918b5606dca5a578f8aca16dabc6c7930b795e2e9ea953708264b02bc4c1b72aca510c0f1550da5be2114350950d0edd5e1e26984d708ae0412bc2c03f04195e0e11f95de85e7015c1798218af03017c12480a2aeff3f647f982391f713b5676a83771ff15df60db81e6ab7b5df4ade829f0542392aaded77d1c4a0aacade577d855a0abc1518e1eaea75df4ba98ded056256f2ba9c2a72ea55df67f08df5054a400abbdcf55047e3df2a43c627290d5de621083ccaeef19ac14057738b2e13ec2da54c18a06530297ac3df25e94bbe27d92ef29512dce39a8b72aedf05ac0a855e58e861e3299cc743050e19ac3c2477781fe5792263c55b03c507660ed81d90a8e15242c28587098e4ce43bb52098bfe51fc327404d809a3d6c0228dd300923aec1bb836f1eca3d5c30697731e7e02b4bb7820905120b5c7b0865924121fec13d576787365d9abb7c0451ba6012475d8f5506de3d5cbb98f3f015a01347ad803f1a82009412f976f1ebe209cbbac4630bde10fabb9c00b057a09fabb8c00d00160af414185db06d55dbe0268f5b086600fc6a080491d7600940f9814f1eaa1e8c12380551e5948262579208aedb009c2f584af2ed7118c21e576985825142bb3c24704495d961b28367002a175411657639f0a3d542118f749de73bcc77c837b1da94e9e9d381c8a9ab0cd49b894d4aec30f4c1f4840aa4ff198c93f54558f2610aa262c1db03b21504a2a44c38fc6130c425853d09895d7e2cc85b4ad230f945f75681825e5a42b02c5792d015736b0295cca4f319b493c549d8ada5272a16c56d285948260199208a58716649615563a7ea558aabac17d2ae9219626f8864ad8b0fc4b62575d8b32159c430931110be4b1c3b1876906fa4e1a2a1cc730eaa150c5f74c0981d603a460456c59afe5b142a1575b81761f92b62c0e92d895d661f083e517bd5d468df9750aeaf1404ae15315a62a16daa63d2b50816161ca63881c8eeb35fc96f87730eea161cb2c57558eaa0f4c96854b185c6495416e4543a5be35fc1f8854329615d4e1548df0aea321742da574fa62a46f2ba6c60323654ffe3aa876891970fc43aa95d327fe232c2a0974ba5f631829ffd3ff2ba5534e2b394d2a7ff232c07893feae931d543b957458fa64c446bf88612e891306a2e84c0ae8f0cfc13952bba5f64aecba2d5550afe4ea2ac1c5672b055d0e0b781daae43159c630550d89c25c8298bd2e70b6d473ea86816f0aca1cc498b91ceadcb1434b7246418c8a1902387c0450e1d3a3e6bf883d1d1d5d062b29386a77b05bc9de573f87e24fba320c6410bcd5c3e390970eae7b19fc25b573b87ca2302b99c335063a2fb2b98c5050b6d5cbe7ea9027053a37e2b36c6f92cd95c6e35a87a0aa8b05bcac353bd8e6215942cc87272a8a4ef2b5ed4a918414bae280807925d54a462b286332d7a13fc430946725215c3e21d943e896b1594630936910c1127633b84b508661272b86c0e929815c060748bdaa8ab15fc2d853db83aa51542bf884510ba4f6a261c7e31afe212c42e84c2adef144ca5756ef8c821242b73c59103914c960bc9324adc718e43a7544b8d2a512c94553bf8b2e4efab70c16703495b6697292f28e831d043c356cd852e3d12b65c4e11f49035e06b8142ad930abc7b056bd89fe16dab55c6ff1f295a9ea8293870afe5b22b4ec8190ff15a6e0428b94a8fb51f441056838092483a438c8711115593e6a68f2904663cf2027c57902d2013aaa8c143029a039426e84c0a9e30f84a7854e1810a2b42a4fc7212e4951c611b960ea8570d34aa853c380920c4a9b4c7272dcd47d64de88a3258e) (ReplayFast.packedGroup 6 0x10322bdc56509ce15ecae888451096217446485b10afa503a2bdc5650e62160c2bd94caa8eb059c2b9978aa85b06dc2d58fdea6eb4dd40c553a18622109a9a6c4eb280d4d2e1e98f94a6134c44a7552c1a1824a3604a87988a83150463051dd8b2e138494650c9ae5a51da855c4cd0d79403e57a83f116fd35ce0fd81f7075d2e162f7976a9677186432d83012f712bee85584631ae5275e231900e929f3cfc7ab82931e2520ce8bd90a10602417a38bc71d0b290cc69d085b284cf482c33190c883af1c9ca1640958662025486087931dda15dc0eb91ed02ce20ca0ebc9d7165e099c4eb8331012a43043c985a907a60c448608eed0aee47b40b397b30e2e07244a783bf036205b4bac81d6947f19644474a178cb202b4068922d04f1275e50b89d70b52059c38b81c9036e2c9a50bc09b04cd275e133809521821e3c2d481670aee56dc77696cf0c164d7c0d3817b02ee16b404283110e2e07441e794f108122074963832f1659253e0d38263035120ce0bb92c104c6069a133c0951dda137486087930f1e16b4133813923e21444a2f8c4b10662cea133c5a904ce059cb0285772b5a1c5ca678ca30bc64d3236ecb49018e4774b9e42678aee43043c98eed0f1e16b429089d71896253c0b386dc834b1944132826703491b762bb90c10f263bb426e8c4b2da2025418885a92b6e1c5cb619479087605ec1fe97d70d26310431993090db9025657d8331012a51d477690c10f261e3c2d6934b170a2cec50b8a3e9677320c0428b3aa69705dcb464b9d8d921d9257dc331012a51d486087930f1e3bb429089d715f62e165238c9306422fe257dc33121821e3c04a94750f2615dc2d6894f15f628fe51f832117e92bee2d6857721821e3c3c980950662253ca3a8a17810a276c1908b0c93af16a40db93d502ee078c3be8840929f320c0428b3b036e59fa198d0c10f261e3c2d491f1129e47c42bb81670e2e5a1ca3c81d102f205ec9c1833107b520ce0478b37166a2ccc24d844d0cee166c2b48633106610ecadb494f801e51da04ac095129b17442f1872b2d9d0ca606f82e0812b51d404a8329066a0c7c50644438136275a194d47521821e3cb998a36812b0ca4a3a90c10f261e3c2bb8eed23e2253404a4331ad9e51dcac5947f2902110a04ac3312d0a02544a780df07fa059cb6794772b16372ca73948104dd253e5d0831f17ae026c5824331929e0c7c1988af3011e2dba4a7cb8506322bea4a6c5a9036e4f549a5877d29690ca6a3a90c10f1e3bb42bb831506560ca45ce894d129e4d2c50b4b9da8ea0cac18a90c10f1e2e16607809b162d2bee5ce809b15f529166418b3b064b0214649432386462eb41928b85065a27b2192c325064e2912a3ad4750b521c5e77685772b6e56b40b396cf2ace328cbd285e30e2e5f14b465475a8ea43043c9878f0aee56b40b396cf1946022c0e481d12af655642f181bb23c60f6cac596fcafb3276c0428a3eafaf51a4beacdcb0f195f4e05e8108afa3374c0898d40a9e353c458d97cf87be2c2a252c5a90ef602cc2528594af97485c06840cb88c6032aa3ac57721821e4ca3a8eed2f960574a3c847f2555591e2d49646af9b0ddc7a954798aee51e2be5d7cb1d7550c6a188594af9706747aa57c9817206dc08357c7af8e3c4a7e0c29d1f815f1e79f82951ba55f160bc81752699539e2d494e701164f22992c2fd070e2f6a332c4c923ce0ff2264c17b02ee0ff20bac1752649129633284c909495f0e3828356af831a5c3508bd49083077c42053af8c6a4ebaa8bd777210a1e12a84d7c12a2e542483b57c19fb6400c1488fc687eb03fc1fa549380ee0642779c077014a350a453cef3114e524abdfc37b1fcd5c9e1b89024acc73fc41ba9104a44f096c91354738d5e51caa23c19d288d49d6015960324ea46ba7f4c2571fd157061648fd6a88f00f413181352a41401e80393c8a81317dc15795dea6c70bd435353178d4203b4a23876e91231a54278875517462244986c84525be4a2c2a2876ea5d3159c999529b8b36598a946c6a109365704ae952878aca5022940d47d081949662cc91e18ace4ba42d94fed87be102a797c3e111813bf62b693349ddf01ac1144eed8aee16ea76dc183238102360bc808d23c13b268bc9009052e4282761c567262e102a75ec3e90eea4c3275bd27d27c934d693e936290b310cc42c488fa4b2223a670c5350ae25122327c7810d79193617482ef05da3cc47c090e91cdd187e310924e8c3b3dd4b938ebe88ef12a4230843c809b3b6c0268efd08ee187430f8621044e08a41ca8f151ed60dfc20f8f71079a17fcb02864e8c3f18747978eed1dfa3c3c6708eef0ca217fc9eb864d0ae2187a30ecebd1d6e0e54b1744779db618740268efd1fda3ad475b8477251a3b1a23bd2871cca3364310822b0bee08a402f8d35005611dc94d8ec51d86118408d84a9087a20ac42992631d921bac32685ff06ea3b2a931c6c724c53fb676d804d1dfa3fb488886210bfe19343809280aad7399c78d83031e214a061b98f28a4c712f428344778e0611dc328422b8aa60e7c115511186e60ddc7935007873e4a027f6c04d1db63bf41b98f0e9fd30b241044f3b815a196413d4efd8c06494c104804505920742026cedb1e5a3bf4b1783951ea6180c02692528457498c11580690abd3bf675d8f131e5a)) (q (ReplayFast.packedGroup 6 0x82475d8f2884ef1c143d042598106118c2f9821b05223d54ae08d42841304ec09f8d46810717cc10d829d05225f5c12c80831e26081c6e9408384b217cc10d8355053a0a240418207241e570410480091a4e17241148dcf026b08ec69f408384ee0a7432c829103e20a2410383031bb610541a88353071a373c30b82ff1b7604d4693802d0476020a1c6c3031bb60e346dd83071bca1894378963304510e36b0a839b1bad0c0e17e83050606373c6f290e91b750d5612c85f304360a74beb82891b9a18fc787867b1cce0d54183956b1e4a58941cd97da86ab18b41c682290c4a0d521c6c43b0012004c02f80e3027e3c7c24884a917f50d561c6867b1cce3c943e584a91e3e04fc3fa8354904f107c1ad87f58e0a3ca23e5c5f5087a18543628659104e21ac35291c91e521db425e84230f321c1478f467b816204c43f283512652585231fc21b053a196414881f12fae185c31f867b1a7608ec3e58d3f1b4609dc17e80828cf75f5c10d829d1b9a09642f9828902765ccc78b463fafae086c14e8dcd0be60e3601b87f484b317cc10d829d2fae18fc01680371e5a19ec1488259071919ee14888591a8118fe10d82912fae18fc30b8f1b0c7e185c69e97d70c7e185c7a3463f84360a44beb867b0c7e3c6c33d863f04360a741448f49048a373c73480451d713d26beb867b0c7e3d1e787824d2fb519ee11787cb0be617d410d82912fae368c1b0867a9e5b37343fac1c71d6919ee11785f5051218f433d86d1087a20bc3dc87f51e373c4c79682471ea91fd611787f500a602040888d3d1e523c7c75dc4232f8534f612b82451e611fd63fa8d3d048a34ea3fac24f04b23c3a3e5c5f50fea5f343fc463f845e1f2c69f821b053a0a44beb8289071a18fc42ccf1304ba3d523e5c22f0be617d410d829d0cb20a440f897d7051209dc17f830105fa020c1c687cb0c7a21dc414843d095218fc75d8dd3027a3d723e5c6c30da21e8c12c8dcd1e363c7c794813b082a5f0a3d1ce6b1ec63d647ae979f215518fe12c8dcd1cce00ec09d9442871b34ec6a082571a85020e2fa808306c35e5c43b408380aa17d4219863f0c7a5e6c33d8b8510b2209c417872f24861e8c3dc9603010602040b8836102560e3440a87ca8be7086c148829b2fae19c414497c519c63d5c02285f3045e096412d82451a8a3e347998d3f05fe39c475cc0b12fbd34fe30b8463005a17d4bcc88670cf657b22f9c6712fae3f8cbe2443f808a0da6144920e84375f5c33882891e223d0c10d8ce31e8a011415392111e7d086e7a1925d1e8e0da4beb8f110ce20a24b96821b04ba095c69f95d10be65e4ca75421b9e9e17d422d920f04120034024803f0b9a180c75c8d3f1e9210fc413924304353f8e1448fe319c510fe01b843ea4bb5f5c7889249851229f21b4d7d71e224974b7e925d2fae3c441448369244e3d221b4d7d71e220a24b4197e31a7e5f5c7888289241a3d1c75c8fe31ba25db44139243241e003492482091e9e17347a1821b86ee3d041b48385072a3cac02a86170476086a92ed7d71e2219c414495d129d6011490786712ba253ac79f82a71e8a071cbeb8f112fc634fc75c85f324563d1a2f9c2892fae3c4433895d129d6011479f950f1e9e17cc92e882d10f65f947a157e78c06528abf2c22f048e097c7958f490c2e118c369863ca4bb00a414497d71e2219c4ae894eb008a543c7a785f3087e118c92e8f48afc75f5c78897e304ba3d0abf1c289007e483abf0c41f2fbb098c1a855ef846a185c02b95eeafaf0a5c1518f3f0ce25b3414497dd2fad5f7e09880e2afbb107c1ed57db9e2e5f5e14b8f42ae5b0a24924860d29465f5cae882572e595f5ea7582571bad5f36414885b087a19ec31e4ce399c637646e8829b1bc55f167888f2305363c62b66d7c5055a5b32be2cf4b05263e3abdcc2632f2b06741e65793838e3ae26b3c03f1acd35dea8f8d7703915e2e0209488aed712ac0908a4aae7b5cf478882ab1e895cf614c82951e315cce20f8350ae5b3dfc14e8f42ae133d2414c8f8cadfb095c7a14ce399c63d2c14c8f8e99c70ac414e8f44929f0a24671894f1d765a3430491b326421824b61d57b0d1d5a36b468dd105163732b46c2a1051e3c42b3fc28f1e89487e6ec828d1ba13aee4a78ce31d763cfa7d7c5db0d1d3aee6e982951e260a24304868f0bb61cac6e982951e2633ce144860923664c824a7cce3051233ccb1c8ebb129e07147d7923f0d1d253e4a7828d2f293ebe0e3921e9d8f3c7c37c8f289d7733ccb1c828919c63cfc788829f1e8a071c0e28eb9247e1a3c302837f1e9d33cea808ce385125744a758ebb19c633cc7a5828d05163e3c79181c7008a3b1c99f80e32a1e006c7d791d506ee3dba671c289054e0a8c1488f1119c63d1402281c701c64cfc00d950f23aa3d0475c83771e9d3aee14495d129d63cfc7b0829705363c4c7ab804501c6006c0e38ebb008a528ca8785cd1eca0dacbe655d1aba20aa414e8f3eaba33d2c1478f60a9d7374c6f182911ba11c8ebc981528a5305c4b84435f8e6a1c8c1af8528a76f194c9db545382e24dca466c3e90ee91f9e3f388cd0fc6212c0759452a9cf17ec21f948ba9160802a65c57101495066a0c809f00760722a3cd3f10abd0ede1de8743076d503eb6287c729594fde35093f6949f126c5274583863a) (q (ReplayFast.packedGroup 6 0x5f126d1c3ed2a85162e2c5855e8d5737bc70682971c751aa635485c50d5534fe34294a69a7b206440143558cae0d5269dc6592b5d345eb848de097f704546934bd78aa64b225e5c0b1289a556a5e3c3d91a2d2a865508a8700f22daa550c07700f62a825e2c1712b0e4c4cacb4bbd98c214fc9f64bb397de2ecc1ee856d161e0fe45f84bb3a8ea2a725d8c41b21812eae0f7861910e52c0e6ab82371f752bfe1eb9508940b194c0db93b8840f081c5d048b781f6084e0db93ba840f2d8445b83851272081c1098f3128ea0e141e448b796c251d41ee83f915222eec0b888b7102a231ca304a018bae08b490049ff9192212c8fb49ad82e201e42b593090325251e0b7970a813b492c93e809c89d3113427486952b0a507a4a2c0790c66140c99688a9115647cc3ed8722927f2f5c0428bcc915f0574aa2445d82e21cd49ca845d0e251f9eb278b608f4715dc3ca92c8885310a404a8bbb08521f9c49f8bad2cf247c49e68eed012a43044a287a3128e22bc5824947975a59e48f888af13a62c0c19a88908f472eb45e68a010f462f224a2ceed09ba2edc4fe8945176524fe8f890c10b5a251c49f8aff1761251e0bb93d5082e077a49fc93f2cf202545848b011606560458349419282274a4a2c3e903b125065008085140d24fe2d693cd17ae2f344a28947010a4bc458248af82ee06dc8f383db2a6e07340b29442811b0234aad4859a79a4b023f3cbc5127e250421485ad0fce2eb497888ae8fcf2f142148095178e1cc477684dd0fce2f0c28d850f177a27fc5fd8bbe8fcf101c21486c32581076634a87e701d60762237c78f0b7910a65d789ad085211bc42c47a3866a1e8a42cca930d862eb48f8967913722a5419a868d0cee224454d8a9917964b2c1e3972888df10a44d6846e8f472e84af9835710b23d8a3b9c0e507ba5df2237d1f10d861a342378a01175a1dcc18f8ba08ee719dc36196a888df15d48f8967908de2eb419a86c32e5511be5d68335179211bc5e7809b16024b2c5d5877307be2e823b9c171081e4dcc40f446f975a0cd45e887550d2a0f4c75e8b0108de0f741f191c103062eaa237d3510ee510a64d693cd0aea2f3454b91f12cf216ec26e8a0508de2c140db87a3039230740ae817108522f5a237c46f152d281654b91f10aea16ec26e9679179a34ec3d18b0508df11bc5eb47a397aa28145d692cb17420d5c5ec83e72f8203b418e87a29a772eb454b91f129be2f342ba85a50b5a30740b88bd7010a2c14a67937301c64cfc46380b10ea65df496e877d17b12f2e04d8a70935b2ebc4d68bb0970b50d424d8695290622444648115284526b65c28575279a47c4b3c85bb09ba4ca49838bcb17b22f545eb89ad140a2fee3aa849b262e2e825e5cbb9260e2eec5d98bc18e621d5433b859b286a520c46280c5258e56625c2c575170a2c049e692c92cf22c1c5828793160656045844b858aea2e148f893cd259259e42dd8bcf14022f343c98bc909ba2f4407594350fce23244259456970b16b457fc085177122be57f80851779216625d97c10d322f62413c56b26391fe61fd940c89d703ac275844d02de50540a945f382de03a42f981dc8feb1fd417682f721451fd675682eb1d191f2eac5950e8f8b414474d82ff21191b4692894868cf702f466e466f9ed24cf47ba460f8baa1d141b583b28be73614a6044a58b2e4bba240c73d06cd0d6e0168b8484371ab43374209a0a208fc81d4207844e585411285d70012125a0efc1b72aca5e2402181ca834b12b4af140f581ea139c5e540f5978213845de40b9a62653da05bc1df0172020ebc3810a809b0134bed804d010649247bc404d8106086c14e829105365f5c3388289009a5f147c48f5704ae4832026c04d016e37748ec920c816f528c103860f23b5013602685eb1e26373478e841f008e069407a8f1f01c607140e380b70162399c1048827045e0934787861705fe219c3fc885b06b6116c31e86c30d8a3ca479284a50f310d6e9f1972527ca149428f854f0de2136a07ac1a501ea5f8469d42598c2e096207ac6d1034a107c2f5846501ea399c1ad85f31e1e18fc792848106ad18fe30a863d10ea490c18088668be7093433d435b845e08ec33d8f0e81eb01bc07280af00a6046c07a41a58bd6044409d8131027e34ec7338f1f015e014c36880f586b63c9418384bd2392069407a435b9a76399c232835b1e1e093420f835309031bbc794435b8c2e08ec12cc63d2306368a026c2590be63734790804d1e390d563638619097a03d435381a590321f12026cf13083e099432c804d06aa0d6a026cf13083e09943e58f1f00de04440988e67015e014c0d286c30dd63c9418384bd01ea1f1440c86a70c32071c02641a58c7e099420f81c7034a12049c1463f883e5a7a2f9c8591eb622bc6e9408384360a7414897d7051217cc041863f0fea21646e997e71ebd216612b9227040e37823facf131e42107c132835506a51f2e381813f06b518febed80831efa086c14e867105120e3491394ea871b0a24bf343558e023ca212cc3551e26373469d841f04c65902041c5f304360a7414897d70512020c231845f04b20826104835586aa081c907803f1a4d0d5612b825d1a8108267898dcd1a76107c10497dc860715cc2984259afae086c12c80830be6117c231829d1b9a3c7c14482911e26) (ReplayFast.packedGroup 6 0x4de618e83df26f15606bac8b2ea9e31b4c45851cbaf6a3c5c1ba8f82a33f472c8cf54ebaba253aa6bdc2af1af54c96a78932518260fac591556d8d560a741578fc4aad743647ec83752189558638c92dcaa8b59849419724aa871b14b10553d8bea00cc21e54258d8a5092084c0bb021154a637586f10929545e3c686ef0f0d13362668520aa1317c412091ae84f3196c180827890a702b4119829510a51fce01387f2a9fb04c4aad54e78c120b5c8d954dd8522046417680af29ba0ce2a60d15d21420bf482f52f38eb61d749799560a8e751cc6b254bdadbe52f2300c6010bfe14c23a8c6330ea152d600680a0a95b15c46515473a8e6416aa53c57319455226024820ca90f40f418690e4a8e709047dd53edacb24fb21c5c38b177551c61628898a8af0bd4a2b546785f60ce2179c23905e5518693d962890a3105c42845c58b8a56baa2bc619042d513632d942d0d9a185440188190d4950f6b098800a85b0bbcb004cc984a63322179c61705e5508e2f882350c2e18f2a0fc2f528e147b609c91eca82b1be42924b9188c62e42a08c24f2c3521463c0879888ef10f4428850686ab046c23b4117822e0d5223bc4a908ed4f6e30c95fb0d4f5a7435350e3851a392a7e7cfcf21c6382414d8e1ea1c70ac414e90769f9f389483d829921c512c6258964d051e423a6fac4b121a937ae6f582a105520a3c7e74deb9bd637d41458e149bd70a441518deaa79f48ac9e18530a7771a5c5d152cd87a64b329dcc6ef0f394eae05887e49b0b3614a5653838a02141464d53738032007c082535189ee13cc5334c99993213f427c8a4c9933292c2828c98a67b1184bb544cf8b4e133c2ca52718176041271bc86d26224e4271ace371c6a38ea812c3fd2822100274dce9b2cc6409271ac4a91c69498e00a801b02093a6eb938e9aa3a3186493a4f5fa3a20ff2429c65b0602583c919827886ab015c1aa447788ee1184415885324c50d5618680ab06a91cfe39f92709eb70e8cbb24f0d9eba3d6c7af8f131ba612ac22f8f0ca66f5a34be352e18b32159497094209b57118c6d5422b8aba08aa992d4f117c5284e17d8a12a5d715ac9754f9986423e62786c0391e194c762b694f692df166c4b7421b8eba086a984c03929cd0ede0bd83b69a6b15bc69a52ef8e86545a23bc5f508ed4bb61f097cea5cf0a84bc144418bf61102057c291015d4b761c983669b8f04bc6e3449f893e51ca92ec03f2f0148ee12a962aa4231c549ef4fbd9f7a03aa35cc6b901d5483e165964885b30b64ad540c1818250f28f5d64b01d512762cd849ca3b315d48f551c39ae648ea3a8c56b0ea13ee633497049f53159ca7e4aad8ace2ab27ccc0ed2d5d3dbe2b496e29e9b159cb53484d81da213279cc567270d110601c84409e6f13ecad44f2b82ee56fc07d4f0d8bf654f41004215800a000c10a91ae9dbb011cab694889d7717dc8d740af85da02bcb144d7b819a546ca0440cd806212b408b80cc82b3056490a4d6385460aa46e64cef86e60ddc8154ae99fea0aa46f74a6194c2358c81d824320a12986530823704723642530cd7b0476434a104c20914c25dfa104c2091f712986118823521a5293e7868edc939313845304987ab36272457484fd15b925fe0fc800b003e02ec24b49778fda25ce2fb95e692df1394527496d9f5225ae4b586c90d9a3e9a4b5cf610d8a3d7a087c183021d259e15e951082a306dc02481f50b5607942a981cd02a2173c21a94b528f614c246ec8dd1e720bbc79548dd85ea0ba47a648cb9e663d5c17a8f908b3f3e647b78f4b264a3cda2bdcfb31cf612f47d2454b811e026c470449382ba5d02075c96f092603ac2a5857b130e167c3ca89731196252a2cfc57b01d637943cb457b92de25fc075854b0f261e444b9897709da56b42b8896b2dda18cc28e8fa08a97124c4bf809b12cd03ae075854b0b7a25cc4b7857b12d61464b65896c8af725fc2de89730aca124c4b784e70b6e21744228ebb12d9152e4bf854b12ee124c4bf896f29be25cc2b2896d23b252522a5c54b12ed03ae24981d312de007c00c810711ba03ac73d454b92d65bb4a944493892637944b944e99092231c27445378e6a05c42a54493922625fc2b2896f086a10dcb2d88f90af6167c03785990b66218467787210ae2124c29b862d28cd33be4bf85650b3216cc430886d2762470c4aa87312596261a2cfc5990aca10d4198815d255515ee47c896b09ce570c430931110da21742b2859f086a33bc4aa8183259647048f3898707ba15ea677c713272a11742318cee83b313c40ec5201809a3d828edc56725ea4b9cac851d990ba2114b56894a9d7759bc078894a8ac7158c8fb88451d7518ee2f7863aa3070f7c207476f8d2a1cec3b750ab9ed20dcc78b44c382de03ac27784c327b53d267a483f927a53d269768f48a0a7435c1749052a147097cb2e4ff98f2e3e127f1c553260a50b27b1c5710a61246e48d8085133d3d66b5c885e9e9305dc9e74f47a04e398414a90be9e5b060c0f44f1b851e37a22bdc0e50af53c3e2b895ac9df359d4a8896609dab0fec99b4ebd8ece4b1c9d545c187f64a940c185c09bbb3774ad083751da93aee42e94949d73595cad24ead823e33f274dd0252f7e598a746c1c30b29379621a85e10b9e1cacb304dddab423be41b98ff89bb70984bc24dcfad9a)))) (q (q (ReplayFast.packedGroup 6 0x205426e85a50ad211347b78639161e215c4548ebd07ba1a848f983cf07ae4e34234806f08765984a3f86e706862e92373c42710fa08ac36883a10e8d1ade9a78b7b09d347c4274893510761b9c393934f255a144426e86b726762f249c446b78e4e1d542b7859b088a1d8c45c886d089626f45c644e9926a20ec37387310e4e1d548f8934f102a1104956851109ba5e342b783490d6e0f04274859b088a1d8c45c886d08963bf456944e98e4e1d54274856d10ae2f2634b869517fd24d68f8856f255a14449a7881510761d5437387270cee11045e48e350692133cbc686b9126a18cc36286d32af215b456883c10d7a435a49ac6770e4e1d5449a874b2b16228496f942927de30b41ee83ef01f62d2a71ac3492d0a0eec274856d10ae1b2456dc6c521a513a63988adb15a215a431984e8979319dc357933b126913a69e084e8926b19dc33c87270eaa1d2c45092df285246e45e446b7a296329cabd947f0d6d20ee41d978d0b5a0fd444fcc5f010a2cc241dd78d18e520562b794810c0255123b4c7550e7605cc1f792d9118a231c96388150ec655043b446e7a55a1374373844518b91f9e1f880f127ed1b9e956851118c9111634a87550b3619dc24d930d107622cc22246afab164f3c1899320899f1744b819544835b3cac20d81ac888315bcaac88bb2a890fd63bb83f5269e319c62f8c7118e641ec209c6992cf50fd68f88c56853b019c2ca84cf2fa5081ea45844083030824530803f24a9052e7279179053a42820a2c3f501fe144c20986b303020024007814b1d0a0d1c37386ef240e08a4103814b1fae01140a24207840e074401d8dcf0fcd081e021803d0289060620986af0d6a0fd407f8e150a2606042e881f503f2178cb7585530ab6060c76c859103ce0ffc1a781490e561ec4298868f28922bfca1582071269131e2e885e30e5607d40fd8ed287eb03fc8f3817701fe0fd42898e15113e131c0c091e70ab63b642c884131d0a0f3406d81c9007a38d20a5c14b00760522742ce15069a02440a54e3582961bbc7c24931895a38d2494c7c512523a24817923d20e924a64948e9105fe40ea497cee521b20ddc862492985d20bb4742489f8d6a104a198c5670661131e00780ff0a26104c26381450296479c2a9855b2a52071c9f244c788260fd407f8513098e05241a686ef23ce060c0bb83c31f091aaeab6908f0d560a547fa44c788260fd407f96eb0aa6060c0bb813b03ea07dc263942b0786227c1048931125e5d54494489f83ea07ec3749703221d131e2e89449038e14ca1fac0ff1c2a144c1a7814b029200ec1fa8180882703fc28984d7113e1644263418181fe008caba81812a950fd628980ff069e05240e385e303ea17441fa836501fe5df4209872b1bb9455e881902b047a36e23a3c7150e8d443e8ab910e9d9b3ed41bf8ecca2af3fec1ba9156a6d3015430b9530a573427c17d8e8a9c2b10e470a50e3a0f2388c14c90e0a13b0a3c152909a9f9f52346ca4ed19da23f3c149829f1e7d3f3e789828d1e213b4678c8f4505163d5a5e9d2b917a65c648734bd3a9ca0a347f24bbf886e10e426980ea81eb03d45e98bc909e62efa70ac4371db203aa707cfcf1c1e385414790e29c2b383c84e82a51c29383e15382a90522383a71dce3b1da13b6628984d49d9f3b6476745d384fe0a04009801b0ba6176c114836b075d498e05a963e9fcf43147f382a3221546ee0268f7e9e9746ec5954ecf9d9e3f62193c1ff064e3f626f6c04d1dce37b47b04ee7809a3d2a6f6c28b1e45358e6f68d631e460a846f14ded9e265b246e94deb9bd637b2770cee121220ddc840420f850209fc2e5820e9beb3b9cbb8922e896312c46fa4fc18f9614c2712c28b05423862704d2631fc937b67128ded055e3f026f6cded052e382276cd6551f8a0a447fa4e3b984e0a4476c4d07815a5184a044cd3ac62341c6694d19854638ea683cd0705463462886d10d0b294c5e7ec8ee506e64312931d07f052a38a28c0cdf91fca0a3c7ea4ae995d23f62807c2a91fe93bee8ab8efb06fe3fea773c5cb0b9a4f641414ee38c1a528a76fc2971dcd3b3eb299074984f3b8c76f82a31d9d2dc60f48426876f0fdc1db4b679e623df411a8f1693eb14148c091bc8cdf1d6c38a878c8c1f126c98b41e983d210548078371867a0dbe1b7837113d6221c4fa43718c1e0dbe7ba8f690cde0dbc1b88ebf27863e0a4facf751e2e0de475f49eb9eea3e0c1bd8f168c3b18744fa84f913e1187628284fb172d07a68078345067a07a41668b7b278e2dda307c36d0c3a4854006831286db0124a8f85cd24a507a619e8b7d067a0d141a1900f03d2183c1888b6713d62dec5b8810f15ea03a43938f171f065d8c737836d24c648547b44b7196e2566439a879316f21c9c2828c268c1f403c7bb41e9a01e0f64215410faa72060c0f4810f0c1e493a807c4250b7a0cf480783bd16f24c669b48b7ca01f0cf41e4833d2632565cacd841f084a106480787430f0e3e542c9875b03960734a8f82cb29fe3dcaacdc33d16cd56665b883ed16fd565e19e932907914c662129318820304049f844db8b1e1e0c26d5587a1a608f47f955858f3216fa9b4c56518c221849b48b70a0f72ecc4a4894b116d3f860bb81a68db350bc9bd86d89c4b37ac7f0907b052a38925dec40d1036208496f92fb1779) (ReplayFast.packedGroup 6 0x48c255949901a510f601997cb08795096144945089ff04dc05044f989fe13e4b6940cb8bd612bc065540785121a3227fca5909fe292a9ffc60728914fde11a917294f32a2c53c53eb918e21b477e536588b6147a93ac61724e9026604c95190c92555a957c35f255e4d94bb05237a48648da071c28901c54f9601d9520a7b75ea48b9507ba2ca41ec72753cf8cd65d4a9e1c4f514ad2a2ea708ad680f72704561807b15152846508807d13d12fde9e18bf701d203c452053c393b62cdc0768b0c99872afc659c085156d2e6eb4d8b9a987732cc0428cc2985f30bc0428c3aa783021452b4325864a320a9d2cac5010a2b329d1c9cd010a27129cfcaa3010a2a9a9c6c08514b94a4e331927925260a1a6b7cd6f0b291b7e18886df0c6a07a29c4c59b27fd3b7e33b8b3495d749e492b4adda45a50b253fcadd14fe0214575459f809a167a3afc66b0ebd38ee625808f1645309e71d8c2705163b7a9c0c04d1f1d2dee7c78b7b1e310d5e1448356a44b08dc7df500f8542403a665cccb14353ebe14492248f9717347d743038ae629f43e58302a44b56f4a8988bb24493dd6a7a8f74a6f357e42154feb8ae63fac29a4b81970227b403e8a3c970301e403b8b80a6ef25142a49722840f081c7bc44e38eaa31ca222c4e308891a8635084e501da5a2a9b8c0ed17a94db6649867719090c5618a8410a6c705fcb6d5335843a09ba7dec231201122562b493351142211444a4e1581d603fc70a8fbca61b35f40898e92a5ff196c02a86190602285610c969d0d49205e1ef8bea8eaf0a24145828f1e3252946ec43f38eb21d5c1f987330e961d9440b85eb10dd0c66b9c8a15063a0c644f9507b895e45e244ad07b23ed20de41b93b08e9b22543a64f659eca1f8a1f1c3e30a524db2979c07900f62a327a4c5ab1e914b9e30c9362a4eb08cc93a52d9977e55ca92ac5eb2a85341e14b8d0686ab00b41aa4d7b815635ea066c2af0199490611d979aa40f00aca8451f3895e54f28efc0652ecd452e2f892e68d63011c19d449f8a16127a356c6b10d5a1ad407585e688bb15b422e46dd8b361b7231fc23b0c7d05d62ab81749083169c4204da5845e3692892c5032e19033605580cc95ab2b5463651058be257ba302c6052d8502de2c880b6a18b1854a12507b85f62f525fdd4d92fa204645fd502f880e521224ad26f09293fae38c94a69faf0c745f84fb787ce2a727b7c4bd061a4f6a7b2c84b17a934ce08a8d329ea71804a364f2b94ea5cec54e4ef994fa3be2777c74b0da61d92772cc09163203b45aa4ed9998a140c6544ebd8f363e6a5d5c6a117552f5624d8bd49d0b2d542268b469c6b4fecb5040d7867e035a672c47501410ed60c2821d0769327e7a98f6506ea3c4a633c3e713a930b60758513177d2ffe0b792b497ab137ca0345b5aa8e16d2569c3e715a52eae2708bab2a5905169f5814497931d5429fd2d30816152429f937693ff1a844ff95d2978731c45f8869918cd2ef645d9240975751742da4ba589aa03aa3a3c6770e8d2e8e5d587f0972f0f9c5f741bd837a05125c6c3e9165d2e161f38b0a94170f9c1f18a0a96f70abc6ec4b4587ce160a56ac3e717d52b4e18e8bbc954b4e8c5ed4a1b8abe189c77749ab87be286a49ac6b526cd233e60f83df17dd2336a3294f691531d0c1fd88568f131e243ae975290af1e843c5483b9d264bfc83b4827a90e3a4a406c31d08211f9e8ef8c60870f4414825838722491d8e1ef8bec8e8f13e436d41bfa73e53da081c1bf0206008a3a0c31d0ada0f7c0b88735081e4de4467881f26220ddca7b47298d421394b4494208e4b4e0409346e7903e15249d246d9853a157a368c77117451ae639884fd0cee1d542cd8b848d3f13d434f46b7807e0b7234fc6330db1148eb6e85228d374bcc3a04637883a3d5a2d0c5030c6d15f608f8f548a6f3edc293d29717a513a60528d9488d34e142a48fea87eb057441343ad87c6159c20592d10afa51f21c7c33526e10d7e0b783e90eaa5d8439287291036207440f92d3256a35fc46692c7262214fc39c81b3036a5d0c9ff8193270e195c02980290f510cde17382dd11765ad20ffc3ab075a1b420d6c4e92f1a4d3c0d68cc5196e16b41fa808516b904b62b4863926de01f409688a8835b4d3c956851109d206b465e91f1194a11343aa84dd03fe1cec4d58b5b0fce303a0ffc4e9269e47c40d68ca5255a144465e844d196a126c3aa84dd288a1a8460741ad89d24d3c956851118c647c49a784e9035a07fc2b4856d2daa2b520ffd1f1269e13a40ff844d18a507fe8f8934f255a144427481ad03fe126c2cd8349045e1cc439387550b4213742038111288a1a6c350869f161e52841ee88a11146204c9638b490ec61d9c33e83cf084e0f041dd8c1d06be2a940b88537071e149c439880d066e33920ffcc9b195a15a4393875510ae1a8460041ad8e6213a48f8934f255a144426e81ad172e326c656933b0ad211347b788a923e64e34234807d087656dc56f41ada3e215bc956934f0a2213a435787310e4e1d54220859b0d6e06b464f85690c723af41eb91b917a906b635b91f10ade16f4956934f2f1a1ae426784e90d5e205422085ad0dce02148dc8b45178606b4329821301460f5c33f81ff2966108480146e78d6e166c8f8856f255a4d3c288978d09d21abc39887270eaa)) (q (ReplayFast.packedGroup 6 0x81a238d4cf255a15bc6f281b703925c94651967501b25c0c39e847128f104069568de5036e1694290889f099e07240b5889523820404bbe4895836e1df42ca8841094252823b1c83d258e301a288c40700c64b043a080630ec647c420385110762023c55f43b194f62a0c8f783b08a2347c420383cf07b6037c41b92ad0a222c9c2cd8677112a2d1c5a187270ada0cbc8fa953b093622cc57b8545108a0cfcaa84895ae2e2cba41bd1f1080e023c62e8c550cee13d441b971d102a110440e884718ca3e9c20886cd23ed1d8e3a085ad079e183c4db8335198629ec46d8a828c1f101c1e783db0512183c51c874d81362762307c763066a104440e92c7106e183cb518b2e8c1f0cd4208881d106e207c988883510da4b1c40d884518ba1c9c2b695d70c1e1d348db874b0eca43145a08545097e59e45a54837a58e20f404d8c5d0cee5a849fd8c068ec713749564741880e018c96092af036e352c03183cf0e8247c43bb89b5289e307455e876318de1c9c2b68735106e318c62d8c53112a2fb24dac77701d6194c0db8407136a56149f981c904265a9407d92d503060ffa3a0d2af080e018c3cc8abd036e513c60e8c6f146e1d045f652af80c62c12391c72315d92c162d68c6f18b60214596493f927e2c127ebc7272e693ede535808513c52ffe1f48bfe9a97101c031876d0f3135065de96a503ea07e41944d278cee103440e92c727112ffe957857f17fd2a0614483da906301e46a547239502021456f460f8c6601e428187228a7f1e64031c0630a7e1e54625453f80c61e3c3ca8c4d0d221cc403187950eaa28b495684dd0a1e310c622860f17c5110e1ee93ea87c70394ba1406387c61e3c63983e32b564f342218eed0a36143c03181b72d25018e51c96932e2a227c0dd806317f5110e22181b7279a1d541f183cf157e227c0e4815d172e14fa221d3cd07c656ac95684dd0a36143c37c889f157e110c4f28b51168e3a145aa8bfb0ad601e424d80e51a96349c9a684af1061110e44f83e914722fec07297431afe206cbb043e3a79a110c0db969307c64f34ad5878f255a146c5608a3b18ae01e47eb8d4087c71a4422193cd0f2a0f3c1f1489f838e5bd21f1c7550e62227c1f192d307ba3b6c1e396c71a85227e7db92c5156d110e3c785ad113e4f34ad592e31dda146c2878755079e4b4422197152d2605e40e297c917f5110eb8f8442a5c7026c3988a75164e1c9c77e859b11464b1c97153eb8e624fac9f74bf5a92e2fd29d2d5e923812cfe59f8085190d29de9d28a76a7cf4f9c2dd55e18e62283c4ed93eb2e7d2d16b62881b16892cde5638b370b7231fa9d1ca4718f613dc64249b7a74626da5c9d2f3172556ae38292aca8bb17c4a2e9206aadb1194af0920693df13ec4f75461aada56aa1cfc39f28c157e64e48a64a6a329449a88a5aabef00b4bba55ef81be1a32af6c12f2ce1574616392b8ab8754040a655bf8b521e0c7dc449783f20ffc24b415782ae0d92ad5d1671b32118c8af54c9807e494a5d2c43708722e929a3c01329914ae605a934690cf0ba44334e1fa57235f470f812121bd54f6b9e8dd8960754f4581903caa630abc727483b8e2a5b7a176d6152c4a0bb441d54f5a9ea3f6c6be824121c154a60c4807e942b2854a988d7c85070a24141530daa524c32ad4c30d0cae033aaa7c97300aa5782a98d53121bd034e0698f56a48325ccaa7924080ff00ac03f8972ab4b017492355a1807e0c4aa9ecb032a7a3f6aa9cc0552a71566e6a28dd902423e2aaccc2331b41565e82c9099060245aa942d4792509562e2818c98aaeb0d4c06f83589fe33fc4894521da00a0a5c84f4aa1a43a4952508caa1142226eaab9c06529f955b6ab6916108ca365aab6c45f08c2366aaa5c4f709f62e3aaa1d56d22dd45a61c983fe9b3b355c6ce82971ad93fc67f8904aa2b7550c8b45095a12a3ff414b915a9fe308d47f85473aa9651caab6d001052e426aaa5d54b046a08ec6ab55579cfe0a5c745554ba002366c119905a8f1716a4a06878b0aa24f22aa3d6810a1659c2aa1d099052e3ffaaa0c4af087954f61198d7ca61b4c3470f553182363a4a051c0130016028a95cd2b92a610a061448280a8f316aca3c54a1a7e2479a0f5d3f103d54ae6092811f1c8d2856a508d99023a34c2069d2b91ce1033e30c8a148007033c00180d2aa73009c04055319a56048c6a35529aa5234ac08a8d30aa53046408f8dc0aa13195c7b741078f4e5382031c063020d53fe0928f8aa9ef1fec59d52b982323512176d2b905de0bb475454f5a9ea355c1219000a9eb08fc11e8d9a96072c0c11e82311ac9539625d845b0a41538617a95f6a9b3185430c905aa99b12ec35148838bee220c4b954a588b61122a50c12502323a8a082c11102091a9e30c86a72c1d52663348adca4db49b4a8d95dea91b119431f526d806249b256ec2b92971170e2e195ae81a302b456e80d0a47b045491e44ff80b613faa45c65905d25334bdd5487848e43a2a42c2e9043151f60159617240d4d9625d9364a8db08fc17494678be2185ca11887510ee490c3f58219000246ba6b0cd612b2151963729260a8c30e842af545d8fe2216ca1544f989f24e0e27d93829393272452c545185d2185c31e885b2f75507ea0f969d25cd511608c9466a8571b14afe4d678c120b346b354298066) (q (ReplayFast.packedGroup 6 0x9960c4812900ba018c03785ad079e1e3c418860104ca312c0b7856d0e623aba132cb3d166a15b439388b4825309ac09491f104ca017403185ad079e126496087cf076222cc04d8a8b09ea5c7422092ad102a1d8c5728141108e113424d896b097d1f3e02e82650f324b04031812904d612648f881b7021a194c9658851078e0f6c06f81c92b6a0cfc2208815194e183e33b8ab689334b0455e432f82e215b40c892a1276109ae135832f025247c41328063079e1264b8e8441255a205426e814112d620dc5aa8e8516a2236c945449980ba09943cc826b065e04a48f8806300de16941e7808f0ade5c7422092ad1d6e205426e814102ba070c4b6896b03161dec3e987d50b2a21143b18499168259cc5a5426b82520174031806f079e06dc08683dd07b6102c06f881f04d60722197c3cf00c60994094805d0f32112c8f881b7021a1ddc19792cb07ba03ac4d98ca5183a4f142b593cb037d0cbe03781b7021a0f74205881f2622062c954815d02da072409791e68253220404a832f0252183c2d689b6865f04a444080950b5a183c1978cc315050cbe2d68881012a04a430787cf066a0f3c208881d258e0cbc6618a7a8c1f04a430787ce90733edc52c47cf84ca2c14094c881012a018c00b845b0aea16ec23f889f025226fc4408063012a005c22d85750b7611fc44f812900ba0f6c03783cf147228c433b859b065e1c9c2b688bd2a761f6c2a4819102ba11c2094c05d07b60a2404a92cb078e16ec26e81b704ca018c2d283cf10722adc55f8677066a06dc037832f0e4e47d445e88b92d661f3c40783dd03ce039409480c5039205741c19309177a44da41cc33500c601bc1e78839103e3d5498882cf274d227e440809500c6005c1328abd04ca4b2c60e805d07b602541e380630aea16ec23f81b700de16947bc8471177a59840e38f7f0e42375c25794131969220602e879904cb1ebc348878f04ca018c4188b310f1e0994639878f04ca16b40428c5e90634f3400b467580ba1e62132c76d04ca0174b8944cd82f60efc0d442658f5e133433a8063079e2afc3aa8b8d00de0992266c063002e01743b684cc8f5f3bb42bb80632d9e56dc93e847f27c519d639883cf0eaa4b4c33a86e787d22e1233ac76d00ba06dc33a8799279a5a4a33ac76d00ba1e643b6869100ba018c00b84cda79a1e6200bc1b7002e0064a0c4017836e50649a38009002e016ca5043278a92526a132d39d04c909ae0ae939684cb102c37392d2826f13c495e405d835a0172086d77d026e4e9202ec42308421e4c3ca97b307b2018c25c85a50ade4ab477c805d08b611fc21485332cc2071cabd953f233e37aa02ed27d014a027c3d5805d1ea50406542808515c503de2bb945a80c70404031810d189209948f88327012a043408080630b4a15bcad6889f1c7606dc32992cb04262ef40e483c707b6133c40a81632d4a03ec07b87810286035c15b82c9044a19d413584cc8ceb36448a48e39211a3fcc4299050899b4db4a598b8684cb043408080631892099419392cb036e0254086810100c616941e3856f177a26d2132c10d0202018c2d68a45021a0c9c13281c5038e16941ed80d90ade5bd4b928ca32cf255ec3ad952484cb0c9c04a80630202043454683c7070a0f341ed82890f5e133444082c904ca093459185ad08fa20c4b3c810b17ee39dc7338d2f1cd239d433a9274906320c40428adb18e920c69b6883118f52b6e3939376899b16b423e8bfb099a59e408544cda55a2fec2208815099a25b2546c10d020216b423e832d110226d67bf867718851ebe2d68a768ed34fc48e04601967e32522bed1111ee20dfc78a40dd8b96572c06e453f8b361da223ed7d9148d0cb66a1857d1bad0c9e29f810d80c6108c2108793021a0f642d28ef9064e1c9c7c1957b2a7e500c8cf8ecf176d0c9e031842308421e4c637810d87b2043477c81ad2dc216941e7860108fa0c9c3938f832af654fca01919f1d9e0cb4504432795360c9c546447d87b25b840d6810d0c020f3c39887af0ada1c9c77e847d2af2228cabd947f253a1a4c9639403194e2e7456d447d8ada1cc43938efd21b255e423e88a28f5f0f64b7081ad1df218042d294db2af654fca01919f1d9e2a42300c3cf0f5e2afa086cef9255a15bc2d2810d0c0209ca3d7c32d1471180630096612cea1cacabd953f2902071c8e2919f08b612c4214432daec60cb46a1447da58e2e72228c5030c6601e43d7932c88135b949b1426b8c5a5d1c228410d84e609ac23e862102190cb6196840891b71d8c42343918e6a0e423b1c677258e38d43b148b395c2026c53d4895838e53aa3e2cf2b157d1d0657e809b1771144633b86791602026c5e7444b98de026c596440980f210a2080c40700c61d0428881010f3206dca2781b7080e0f6c06f81c925820f1c3bb80eb0ca647c42d283cf0ade084c9568bbd102a133c0b184dd2d4a03ec07b83dd0286035c18882b705924f24204881d103e4b1c22586770ec65a8c6c9914729662e42225c86d156e112c3e2933b16ce2e623e2d3950f8a300a225cc31089630a2103c1b701be072432981e325aa04e46a04101880e018c2888799258206dca2783db078e1d042d2856f177a04042388207278e2ada103c207278e28c2103c15d080e0f6c14483351efe3d546a18677059201dc8e58f170a5e) (ReplayFast.packedGroup 6 0x2ac4b608aba88d30f64014956501c206dc0e595270b56106c8e081510aa6156c2ae95ad177a53e4a3c445197624f52199c22f0052054e9949475079100a6014815307762df4199802902a606b463783bd157e4ab426e978d14722cbc6398077281e2fba199c02902a60eec1de83d906660d0c0eec0df03ba18c2199cabf165e05bc2284029805218c41a183d901be054c1dd81dda7ea1d240e694b10b1a164c0ee83bb2c1a59720eed293237100a60ee802902a60eecbc692ad0b5a11a41998af516fe02143988b42866713742b68487165a2cc431a83330e624e2c33b8b26890f05bc9c287b3115a1c9c4de812918e111a62d689d907df021451841dd82a60ef453a80290b5a054c1de8cb28053054c1f7840707b20eec0148b2b0776101c1ec802902de0772014c56d005216644ec8acd08d100a6ac1815d03a20314014895918b500a62cc955510c221b477e87330e5e1c9c3a5885f107a1f74ac180292522575c317892b16ee187424e43ef82a60ef455d8153077a0eec2b28a89157a318431a87271381077651a872718d252745bc4153967a07740a98631035a057459f8c6a82a7077460f81dd167a16bc55f84872f1a28e46378b2f18e60fbc8df81d90fa631940a9967918a916be59e81dd157e121c228cc6b147231bc59f85670a0a057463092eb10be315441e92c718ba4aacb87921883bb2cf41ec84510686037c3188749035a44ac0ae81630792077458d8b3d08a20d0c06f83d90e9206b4895863102c60f240ae81dd1556560c61741dd839a06c42d781dd07d71cd459589132d82024433341dd8e4e05c439a8efd2b064a3c450806f1afe050c0728beb07d607722d7cabb157a1cd439396c10b3223e42d784dd0113022455a445188a2226c58d85ad010a305a44dc45116362cf42288c1d15561c9c60d8a1d2522560c28291bd182a057442f92ab107a4b1c21d943f11b5114656d8b4b160a5e3439a8efd0e4e228496f92ad09ba1cd44ec8b2d166250d45949679164a2d9444d845096cb4f4445192c7107a2cb4a1f8b26960b5e342d680850ada2c125a5cb3d14ea16b459e8cb295b712d459584b515b52d1ea6f967916a21e4c5aa889116bd2d0e5188b77275e316a59fcabf2b062cba59ec3d92d9e56dc96d81672e060be430581d101c2512459bd60523c52c8697b952306c92c16a488c5e95f3067444f4af7965631ac56dc08518b11b5e7c586d71f192b369898c6095872b3456197ad244904060808af0959b2b0c6af82311ad12b0e6c397ad1fc91ade35b94b0954b089c11285d524d52a7e5cd8af8951b01dc0934a8b98c24adc0944a858b3215943939534948b256456f49c1a56e1d2a4dac7270aca2dcc92d93b093675874663498b80ee1f7229fcaed0a7e2b824b5cb21010a30ca49dd38d13cd14fe33b853e876f05ec2d4874314360eda3eec56702de1f74aaa49378e262d9246dc4b5182d22d645a952a894b2fbc62e84a5183d11a65968b2f08d22bd2461c01529690e2e1c58ba0916b16cc42e8d7f116a5b14b5e48b5954a2fc231bc637225d22ce46e92fc913f47e40a1473da4f2165213dc5510e7a328a0dec659240a09ea0a2cabf096a2aaa07fc51301fe156c0be814481ff03fc96a81bc913b0fb456048818d0a594225fc4bf18e50bb644e82ec90df1b2ca46413d827a551a428c23528cd02661a68098908f0a2ca3640d1851e034241bc05d1f1d20c65d29552904b0444ac547f38bd650aa31bc4170c6d1f9e02e87a0825f04bc9f2422b8aae08aa3eac05d03950d7e1e9835e82a3106c0a847cf8b2e2eaa3d7c23b26d11ca60768728853b155414e4181845e06023b1c23b0fe51d46177944c8d7708cc8e846ab8aba13243c34675813631ca27ac93b126e21ba25fcbef1b46307a24cce091c4a4602245ce19055e3f52238c3e5174111360fc94c31185104e2cc87e687630fec9ea419183224c4c2d8432f8a0213ec63a432787f63cb2192cf5108463cfa135c04d1f61099613f977723fd081e1e386aa826f38a409b90fc831734cc69641419b5234b42578db4826f12bc8774063acc25c9421d815d00c63c0a02ec05d0b7904a63988efc821b3acc08a910280c720940c5405d8282018c02e8129026e0434776851b251904368f88ac3158a16b453b8acd021a1ddc1ee8ac7089a081c3c78acb08262a7a103c777158e2b3c398944b0d222b2a0a0c1370252017403185ad02821e3c04a8acb14ee270456280172cf22b1c7cc8a9e82831ebc09b812900ba018c2d68a77106219d209bc12900ba04dc0a081d31c750506094805d164601740318137255a05048f8971d1a6a09943c7844107b6057426e8815031215bcad68129189201bc2d2810d2596081c42883c702da329c9b6867718ea1d4463f426580ba1e6434881378252017403185ad079e099419381d304d611f41928137010a312a09bc16f03a606240378c85131a262c2b6872728264ddc0c98c2318ea15bc93e87d50fb21ecc8ec92c70f9a22b459b8eef026d0c9e132812900ba018c03783cf04d631241978b3d166a3b7cb5187270ada166c45e83272a750cbe2b7806304ca0624094805d00de16940db92cb002e4ab45de83c707b6116cb3c847108fe122c144815d2cc21c84abd947f0d760cbc33b9137194e57041ac8ff5045e4c22197cc85065e308a135c05d0f32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15de56f8aa315a20fb42d0453f920e242429f93f12942058c08140f7836e15dc8608f4901ed176639a84a507b25594062930700522f1c2ba96790b76023426e84e90a7f2b8c5778aa91f322b9a252c3d92aca03840db930700522f1c2d2853f1fbe12942ec80f7218117664e589bb138a270c34b86770d3d03de0db93d328be3bb407b92f1083a176427f453facf203ac252808d139627145e089c6811b0234a2f44a5a60e273c47692f087eb0fb4350439187f21dc429f83d9094a1e4c1c886b10ede2cbc0b8931f261e231c0d8931118aa0fd40e5476f80522f1c6548cc516be3b6403c8c111b0a52a2358c39107f21dc429f83d90d621f4c1ec815d0c5f15b439a8efd161e22ac1ee87db0c5e12fa358c53f07220fe43b884a50f2600a45e385ad1662021465b941b19390e461fc87710a7e12943c98029178e59e41c886670eaa3b94a008b5116b62d547cc8b188ccf32e465f8cc51f3230421c8c3f90a7e59e41c88029178e1d542b687351dfa524458788a107da4b7c589876f162d0e4629f873507f21dc42528793072205749ae8b3087230f640e887350aea16ec0148efd1642228477588130596109c1ee972525560e44b7c860d0d624d7ca5d44a583120f6401494df094a127229fc3f92f1a00a45e385ad0cce04043d9853f15051f4eb7a81d08f670fe42d686670f472adc0428a74898f1f5426391e28ee300a41fc8bc70b5a199c4db978d107216b431d8a39077b1d542b68029077a502c9ad81e88ccf0fe401497b28c7724ec537446d87ba4e82235c07908da18ec235462f82e2524a274c73b157a2a7455b889d09d1187622892da89d30c8433b8771277512fe0148b70894b08bc03b84e8893b00a40f4843083173a540c58119023e370a1fcc3d9167a127425285ab036e5594a9381cb01c2058c1fc83c11fbe0f745d98c6b0c3a159c25f461d92062bc4a818ae12942563c9df8ab887f30f64ab280e12a4e16ac1fc93052efa154c2ad855d2b5a25ec94244a5893a31ac59e849d157e159c252449d967a0f6424e862f07820f7430e8bfd1575187625a861d03b918be1ec956501c2549c2d5802907f24c14bbe84270aa6156c2ae82cb2b5a4a14b8185ae878300a41e0449d95ee127425a86670aca3184430931110ba35fc0b783d9005228749c281e90c5e109a333c4b5167a2aaa317c3dd2e025d0a252c4a5093918762cc85651842305c3aa8731187107762b281dc8b632bac14345af9d364bdc4534487886e10e407593731f5910b653095a104110fbe34b94c526f650ba1e4c9e513c62754398856d0c6a1a5c1e443eb80ba51521e4d4ef28410f069bc8426876f15e41db43bd80ba109c218879308090eee61d8b588637563ca50416592b22d3a0a9c3ef147105464ac8a58828b4f044f0408987b203840b281d080530f640148345011255a40a280df1c2a44acaca414587b200a41a28089028a0544ab4932913320f040a983bb0ace0c6c60f8b0f18410eee5fe8c6a8637159c25a84be83bb28e45878a3a82a74ca455d83c9137e13ec55b415187b20224ab281b700520d14ab485ab1fbe072c9948b2107ba10b4bb781512e0653a20a2c153011300a40a2831b0c620d141ec80df22560ef40ee83bb02c61d240ae934f01120faa0eec029028a0774243431b868a0f0418d43bd828a18c40ae8029068a0f6406f912b269e47ac3c88b631aa60f741de83c10e92058c0e68091036216bc1f5cb1b07d62cba2d7c14d09ba2bdc1e485672a090f2655f977315550ef61ec834516c60f2418dc63101be0f6457c4145863605141dd8af500520c6c0a285af07760d141ec83bd0f2a4b24216856107ba2df45878b7e877b0c6c0a283bd077600a42d78a9f16fa2a249de8b7e8b5f0d141ec8b62828b00a40a2849d13322caa24ecb1b096a2cba0a2c49d090e0f0401483d9028a266455d8c6d1836507463541458b5e05740e581b10b3205142b388b5263516beac181448a93172c1028880893b121cbc680290f220f041a283d9164210b41ee849d146a2aec0b78f75183631ac5f587350ada52a48e987e103624c44b3281ca893b3dd424e8144894b129451c449da766560a243c31b00520f243d19319153d11a628c87b086370c6c014822f08d207761ec834503b9022657b9583157e2b0447c8ab70e625b0426e84f3011111a618d8029045e0f241a283d901be18c41178af888a3059ca678b3686675e940e8431b863600a41a283d9045e06241e48b630666266457b43338ace3184430931110da166419980770fba064c59787270b110cce51c812914750c6e014899900520d141ec831b077a2afc55d87270aca4f745b1886128662b0218dc34515ee166418d8c1f1636287460b895312aa1c9c2b284fb17d216c42a485450e6221744308c211afe2114436879123d24dbc60c88a518290c6e18d833308a213ec2348599096a5d44639433394722764a5b8a3a86371e4418d833288d35dcc597431b896a3d9c18d8bee88a312d462e4333947227644da8a0c832316642b38190805311441ec8029066606dc99494752aca072c06f815d18d62afc60f8c5d155a28e2228c02908a24ca49c7846886670ccc0f4848708d311a42de448787b200a4199947503d206dc99495650396037c0ae8469085a0f741fc84870ada2c3c6368a3b18be2ab46104487930e) (ReplayFast.packedGroup 6 0xe7e764839f204e0a6c7ea439f85260ab485f439182ce54da1b8c06b073d0d166f89003095a3ffa1a1c29b1cf90cf619e82ad0556378a19ecdcd05623c8a0f4cf1b1ea10766900828d1dcd075e1ba8f16831b3ca4bdb828b1ea1061e0c3829f055a3d820c3cf13054e3c8a0a9cdd31bb20a7c6e640fd8f7a033207cc6f92b85029e53e8fc081235cf4ad3953c80eb3ca47d882af1bd101b65c989f8805301d4053834307b2037c895815307b2029c03a8029181a0f741a180df225610c43c8863100da03f407c8187167a0eec53f874902c64fac4d7956301220874b35418787b2029c03a8029181a0d0c2188791080901b61ec80a700ea0d0c06f912b00da054e07f865301d6558a036c3d9014e01d40148c0d07ba0d0c06f912b08621e443188b3d01fa10140a98755030e29d42b38b0f163224849fa874902c601b45a891dd16a9061e0a9802907b201d40538c0d0b320f7406f81cd036258420a9c0a700ea0d0c1ec8029167a18c460684310f2216641ee815d01be061c0a98b30830f01d41a183d9014e00a42188791158103f6053807506862cf41ec80df0c6247e423480fc82f3291457640a787b201d405381b701be073207ec0fd113d054e2b397452aaa05bc0c6885d00de35fc1f1814281fb028c35b82870cc6172ca6482e6814f029c07cc1ad00e9029e59e8075068600a421384310f2e1dfc3c083f70b5218c406f912b27ea1d240b181cd014e054c0bc8143029a147407e8a0101f105e62c8955d086e5724075415381be47e444f94b1029256d4143851d00c25e8a053c1630ae249bcad692652d4a061c053814282a31434b2f4089811213e452693c314c905162fa954081134e0c0a240758052022403a8179178e4ca40a981510312075c188833d03d207641a28b5b168e3bca1a2c089265201d40148bc702f2054c0a881d703d215b45988b2d0e6218d43a788a125be508434b8b0a83af05440a98029011201d40bc83d92652109c1ee81d7165d07661e489e683af4fac598415380520f641b8815282f30fdc1f5415382a202241ec802900ea2f1c2d6842707ba0fdc0eb967902a605e46378c550a862fbc3e3912483af00a41ec8089265201d45e38151084e0fdc1ee85ad02161af40a981791812199c73c8c6f0d2a31920bcc0850ada2c3c62f4151811201d42d6932902f202363d18abe80eb0234044932900ea2cba0a2c825194213dc65840ef81c222fa03ac075011a31aa03ac07502a205142cc808d2aaa150c42e407582a205140468a6f14b628642cc95550eaa5d7433b8a6b0ce619f447488e710c24c4442e8d7f0ace05bc1f8950d27525d0c999877514c606cc0da80e501de1ce439b86930f524d9c0c9807514a10546046808926b22afa0a2c08907ee0f640148371084d03de988886d03ad0236046808907b24ca420380f7028a0d145b183bb1e964fbc463886d02f207620a2c959196103de07b808907b200a4994814507820f749aa8150863713ec2808b40828b023404483d90052101c1fb9357084e12fc4ac8525193613e419e863928d503de04483d9265203dc1e083dd028a0eec9f788c710da4d640ecc12914fd0516044932901ee0f641e083dd028a05460a881d9250e2cc20ecc56518c24a1c42e8d7f15824ff4ba14151937e054494389e682a3473c51d414581120f6401494d106dd03de046808907b200a4994840707ee4d5c21384bf02a2256419e8cb1169e0edc2cc898b14890236361808926520f6401480f70a4a02343cb8431093a0cf431a8651232e209427c8144811b1b0c07b852501120f6401483f7084e12fc19e86350ca205e4052808d227e364403e8c9882f34d6404440f78d8600a47fc808907b200a42d4874307ee35cc07b85712a4e56b495940f7805202241fb83d91ae61d0c2d481d101c2036495581cb086a5bca046c3d901120fdc01484270d864ca453f89870aca16dc43188970c1e1b7a044c3d900520fe45e3808d183a02240db93072aca072c07b895f145225745ef8c31187e5dbc190869709fa19dc1ee86db26f65d2207bc02907f22f1c1ec9527011255940db81cb01c20c6c01483f9178e02340448c1d2cf24c1c07b8179182e1ae460c41799446111451240f7945630cc5f08f99186d0226044802907f22f1c0468c1d07b203dc5148b1f2f1a30fc0bc8c2b00f2140ca078bde82f359e46188c35112211b40ec40f787f2023404485ad00522f1c60e978d077a25aa044c02907f202341ec87b312be2abc04481672b9e05e4263408d87b20fe41c881b703965594070952700522f1c046831b01ee0f64ab280c5260e00a45e3967909c60fb4333873b18ba129460783f5197912962cd873b0cee520c63243ed94de296c5358a630e764a6a07bc3d9036e072cab280e12a4e00a45e380f70637379495684cf02c60c6c29040f787b206dc0e5815d2aca4c1c0148bc70b4a537c2ba96790b7657cc07b862f07da31c40db8677177a2f0c8a743ed81d632bc65b89a9180a5dbc1908699083a435a07bca3b146228cc5e08a36811b0fe41ec83912aca0384062930700522f1c252808d01ee2b5c4e68aed154e2bc457085030cee0fb419086970e761b42046d679011a2b944e68aed154e3e6457044a587b20fe41c881b70396559407080c5260e549c0148bc70e6a12942ec80f70a7e2af42bb84fd09d1)) (q (ReplayFast.packedGroup 6 0xa400b81f903ea07ec7e18deb1fa60ddc0e38c26804310bc00ec029002e05441eb82f9002207ec2f185df0042003c00e81f70ba22524181842523860e1c4a9430383f207dca6041518052005c2f181f903ea07ec1818aff02a2106cabe8e9a82a300a40a88016860700a400b841d02a30f5c0a842f98052005c2ef81f903ea17443478afe82a300a400b81f903ea40248508bd30516106431b40eb80ba54da06fc0df002d007e18188688033206c4108d7f25f615040ed401181d605442228431086a00442ee85e10bca007c2e780192b6e56b46f28571013e0fd44a582f9131e2404472899f0e4e265c27b807925620fc4a0989b112ae1ab43fc83fb050e1c146b542f987ea5e443a984310b320be47ac93dc85f356b42b884352b6e03ac22288e1131223f4bab8861086210d417c43f581d610d4adb8011003256b42b8809f02a2111420b88e113120fd447e4417886a56dc075843100220064ad68571013e054404d88f1122e234c1fac4872ccd03ae787841702a230b4349843701d610e4b7b8e15088a10c46f283f5011e245c49292e109e610a220bc151086e03ac21c96f71c2a044422284310a9624520a8c41702a2111421880eb086a56dcad68de50aa65bac1fa808f11e2245c948891e82a305440754417886a56dc6f284450f4211a4ad684350022175c2e780190ac215c404f80890c9614948cb918b1b5a2efc6a784630d26238c4ca899b066a105a234c4450f42173c2ee8687131e26344c891991e1e1492222c4691bca11141fa446988624f7442f92c7086a56dc2348029002e1c9c5a488fe88d310c421a846910c20be617c83c90a7111a69ee843087e700a400b83f3084601d2222cfe32b5910c621a82f90a7205746f289af0b3256b42b8899d0aa656dc48280eb2b060cc449080792dd623aa214c9a701362462213c3e727dd105e6b08746821b04347314405850e07521fcc1b707110fde1ee87870e864c921fac91b135d0fce0148d63002d0fc65df8dad0dde252c18e8d8087df302c43443db855a3f920ecc1d927010e2602e81cc85c7383c171801685cb01347c78f450eae3d5a0eac2e51d72005a07dc0fb16162fc41f48be281f703ec1f2962281f72cc41f38b22802f005c0ea8bad26b203ea0eac40707b60e2207ac3e1298d005e1c483db152203ec1c480170ace318442f886110da4b1c42e8d7f079e03d49948bbb17722bf42d483f71dfa1c9c0b787330e5e104c3b2874b0b0e1d4c3ac85eb03aa53ecaf284f508424e643ff9763015e3d0a1f6c56718c221a4411840b10c221b442f92c70b323bf439396b7096a0fca1c5d3f521910e261c581b725b60e221f5c0c51e6d0f662b296e927b90e2e07d83890e824d645d6438995220e2c00b856701f60e245d68c6110ba35fc9948afd174205bc07481d50362005c2b38c6110c22ee40e583c982ba03da1c5c0170ace03ec1c48bad07163184430931110da1d0c1fb85a9127224f44fe8bb90e92558c9fa817f24622ebc9c8923916c10e2e07a8bba87130e2c1c489fd080e023c5dc438987160f241c4885d1afe05bca5581da879311c41c5c0fb01ea2eec9658afc87135c8400b43039046460a0c7c1ef03e60e2207dcbb9002e12d45d440f581ea03ec00b818f02ce0c0c5038a990ace0f246304303950a005a0c7c0170eaa063cb6783031fd61c847b583cf257e2ee20c7c0f5002e2a449de8bb882675eac79440f581ea2c1c00b87312d8203d407d89d3002e13ec58040fb81ea2bf45dc801701f603d43b6838b239d03ee54895b72d9e10d407d9703012d03ee0d8801725864c3c5d69359175103d600b83d90ca61d5407d856718c2217496f80f502665bac96a91c101d65a941ee89332ba6250a099c0f502ba005c07d856718c22184988816d031d03d600b80fb0ace0f643b68755036e16b40e581c9079e104c39085352432154cb7591e7238203d40998fa5082e1e6a07dc3d9042603ec1f5939b28ed0fae1ec81b701f6072406a8213002e23d44798a9327e2528454796eb01ca1f3c54a40fb87b2084c00b816711ea23cc07d83dd250e2a621ecc3ed07d60f6454843ed87d651d454843eb87d64ca400b85671742368c5d443eb975a0fac00b85670b32589a1f5cbad002e281c1e98ad3174d0f8e39391c687b30f6c1c843c990ba5b145d04017802e2ed20dfc3d3037d005e00b8bb887775c6c3cd40178776005c3bb80eb0852116c02e84cf1409005e2de801700ba169446a88d7036e0e440e581cd137205ac99f976f07ba1df49f58a08877b518ca1388c70e424c444579724877710a422d92ad002e01742d689410a3606b4346893f102a2eb4319851107a645ba00bc05d0776005cb2d83bd1216059c30e87d2877b005c02e8390802f10a41de978d15222eb403c845b0776044457e805d002d0ef622d83bb022201741de83c900f20f645ec8b0913322eb400bc01707a635121ecc3bd176e26645d692b117410f265388a97079226645d643c9822215bc02e81b72592005c95681cb039a1c140b5944307a6034a1dec6330a060f241de8a9a879301e431986c308b60eec088868d102a0f245e88b090cee005c6d743c98a0618cc1dec73107de2e821ddc5ad07762eb4042978d0852266422d83bd078301740b387d2877b2f345e88a930e6225121ddd73b17410ede23a84830abd) (q (ReplayFast.packedGroup 6 0x661f280e90032160a0b2c76d02ca05e40bd801d2d0e5b3cadb860b0ae6059ca53947b0e2a101c2d581b70db2517a203d359080e5b3c39085ad01ae10d49678b5a880f16b41e980d682f305e4565843515d905e62d6840702f1035e64189591925005e06b801685130a24a5c44178512105a3e9c2891be91f3e14492608f970a243e540ef81de005a053c289014d15262a48016805300a400b47b38512510a132c28904c91ec614495068f530a2495c4099851202623d1c28928c9174e14485d28f270a24ba6477585123b8a107c289041d1dc6144919e84cf0a24133476f85124a623b4c2892c750c8e1448322832b0a240ca45dd8bba005a3b2c28917951d66144927e8c0b0a24302475785124a520efc28903bd1d3e14492268e930a24a51474785124bba194c329002d1d0614497c28e7f0a24bbb473b85125e9a391c2892a1d1b7e84480168da359f400b46b993f6005a35bc2892b451ac614494d68d430a2444c469f8512523a34dc2892c6d1a6614496428d2f0a2484246958512505a347c2892b3d1a3614496768d130a24a884687851246ca342c289254d1a0e3d880168ccf0a2490646518512482a325c289240518de14491b485af0b5c00b42cd859a005a101c203002d1876144922e85a30b4400b42c98592005a16dc2db002d0b5616a801685870b0c00b42cb8596005a167c2cf002d0b4e1698016858f0b1c00b40e181c2005a162c2c5002d0b061608016857b0af400b42b5856a005a15dc2bb002d0ae615c8016856f0adc00b427d84fa005a06cc0d9002d082e144820a86a30a241a8435385120d4a20dc683002d0d1e1a3801686830d0400b433f85121a3a173c2e7002d0b861708016840b081400b43378d0a005a16ec2dd002d09fe144827e862f0cfc00b41ad9f5e0cdc00b416582ca31a40d4c7990b79059663481ad146e31a40b281a9157a025486041a998de00a434681ad03522d745a78029002e4ab426e81290e4e52fc45141a98052005c02e80eb07f2077cbd395070086154c0be85a124c64b245d9841d08360c5c83a8637053643520b2c1d318de02140b2861c82eb05d40d4461d98d21c8c4d0861c82cb31bc0b78085196e1d5439891cd1801035e1e180d7067e09741944095812a05942a0d2c10f4105960bb9305003a15043cb4095923a025430e8b56812b16b40b2864b080e02543d0461d80ba0cceb6795b702ce1874199464b880e4b043ce46418f1e178a0a9c18702a63d5c789929705263cfa31ccdd3054e378a17cc02905f112fe25f8fc48c6b490ca7b4187830e3e3c78c82a31ead004600888b68c6700449db46318022281230ec0110c3903be00880ee88a30044228462f8022563a226c011089910260088408892f004424b460f802251e22f3c011294107ae00881ea81af004406b41038022040a2f2c0112db1178e008869a8bc3004439f45dd802234fa2ecc01127e105d600881748127004404945d7802219022e7c0112ab91686008976e8b0f0044753457780225a920bfc01102fd025e00880968a970044aaf45438022558a2a0c01125e114fe00893448a4b004498045218022478a28ec0110bcd008e008802289173d1cb97829709150f8e398875507ae0f8a288d639247d140e281901d052642d2281c2ad05363f32157c2af1bed13e60148dcf002d13d675f8f8306fe3c5a277d0ab1d7d13a60918cfc89c738fc1ba8e2a83d307a47b344cf8846443ca8f8efa898f00443b4432588460c4401480171bd23ca414a8324897f42441ba9080846700ac119954e897300a499b8016831b0f74014818d002d0aae15590091bf20ac481342ab855654c48bc42ab855a0aaa0c6c18d094b3ca41498f5085570aac730433d867a2dea241cf8b0562377a1f9c3771f0501361f98029041e00a400b804d090512762318762890712e42418fb0890f3bdc885837722a1120e21084b91efd11c6014841687e711c41f9841f097200a48dd801688e300a400b83f3097237b21f9c44507e511b6a998dc4886f58c466a42af886e0abc87d82a1086d11a62c681c887e712e41f94445805258ea0b2c16516b510e61508d18886f397c1518e2688533774ab581c7085110c6ab584299fce403c71f83751bdd105e90580b5038a4432181c417060610a427284ef196110a6afc841794be105c27684f114ad105e52f8a550a0a32aa181ccbb139213ec65642f984d6005a0fdc0110ca64b54b52401d803a0be44c9801d05f2253447d830303ea07ecb8185990e4e10a44ad42f9882e059c18182f9079e25ec21a809b08621c9c1ec83868863166449188ef0862478221ac5990aca589a20bc2f9079e0c0c20b843513064d841f38950886b10d418144178606105c218843585f20f3c2f1840b1042529c97d972111ed10c63b6890f070e0f7c4a4442f9ea23ca414a8de8885344447b84419921e105e04d897a87eb3ca47b983751f690e3e1c7973087e305dc0b3968f2e290e1e4c1838712a50c0e1818970870f1d0c0fb81fb07f6060c1dc430380ba0be62f181f50ba207ec39594e885bf0fe4098813f27cd06066778a4e82a307e40fa912b2a26005a010c2df15fe005a00ec5df003a008421085d1084600a40fa81f702a21a24379826d030224b20a8c01d004210842118029002e07e40fa8ece8043008401485e30bbe1744395868f003a) (ReplayFast.packedGroup 6 0x1cac02f8065020614bc36182c505b60b4433885d5044e0e6c04986e50df243d48d28e5d2172062c67e4093858a0b6c16886d901261fd45fd87bc812712448788e2321da4cf46c1404f82060b5c16886f30c42013c68690db114209541159209242248c4114404f8206007431085dd0de61bd405b833708360b44014804f045e089cb0f8229249e17840048013002a01ac0c281610a5e3f3c00e920901260f320b0d2e50e3e162c8f3840102c20eca027c1030de602dc16b8029009e443c44082550bf7401c0b0c1a10799013e01481030c421bcc37a80b705b6007429785c304aa48241e6961f0452013c0b080130125170e4579144866302dc08182c505ae0b6c44885c30dc21bcc2fd87db066214bc40a88afa27a20e4720481582061bcc37086c3058a0b6c44f82691029227e01487e1016d0cc60ae805d221e07ec429889f00de067413482f516da2a1c2cc83308fb717ec08186f3016e0b5c1688029046208bc561979520a917ee08186f3016e0b5c16880290bf608bc86d9795158517ee08186f30dc202dc16282d705a241fc8219101114218d429787e9040243ba2e1c891016e0b1416d82d10b86431c711907906ea43dc869852f21da17ec255926d05a20b5c117887d033a5de487c45c3912202dc16b82db05a200a42e190451c060dd483490510a5e418c41c822f2f2a21f22e1c891016e040c36182c5046222bc09188390fb60ba419c880b100e1fb43fd85c28fb7420c1ba87da9073048c2558839040122be11880b702060b1416d8e2d1c260dd472d852f1ca653b43f486351cb21b8c72e48919122040c16886f50de643cc83381030de61b8437a80b7058a0b5c1189117233642cc297863523161fa4a76489182063eac37c8fa08d7b3c7422f85ef28510c6618c8b828d57047c06440b7816e0b6c2e746078dc650e43cd45cf836e072205bc89102060cdc16b8029016e55f4a3d87152cda22ba1dcc401077102de01482d7016e22ba228c6bd13a102de4488103066e51ecabe802905b600740e480b708a25c5426486ab0dc619ba05bc2d709de00a41e383cd05ae04cc081802911220b6c0e481bb0b220b5c19b947b0e420b44338801d079e1bcc37195e507ba0e6c13785cf016e5e1c30396b117ed181e3038e668fff1ffc78f48af80ba1e6c09948a580ba1e6c0c0489185ae15f2081c02905ae040c452810305ae0b6c44881c902b21f0a452c7e70265228eb0b91ae83cb4f5c38c815925ba07922bec57d2c8a3b2a450cfe522060dd48664853913e22841ba90871c62362442990489143430c731907110a636e244fd12106ea46b2448c0290fcd1af600c89ec8b87170caef4103912200a40b383cd045e0f1c1c2805d0f42058c0b582c505b60b4400e889f2596060c8e091e702060e6c35e82799ea237a47b38f3d1f6602b4a2b923304f1227e014805d0f4222441e382d7113e1d0c4508787072655641fa48a18eb64754abe83f4913f100407d8f9a913b16ac2d4889bab9a100468f41d79f06075c7b448918052224244cc7152af91c6e38d951e912301743d08f849103344467f83751a4920e6a8d800290630cdc91a465f86ca4bdc006865e904b00f481f95b4902b35347d98f511d5a37a23ffcec506e63db23f0c16707991f7e6f98fcb1fba405480c87dd815a1d423edd0ad0a5e42da329c743077106060c08fef0ca6448a121c2432b0d1f568c3900d06fe3c023e1cecd1e51194e1bf8ef089e33d746ef81151ce5139e52a84e7149513b602e84f10032194c28284ed13bd13c63e18c8909e2290a3e1c50509da2902329c65309e2160a3dec14d13d11b6616882db028d194e02e8b5300323222307c05d169a006464046079cca0dcc736458380ba278400c8a4284b317ac12c44a399be33641b98ce8892f421c1ba90c28543337c67382a119a107fe0ff84a11d19084e99b8173838e13d207ac167294d00660b980f5003a026c00c968702f6307a00cc09b1472084c04d83cf00322fba203cb4517d50d3e40d881d1afe4b7c96392d727d9098691f8607067d084e02e8213118231aa109c05d2dfd05ce02e817318d65bfc460417381362afcb4883cf0ace05bc3ef40f5879e084c0af80f529a62afa07ac3cf07c205cc95a857f01e9084e02e82079e5e31aa0fdd0711f7e0dd482440f5ada203d20f0c0df068e05320bcc51927c1019e0b585770bce019c30740ff836e16ac93c8595279e078c0c1849681e7037c4f440e98efa1cf2061c5eb0c2e08ec31e40978f1a1b8c2f140178bde118c3d74011803a00440e3863326fe005c99497a106ce14e42e68ce0802f31dc008c01d002206dc04b865301fe16ac0e981c903f615dc2a9855d03060784103801701d2007400881b7039207ec0f086530aee074c07f8213012e154c2ae8183040e005c06185ab0b2a14640148347092e0b140a1877d0f0656d42c38708802f146400e85770152058c08886c30b1e0304251817900520d1c0a195b5045e0d3c00b83292bb6098492e8929080e03cc83a8e1d21aa22c486840f38672201c40487c30f7a03ca203ce991d3a36fc4588e8881e703cc000805724d237f21a7c0292cda0ffa0bcc0a7150205e41a78dea840f007400881b7039207ec0f081830aa6194c2bb809701fe16ac3418831014e0d3c07480c10946081c0bcc8bb067d03a62ca873f0185)))) (q (q (ReplayFast.packedGroup 6 0x162caf281fe844708840c580b703f606840cc80930206007403582270742088c2c5871f0bb9089e01483c48443024c08182d7003a017401482270442085a113c1fb03160efc05b81a10332024c16b805d0052089c3cd88812aed089e2d4957683f7062c049810305ae007402e802903f60f1c10f82178bba4b940ffc79b07e907ee0c58029079907b60bc818b016e00f40ce8cc9031602dc0ce803d02f2013c08186c3058a0b6c0f6823f03f60dd40ff82170c2e089c7178e0b0cb6211c447845b286e36f2113c617047e17c4014914b247a1fa43f8924310b60f1c31e838508b6515ca1b8e96842f411c81682271bf507fe08186e32092040c04986e303da0b6c10b969883f7013c0f6818b016e06740bc809302060cdc36182c505b607fc37181fb1cc6085e0278617047e062c04982c50052452c3f49243078e0e1424b82e9042d07ee04982d703f507fe0ff90351c0a41bc113c0ad06e2452a0ffc23f033a00f42f8802903fe0804aef8e551c2e4a0c22d884683ff185c3f487f12486216c179863d08b60f1ca1b838528ae3ac20f6c093009e17c416282db05a207b4113837520fa389c87f81ff2081089e2f890392196386c83981ff846a18d43f495de83db024c08182d705a21b8c450417982f2024c16b82d1193d05e60f6809305b65a6402e80290f360b5c05b82c505b6040c35c82d1031606743718093009e18b419b801d00524b942ee83cd078e50ec0bc854f250614c20f6c04f047e044404985f1058a00c4aef87ef0f8203240568f4106ea3d3a0c5c093009e17c416282d705b60b44ab584e3097e08fc01895df015a1fbc3e0927705ae024c081801d00ba00a40c586130bba4b940cbc79b221d062e05b82d705a2013c316818b04e600f413682db0206024cab584e30be208fcaef87f110b61b0c31e845b0f56065c0cf8f850206007402e8029199a1e6c31392e50bb9062e16882db05ae040c02780932ad6138c16284bf015a17c411f95df0fd21feca1687f110b61b0c00e805d00520c6488786f90dc61e6c97285dd0c2618f48a1812309e627c2049c10303161b8c13c8093113202dc297804f0c5a0cdc16b82d100ba00a4a3f957d28f61e6c29685a90cde089c04b827303da116c9848f78812f16a4296947f012e5ec4116819924a107b62d4801d00be5b5c0ff85768317024c05b852f009e17c40f682c505b60b44115818b0fd255f4388833120fe43bc880865b0866171a198c10305a214bc3728331261243ba198d0ef08be43ca115d47f02060cc413c8093016e14bc02785f10c5a106c16282d705b60b441d9822b044e464437285c3215e395c8c58253015a048ca3e8da8876742bc72b80ad2bbe0dc693d942c866309e4049804f0be207b4162843304021fc442d83310c2a57fc231947f2afa1c44439865b1af2587c12990928663024c10087ef105a09e408180b70a5e013c316841b05ae0b6c168947f0456089c98495f70662117c37285c304a636b2198cdb704a64552115c5a90b4e1b0469142278452089c2968371045509e602e802904f21e6c2d4833084f3040cabe8711009e0b4413c8093016e14bc2f882c505b6436c2e186e520aa44f484991550866080432d8ba2866302dc0b381030dc61be405b852d05ae013c31682d104f209b416d82c50a5e024c19888990d860ecc19885f10772508c22c913322723634437908a88b3118c22f8d8e8773413c81d904d107237f21d9c3b308b6508c984904c876756d4ae3924684f30b4416d82c5009e02dc081852f01260cc444c862d066e1b0c16b801d00ba00a4296889f04de0674a3f957d28f60f1c1d9924b04f21b8c3cd866f073a157c746857709420ee422c42798206226405b82d7009e18b4168889f04de067419b947b076651fc29680930a5e00a40ce83c724960b4416d82c50662040c361801d1d1a15dc05e84a104f259b40a493470773116ca1193091e6909e601483c7070a040c20d82c505b60b443608278876700a41e385ab0aae16a41dc43318be221d443b92430fd60804aef91af0316380470880010c2e52120c5c2012bbe3882049c0b7009e18b416b82d1045e08fc11a8093041221f40ce97792085024e11f822f0052024c296900713660e6cae68d08812708bc2ea95ea809f02dc16b82d100520cc40278093045e0ecc0c585d52b0e36422ead47f2c3d062e0c5852d200d0ece11783b306ea442468785fa876708bc87b90a71a4208f48038db1033e0f32049c331009e040c04983b306ea17548ca86f9234d1756198804f05b6024c1d983751cb60b4487b82c5216e040c361812319fa468c37191a68767024c198804f02060b1416d82d1223638b486390830bf200c405691af0fd21feca1691190dc64472049c331009e02dc08182c505b60b44297809321a644d471c908d040202b441c87e9227e1fec372942d229108ae00e806900be09cc296862714361c542ee40938662013c05b8103003a00a4049818b045601ac03482210bba1c54296855e845700a4198804f031608ac2a8855d074255da115c33102060cdc11585d5012f00741cd947b012d08ae19883b304560e6c2ead47f04590ece081833728f508ae0148331009e062c05b801d04565df47468255817a15da115c0290662013c07d8f96831716ac2d484032b9a3472049c09328fe08a2049c103066e) (ReplayFast.packedGroup 6 0x27fc5fc412d83560fe406280eb279a01740f6856f255a16f41c884dd0a1e1c143c7801d159e32346438c7d0e4e15b403c849b0b361b74096886501b22e2421d80672cc215248f241ed81d60fe402193cd00ba4ab41c8850f003a16841ee93ef118a232441e884b03f607b49f58ac483f74fac56341ed8e5225bc06c85e701ca2f545f941ab87f203ac46f85a107ba291c9e68a3d0ad216f43c78b0f1491068617186b72a2501ee5c0807a824713c40d08dbb024639aa0d0c11d2f7906768eb88c325b106662cd875507a60d7c1a79760832f038410182e68317279c2dc8a6e82f34e7c539415788aa043e321943a8207065416040a39502028c3ba84210c0a02de6f48fb105523d9a051c72300161dd430284b12af60a0a049c1c30306078c93c93cf1d19021e3f68eba80d735fc42e87e31096525429e81aa80d30bf4683404f809e55fc035804f02060cdc20d82d705b600740148093014601a4087951f25ee1c741df80870bc61b8caf2408780ba1daa034c0a3012601ac034804f02060cdc20d82c505ae0b6c168801d005202dc0ab951f0e3a4bdc38d822f0d8609b413983a9007a05e47b185310f56153408880870dca1be4b3680fb21d642a48c28cfd1ca1055e97b871b072e0e5413781570a6205e694183b702c357346764157803a01742a7818b01f63af2087c01d016f02dc2f186e30a7e5f5205bc05d01f61e6c3ea40a380d602dc027409380d6013c081833708360b6c00e80930dc6028c29f878d0e3a35da05bd1c10306055a051c09300ba00a43cd409380520b5c081804f00d60cdc00e85e3012602dc04bd6cf0799024e97b83c51df501ae027806b07264b7438c865e80d7013c7ad806905ae0b44136804f00d20b5c1688093041201ac7c2409387462a92035c1030df2013cabf82db05a20074b67865f074601ac2b880932f16028c05285390e5a15da049c5712d9e040c16282d705b61ae408186e30df201a416282d705b60b4427a80930a562374786406b80d6013c08180290cbe0fec1d2801d066e106c29f85a905b60b441d385350a624a0c23a81e1276a0882035c02900ba1e6c035409380ba27a45b68a87264e2daa035c06905ae013c01483ff07260b441d1826d020610040db85ab074a20c40498efb0e3a3a340f180bd09a255bc420870c80d3013c0148069012e45a404b810300d21bcc37086f5009e1b0c16282db05a200a4087817902c20f1c16882c502061b84379802905b6013c03480970dea1b0c087806b02f105861cb816082f343ac8bf91851ca213a4854410f845e043c1e18397072a36940b0d1c101f5043e11783c5072a01ac6d240b7821e03ec898409782061bcc7c24093aa3e0d9c77d83cd07261f54035d3d501f501a608186f30dc2013c19b841b05ae007429f85e30f0a55fc38e951f25ba3bea027c103066e106c00e809300d214fc02786e10de618842928784809f01a43b682db05ae0b140278097033201a416d82d70206013c04b80b7066e007437285e50a5e373478f86bd1e4101a6081809300d2067431286e10dc60b6c16b86c3009e025c372841b0d8212ec05b8179221e14bc8108df92036404c091845f006617bc0f640698052017416882d70206013c049809702f202dc19b841b045e01a41218d550baa065a034c22f003a188468096192c5e493c03580690bc205842968cca833b0174014879b05ae0b140ce804f1fa9067616b804f033a05e47fb419d809e0b5c16d805d005206743cd8df8833b025c02781030d860b5c2748ec682f3024c02782d7005205e42d585a90806573467d4179812602dc081801d00ba00a40d085fb033a1e6c97285dd02f2087c1e3419d812600a405b85fb04a608bc16d82d70206106c19b804f012e06840fd86c3058a06720fdc01d0dc21b8c37286250bca1b046fc91172056408409185ed03f6094cb0f41fb897640843618d5f004e11940f690132b124a0a0f6c4ab08ed068602780b702ba19c41e787210706203caa6419d9faa37e46af9029015a047caec41999e223c846e687dd1e49025e02782d705a201740148fe50f36025c16882d7020602dc0278fd919ee024c00e802925ca17740bc83c7043e0f320bcc1990342189a04bc2d105ae040c05b804f1fca1b8c7ec8093066e017401488990f3651ec04b878c8127040c04986f303f5024e16b804f1e42024c05b802902f206741df87e0833b00a4049804f05ae01740ce92cb0f363ca20cec103005207b40bc82d70c5a0b441e6822f0126013c36182c505b60674200876d03f61be437187df1e22373479284e91e25021e746801d010e09540a441fb85ae013c794419d80ba194c0ce41ed85ae18b401481790126013c0818337003a01742ad855d03060e740c5819d8f3603ec806418b8bc61b8c31585250f1905e60278103058a0b5c16d82d100ba05e2049c62d009e02dc08182c505ae0b6c168805d0052024c0bcc0291f8a3fec7ec8def0dc61e6c0568ff70eda1d42049c3c5078e0674137404f85ae0b44014804f0c5a062c0f681fb04de0f1416b80930206007402e8029042e0b5c027862d05a207b40fd826f00ba00a4081887d02f2024c16282db0e8a07fc311845510a61e6c965822188a2042c5fd41ff8c561b8c1fa41fb8316024c05b82d700ba00a40fd81990342088411182252c1208a41d0839b0c52)) (q (ReplayFast.packedGroup 6 0x499c1f1804f00ba58f43d086ff0dd20db403980df029a376c27a40738d86013c27a8ddb04720b547bd832d1eaa350c7c08f7f1e86375c21189bf00e6105a1b6c6c32a3e071c20e85cd045a0db46ed90a3045e108e1968f551f023d0c67e8dd6883b16a40aa81c323aa1cf220dc14317f63b5c4ea8019141d0db60e3836d0459105e25680d0880b346c67c837f19b5100e1bf846c87c701743cd434987f60d221e0c0b307810f0e14382e0878347f417043bd8f1a57942404377a2763bd41bb91068773009c355436f890e07bc154892e83ff07fc98b41ef83de37221b0c6f300990d260c1865285bb17ac369802d08c60d8406141ff88722ba20f7ce3f06ee38aa0c0c05d0f3a06020f0c0bb016208b20a8c1ef00320d2203dc05d0b4a037c0e6859303fe0b741b7805d01be07340ff81510a4201ec28d81e100b61a0a18bc3dd2bca4c9216ec2dd252604b20ffc31707720c5c0ff43b9879a0ece42c83c0875307d40fc80208487090c2ca40a783de237c19980a6835b00240b5807c814f26fc5238a4903de237c05381b70396073422185a0814f29244df95e1148d01f60e881cb2ace148203dd2ad23e200742a18013088201ec2b781ad05c655c4a5e407b8ade04fc03d96612a8a48ac2e5840480f755ec14381d5014e0c5c3574077aa960d3c27989f280db01ec06e806d00fa294c03b8ad8874f01143d9433f867e0e7414d82ad1fa10d3e5c789ef1715062e07f85ad03150a4e6ce834f055a0a4c6ba407d80da4bcc03e89be831726fc23e80dd0316317a1d2d57b078a16ba1d0cfff0e0a40221ced21d067d0dc66ff8e4d2a12392a1b5c32f18f10d6e6b7877083df07bc524434983de279a179c00d0e81031e231887710f620a43db835b018e54e2172c5ef0bda17ac8c7422b87a631020f9c2650cd2197401041f1866e0fe20ccc1f3033207c2105d5a50a410666b688199259907ce51c928707ba4f544df41f1939a4a1c1f389ba83df28e40f881ef086a28b20f8c02903de0f8c51c41ef80ba28d20d0c25b06a50516056814481230244350802882a707bc0f881f320590246014809102a6082c0d0815303a2082e04880290416028c679420b82a612e4048c09104560244014804d06961a3c3e5841f099d024601480910c12082c1a594068123054c04842299c260bcc724418d9bce37341ba8dd482a70634114841f0052501c94b83112a02054a114c229252e0b92114c229038e5404293802884534a5c01483492a023b440e2851104510d260c694e32a0210843e1418da52e0634172d50105c9063694b9501069206342154349845654040b942e5801a084c01482d785ae0b92109c08908420034014822b04250c0ea9f8594811300346f68028801b0034211802901120d2418187910cc2373a1a4c44501110c0e044800d08460d24181802886930d2437d879686931e54044800d084600a433083038ed213e2048c0910051022618180290112501a181c029001a108c19e4089801a108c01486fb06790036211800d06961bec0448029087e0dc2044c02906961a62006c423001a0dbca128028801b0c0c1228089083a00a4006864b0b3d003618183490112108c014836b003600340718ce286d700a41818245084a10741d7808908460dac2e6874919c50dc667180288607108c014836f06d10226014808906921a62044d515084600a438783030ca21a5c34685230112120c181868d0ca21a5c04485231f450c0e1c481bb04fd022626e830323ae0222105c20b06df012402281d086cf4054156919285a30b4484a43439d06555c156834286bf456c1af829b055a3f2a1afd0b10526405a1a7cd51053635721a1c3431d050cfe85d91750526408a19bc5a101d50cc62819542863319fc52542f3851a388a173c29b1cc1099e048826706790b7e331822685b7006c00680e285af076416b82a5053e0a3478895011ba10b5e79f82990526374ca808f1285a30b4414d829320150b467e482ad214906560ca800b2ed1054e6e7973d02a61bec2528f9482ff05fc2af40b98ace02e4b9042c59f2a3ec41568f2881e31f1c74787c880d7126c27083e501e201ac0ed84c50a8e130200fc01f27b90b069ba840e852b0a549364283882e0b0a13cc3410a910996add802084ab1b3c2744017805a005a121c71d0ebd08e63e982bc845b37ac170422b8c0a013a114c757009d089e1418028844b544c16e4223873246c2110d2bb1155018e2b58062842f0a44a454209847251420fdc0f11eca5d0a0abc6b302ad06661f48c66825b56f417340dd8eda01742d2812d01d60fe40db80ff0eee037c28d82df0b7609940f6863301ba07ea096c209025a1b9c9628217157e25e44be8198842f04b437392c5165d08269e683c083ff01741b741fb80ba16943438aff247e0cfa0f6c5d103ea177c19f8afe825b4f340d583c1025906ae34880fe825b04b41f381ab03da4fac53d41ed835616b41f4934317ba29e20d5c9a513462b845a8817987a62ffa096c5ad02f2300c1de8b1081ff04b43c781ab01d60fe402193cd00ba15bc95686f90e0a00740f680e300ce03fc3688021107659820f6c05d01b202d4358802083bf01e4392412d835604b402e934a83570174014879517ae077a096c12d035611bc64a41ab87f203ac09689930b420f749e68c7b190a1d54956850f1916) (q (ReplayFast.packedGroup 6 0x547200aca8100c2017407780150586079c2348dcb0f360f1c1c98fb92bc90056540804f01d20ca40b5822d01de0184001801509ea1eac38c94ac802b01743cd85a9009e03a417081c501b20ca40b5822d00c2000c1e38397072a0e641c9826f02b607fc00a91d52bca0eec03941ff80ba1e6c2d487a101d2018400e80030046027c1b183b70c221ab41de870b0b1e11e4244877882b71c64b7d8ca30ae2027a077ca81009e05ac074801100c20074001805d079e13bc2be84a30f3655ec1e3874303fe08b419482e101b20714077815b00465bec99a821d00b61e0476b821b049700645f1421b961a2c5410d8b1883cf0b0c0f341ff809e0b0c6e583c1050d079e27784f502e705640e4416b802205ac5ba801915e905ae0b9816b01d2000c216817302d603a4001906100130c4cb6f80091e0905ce540816b01d2000c0f38173009e03a4170927909ea070c0eb8ceb0e2e35da0f3c04f05aa0af43fb8f551efa3dfc6eb8f431ef21934a7841bd9e9a2cb2074c0e9150201843f38341079903a654082c9056e0b3c027800300ba06f407482771f023dec7bf8dd71efa3d0c78b84ad015a00c455041bd8fce2a0415b82cf009e000c36186ef0e0a375c7c08f771efa3dfc7a18f7b0cae17ac25680ad060a21fa0b5c061079903a602e878127710046030801101d20f1a0b4c567262903a602e92cb0f3500e632c820880230f8c3f386c30b56018400e800300ba06dc00881ff02ba05ac540804f007247040f384c702da02a44bf80bd0b2a1dec7bf8f7d1eee3e047a185eb060a2a740de8a0d1f522faa01cc1ff1502013c96592f7038e06dc2d5800300ba1e04074816904ee0b246eb81d71efe3df47c08f431e2e3dec25680ad0a5e2a8401c8f7882d31e0400187e7003a07fc0b58a81009e1c2c2d581b701d20f740b192cb00220174125851f0c5e05a2125c1ff003a2a0402785ab036e03a43c080030fce1c2c3be85950efe0f7496580110ae2019c05e816883ff1f9c00881b70b560074001805d04f607242a5877d0f0202cc540804f01c20b3c2f385d90e160a7442092650a3d05a6030805d09ba1c141258169188e312c39381fe82d30f3c205882125f609540b48ec32f1e2a9a12ac31d20ea435c1838e90849701741e789bf145a3b0c2058a270a52299a116c0e1040608b20d7c5672e9d018602e879b035e01820b4c05d17d5018603081690443017400c8b2a82d301840f7816902f60074b43416980320f3c0b4821ba7ba27644348823101a2c2a0f7d6d100322cbc0d3c3d9163505a600c8b2e811f2a04027406180ba1e6c00e808f02f6059cadb93550ae65a1cb238169077e069c0308ce4811f07bc047420d810a183a047c05d188e5b3c3908c4b03fe12d458e8c23011e13ec51641ff8b32129a0f7c05d0f3606be96583f0831b2b5462341459ed20fcc75f40d189a21c2a04bc65106b502260018f8480e7071406c8a2080070174039808903fe013c141800301be025c3d086ff029a05246ed82e101a23774abd975281a30a0c0ff804f0006037c044805d0f421bfc0a68ddb0292078402d801d0aed025e0a281ff0006037c141808900ba0f343d082692cd1000e0c6808900ba07fc001879b0b5255ec04b947b0506013c03981af01a20f041e140d18112017403981ff031a06bc3d086e90dfe0a0c0278ddb057a3dfc7aa8dd71a863dec7c08f43095a009c06841af85aa071c277418d800607fc02e80890f364f7c3d086e90cde0f7437f85a92af6025ca3d87210506013c039862d028a5de41e3825f0c9250e41e0828705c2071c3ff818d26a2160c4df874b115a0884411970713b5063602e8af7065e0f3c00c8a7506363b0a0a2c0030ae656dc0b3805d01121e6c9ef87a10dd219bc24284c9034d000eb67814500e6022400183cd04be15f40e3818c828b0514039808900065b3c1e6825f0af905160448097000607fc02e879b0f4201cc97281c3009e031414190a305c216a400e96cf079a190c2c381af0a39000e04b808900e6007402e828525ca1e840f780030a3a190ca4481d68007071c044805d03fe1e840a286e90dfe1b0c2d4876d0506025c02786550eba5a54157822f0496376c15e832d2506000c6fe8d291c7a4bfc7064003841a000c86a9141229e0954847420da1a244cc84582552271000e2fa84af0d02486c00141ef811201743d08073050a4b9404b801d03de086c28e41ef80e607fc6ee82d503de0af47708283125e013c24386e90d861884321820d0fee00941bb84af11620344829421b83fe01cc6ee82bd011201743d0804f05aa0a14b73821a828b01cc97285a903fe013c00e845b0bae19243ae83611bba121c15e82d50fee05121b0c28303fe5224157c1c7009e0b843368e8c828b3b840f7814506ed0a1604483e2812f17fc301807303ae17fc044805d0f42191c04b428381120174b1e41ff950202260398029084200341b08089050608b42188cd303fe19442ff947b1d190a0e0448361001a1084014807301461e4c1b7408980520e341b0800d084200a403984292af60a140444073a4ce01cc0148421001a0d841b682390ca20abc0e3840505050abe15784032a3e1c7421b8e8c8807100c574436d80e60d84006842100523b3c301874929d501ce54092672d9e01743d086e907c6007403983cd078e0e4c2c383bc80e7) (ReplayFast.packedGroup 6 0xcc44492170191004e2f4804d057a0b0c01480030026059c1e6822f003637a479480318062228a00dc04d05860adc00195b28027013416181c8801701840268029000605240e2800b002606e40e1816c8027000c02682bd038a00a40308149001603ec80692790b2a0654a9f911506ea461a005c1b727aa16c41e380130016006c0c1844c838b000c02680290292018493c82bd07fe10041c981b701261654a9f88a4834316a493c804d009e0adc01480030d7e0a1c38493390cd60f141e38e8d0f0a09a4a344195a4f2090c2d885950eb64f620c8c04d057a000c3e19215026505b602682bd0052000c20080fb0faa4854b5d416ba4220f3490483c52b6e05ec239404d82d61944540841f082a09fc39f80bf009a0d2c2e985951a2a344a0b5d4710ed2083c6b140b7800602da0b1c003221e4bdc77d409780060f1c0b385731fc23fac04b41438006050c0a2911d06e640820a4c5ab113505168d490fd0d8a1b4c88041439e123c2c3628f06824700acab6410f83420b3207cc3b3001a16f2077c6fd0df616fa074c9d71a8d03460018fb0817b08d479e40a38006025e1fe93252d7501860018f84809339843698e5c804707e40f6401184524274871400d8046012405a800d0052000c16f8187008a00441134049801a00a400182d6807b00f402482a505323cfa024d67f1ead00f690f8dd28047000c014800d0122005600a8f8f1ec20a946f14015802a0ac431c40159eae0aa46ec40118b961872001c011000610840068029038e0054a738637050212c200ac0150022071c0e180030052084c328800308420034014804d01221e442148cd30605005600881c700060034014951f0e3a084c15080968023000c210800d0052004402686e30d86005405195010d1e50940a2822f007e08e4211401589ea55fc27740118006108400680290022358c6f6963508e100460518145047246ea001c0e9002a008c01e80030146051411c80112a0246ea008d4eb009200fca124003807a00540b5822f01d2000c02782d5057a01840088f551f063df47bf8f770bda1b4c6eb8f4305d6196405688b12c523de440187fb0f5a201c3408339095a0cb4aed8f7a802300f400a82bd05aa03a40018f551bae3df47a180ad00221db43c087511f010046008840080c3005415e803d01d200447aa80611e863ddc175824b16150186011816b002a0b540b98203007a004400e8f5f07fa0ed429081c880930124a75403d802a05ac12e80e9007a013c0ca8049a80e03e44a7403d950201743d08015057a0b5401e816b048e008c1f18dcb028500f603083c7002a05ac01180e9000601743d0879b0e161d0c3c0801d1502080c16a81c926425bec2904023802a07f40b580e90022018402e83cf02ba00f41ae8155047247540e392f70f421e6c011824704ba0e4c1c08143077a20440a686b525f6042c5fd85832e4226fa011c03d002a03a4a73823902aa4bdc8ea805d00061e6c3d080bd004648840a187810e15008e01e80bd0a560054024857102aa475402e816b01d2539c97b879b0b523a343d081c700220074124821d0746008c1de84a123f61bb45fd81491ef6160c7bf893109cd02f600a803d02aa475402e816b009203a4a73823925ee1e6c2d48e8d0f421b0c117801d01a2092410e8023017a058a068c03d01d20054a738239112a055444380490a62475402e800302d61c6c3cd85a91d1a1e843618205045e007413895a5004602f4aee8f7f08b63cc47be8f4304b239ba01ec05d0f36043c0e18015007a1a242d480ef05aa259c306872100c2539c0ae81fd01d20044001805d079e1e84a3d814301a205242c189bf0ace0e0cba58810821f005401e860d28f60054a73803d0c1a1a2416a80ef0b52043c088896701d2004402e8e8d0cf6048c3d0814389ba03a400880610dda22cc18b8142821f070c08880e90022000c02e8bfb0f42042ca3d8e8d09960342077c03d00ba1e6c0778015021e19bcb6f410f821e05ac00a8249048e1a2416a896729ce08bc07480110fce1bb435a814d0216058e7bf8d431e863d54a6e8e6e821f017436187a081df0054a7380e90006017407786c3245225b2077c16b002a0924123868905aa259c11780e9002210043c08422807b005401e8a81057900f60b5801501de092412394e7045e03a40088003112a081416a803d043e043c200878112da108a087c011007a007402e8f7701f64b9429295e50d5a1e82077c01529ce03bc030805d078e1e6c00a8a81057a05ac10280e90022018400e800300ba1e842f2870b09ba22cc0a183dd062e194c292855b021d050e125805d079e29cc58a8ec3161903be00a94e702d603a4008800300ba09c41f1803d075e33043c087a10e16576c298403da64a0ff47bb4015802a000c074816b01de09cc01e826d00be01743cd85a91502013c00e8143058649e40e1816300461654054877b23aa075c2978f7d1e2e375c7bf8f811ef200c42578aa08287013c0e382e081df01743cd85a9002a2a0402780e9038e0b84077877d24f23a32077ca81009e03a400a81c705c2070c02e879b00c20f1c3a185a90f4205740b580110006058c93c80730b2a02ec3bd91d50e161374077825302862fec2c189bf0ace16dc43093111e722762077c3c700ba09bc3298ed700de05b41258a7303222c52039c2870d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x40dc832816b015a032c83540c99502013c03482d50592002402480a300c2025c3fb802f015e0c4c01296df0e3202ac00580030192035c682816a8157002c0a9800320fe3ba409b90ef208643340569213086601540a787a4812f0b2416a804f0016000c12f8097005e009c07a907f026e02ac90940f58016000c08f80d7206e41ac83280ad0195035e027800b0006032485782dd2171032601382e9019100be02780130016000c6bc8d391b0e35a40a082e9005e285a04bc25f040602bc30682c90026002c00180971af2361c6b48db30cb217ac36994a50411025e1648003012e3d9a055c003001641fc3dd87fb1e75025e12f800b0006025c83580ab2171025e08f800b000617ac36980d7012e40da06bc02724be1eba024c009150201a416482d5009e0184009800b000634b470c8e611c52381c32c80d704be012472e85eb05ba082492f8e5681af2a0403482d50592000c71480131a5a0024703804f1cc2335c0518061015e1fdc0b58e5705ba3972004c0a300c22a0403480af048e0022064c0ad2c52285c40081370f8202a2057c2c905aa013c009800b0006430c6dc8e63220646ac05680a90f761fec0578d3b285a3acc8389487235901a65408069059e028c0018fb502e604ca034c0031e520324005800300d23d42064c0031ecd01a60308a8100d2013c00980031a9a04cc2d195612f423e6c1c2839505d63cf47d885f72a161fa43fd82152c5101a60278068817f002c001909281571964054922d2b5d028e03080130016000c540804f01460b541648d4d1ea23ec46f48f67015a02a43dd87fb2c5202bc69d82eb1cf63cf48ef8f9a815302b41dc40a39502013c39080698026002c00187c31e523d441fa8fb1038e4bdc6f4839507263cf4b2780691f35024e00580030125028600186091fd23e1204bc0ad004e50f479d40898052002c001826b2a0202247c24093aa0209aa009c00300263e1201fc00b00060be2009c01325f200fc0148089883e022201fc013007e04ec97c80df0113002c0018f5101423ca201fc0930112025c05183cd0732004c38c92dd007600fc0ad40a381125e8404b40a185163d9a04bc01300064be401f81328127004c04492f9007e000c04981e50265024e04983c50336068c00992f9007600fc00580031ea23ca40998cf5072a0e4c1cc95a51e7a3e6c2af80a105fa116c23d844f08f23eacafa8fa51cf613b488240938026022497c803f00060efcbd081328113000c01f801325f21f0a02ec13b06a1004e009804d800637a200cc00b0006126400c403f8026000c0e38de88027002c0628013007e00a402782e100c25ee400580c5007e013c00982e100c2098c0268029003a0f340d18ca324fa072423487150415013600580c5007e013c00982e10052000c03097b90f8500fe00180c50026002c2174031860e4a2425e8d3d0d51006602782e0802700c400195c11bb6031401f8019009e004c3fb92530bd23d9c7d88fab1f3e196436992448063002c0018f508033509405b4013ab82031412e800b0006436c849828f009e0b848a9803f1bb64534369801324a61fdc2e4913d11620ba4b0f90548027454c2f586d30cb208bc12490550c2e082410b845b24565a5a005c013001600748e085530aba05f44bf80670321002e044801900162cb402e80890032002c0188727165d00c602682bd009e0b0c15b8003006246aa02ec0930b32017404480190026000c1e78721012e1d0c3c387530eb61d9c07a88bd25f65c8453a40978016022402e80930e4200641e780a3012e05945ae4097879e022400c80930e42028c02e8599009a00a400e809702f65a1ca6a81508147159c20987551661025e00c8a7481270884044405d8112006402e8b2b01120064009804d057a00a40018093078e058c8988721034e5602049c1ef0113025c0498089002601340148003079e16646258c130aca1c9c0518767117a4becac88c4281471d4c9be9710812f002c026802900ba035a018d02b0bee398c88186d30d921b548d391ad233a57c4759810d015600c4117962d22ad024e026802900ba025c5648c8f012632440c693ea81270134014805d191e0224612801300065034af885c10125025e026802900ba004c9ea8c8f0127083459c4089812606241c2800b009a013c15b802900060f1c044915321b645343698c4881270e1402680291566004c02682bd00524f540b38feb0145004e005804d057a00a493c960700260ffc20081b7012616540ca80c880270134014960724f2000cadf8013036e1fe42d88595015202ec3ad945f009a0af402782c3056e00a400183c702c6436c74f91531c821cac3058115003644f2009d5bf002601341ee800b009e0adc001805d012e05740b380bf18d206f455e40bf828a46948d086c921f1025e005805d009a00a4b0380032b7e40942c981950eb64f3c00983dd057a013c15b83cf294e328c0a1854f0ae231a455e84db192e3b0c06b4013809a00a4001889d009a0af40449279001600a405f8269012e0e4c0098401036e024c2ca80c9aa7e0602009c04d057a0224014800b04d2025c91d805d05860adc00195bf11524ce405d841a8017013415e804f056e00a400e800300c2002c2d481a10782004c3c187090b0e02fe1e6816b2d9d004e0058061034202fc05d80a9003a000c00985e28037) (ReplayFast.packedGroup 6 0x367a05ec0030082023c01a876d0d8601a40ea81090976012405e87e910d60344057916b248245c2057c657015d03460018d9f1b3234ac065c657034902f600185f72812579c695404980060e846ab900500924002020c003011e00d4048846f00d201041d09009200a1374027870108b6032480080b7868a4312020c00300b6023c01a80910d8601a405b8705027a45ec0ea8e4f0cae0424af1850b20f6010427f40b78006016c108808f006a02443b686c300d202dc8b5916d0cae186438080c903aa391c084940909761fa443586a2816f000c02d808f006a024423780b70e0203240ea80bb021202f402740c98b5257b46e39681025e15e4227848d02ee0edc3bf93d4816f000c361806922f61c1c32b81a51c9e57b415c8dc72d0204bc4198579093e19140bb89270a7e4ed2047c003006a024403486b50dde1bac37890e9201201348b9916d20be49046d095ed00b604240ea4035800607cc0018021006a0784096809f01221db43618069017e023c05b810b2baa12ec0288f910006195c30c80870d4635f44bb888c816f000c0f08021050e4f3ca1c8091025a027c01483a4815f18643514035800600d40c4812d013e00840488069016e02ba05fd5ed2d0202f624f8286816f000c35a90e92bda556c82f903d1f76359402886ed00fe049482c4035800600840488035015a02be02c96152eb64f3ca1c405980063cca01ac003025a0244097846f013e00a401082750eda01a404785f7015a00d48728d7d0d760e141e586de806b000c2fb86c3015e367c17a808701522db44f48a87006a016427d815d02d102be00186c300aa021c7c840ad800607ca047c0030eda1b0c8048fdb1aae015404390050dda1e047ff8ffd024a0bc407940878cae023a01ac0031b3e34dc32b8619006a021c35240ab80062c0a054c6570c321a0443886a48147000cb5540018d4a0004043c0871119025e001917b1d56417c02bc0572b510246001809703e60242050c0031f29024e0018fdb21c251746be40918006024c04b80210122030405a85a9014206dc92b82868143000c04980970042024404f80c1032e02d41d486c300d2042c1438003005208bc2d4876d0cd60c5c2ca852100a239c47c88f872b520ff410e8f32813f000c3b48020812f02441a0876900060d04012834b01260244237876d0d860e7c37782770e020e741af8331000618540348657045e1d941a184bd1ede1a8c44688790fe6116c232845f2f4a0a4c12790568127000c048846f0d6a024c49a809706960d04012873b05b65e943b4839f068609dc38092d90076000c1af80690526518408d8318812f000c0498091004202d404b86b5050e49e433597a309ae156422b878500e61bfc137827307365bc204bc003004202d449a86b50b5200ec3d48029050e49e433597a30a9e156422b80732646027c26686648127000c0498341004200a404880b10d6a4f3c93c80971b8e4eac041826f0dfe40943c440978006024c1a0802124f24f3c2d481b70b29024e001809101621ad425d822f0eda1b0c034868d073a00841cf86570e0a1c041af83310c2a1a8c44688790fe61194149803b01c50246001812d00360d02047c2f5019d022600183cb1c66412c6c59129224e08ec09084ad13e101de0068798800b0bd49268339000a041c405406980063e3a030cc472b26310a027c077069e27c42808b94809b000c1cf86850555012600184650d96137415c82bb1be20d14801812124aa141c42a8884808b000c7c640438006011430e85cb05120b5a01fc00303b100be0018ed0804b000c00d8013004a2e7c6e740258006006c3d882db005e004c1a8822f004a1c1438086ef007e1b0c02380430076124476988a7049a1da419f833106be0a4c23282e50c2a18f443a886b2f5e0b44517836b0092046c25d94fd068501265f283e706160c143518657206500fe2de80ff005e0ecc2d6801b0f1e062c01f8a770c0201340248003009e1c140c3404f80061da41af404d805e321459a87310eaa2fd2024c02f0f1e16b407f803f076629dc0c584e509ee01242dc8c8b2cf24e8a024d3cd166500fe3c780dd18be0f5433f8836805f0034012c0030589006e001833c8033000c6e740138006061a004c009217e0ac470c400b8006338a004c29905cd000e0058009003203140098019018a00240148003083e006a001c003014200fc0044003803200240148003017e0a3c86d4019801200a400c80930099006e04880b680330024001801b0032107c720401b81120022009c3250031002600481c7000637a400480a30006004c2978fb48027000c7cf80030012071c005808f0036122c01285f5095e004c21e80ad1ea1004e0018009038e002c00d81670026009c00c802508c600bc85c969f212500be25792130f7e20ac4444013800600240e3800b011e006c24580250146004c6bc8ccf1b72357c056852f0bee36a40a0843d052a116c6ca822f241214b46d990070179006e00980031a9a000c54082c9265e2a0401280090146002c0018fb51ea214bc056801b1f3d009604780d08013004c00580031502013c03482c9001201240128db5217e43f483680a905d208dc02a87bf0f761e9c3fd85c5043100960248009014601845408069015e0b2416a804f0016000c04b87f706265b7c01780250e3202ac08f80c91a06)) (q (ReplayFast.packedGroup 6 0xc75240bf8006370205ec003213d02de0019098816b000c74540af80063d12056c003213502a600190a08147000c83b409f800635b204ec0031a61025e0018e708127000c7274091800645b2047c00322e50226001905e810f000c897407f80063682032c0031d55017e00190e680b7000c8ae4029854601a2006c00d000600a41eb8f9480af0a9c1ed4009800600240a5405180063e2a026c00329d10126377864e8083000c0e84031800614da010c99908de16b407f80a701ba18ea000c46f0eda01a40488041009a02843c88031015a000c23780690eda0244020804d01421e44018812d013e1b0c02485f700423aa47498d310cae08f400095e71d0e1fa4435805113d21a9450a86150dfe3a92028c00300a2034c4f689f701362742028c0031daa0bb2010c00308de0244020804d01421e44034876d00620124096809f0042367c8728053047a0464079807f13da27cc17b92588043000c034846f0122010402680a10f221db401880490bee04b404f80210d86195c028870b29ea015caf387e90fd621ac40494450126438422d8615299a147a02bc0031afa0bec02b405180061e443b6803100921b0c37f8a1500a235f46cc82fb142627a426c80ab08ae5862028c657016a014c028888301e601fc4f689f713e6166c17d830f0ada4a02028c003047a02ac867962f24761d0c039404980063f6c73f8d57200a046417d89e91432283ca7a80ab013658bc76a89d48063000c361963d0dde09dc1a88051074239fc8028031097a01247e3405180060d4402d80511b3e34c46cc86570c2a00c425e8d6d0d460ae444580fd1a55014600183510482481c3f8885b00a23aa475184650fe50146001824106a2014c02f805122d5017e1a892070fe2216c3d687e910d6090418886570c2a49543f986a50d46166c233830f01da27b494089f280b7000c2fb8ea522e2459c32b803121360ae472480cd095a53ca028c11b024501360488087000601440268041012211bc3b6806920be3eec743879100b640f411f905b0dd21bfc032905d1426416202dc00320be1b0cb1e86ef04ee0d4482d905d20b2185432b8031097a40c435182b9111603f46ff405180060134020809108de1db4361806900b6017c377879104ee01440438e8720ba41640448031057240c2043c5a92c3a587c3a18629010e591c04e40878ae6532a02fc0030b52417cb05961d00be587ca08878b0e0e1d0c31483ab07360e8c2af8eeb033e209202dc00308de04b404f8029009a010404880ad00b63a1c043903c80b7000c02d4087800601bc02b82fb20ba016e951826480af2db44f48b6916de047404d975f15e62184a2f8ed5262224dc543404d800601043b686c300d2016c026812d013e02b4051800100ae3e42000c0031d523a4c32b8619010e0bd4000404d80060844020876d0d8601a404780a920123aac04b91730de2013430b916d1af6393ca4c8a3f214102a6001808f04220104048846f0eda1b0c03486ef0f2209dc02880a90c2e028c0578ea922d635ec1b882b9147e427a057c0030cae015c75181a51b820ae4745830116da27a428088508147000c73f80572009016e02d808f01461bbc001846f011e028c02080910eda1b0c0348051005209dc0548235074239fc8028031022e3f1c15c8df08153000c752917122ce045c0188e490572426a051c0030179023e001804101221db436180690e021c0c375917b1d5645b402881170062038a02dc05b011e1ba4001805b011e1bfc096809f042201043b686c300d201940518fdb104e439486f85f7015212a424290dc8147000c1188e7f200a284c7ff408f80063ef48734065800604b401d83a900820244051819c80b7000cad890e104624002020c00301220104032821100b604b401081e1017e02aa02dc0030082019405782110122014401480c300b603248f68701011e3fc40ea93cf016e49c2064c003201244bc11a944722e63bfc1bf917d24ce444a061c003042251cc3809599201102be00182110d6a02bc37786eb017b4fdc80440af800602ba032c0030082024403286b521d2417c37780af825a57b40554065800601040488065025a00840f080bf0156187ca7a406580060104048805100ca00a48f68701011e075405d93cf015e000c01494731fe2337405bd4390789023e0018701019202f4a394041800602443618069006a023c0288029008201948f68701016e032405e8fbb20ba416482d8d6508ca517205ec0b12c2a493c3f295732b8a163ca1c40b7800601a40ea93cf011202beb0a94392eb502260018fbb20ba41640658dfe80cb000c82f961500ca1fe4aea927103a9014600183510f220b12020c003011e00d4237876d0d8601a4020805109ba1c1438183a122f636848b989730fd21fc4435885b015e4d94061405180060104047803501221db4361806901ea1c0406b80bd0cae0144067830101120e846ab90011f8e119415c80b68113000c32b80cf060202246b682b901a1022600185f70cae033c1808029042225cc35d88830fd20e1443580af020e426415c80892b3654a2083c4e509be08ca07ac003201245ec8b68da10cae4bfc0d280e3a1420ae472740bd8006010404780350eda1b0c03480bd2ab60ae425d80d7015e223444587a70ffa2cec84c8fc7213649046b640d7800640148b591712482) (q (ReplayFast.packedGroup 6 0xac37c8247058e02bc01d80450be24eb43f487f1248621ac42d886700b24c0c0a586cd05de57fca7291c8807700fc0ee80cd004200bc06581cb0df2091c16380af01c202ac16c8141067605dc10087e90c364a7c0a5863500b100be01f81dd019a008401786f30076025c08e962d00a100ee379803b04925482017c02f007e036c03d80a5033603e4a0a402f807e036c0bb82d90282077406681c508b64c240ee87a9005d036e022803b05b205040ee80cd00424ffcae8845b08fe02bc028820b108e047402c809703ee080ca90403f842a037c017803f252e004a01fc0df01b60da2017c03f005d07460be8355016902ae16c80ab253e074210ac0d501be090437d827f038d083e231817a83bb08cc16941c5828208fc022419b80a205dc22f804481ff083c07f415b82c605a4231815a833303440b684630335000e248800300f5029e28c807a8117022c11986671bc204fc09d849100f6029c0cc84611f39066604582331bc204fc7d040a7811608cc6f0813b1a91022e1658de0804308ac51c81c5045628e4045822b0136008421a89e6804308ac12f8253014e0f4cbaa802114d25d541e9859913564782010c1b70b5600842b7821514d9029e053822d07a60774513859904b228ac0cc8a0b23c10966053825f045906a61e981a883bb029c11683d311b203e40f880eb04b226fc1ee815d179228aa0d4c1a90141029e51c92cb014e3b6c1ee81dd0389097e0458a3884bb113c03d40738d1a01cc13e9752838b28d4010808b00ee16f2045c01d04060f4c0e292cb0e9901f60b38573011601f210acbbd042a297212cc1f10456019c1ee8a3911822762059c57500f5019e07583f90b4a15bc2de877d0efe02cc0334255891e01ea129c1e1137d093e1ea831480db03e4036405d8e161a540de400d801a0172030c00d00c10636006818c821f0034087424d801a0c5a053c00d014d092e0068606849300342a04247801a0c8a121c00d07ed03ee00680fa84830034aba423d801a215a11cc00d0b7108de0069710846700341a84231801a0d62116c00d143d08ae0068a2c845300346224227801a1e82111c00d1895087e0068964843700344b04219801a304a109c00d188507fe0068ab28387003462341c1801a258a0d4c00d0f3d0696006840082c300345f14159801a2c8a0aac00d189904f60068c48826700341e34109a492068a026c00d0f35012e09e9249009a070c08481a502b204cc006804b0446055400e951f06ca5ebc2ed871d02c25cdc204943082b316342c98158834b4924084804b034a173422441a5a4920424a8f804c82b307040ff413da49214bc0918159034904260d4810902820dfc09e41a983523c9c1be8eb483530dec1bc8eca804b55ec01240438026010c00a406d801a01b209bc00d06a20ad207fc1ed0df2000a03dcbe5001a089c55a81a900f604dc07f8c512e4221a4411822b043606a409b8fed2596305207fd33101fd04de09b8b2480f701ec62941bfa80e0f54109407b801a087c10c821b044e2ad40df807b17ca313c8ed8c50837f089c55a8137164a25a410c821b045231441fc80eb18aa0cdc0ae856d07ba06fa114c227156a086c5178219237a21a441192f517c907ae06280d901c227d407281ea844f04dc0f08b24844b4d049f441e5803a079210cc219182904de10c821b026e026c6154137801a074c10d83e104320ff41e9813684430f944ba421f8d86086c1ea8679280e01a210cc219035306a462b42198436315404d92cb1649085633b80688353003410c82150eda06a210ac00d0456003410c876d0429086610d80dd0432315210ec3ef2e41086e0068c40843310d4628401f863a007a10bc00d06ad08563ce80a0842719fc034420f8de61bd41074211830212bc07e420f830601fc230809083d706dc0f5420d801a0d4a0a4c00d078902ee1e980a080af0f4c92c4031aa5e1fca014c0310176015c014814880af015c8bb40bb80be015c87e403f85b200fa041c0bb0105000e00194608417000c36b40238006008a01ec003007900560018014835b000c0d6420980060e72008c0030021081600183a08407000c199407d800601f20ffc00304cd07e6001829283e7000c50a41ef8006345a0f6c00327b5079e001838a83cb000c31841e180060e420ecc00304f1075e001959683ab000c70f41d1800653d20e7c00326190736001959a81a7000c06941cb800653fa0e4c00329b1071e0019380838b000c81741c3800627aa0dec00305c506e600188ca825b000c09641a7800654da0d2c0031ed5068e00182248343000c96d419f800637fa0cec0031c91066e001905a832f000c80041958006390a0c8c0031c89062e0018ea0830f000c8ac4183800645920c0c0031b2d05f6001909682f7000c86e417780063e220b9c00322c105b6001905682d7000c8af41698006458a0b2c00322d5058e0018d9e82b7000c8b84153800639320a8c00322f5053e0018ea88297000c7c84149800640220a2c0031f8d050e00181d48283000c78c413d80063b0209bc0031f0d04ce00181cc825f000c0e741238006072a08bc00322cd04560018d9a821b000c870410b800644b2084c0031f25041e001905881fb000c69540f580063762079c0031b31038e0018e8681a3000c6b240cd80063d5a065c0031a8903260018d7c8187) (ReplayFast.packedGroup 6 0x1ea015c67502a9009e3e281fe804b089c05d402383ce008200dc07b0a2e008200cc51500f5005e27289dc802b16b462f8101166208e46394011828e0082006cf1f053e3d72000c3d10001002e284807a8013093407d400581723072001c34700061bec002800b068e0d3434c8347000a02ac0014005a4e6000c37d8347069a1bbc3808705026200fc00286670031001600680c5092201ec0088009057e00140454011801a124403d80c5002a0afc0458afb0536004200ac49100f60d9c00882ad01d100466d5918880130024232845f1ab20ab46d3400980120ab4808901f1ab60d5474040099b5e11848c6400588ca117c6d3829b1ae1000e1a381e50006069407d83d700b5000e1a3834d000a1d1c1eb8002800b05241eb80868007000409d80091ace10ba000c04b000a004400a920f000604fc10b8005002a0044025920f000604fc0008232802b001400880152932005c37581c70bfa1f3a00bc005002200540258003027e1bc410b4015800a00440258017000604fc00a9297042e009456e4017800a005c0528216802f00140088131027e005400d822f04a24a5c0348017013a058c36380f2802f00540028011027e006c56e8655252e01a4128822f0262012c0a5801702d6062c0b686c71edd006e01f80a0802f01a4098813f00a20d5404b4015802e00540028217002a57bc008401782820044002806904120a5c0548017027e0bca00bc069052e0014025801103f202a400180b70e02074409882168023004400b94068023004400d40178022001400a80170e0a01d200bc011002a001402580030e0201d200ac04b002e0012008c04b000a005400880178dfa1bdc00140118096001400880170e9e000a00bc4dd000a0c440fe80150ce2008c15988051126032c00b819f00aa012c0c8802d022204e405f8027033a0174231823b01021ed492195fb0db5008e00280cb002e0054011810f009600140018609042e044409c818b0186038c34587a3093a02d4180814e8047032c00a8609002e012c011802b000600bc3d1805900620c3417f80bc8063044c3b181ee805f012c019402b802a009e0878004804756e400ac0cb002e012c00a800500d2000c01180a1006600ac0c8816d02e6085c11d8055004e01ec08881390a1a1d8c018818b061205a40248186805701ec10b81110272143401591f3105e1ee401780c301c608eca9c402fa3e620bc3dc979d045e0832015c02d017e06740cf8053047604d4018830902a601240ca40238096005400180050de21c1403480170196013c0698183011e024c0448151018e1fca00ac005014a00540024017800a488c0e38005048a012c106869f0dfa000a00ac25b04190006117824504ae096c00080868023085c002c043002200549ff8047280e008c00b80051dba1bcc324869b005100160088043002a4ffc28c8004802f1554229852104c100560218011002e57bc00b8043002203fc03d85192dde0054a8c80031a1600a200bc0170086004400294070085001637c8004802f008402880cb024a033200ac0032a321a6a008c0150056068c00b922b002e01ec0158035002200e401d84630079005e01780170a32501a017c02f006b00ac01a9406807b03f4147809e80770644147817c806b1bcc0f4402f80060424015d4070056005c01780350a3201ec014922b01fd00d60a386950e1900be01580170df200ba015c663002e1d640a386f50edd005e0108015039e1d6401e401381f22af2002c02100be01fc0148119074e0192000c001000a004c3828519007e00d4137401380021be43768705002e004c0a08059019606e4022802b0075005e00080170a2a00d603d922b0067032c022846302ed005e0008705000a1be403486ed0d861c3c019845b006a01640dc8017029500e6064820f021900d606480d1022a027c2f58291007100ce03d922b0a3e06640ad84bb0cae072401980c9013e0bd4973881905225eea019c6a7283e0c04051400580021be403486ed0e0a04b401a80050042032c01980cc802f195c02a8017019d00ce08f80f4802f1db402640058d86044428c922b00f606640ad8017019203f40c082110066001200bc05500da043400b817a80db0bd491b94e080bb064400b819c806b000437c8705002900be0a3875900b90006000802f029a000c01f826f2456026406f402f8002000c01081f303aa011c058802f03ea48acac485712ef61252017c001004207cc0ea92ad04de00bc01a804c80031bbc37d80af028a08cc034800108b604740a28233004201a403680590242020c0a982cb01ad020e09080830116065c0ce802b1d760ae43f486350159020e92080da80db08cc361810702ca045c2f587f30c7e21dc05b87eb026e25cc102404f811e01fc11d80888003051400085bf012100060cd814528ee08cc377800105724ab402780f303ae2842000c6ef000648ac0a280ef000201a43618143009a210c0d5806d0182020c04e419b8006011c0e6802081df1bec0778091809e02420a2c00300960d0208ec0d1022a058c07987f3218a21d4256863501fa0ae404f40db839a17ac16582b901ae21bc0a240d3809607b2057c34d068e000c333803f01571bec00d409d81a2058c07995090139029638080a08077015430b82352a9100be01f81dd05b200840668141005e034c05580cb0396)))) (q (q (ReplayFast.packedGroup 6 0x3bf43a587330e5e5012006c223002a004c0058005005e00dc9ee8861262200ac00d800d0425006e00e801b0d261ad426182288037007409181b10b264c6c1ee95e48033088c00a801300160014017803727ba217c3938038801b088c00a801300160014017803727ba2184988885f00560104062883d0b32011433f80190086005400982230016001401780370b324f7442f883d10c24c440158041018a011433f80190d6a000c00e816f10ba35fc00d84f300723e8c006872119e5006e0e9825d0042134c072858f0012076a00cc22900c24e4a009c013006e088c00a80190059004e00e822304321cd400a859d0b5a4f742cc885d10c22f14009886d26220574995958d08ba4e5438980050076009ca29858108ca05642a8931b19e2048c1ee86ed27f100660e0804e802f1e3c00b4013803a15b4630801310c1005e00c8254802b00740148015006e5c844348823004600eca3780230076074c00e8029002a00dcb90886110da005c1e98129043a26144c0831d07d9005e011801d0052005401b972110d2208c026801b000a31cc00b834117de4dac5be40178076001400e972118ba13ec4bc897d10d2208c430883510ba4b7c422856717de2e5c00b831d26d64ba4ba48c6521e6151439b87390d3a11ac018402380520054011803312f200744be8179165d00ce00e80372e42217496f809b084e2c2a00ac0290036001400e81890356037400a4029803600141118029005f16b40d5802d80660562014c22302aa00742b68a8b006d009e01b85990446007401d800302b2555405088611ece4c440158041008a00f41538029051a3ec40818f50804b087401b401b8036088c11b8155003a084c33b859b0e4e42f4094401b8d8601dc05d400b8d8600bc0128027005e002c04d8c5c801700b405980270b5a021433b801b0b76002c632884d17dd00b6013802f0b3619dc01685ad010a0074028801d00960e22016c027005e16b404286c3037e00740b78045071206c45f38bee804f00bc0138b2f00aa012402d86c3005a0102024c02f0d86009c59381bf165e015448787430b52016402d8b0b1f322ca402e80b30016097402f80e101b2012202fc12f0b2206ec2af84d5030a041202ec01d293e4dda02dc01d02ba0f4c39380f72a99016619a801d165e15b43618037044e014c1c78f671f6201041ea82d280ab19dc017802701362c9a029c01d0ada31841e4886080a303145f784fd07ca03c488f404b83622fbc1f285f280931d0c2d4817e805f088c0138159005e00ce0428212805f0074111856d004e056436185ad0b32089c2d98861262200ac09181b10b2600cc98d402b89260072013c7430eda1b0c1c2801d070e00ec1fd81f1047a00dc11386930ace318428292a510c61d6c44b8a03004e0c8419a8160804f00ec1c2876d070e0fec0f880370a0a0c9caf88693036e1b0c00e81eb0db604bc33881bd0286547c025802e8037006c956401f807e16fa00ec01d003d008e0158b30803b0074101401f957e07fc00f8037013629d401d93dd10d2208c0ff83d311a2104200fc01f000a16b40d5808c8043097401084d8803f1b0c0ff83d3003e009cace8ab70cee01a401195590266042a013c1ff07a62adc0ff8027066a2b040248d26804f00ec013404991ee07fc1ee83e903e229d200fc037003e07fa011c1ff11ee2afc00f8037156e021453a83fb03e1007e1e9859929aa007c01d8a75088e007c1e985990046103441092fb0b69008e18f8a9c803f0074011400f87a6003c0f08049157e00dc00780490076007c54e4049806e12d41c288cf00ad003e01b800f009229d41d68b2f121a24449ee886910463fb41f64049801e00dca69815f157d003e1c2801d02ce15cc03e81a1001e01040a4859302e900de63581c3006e306c0248abb102e14a49854049806e306c0e18f2f00a100de0248037038631ac02a83b116562fac29d970b103e21b402940558092070c55d803717d6251c9658b2a80a75b442c4404980922aec6358c6d031a4faa024c04900a307845954049806e070c63683d3080d00de01d8af6800f0f8419a840f103635fcba180e71026063c40e883d0a524d4c0da81b30b0a15fc0d889ad006e0b04038811b0226317425b84b30bea10cc003403782ba04bc0628c5d09fa12dc25985f5086600dc0034001800a01241f0800100a205740208123008a06c4195935280a30144a82938703624c441c4881f2d7e0112028c5610ad6006c2dd40018002081c024c00100762cac0028b270b3619dc956801b0ad60f4c7eb8b2e805b00ec02281bf164d004e01694528003000401d92ed00ad00062b38171000a46f44309311032601bc0008005066a141411292ed000a141419a822507be0f74009894903d5004e0028171035e05742e74005800a004c0d4813c800b04f402481d3000a025405d4005800a0122025c2450691001655e801318d2069c965815d0009004e009804b009201440db80eb07f24b242df815d018a154c05984dd03c603940ef4051803a01dc024804f80ce07c2025c03b0093112c09e402f822208c2010c02f0041011e0538020808b037c01040438a26008201fc51b004100f606a80208077079401040038006008201cc59b288100d61258226801b00340284033848603ea007c00f035900c6285807a805f143403d402d8ae2) (ReplayFast.packedGroup 4 0x2401b800b8036004c0018b2f001a0f9400e8c5d002a210c00b81fb18c900260098003165e00341f2801d02de317400a859700d65554632885d1afe08840ed80e50016009c00286b50086135a001c00d0136007400680130042005400c8005006e014c013856d18c221a4411885d108a16645938b0b049e008c0148b2909c200ac0018045008e0024349952d28b203942a38c3d002100ae18e80ed07d60102004c013003a003401080370ada318443488231616093c02980451b960022014c25d006252ba013c5910245008e00a8019000a004c00e800d004200dc2b68c6110d2208c585824f10ba21142cc8b2708321f5c57a81d900462ca40ab86b50a4a00260048056804713cc2b18bd505f60c3c112402180320014009800d01362c9c006801510862ca4585890f0f1e005c00e80231092213c0108e3710460f7457a824f03b21902011cbd523ee4dc40728693007e15ea010c84f1046103c18e801e8037001400cc00b0029004e9658014801b00541118013003a002c002802f006e4f7443083c9002a004c0068159064e0fec111800b000a00bc3a18213003203146e592a5006a545c03981bc8033088c00a8013001600140178037001a056401d84fb064e03949ee88690fa22184436821b043e007400c8127151a19cc33e80790e4e)) (q (ReplayFast.packedGroup 3 0x32000c00d000600140008b1b00760cd400e800d0006254c00a804f004900060028007001a00742b681710e6a000419a800902ba016c9a487611199002600e800d000e003c0008005066a506c0598009001613f4593400b800e003400e800f066a506c059800928a614d4299883f11725c3c593400987f203ac06285bb02ba137498e87d926221f3440f812b0ee6103a003c003001a00544bd8c1f001e001c0278b2e800f00340018c1f000e003400e8003183e003c00a884318ca005c275878f003d001e00e80050002001c00e400380062fbc005801300062cbc0068bef07ca00240ae801d1e9a00da004c00317de) (q (ReplayFast.packedGroup 1 0x3400380150002000c00781ab1086005c3c78b271652007c03c94130e42018a001c00100062c6c006803b0006001418e8bda800b06ac01b801d043a) (ReplayFast.packedGroup 0 0xd0002026c0034001803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32703 : (runProg 6 (evenMask 217) (s32703,get4 s32703 0) p32703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s32703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,Z7456,(R u1 Z3 1)⟩,⟨Z906,(R Z4805 u102 102),Z906,Z906⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5562 u87 87) u102 102),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),Z6952,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z164,Z3811,(R Z7578 u28 28),Z164⟩,⟨(R (R Z1090 u87 87) u93 93),Z4933,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1877,(R Z5763 u102 102),Z1877,Z1877⟩,⟨Z2757,Z7077,Z2757,Z2757⟩⟩,⟨⟨Z341,Z4104,(R Z7686 u64 64),Z341⟩,⟨Z1161,(R Z5214 u102 102),Z1161,Z1161⟩,⟨Z2067,(R Z6364 u28 28),Z2067,Z2067⟩,⟨Z2884,(R Z7271 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4549 u29 29) u93 93),(R Z7811 u64 64),(R u107 Z556 107)⟩,⟨(R (R u26 Z1328 26) u28 28),Z5373,(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u45 Z2308 45),Z6823,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3246,(R (R (R Z7359 u16 16) u28 28) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7482 u64 64),(R u65 Z31 65)⟩,⟨Z972,Z4840,Z972,Z972⟩,⟨Z1664,(R (R Z5662 u29 29) u93 93),Z1664,Z1664⟩,⟨(R u113 Z2605 113),Z6975,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z190,Z3858,(R Z7604 u64 64),Z190⟩,⟨Z1107,(R Z4970 u87 87),Z1107,Z1107⟩,⟨(R u109 Z1931 109),Z5807,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2807,Z7138,Z2807,Z2807⟩⟩,⟨⟨Z366,(R Z4244 u124 124),(R Z7731 u64 64),Z366⟩,⟨Z1211,Z5257,Z1211,Z1211⟩,⟨(R Z2098 u102 102),Z6684,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2946,(R (R Z7302 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z607,(R Z4634 u102 102),(R Z7845 u64 64),Z607⟩,⟨Z1395,(R (R (R Z5420 u29 29) u87 87) u93 93),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6855 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7383 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,Z7510,(R u65 Z65 65)⟩,⟨Z1005,Z4861,Z1005,Z1005⟩,⟨(R Z1756 u42 42),(R (R Z5708 u29 29) u93 93),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2660,(R (R Z7000 u28 28) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7630,(R u65 Z239 65)⟩,⟨Z1128,(R (R Z5011 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2018,Z5865,Z2018,Z2018⟩,⟨(R Z2839 u87 87),(R (R Z7179 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z398,Z4336,(R Z7755 u28 28),Z398⟩,⟨Z1240,(R Z5277 u102 102),Z1240,Z1240⟩,⟨(R u43 Z2214 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R (R Z7321 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z702 78),Z4741,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1456,Z5476,Z1456,Z1456⟩,⟨(R Z2486 u80 80),Z6892,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3378,Z7411,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7545 u64 64),(R u65 Z118 65)⟩,⟨Z1031,Z4885,Z1031,Z1031⟩,⟨Z1850,(R (R Z5733 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z7033 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4012,Z7655,(R u78 Z290 78)⟩,⟨Z1144,(R (R Z5033 u102 102) u124 124),Z1144,Z1144⟩,⟨Z2051,(R (R Z6240 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2867,(R Z7217 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4513 u29 29) u93 93),Z7777,(R u106 Z489 106)⟩,⟨Z1270,(R (R Z5316 u29 29) u93 93),Z1270,Z1270⟩,⟨Z2242,Z6794,Z2242,Z2242⟩,⟨(R u62 Z3176 62),(R (R Z7339 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z767,Z4779,Z767,Z767⟩,⟨Z1578,(R Z5531 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2518 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7430,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R Z7460 u64 64),(R u65 Z19 65)⟩,⟨(R Z931 u90 90),Z4812,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5569 u87 87) u124 124),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2555 113),Z6959,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z174,Z3818,(R Z7588 u28 28),Z174⟩,⟨Z1095,(R (R Z4941 u29 29) u93 93),Z1095,Z1095⟩,⟨Z1881,Z5769,Z1881,Z1881⟩,⟨(R Z2782 u126 126),(R Z7097 u28 28),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z349 u87 87),Z4120,(R Z7692 u28 28),(R Z349 u87 87)⟩,⟨Z1165,Z5221,Z1165,Z1165⟩,⟨Z2080,Z6464,Z2080,Z2080⟩,⟨Z2888,(R Z7289 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z565,Z4556,Z7819,Z565⟩,⟨(R Z1381 u28 28),Z5381,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2312 45),(R Z6838 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3261,(R (R Z7363 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R Z7487 u64 64),(R u1 Z37 1)⟩,⟨(R Z985 u87 87),(R Z4846 u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1673,(R Z5672 u102 102),Z1673,Z1673⟩,⟨(R u113 Z2617 113),(R Z6981 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3862,(R Z7611 u64 64),Z194⟩,⟨Z1111,(R Z4978 u87 87),Z1111,Z1111⟩,⟨Z1955,(R Z5815 u124 124),Z1955,Z1955⟩,⟨Z2811,Z7142,Z2811,Z2811⟩⟩,⟨⟨Z376,Z4266,(R Z7736 u28 28),Z376⟩,⟨Z1215,(R (R Z5261 u29 29) u93 93),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6721 u28 28),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4646 u102 102),(R Z7850 u64 64),(R Z614 u80 80)⟩,⟨Z1400,(R (R Z5443 u29 29) u93 93),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6868 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3325,(R (R Z7389 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R Z7521 u64 64),(R u65 Z69 65)⟩,⟨Z1018,Z4867,Z1018,Z1018⟩,⟨(R Z1780 u102 102),(R (R Z5713 u29 29) u93 93),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2673,Z7004,Z2673,Z2673⟩⟩,⟨⟨(R Z268 u14 14),Z3884,Z7639,(R Z268 u14 14)⟩,⟨Z1132,Z5016,Z1132,Z1132⟩,⟨Z2025,Z5984,Z2025,Z2025⟩,⟨Z2844,(R (R Z7185 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z4378 u29 29) u87 87) u93 93),(R Z7760 u28 28),(R Z403 u80 80)⟩,⟨Z1244,Z5284,Z1244,Z1244⟩,⟨(R u43 Z2224 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3073 u64 64),(R (R Z7327 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4746,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5481 u102 102),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u113 Z2506 113),(R Z6907 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,Z7415,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7559,(R u65 Z128 65)⟩,⟨Z1035,Z4897,Z1035,Z1035⟩,⟨Z1858,(R (R Z5743 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,(R Z4039 u124 124),Z7665,Z308⟩,⟨Z1149,Z5047,Z1149,Z1149⟩,⟨Z2055,(R (R Z6252 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2871,(R Z7237 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4518 u29 29) u93 93),Z7783,(R u106 Z500 106)⟩,⟨(R Z1304 u90 90),(R Z5330 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2250 43),(R Z6805 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R (R Z7343 u16 16) u28 28) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4785 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1582,(R (R (R Z5535 u29 29) u87 87) u93 93),Z1582,Z1582⟩,⟨Z2522,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2522,Z2522⟩,⟨Z3488,Z7435,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7469,(R u65 Z23 65)⟩,⟨Z936,(R Z4817 u87 87),Z936,Z936⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5585 u87 87) u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2574,Z6964,Z2574,Z2574⟩⟩,⟨⟨Z179,Z3826,(R Z7595 u28 28),Z179⟩,⟨Z1099,(R (R Z4955 u29 29) u93 93),Z1099,Z1099⟩,⟨Z1886,Z5782,Z1886,Z1886⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7108 u28 28),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z353,(R (R Z4211 u29 29) u93 93),Z7703,Z353⟩,⟨Z1201,(R (R Z5227 u87 87) u102 102),Z1201,Z1201⟩,⟨Z2084,(R Z6532 u64 64),Z2084,Z2084⟩,⟨Z2893,(R (R Z7294 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z589 u28 28),Z4576,(R Z7831 u64 64),(R Z589 u28 28)⟩,⟨(R Z1385 u28 28),(R Z5387 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),(R Z6843 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3299,(R (R Z7367 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,Z7492,(R u1 Z41 1)⟩,⟨Z990,(R (R (R Z4851 u29 29) u93 93) u102 102),Z990,Z990⟩,⟨(R Z1677 u80 80),(R (R Z5684 u102 102) u124 124),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2642,(R Z6991 u64 64),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7619,(R u65 Z221 65)⟩,⟨Z1115,Z5001,Z1115,Z1115⟩,⟨Z1964,(R Z5828 u102 102),Z1964,Z1964⟩,⟨Z2818,Z7170,Z2818,Z2818⟩⟩,⟨⟨Z382,Z4310,(R (R Z7747 u28 28) u64 64),Z382⟩,⟨Z1219,(R (R Z5267 u29 29) u93 93),Z1219,Z1219⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u110 110),Z6739,(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R u106 (R Z2202 u105 105) 106) u110 110)⟩,⟨(R u43 Z3005 43),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨Z1408,(R (R (R Z5456 u29 29) u93 93) u102 102),Z1408,Z1408⟩,⟨(R Z2457 u16 16),Z6876,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3337,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7526 u28 28),Z88⟩,⟨Z1022,(R Z4873 u124 124),Z1022,Z1022⟩,⟨(R u107 Z1818 107),(R (R Z5720 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2679 u124 124),(R Z7015 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),Z3976,(R Z7645 u28 28),(R Z272 u14 14)⟩,⟨Z1136,(R Z5021 u102 102),Z1136,Z1136⟩,⟨Z2038,(R (R Z6040 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2852,Z7190,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4410 u87 87) u124 124),(R Z7764 u28 28),(R u65 Z434 65)⟩,⟨(R Z1248 u87 87),(R (R Z5289 u102 102) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2229 107),Z6780,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4768,(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u26 Z1530 26),(R Z5487 u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2510 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,Z7420,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R Z7566 u64 64),Z152⟩,⟨Z1040,Z4922,Z1040,Z1040⟩,⟨Z1864,(R (R Z5749 u29 29) u93 93),Z1864,Z1864⟩,⟨Z2734,(R (R Z7059 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z320,Z4056,Z7673,Z320⟩,⟨Z1153,(R Z5055 u124 124),Z1153,Z1153⟩,⟨Z2059,(R (R Z6269 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2876,(R Z7247 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4534 u29 29) u93 93),Z7788,(R u43 Z522 43)⟩,⟨(R u26 Z1314 26),(R (R Z5352 u29 29) u93 93),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6811,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R Z3234 u64 64),(R (R Z7351 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4791 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1592,(R (R (R Z5541 u29 29) u87 87) u93 93),Z1592,Z1592⟩,⟨(R u49 Z2526 49),Z6937,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,(R Z7444 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7476,(R u65 Z27 65)⟩,⟨Z959,(R (R Z4823 u87 87) u124 124),Z959,Z959⟩,⟨Z1656,(R (R Z5656 u29 29) u93 93),Z1656,Z1656⟩,⟨(R u49 Z2588 49),(R Z6970 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z186,Z3830,Z7599,Z186⟩,⟨Z1103,(R Z4963 u124 124),Z1103,Z1103⟩,⟨Z1890,(R Z5791 u102 102),Z1890,Z1890⟩,⟨Z2797,(R Z7130 u28 28),Z2797,Z2797⟩⟩,⟨⟨Z359,(R Z4224 u102 102),Z7724,Z359⟩,⟨Z1206,(R (R Z5232 u87 87) u124 124),Z1206,Z1206⟩,⟨Z2094,(R Z6556 u28 28),Z2094,Z2094⟩,⟨(R u113 Z2928 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4606,(R Z7839 u64 64),Z594⟩,⟨Z1390,(R (R Z5394 u102 102) u124 124),Z1390,Z1390⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6850,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7373 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,Z7501,(R u1 Z45 1)⟩,⟨Z996,(R (R (R Z4856 u29 29) u93 93) u124 124),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5698,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,(R Z6996 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z231 65),Z3876,(R Z7626 u64 64),(R u65 Z231 65)⟩,⟨Z1124,(R (R Z5005 u29 29) u93 93),Z1124,Z1124⟩,⟨Z1969,(R (R Z5836 u102 102) u124 124),Z1969,Z1969⟩,⟨(R Z2835 u87 87),(R (R Z7175 u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z389,(R (R Z4326 u29 29) u93 93),(R Z7751 u28 28),Z389⟩,⟨Z1224,Z5272,Z1224,Z1224⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R Z6763 u64 64),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨(R u43 Z3016 43),(R (R Z7317 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4736,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1412,(R (R (R Z5461 u29 29) u93 93) u124 124),Z1412,Z1412⟩,⟨(R Z2482 u110 110),(R Z6883 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3359,(R Z7401 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z7533,(R u1 Z102 1)⟩,⟨Z1027,(R Z4879 u102 102),Z1027,Z1027⟩,⟨Z1833,(R (R (R Z5727 u29 29) u93 93) u102 102),Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z7028,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4002,(R Z7650 u28 28),(R u78 Z281 78)⟩,⟨Z1140,Z5028,Z1140,Z1140⟩,⟨Z2047,(R (R Z6172 u16 16) u80 80),Z2047,Z2047⟩,⟨(R Z2861 u64 64),Z7198,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4498,Z7769,(R u65 Z449 65)⟩,⟨(R Z1252 u87 87),Z5306,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2238 107),Z6786,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7335 u16 16) u80 80),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4773 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1559 78),Z5505,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2514 113),(R (R Z6923 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3436,(R Z7424 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3795,Z7573,Z159⟩,⟨Z1065,Z4928,Z1065,Z1065⟩,⟨Z1870,Z5756,Z1870,Z1870⟩,⟨(R u62 Z2749 62),(R (R Z7065 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z330,(R (R Z4080 u29 29) u93 93),(R Z7681 u64 64),Z330⟩,⟨Z1157,Z5203,Z1157,Z1157⟩,⟨Z2063,(R Z6312 u28 28),Z2063,Z2063⟩,⟨Z2880,(R Z7255 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4541 u29 29) u93 93) u124 124),(R Z7793 u64 64),(R u107 Z547 107)⟩,⟨(R u26 Z1324 26),(R (R Z5368 u29 29) u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2277 107),(R Z6817 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3238,(R (R (R Z7355 u16 16) u28 28) u80 80),Z3238,Z3238⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4798,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1608,(R (R Z5548 u87 87) u124 124),Z1608,Z1608⟩,⟨(R u49 Z2531 49),(R Z6945 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R Z7451 u28 28),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,Z7457,(R u1 Z4 1)⟩,⟨Z921,Z4806,Z921,Z921⟩,⟨(R Z1623 u87 87),(R (R (R Z5563 u87 87) u102 102) u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2552 113),Z6954,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z3813,Z7583,Z165⟩,⟨(R Z1091 u87 87),(R Z4934 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1878,(R Z5764 u102 102),Z1878,Z1878⟩,⟨Z2764,Z7078,Z2764,Z2764⟩⟩,⟨⟨Z344,(R Z4110 u124 124),(R Z7687 u64 64),Z344⟩,⟨Z1162,Z5215,Z1162,Z1162⟩,⟨Z2068,(R Z6400 u64 64),Z2068,Z2068⟩,⟨Z2885,(R Z7282 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4550 u29 29) u93 93),Z7815,(R u107 Z557 107)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5377,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u45 Z2309 45),Z6824,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3252,(R (R (R Z7360 u16 16) u28 28) u80 80),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7483,(R u65 Z34 65)⟩,⟨Z982,(R Z4841 u102 102),Z982,Z982⟩,⟨Z1666,(R Z5664 u102 102),Z1666,Z1666⟩,⟨(R u113 Z2613 113),Z6977,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z191,Z3859,Z7607,Z191⟩,⟨Z1108,(R (R Z4971 u87 87) u102 102),Z1108,Z1108⟩,⟨(R u109 Z1936 109),Z5810,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2808,Z7139,Z2808,Z2808⟩⟩,⟨⟨Z369,Z4250,(R Z7732 u64 64),Z369⟩,⟨Z1212,(R (R Z5258 u29 29) u93 93),Z1212,Z1212⟩,⟨(R Z2099 u102 102),(R Z6708 u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u26 Z2950 26),(R (R Z7303 u16 16) u80 80),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z611,(R (R Z4637 u102 102) u124 124),Z7846,Z611⟩,⟨Z1397,(R Z5424 u87 87),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6860,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3317,(R (R Z7384 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7511 u64 64),(R u65 Z66 65)⟩,⟨Z1008,Z4863,Z1008,Z1008⟩,⟨(R u106 Z1771 106),(R (R (R Z5709 u29 29) u93 93) u102 102),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2661,Z7001,Z2661,Z2661⟩⟩,⟨⟨Z244,Z3881,(R Z7632 u64 64),Z244⟩,⟨Z1129,Z5012,Z1129,Z1129⟩,⟨Z2020,(R Z5867 u124 124),Z2020,Z2020⟩,⟨Z2840,(R (R Z7181 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z400 u80 80),Z4342,(R Z7756 u28 28),(R Z400 u80 80)⟩,⟨Z1241,Z5278,Z1241,Z1241⟩,⟨(R u43 Z2221 43),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 Z703 78),Z4742,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1460 u90 90),Z5477,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u49 Z2491 49),(R Z6900 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,Z7412,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,Z7547,(R u65 Z125 65)⟩,⟨Z1032,(R Z4886 u124 124),Z1032,Z1032⟩,⟨Z1853,(R (R Z5734 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R Z7036 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4016,Z7656,(R Z296 u102 102)⟩,⟨Z1145,(R Z5035 u102 102),Z1145,Z1145⟩,⟨Z2052,(R (R Z6244 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2868,Z7223,Z2868,Z2868⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (R Z4514 u29 29) u93 93),Z7779,(R u106 (R u78 Z492 78) 106)⟩,⟨Z1296,(R Z5324 u124 124),Z1296,Z1296⟩,⟨(R u43 Z2247 43),(R Z6796 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R Z7340 u16 16) u80 80),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4780,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1579,(R (R (R Z5532 u29 29) u87 87) u93 93),Z1579,Z1579⟩,⟨(R u113 Z2519 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,Z7432,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7464,(R u65 Z20 65)⟩,⟨Z932,(R Z4814 u87 87),Z932,Z932⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5577 u87 87),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z6960,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z175,Z3820,(R Z7590 u28 28),Z175⟩,⟨Z1096,Z4942,Z1096,Z1096⟩,⟨Z1882,(R Z5771 u124 124),Z1882,Z1882⟩,⟨(R Z2783 u102 102),Z7098,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z350 u87 87),Z4194,(R Z7693 u28 28),(R Z350 u87 87)⟩,⟨Z1166,(R (R (R Z5224 u29 29) u87 87) u93 93),Z1166,Z1166⟩,⟨Z2081,Z6476,Z2081,Z2081⟩,⟨Z2889,(R Z7291 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4558 u102 102),(R Z7822 u64 64),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),(R Z5382 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2320 109),(R Z6839 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3262,(R (R Z7364 u16 16) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7488 u64 64),(R u1 Z38 1)⟩,⟨Z986,Z4848,Z986,Z986⟩,⟨(R Z1674 u80 80),(R Z5677 u124 124),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2626,(R Z6982 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3863,Z7612,(R u1 Z195 1)⟩,⟨Z1112,(R (R Z4991 u29 29) u93 93),Z1112,Z1112⟩,⟨Z1956,(R Z5818 u102 102),Z1956,Z1956⟩,⟨Z2812,(R Z7144 u64 64),Z2812,Z2812⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4269 u29 29) u93 93),(R Z7737 u28 28),(R Z377 u16 16)⟩,⟨Z1216,(R (R Z5263 u29 29) u93 93),Z1216,Z1216⟩,⟨(R u106 Z2196 106),Z6722,(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7307 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z615,Z4694,(R Z7851 u64 64),Z615⟩,⟨Z1403,(R Z5446 u102 102),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6870,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3327,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R Z7522 u28 28),(R u65 Z70 65)⟩,⟨Z1019,(R Z4868 u102 102),Z1019,Z1019⟩,⟨Z1784,(R (R (R Z5714 u29 29) u93 93) u124 124),Z1784,Z1784⟩,⟨(R Z2675 u124 124),Z7005,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z269 u14 14),Z3885,Z7640,(R Z269 u14 14)⟩,⟨Z1133,Z5017,Z1133,Z1133⟩,⟨Z2026,(R Z5992 u28 28),Z2026,Z2026⟩,⟨Z2846,(R (R Z7186 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4380 u29 29) u87 87) u93 93),(R Z7761 u28 28),(R Z404 u80 80)⟩,⟨Z1245,(R Z5285 u102 102),Z1245,Z1245⟩,⟨(R u43 Z2225 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7328 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4747,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R Z1464 u124 124),(R Z5483 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2507 113),Z6913,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,Z7417,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7560 u64 64),(R u65 Z130 65)⟩,⟨Z1036,(R Z4898 u124 124),Z1036,Z1036⟩,⟨Z1859,(R (R (R Z5744 u29 29) u93 93) u124 124),Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,(R Z4040 u124 124),(R Z7666 u64 64),Z309⟩,⟨Z1150,(R Z5048 u124 124),Z1150,Z1150⟩,⟨Z2056,(R (R (R Z6256 u16 16) u28 28) u80 80),Z2056,Z2056⟩,⟨Z2873,(R Z7238 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R Z4520 u29 29) u93 93),Z7784,(R u106 (R u78 Z503 78) 106)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5331 u87 87),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2251 43),Z6806,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7344 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z776,(R (R Z4788 u29 29) u93 93),Z776,Z776⟩,⟨Z1589,(R (R (R Z5537 u29 29) u87 87) u93 93),Z1589,Z1589⟩,⟨(R u49 Z2523 49),Z6933,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,Z7440,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7473 u64 64),(R u65 Z24 65)⟩,⟨Z941,(R Z4819 u87 87),Z941,Z941⟩,⟨Z1652,(R (R Z5653 u29 29) u93 93),Z1652,Z1652⟩,⟨Z2575,Z6966,Z2575,Z2575⟩⟩,⟨⟨Z180,Z3827,(R (R Z7596 u28 28) u64 64),Z180⟩,⟨Z1100,(R Z4958 u102 102),Z1100,Z1100⟩,⟨Z1887,(R Z5783 u124 124),Z1887,Z1887⟩,⟨Z2787,Z7109,Z2787,Z2787⟩⟩,⟨⟨Z354,(R (R Z4212 u29 29) u93 93),(R Z7704 u64 64),Z354⟩,⟨Z1202,(R Z5228 u87 87),Z1202,Z1202⟩,⟨Z2085,(R Z6540 u28 28),Z2085,Z2085⟩,⟨Z2916,(R (R Z7295 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4578 u124 124),Z7833,(R (R Z590 u16 16) u28 28)⟩,⟨Z1387,Z5389,Z1387,Z1387⟩,⟨(R u109 Z2327 109),(R Z6844 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3300,(R (R Z7368 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,Z7497,(R u1 Z42 1)⟩,⟨Z992,(R (R Z4852 u29 29) u93 93),Z992,Z992⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5686 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2645,(R Z6992 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7622 u64 64),(R u65 Z225 65)⟩,⟨Z1121,(R (R Z5002 u29 29) u93 93),Z1121,Z1121⟩,⟨Z1965,(R Z5831 u102 102),Z1965,Z1965⟩,⟨Z2819,(R Z7172 u64 64),Z2819,Z2819⟩⟩,⟨⟨Z383,(R Z4314 u87 87),(R Z7748 u28 28),Z383⟩,⟨Z1220,Z5268,Z1220,Z1220⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u110 110),(R Z6747 u64 64),(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (R u106 (R Z2203 u105 105) 106) u110 110)⟩,⟨(R u43 Z3007 43),(R (R Z7311 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4710 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1409,(R (R Z5457 u29 29) u93 93),Z1409,Z1409⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6877 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3339,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7528 u28 28),(R u1 Z89 1)⟩,⟨Z1023,Z4875,Z1023,Z1023⟩,⟨(R u107 Z1819 107),(R (R Z5721 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2680 u124 124),Z7017,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z273 u14 14),Z3984,(R Z7647 u28 28),(R Z273 u14 14)⟩,⟨Z1137,Z5022,Z1137,Z1137⟩,⟨Z2043,Z6044,Z2043,Z2043⟩,⟨Z2853,Z7191,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4470 u29 29) u93 93),(R (R Z7765 u28 28) u64 64),(R u65 Z437 65)⟩,⟨(R Z1249 u87 87),Z5293,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2230 107),Z6781,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R (R Z7332 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5489,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,Z7421,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z155,Z3774,Z7567,Z155⟩,⟨Z1041,(R Z4923 u87 87),Z1041,Z1041⟩,⟨Z1866,(R (R (R Z5751 u29 29) u93 93) u124 124),Z1866,Z1866⟩,⟨(R u62 Z2742 62),(R (R Z7062 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z321,Z4062,(R Z7677 u64 64),Z321⟩,⟨Z1154,(R Z5194 u87 87),Z1154,Z1154⟩,⟨Z2060,(R (R Z6280 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2877,(R Z7248 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4536 u29 29) u93 93),(R Z7790 u64 64),(R u43 Z531 43)⟩,⟨(R u26 Z1315 26),Z5362,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6812,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4794,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1598 u29 29),(R Z5542 u87 87),(R Z1598 u29 29),(R Z1598 u29 29)⟩,⟨(R u49 Z2527 49),Z6940,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R Z7448 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7478 u64 64),(R u65 Z28 65)⟩,⟨Z960,(R Z4825 u87 87),Z960,Z960⟩,⟨Z1658,(R (R Z5658 u29 29) u93 93),Z1658,Z1658⟩,⟨(R u113 Z2602 113),Z6971,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z187,Z3831,Z7600,Z187⟩,⟨Z1104,Z4965,Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R Z5792 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2801,(R Z7132 u28 28),Z2801,Z2801⟩⟩,⟨⟨Z360,Z4236,Z7725,Z360⟩,⟨Z1207,(R (R Z5247 u29 29) u93 93),Z1207,Z1207⟩,⟨Z2095,(R Z6564 u28 28),Z2095,Z2095⟩,⟨(R u113 Z2934 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4608,(R Z7841 u64 64),Z599⟩,⟨Z1391,(R Z5409 u124 124),Z1391,Z1391⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6851,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R Z7502 u28 28),(R u65 Z62 65)⟩,⟨Z999,(R (R Z4858 u29 29) u93 93),Z999,Z999⟩,⟨Z1731,(R Z5699 u124 124),Z1731,Z1731⟩,⟨Z2650,(R Z6997 u28 28),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z232 65),Z3877,Z7627,(R u65 Z232 65)⟩,⟨Z1125,(R (R Z5007 u29 29) u93 93),Z1125,Z1125⟩,⟨Z1996,Z5843,Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R (R Z7176 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z391,(R (R Z4327 u29 29) u93 93),(R Z7752 u28 28),Z391⟩,⟨Z1227,Z5273,Z1227,Z1227⟩,⟨(R u43 Z2210 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3018 43),(R (R Z7318 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4737 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1444,(R (R Z5463 u29 29) u93 93),Z1444,Z1444⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6885 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3372,Z7402,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7534,(R u65 Z115 65)⟩,⟨Z1028,(R (R Z4880 u102 102) u124 124),Z1028,Z1028⟩,⟨Z1837,(R (R (R Z5728 u29 29) u93 93) u102 102),Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z7029,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4006 u29 29) u93 93),(R (R Z7651 u28 28) u64 64),(R u78 Z284 78)⟩,⟨Z1141,(R Z5029 u102 102),Z1141,Z1141⟩,⟨Z2048,(R Z6196 u28 28),Z2048,Z2048⟩,⟨(R Z2864 u64 64),Z7200,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z455 u105 105),Z4500,Z7772,(R Z455 u105 105)⟩,⟨Z1253,(R Z5307 u124 124),Z1253,Z1253⟩,⟨(R u107 Z2239 107),Z6788,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),(R (R Z7336 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4774,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z5521 u29 29) u87 87) u93 93),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2515 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3437,Z7425,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,Z3799,Z7574,Z160⟩,⟨(R Z1067 u29 29),(R Z4929 u102 102),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1873,(R Z5758 u124 124),Z1873,Z1873⟩,⟨Z2750,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z331,Z4082,Z7683,Z331⟩,⟨Z1158,Z5204,Z1158,Z1158⟩,⟨Z2064,Z6320,Z2064,Z2064⟩,⟨Z2881,(R (R Z7256 u28 28) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4542 u29 29) u93 93) u124 124),(R Z7795 u64 64),(R u107 Z548 107)⟩,⟨(R u26 Z1325 26),(R (R Z5369 u29 29) u93 93),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2299 45),(R Z6819 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3239,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4799 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,(R (R Z5551 u87 87) u102 102),Z1617,Z1617⟩,⟨(R u49 Z2532 49),Z6948,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3517,(R (R Z7452 u28 28) u64 64),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z7458,(R u1 Z8 1)⟩,⟨Z922,Z4809,Z922,Z922⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5565 u87 87) u102 102),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2553 113),Z6957,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,Z3816,Z7584,Z172⟩,⟨(R Z1093 u93 93),Z4936,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1879,(R (R Z5765 u102 102) u124 124),Z1879,Z1879⟩,⟨Z2773,(R Z7085 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R Z347 u87 87),(R Z4112 u124 124),(R Z7688 u28 28),(R Z347 u87 87)⟩,⟨Z1163,Z5218,Z1163,Z1163⟩,⟨Z2069,(R Z6448 u64 64),Z2069,Z2069⟩,⟨Z2886,Z7283,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4551 u29 29) u93 93),(R Z7816 u64 64),(R u107 Z558 107)⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨(R u45 Z2310 45),Z6826,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3258,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7484,Z35⟩,⟨(R Z983 u87 87),Z4842,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1669,Z5667,Z1669,Z1669⟩,⟨(R u113 Z2614 113),Z6978,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z192,Z3860,Z7608,Z192⟩,⟨Z1109,(R Z4975 u87 87),Z1109,Z1109⟩,⟨(R Z1939 u102 102),(R Z5811 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2809,Z7140,Z2809,Z2809⟩⟩,⟨⟨Z372,Z4252,(R Z7733 u28 28),Z372⟩,⟨Z1213,(R (R Z5259 u29 29) u93 93),Z1213,Z1213⟩,⟨(R Z2101 u102 102),(R Z6712 u64 64),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7304 u16 16) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4639 u102 102) u124 124),(R Z7847 u64 64),(R Z612 u80 80)⟩,⟨Z1398,(R Z5427 u87 87),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6862 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3321,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z7517,(R u65 Z67 65)⟩,⟨Z1016,Z4864,Z1016,Z1016⟩,⟨(R u106 Z1772 106),(R (R Z5710 u29 29) u93 93),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2666,Z7002,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3882,(R Z7633 u28 28),Z247⟩,⟨Z1130,(R Z5013 u102 102),Z1130,Z1130⟩,⟨Z2021,(R Z5870 u124 124),Z2021,Z2021⟩,⟨Z2841,(R (R Z7182 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z401 u80 80),Z4354,(R (R Z7758 u28 28) u64 64),(R Z401 u80 80)⟩,⟨Z1242,Z5281,Z1242,Z1242⟩,⟨(R u43 Z2222 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R (R Z7323 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4743 u102 102),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5478 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u49 Z2495 49),Z6902,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3390,(R Z7413 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7551 u64 64),(R u65 Z126 65)⟩,⟨Z1033,Z4894,Z1033,Z1033⟩,⟨Z1856,(R (R (R Z5735 u29 29) u93 93) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z4032,Z7657,Z300⟩,⟨Z1146,(R Z5039 u124 124),Z1146,Z1146⟩,⟨Z2053,(R (R Z6245 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2869,(R Z7228 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4515 u29 29) u93 93),(R Z7781 u64 64),(R u78 Z496 78)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5328 u87 87),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2248 43),Z6797,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7341 u16 16) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4781 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1580,(R (R (R Z5533 u29 29) u87 87) u93 93),Z1580,Z1580⟩,⟨(R u113 Z2520 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3465,(R Z7433 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7467 u64 64),(R u65 Z21 65)⟩,⟨(R Z933 u90 90),(R (R (R Z4815 u29 29) u87 87) u93 93),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5580 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6961 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z3821,(R Z7592 u28 28),Z176⟩,⟨Z1097,Z4951,Z1097,Z1097⟩,⟨Z1884,Z5773,Z1884,Z1884⟩,⟨(R (R Z2784 u102 102) u126 126),Z7102,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4209 u29 29) u93 93),(R Z7695 u28 28),(R Z351 u87 87)⟩,⟨Z1167,(R Z5225 u87 87),Z1167,Z1167⟩,⟨Z2082,(R Z6492 u64 64),Z2082,Z2082⟩,⟨Z2891,(R Z7292 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z587 u16 16),(R Z4560 u102 102),Z7823,(R Z587 u16 16)⟩,⟨(R Z1383 u28 28),Z5383,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2321 109),(R Z6841 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R (R Z7365 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7490,(R u1 Z39 1)⟩,⟨(R Z988 u87 87),(R (R Z4849 u29 29) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1675 u80 80),(R Z5680 u102 102),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2628,Z6987,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3864,Z7613,(R u1 Z200 1)⟩,⟨Z1113,Z4998,Z1113,Z1113⟩,⟨Z1959,(R Z5819 u102 102),Z1959,Z1959⟩,⟨Z2815,Z7147,Z2815,Z2815⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4270 u29 29) u93 93),(R Z7739 u28 28),(R Z378 u16 16)⟩,⟨Z1217,(R (R Z5264 u29 29) u93 93),Z1217,Z1217⟩,⟨(R u106 Z2197 106),(R Z6730 u64 64),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z2999,(R (R Z7308 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),Z4696,(R Z7852 u64 64),(R Z616 u80 80)⟩,⟨Z1404,(R (R Z5454 u29 29) u93 93),Z1404,Z1404⟩,⟨Z2435,(R Z6873 u64 64),Z2435,Z2435⟩,⟨Z3328,(R (R Z7392 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R Z7524 u28 28),(R u65 Z71 65)⟩,⟨Z1020,Z4871,Z1020,Z1020⟩,⟨(R u43 Z1789 43),(R (R Z5716 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2676 u124 124),Z7006,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z270,Z3886,(R Z7642 u64 64),Z270⟩,⟨Z1134,(R Z5018 u124 124),Z1134,Z1134⟩,⟨Z2032,Z6012,Z2032,Z2032⟩,⟨Z2847,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z405 u80 80),(R Z4406 u87 87),(R (R Z7762 u28 28) u64 64),(R Z405 u80 80)⟩,⟨Z1246,(R Z5287 u102 102),Z1246,Z1246⟩,⟨(R u107 Z2227 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7329 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z4748 u124 124),(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5484 u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u113 Z2508 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,Z7418,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R Z7563 u64 64),Z139⟩,⟨Z1037,Z4900,Z1037,Z1037⟩,⟨Z1862,(R (R Z5746 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z310,Z4046,Z7668,Z310⟩,⟨Z1151,(R Z5051 u124 124),Z1151,Z1151⟩,⟨Z2057,(R (R Z6264 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2874,Z7239,Z2874,Z2874⟩⟩,⟨⟨Z512,(R (R (R Z4524 u29 29) u93 93) u102 102),(R Z7786 u64 64),Z512⟩,⟨(R u26 Z1312 26),(R Z5335 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2252 43),Z6809,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3211,(R (R Z7347 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4789,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1590,(R (R (R Z5538 u29 29) u87 87) u93 93),Z1590,Z1590⟩,⟨(R u49 Z2524 49),Z6934,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,Z7442,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7474,(R u65 Z25 65)⟩,⟨Z957,(R Z4821 u87 87),Z957,Z957⟩,⟨Z1653,(R (R Z5654 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u49 Z2576 49),Z6967,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z184,Z3828,Z7597,Z184⟩,⟨Z1101,Z4959,Z1101,Z1101⟩,⟨Z1888,(R Z5787 u124 124),Z1888,Z1888⟩,⟨Z2795,(R Z7117 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z356,Z4216,(R Z7711 u64 64),Z356⟩,⟨Z1203,(R Z5230 u87 87),Z1203,Z1203⟩,⟨Z2092,(R Z6552 u28 28),Z2092,Z2092⟩,⟨(R u113 Z2921 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4592 u102 102),Z7835,(R (R Z591 u16 16) u28 28)⟩,⟨Z1388,(R Z5392 u102 102),Z1388,Z1388⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R Z6847 u28 28) u64 64),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,⟨Z3310,(R (R (R Z7369 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,Z7499,(R u1 Z43 1)⟩,⟨Z993,(R (R Z4854 u29 29) u93 93),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5690 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2646,(R Z6994 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7623,(R u65 Z226 65)⟩,⟨Z1122,(R (R Z5003 u29 29) u93 93),Z1122,Z1122⟩,⟨Z1966,(R (R Z5832 u102 102) u124 124),Z1966,Z1966⟩,⟨Z2821,(R (R Z7173 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z385,Z4322,(R Z7749 u28 28),Z385⟩,⟨Z1221,(R Z5269 u102 102),Z1221,Z1221⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R Z6748 u16 16) u80 80),(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R u106 (R Z2204 u105 105) 106) u110 110)⟩,⟨(R u43 Z3009 43),(R (R Z7313 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4718,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1410,(R (R Z5459 u29 29) u93 93),Z1410,Z1410⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6880 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3351,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R (R Z7530 u28 28) u64 64),(R u1 Z91 1)⟩,⟨Z1024,(R Z4876 u102 102),Z1024,Z1024⟩,⟨(R u107 Z1827 107),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z7020,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z275 78),Z3990,(R Z7648 u28 28),(R u78 Z275 78)⟩,⟨Z1138,Z5025,Z1138,Z1138⟩,⟨Z2044,(R Z6064 u28 28),Z2044,Z2044⟩,⟨Z2856,(R Z7192 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4472 u29 29) u93 93),(R (R Z7767 u28 28) u64 64),(R u65 Z440 65)⟩,⟨(R Z1250 u87 87),(R Z5295 u124 124),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2235 107),(R Z6783 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4770 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 Z1534 62),Z5490,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2512 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R Z7422 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z156,Z3793,(R Z7568 u28 28),Z156⟩,⟨Z1042,(R (R Z4926 u29 29) u93 93),Z1042,Z1042⟩,⟨Z1867,(R Z5753 u102 102),Z1867,Z1867⟩,⟨(R u62 Z2745 62),(R (R Z7063 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z323,Z4064,Z7678,Z323⟩,⟨Z1155,(R (R Z5197 u29 29) u93 93),Z1155,Z1155⟩,⟨Z2061,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2061,Z2061⟩,⟨Z2878,(R Z7250 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4538 u29 29) u93 93),Z7791,(R u107 Z542 107)⟩,⟨(R u26 Z1316 26),(R (R Z5363 u29 29) u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2273 107),Z6814,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3236 u64 64),(R (R (R Z7353 u16 16) u28 28) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4795,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,(R (R Z5543 u87 87) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2528 49),Z6942,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R Z7449 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7479,(R u65 Z29 65)⟩,⟨Z970,(R (R Z4838 u29 29) u93 93),Z970,Z970⟩,⟨Z1660,(R (R Z5659 u29 29) u93 93),Z1660,Z1660⟩,⟨(R u113 Z2603 113),(R Z6972 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z188,Z3833,Z7601,Z188⟩,⟨Z1105,(R (R (R Z4968 u29 29) u87 87) u93 93),Z1105,Z1105⟩,⟨(R u45 Z1898 45),(R Z5795 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2802,(R Z7133 u28 28),Z2802,Z2802⟩⟩,⟨⟨Z363,Z4238,(R Z7726 u64 64),Z363⟩,⟨Z1209,Z5248,Z1209,Z1209⟩,⟨(R Z2096 u102 102),Z6612,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u113 Z2937 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z605,(R Z4612 u124 124),(R Z7842 u64 64),Z605⟩,⟨Z1392,(R Z5412 u124 124),Z1392,Z1392⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6852,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3314 u126 126),(R (R Z7378 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,Z7503,(R u65 Z63 65)⟩,⟨Z1001,Z4859,Z1001,Z1001⟩,⟨Z1754,Z5704,Z1754,Z1754⟩,⟨Z2651,(R Z6998 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3878,Z7628,(R u65 Z233 65)⟩,⟨Z1126,(R (R Z5008 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2006,(R Z5847 u124 124),Z2006,Z2006⟩,⟨(R Z2837 u87 87),(R (R Z7177 u16 16) u80 80),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z392,(R (R Z4328 u29 29) u93 93),(R (R Z7753 u28 28) u64 64),Z392⟩,⟨Z1238,(R Z5274 u124 124),Z1238,Z1238⟩,⟨(R u43 Z2212 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4739,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1445,(R Z5473 u102 102),Z1445,Z1445⟩,⟨(R (R Z2484 u80 80) u110 110),Z6890,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7536,(R u65 Z116 65)⟩,⟨Z1029,(R Z4882 u102 102),Z1029,Z1029⟩,⟨Z1847,(R (R (R (R Z5729 u29 29) u93 93) u102 102) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z7030 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,(R (R Z4008 u29 29) u93 93),Z7653,Z285⟩,⟨Z1142,(R Z5031 u102 102),Z1142,Z1142⟩,⟨Z2049,(R Z6232 u64 64),Z2049,Z2049⟩,⟨(R Z2865 u64 64),(R Z7201 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z459,(R Z4502 u124 124),(R Z7775 u64 64),Z459⟩,⟨Z1254,Z5309,Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z6789,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R (R Z7337 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z750,Z4775,Z750,Z750⟩,⟨Z1572,(R Z5527 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2516 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3439,Z7428,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3800,Z7576,Z161⟩,⟨Z1078,Z4930,Z1078,Z1078⟩,⟨Z1875,Z5760,Z1875,Z1875⟩,⟨(R u62 Z2751 62),Z7069,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z333,Z4084,(R Z7684 u64 64),Z333⟩,⟨Z1159,(R (R Z5211 u29 29) u93 93),Z1159,Z1159⟩,⟨Z2065,Z6332,Z2065,Z2065⟩,⟨Z2882,Z7263,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4543 u29 29) u93 93) u124 124),(R Z7796 u64 64),(R u107 Z551 107)⟩,⟨(R u26 Z1326 26),(R (R (R Z5370 u29 29) u93 93) u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2300 45),Z6820,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3241,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3241,Z3241⟩⟩,⟨⟨Z883,(R (R Z4802 u29 29) u93 93),Z883,Z883⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5554 u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2549 113),(R Z6949 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3519,Z7453,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7459,(R u1 Z18 1)⟩,⟨(R Z930 u90 90),(R Z4810 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1625,(R Z5567 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2554 113),(R Z6958 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,Z3817,(R Z7587 u64 64),Z173⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4938 u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1880,(R Z5767 u102 102),Z1880,Z1880⟩,⟨(R (R Z2781 u102 102) u126 126),Z7086,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z348,Z4118,(R Z7690 u28 28),Z348⟩,⟨Z1164,(R Z5219 u124 124),Z1164,Z1164⟩,⟨Z2072,(R Z6456 u28 28),Z2072,Z2072⟩,⟨Z2887,(R Z7286 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z559,(R (R Z4552 u29 29) u93 93),(R Z7817 u64 64),Z559⟩,⟨Z1371,(R Z5379 u124 124),Z1371,Z1371⟩,⟨(R u45 Z2311 45),(R Z6828 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3260,(R (R Z7362 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R Z7485 u64 64),(R u1 Z36 1)⟩,⟨(R Z984 u87 87),Z4844,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1672 u80 80),Z5671,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2616 113),Z6980,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z193,Z3861,Z7610,Z193⟩,⟨Z1110,(R (R Z4976 u87 87) u124 124),Z1110,Z1110⟩,⟨Z1950,Z5813,Z1950,Z1950⟩,⟨Z2810,Z7141,Z2810,Z2810⟩⟩,⟨⟨(R Z375 u16 16),(R Z4258 u87 87),(R Z7735 u28 28),(R Z375 u16 16)⟩,⟨Z1214,(R (R (R Z5260 u29 29) u93 93) u102 102),Z1214,Z1214⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6715 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R (R Z7305 u16 16) u80 80),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4640 u102 102) u124 124),(R Z7848 u64 64),(R Z613 u80 80)⟩,⟨Z1399,(R (R Z5428 u87 87) u124 124),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6865,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,(R (R Z7388 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,Z7519,(R u65 Z68 65)⟩,⟨Z1017,(R Z4865 u124 124),Z1017,Z1017⟩,⟨(R u106 Z1777 106),(R (R Z5712 u29 29) u93 93),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨Z2667,Z7003,Z2667,Z2667⟩⟩,⟨⟨Z263,Z3883,Z7638,Z263⟩,⟨Z1131,Z5014,Z1131,Z1131⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨Z2843,(R (R Z7184 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z402,Z4356,(R Z7759 u28 28),Z402⟩,⟨Z1243,(R Z5282 u124 124),Z1243,Z1243⟩,⟨(R u43 Z2223 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u124 124),(R (R Z7325 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u78 Z714 78),Z4744,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5480,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u49 Z2505 49),Z6905,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,Z7414,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7556 u64 64),(R u65 Z127 65)⟩,⟨Z1034,(R Z4895 u124 124),Z1034,Z1034⟩,⟨Z1857,(R (R Z5737 u29 29) u93 93),Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z305,(R Z4037 u124 124),(R Z7659 u64 64),Z305⟩,⟨Z1147,Z5041,Z1147,Z1147⟩,⟨Z2054,(R (R Z6248 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2870,Z7234,Z2870,Z2870⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R (R Z4516 u29 29) u93 93),Z7782,(R u106 (R u78 Z498 78) 106)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R (R Z5329 u29 29) u87 87) u93 93),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2249 43),Z6801,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4783,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1581,(R (R (R (R Z5534 u29 29) u87 87) u93 93) u102 102),Z1581,Z1581⟩,⟨(R u113 Z2521 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R Z7434 u28 28),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7468,(R u65 Z22 65)⟩,⟨(R Z934 u90 90),(R Z4816 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5581 u87 87) u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z6962,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z3825,(R Z7593 u28 28),Z178⟩,⟨Z1098,(R Z4952 u87 87),Z1098,Z1098⟩,⟨Z1885,(R Z5780 u124 124),Z1885,Z1885⟩,⟨(R (R Z2785 u102 102) u126 126),Z7103,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4210 u29 29) u93 93),(R (R Z7696 u28 28) u64 64),(R Z352 u87 87)⟩,⟨Z1168,(R Z5226 u87 87),Z1168,Z1168⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,⟨Z2892,(R (R Z7293 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4572,Z7828,(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),Z5385,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6842 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3298,(R (R Z7366 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7491 u28 28),(R u1 Z40 1)⟩,⟨Z989,(R (R Z4850 u29 29) u93 93),Z989,Z989⟩,⟨(R Z1676 u80 80),(R Z5682 u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2639,Z6989,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R Z7617 u64 64),(R u1 Z206 1)⟩,⟨Z1114,(R Z4999 u124 124),Z1114,Z1114⟩,⟨Z1962,(R Z5822 u102 102),Z1962,Z1962⟩,⟨Z2816,(R Z7162 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z380,Z4274,(R (R Z7740 u28 28) u64 64),Z380⟩,⟨Z1218,(R (R (R Z5265 u29 29) u93 93) u124 124),Z1218,Z1218⟩,⟨(R u106 Z2201 106),(R (R Z6732 u16 16) u80 80),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u43 Z3002 43),(R (R Z7309 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4700 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1407,(R (R Z5455 u29 29) u93 93),Z1407,Z1407⟩,⟨(R Z2456 u64 64),Z6874,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3335,(R (R Z7393 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3688,(R Z7525 u28 28),Z87⟩,⟨Z1021,Z4872,Z1021,Z1021⟩,⟨(R u107 Z1815 107),(R (R (R Z5717 u29 29) u93 93) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2678 u124 124),(R Z7008 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z271 u14 14),Z3974,(R Z7643 u28 28),(R Z271 u14 14)⟩,⟨Z1135,Z5020,Z1135,Z1135⟩,⟨Z2035,(R Z6028 u64 64),Z2035,Z2035⟩,⟨Z2850,Z7189,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z414 1),(R Z4408 u87 87),(R Z7763 u28 28),(R u1 Z414 1)⟩,⟨Z1247,(R Z5288 u102 102),Z1247,Z1247⟩,⟨(R u107 Z2228 107),Z6779,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7330 u16 16) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4750,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1519,(R (R Z5485 u102 102) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2509 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,Z7419,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z7564,Z141⟩,⟨Z1038,(R Z4902 u124 124),Z1038,Z1038⟩,⟨Z1863,(R (R (R Z5747 u29 29) u93 93) u124 124),Z1863,Z1863⟩,⟨Z2731,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z317,Z4054,(R Z7672 u64 64),Z317⟩,⟨Z1152,Z5053,Z1152,Z1152⟩,⟨Z2058,(R (R Z6265 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2875,Z7246,Z2875,Z2875⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4528 u29 29) u93 93),Z7787,(R u43 Z519 43)⟩,⟨(R u26 Z1313 26),(R (R Z5337 u87 87) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6810,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R Z3232 u64 64),(R (R Z7349 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4790,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1591,(R (R (R (R Z5539 u29 29) u87 87) u93 93) u124 124),Z1591,Z1591⟩,⟨(R u49 Z2525 49),(R Z6936 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R Z7443 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3609,Z7475,(R u65 Z26 65)⟩,⟨Z958,(R Z4822 u87 87),Z958,Z958⟩,⟨Z1655,(R (R (R Z5655 u29 29) u93 93) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2579 49),Z6969,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z185,Z3829,Z7598,Z185⟩,⟨Z1102,Z4962,Z1102,Z1102⟩,⟨Z1889,(R Z5789 u102 102),Z1889,Z1889⟩,⟨Z2796,Z7125,Z2796,Z2796⟩⟩,⟨⟨Z357,Z4220,(R Z7722 u64 64),Z357⟩,⟨Z1204,(R Z5231 u87 87),Z1204,Z1204⟩,⟨Z2093,(R Z6553 u28 28),Z2093,Z2093⟩,⟨(R u113 Z2924 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z593,Z4604,(R Z7836 u64 64),Z593⟩,⟨Z1389,(R Z5393 u102 102),Z1389,Z1389⟩,⟨(R u45 Z2331 45),Z6849,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7372 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7500 u64 64),(R u1 Z44 1)⟩,⟨Z995,(R (R Z4855 u29 29) u93 93),Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5692,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2647,(R Z6995 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7625,(R u65 Z227 65)⟩,⟨Z1123,(R (R (R Z5004 u29 29) u93 93) u102 102),Z1123,Z1123⟩,⟨Z1967,(R Z5834 u102 102),Z1967,Z1967⟩,⟨Z2834,(R (R Z7174 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z386,(R (R Z4325 u29 29) u93 93),(R Z7750 u28 28),Z386⟩,⟨Z1222,Z5270,Z1222,Z1222⟩,⟨(R u106 (R Z2205 u105 105) 106),Z6755,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u43 Z3011 43),(R (R Z7316 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4734,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1411,(R (R Z5460 u29 29) u93 93),Z1411,Z1411⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6882 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3357,Z7399,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7532,(R u1 Z100 1)⟩,⟨Z1026,(R Z4878 u102 102),Z1026,Z1026⟩,⟨(R u107 Z1828 107),(R (R Z5724 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),(R Z7021 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z3992,(R Z7649 u28 28),Z276⟩,⟨Z1139,(R Z5026 u124 124),Z1139,Z1139⟩,⟨Z2046,(R Z6100 u64 64),Z2046,Z2046⟩,⟨Z2859,Z7193,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z4496,(R (R Z7768 u28 28) u64 64),(R u65 Z446 65)⟩,⟨(R Z1251 u87 87),Z5303,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2237 107),Z6784,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z7334 u16 16) u80 80),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4772,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5503 u124 124),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2513 113),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,Z7423,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3794,Z7569,Z158⟩,⟨Z1045,Z4927,Z1045,Z1045⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨(R u62 Z2748 62),(R (R Z7064 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z328,(R (R Z4078 u29 29) u93 93),Z7680,Z328⟩,⟨Z1156,Z5199,Z1156,Z1156⟩,⟨Z2062,Z6304,Z2062,Z2062⟩,⟨Z2879,(R Z7253 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4540 u29 29) u93 93),Z7792,(R u107 Z545 107)⟩,⟨(R u26 Z1317 26),(R (R (R Z5365 u29 29) u93 93) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2275 107),Z6815,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3237,(R (R (R Z7354 u16 16) u28 28) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4796 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1605,(R Z5544 u87 87),Z1605,Z1605⟩,⟨(R u49 Z2529 49),Z6944,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R Z7450 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,Z7480,(R u65 Z30 65)⟩,⟨Z971,Z4839,Z971,Z971⟩,⟨Z1662,(R (R (R Z5660 u29 29) u93 93) u124 124),Z1662,Z1662⟩,⟨(R u113 Z2604 113),Z6973,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z3854,Z7602,Z189⟩,⟨Z1106,(R Z4969 u87 87),Z1106,Z1106⟩,⟨(R u109 Z1930 109),Z5798,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2804,(R (R Z7136 u28 28) u64 64),Z2804,Z2804⟩⟩,⟨⟨Z365,Z4240,(R Z7729 u64 64),Z365⟩,⟨Z1210,(R Z5255 u124 124),Z1210,Z1210⟩,⟨(R Z2097 u102 102),(R Z6628 u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2942 u105 105),(R (R Z7301 u16 16) u80 80),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z606,(R Z4632 u102 102),Z7844,Z606⟩,⟨Z1394,Z5414,Z1394,Z1394⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6853,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3315 u124 124),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,Z7507,(R u65 Z64 65)⟩,⟨Z1002,(R Z4860 u102 102),Z1002,Z1002⟩,⟨(R Z1755 u42 42),(R Z5706 u124 124),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2652,(R Z6999 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R Z7629 u64 64),(R u65 Z237 65)⟩,⟨Z1127,(R (R (R Z5009 u29 29) u93 93) u124 124),Z1127,Z1127⟩,⟨Z2017,(R Z5851 u124 124),Z2017,Z2017⟩,⟨(R Z2838 u87 87),(R (R (R Z7178 u16 16) u28 28) u80 80),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z395,Z4334,(R Z7754 u28 28),Z395⟩,⟨Z1239,Z5276,Z1239,Z1239⟩,⟨(R u43 Z2213 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R (R Z7320 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4740 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,Z5474,Z1447,Z1447⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6891 u28 28),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3375,(R Z7410 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7538 u64 64),(R u65 Z117 65)⟩,⟨Z1030,Z4884,Z1030,Z1030⟩,⟨Z1849,(R (R (R Z5731 u29 29) u93 93) u102 102),Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z7032,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4010,Z7654,(R u78 Z287 78)⟩,⟨Z1143,(R Z5032 u102 102),Z1143,Z1143⟩,⟨Z2050,(R (R Z6236 u16 16) u80 80),Z2050,Z2050⟩,⟨(R Z2866 u64 64),Z7215,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4504 u124 124),Z7776,(R u78 Z486 78)⟩,⟨(R u26 Z1258 26),(R Z5311 u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6792 u64 64),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7338 u16 16) u80 80),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z764,Z4777,Z764,Z764⟩,⟨Z1577,(R (R Z5529 u87 87) u124 124),Z1577,Z1577⟩,⟨(R u113 Z2517 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7429,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3810,(R Z7577 u64 64),Z162⟩,⟨(R (R Z1089 u87 87) u93 93),Z4932,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1876,(R Z5761 u102 102),Z1876,Z1876⟩,⟨(R u62 Z2754 62),Z7073,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z335,(R Z4092 u102 102),Z7685,Z335⟩,⟨Z1160,Z5213,Z1160,Z1160⟩,⟨Z2066,(R Z6348 u64 64),Z2066,Z2066⟩,⟨Z2883,(R Z7264 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4544 u29 29) u93 93) u124 124),(R Z7807 u64 64),(R u107 Z554 107)⟩,⟨(R u26 Z1327 26),(R (R Z5372 u29 29) u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2301 45),Z6821,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3244,(R (R (R Z7358 u16 16) u28 28) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u26 Z894 26),Z4804,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5559 u87 87) u102 102),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),Z6950,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3521,Z7455,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32703 ok32703)
