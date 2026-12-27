import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28516 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 864770301345923088) (lf 57727649128485) (lf 57727649128485)) (node (lf 1153027620096901296) (lf 116562057658446) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 17181409340) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432581) (lf 774708755769425936) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992683) (lf 83570937397272) (lf 12684992683) (lf 12684992683)) (node (lf 1053955576127045770) (lf 131956428505164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1648378493627318350) (lf 8560172045895129923620) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3422724115) (lf 13087244334) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376620322978) (lf 116559507521576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 1153018270757289992) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 8560226095687728234544) (lf 2023607) (lf 2023607))) (node (node (lf 10671579275) (lf 116561319460940) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 983086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 3473689))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 1080950782188306456) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377215173) (lf 8264979114614571089974) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 17181573200) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171595) (lf 13087473688) (lf 1171595) (lf 1171595)) (node (lf 34637904994319) (lf 94568603549726) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 14161428530) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419347177) (lf 9002839861568947552294) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295441557) (lf 14228414548) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 131952670244904) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 81373390077966) (lf 974919) (lf 974919)) (node (lf 68727732084845) (lf 9002947957855609290808) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 105014032031887) (lf 5829855753602429288464) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565801365676) (lf 16106749998) (lf 105565801365676) (lf 105565801365676)) (node (lf 778271) (lf 129753513033766) (lf 778271) (lf 778271)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 1080973874214535226) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388457) (lf 6494019616045590200356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43432789811215) (lf 878301993499017246) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622121) (lf 113260301500446) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 78074452492296) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913395) (lf 6936804527508742930474) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546503) (lf 954870335600754742) (lf 10671546503) (lf 10671546503)) (node (lf 35737953443865) (lf 102266124582956) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 6493992582353198022670) (lf 5973385289) (lf 5973385289)) (node (lf 137455464202430) (lf 9002947961154144174142) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10773348921001831055364) (lf 7379472327789397770256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575607) (lf 12214796342) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 97868346441776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 837753098675372056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668906181) (lf 927847084408291392) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 8560081973902582349860) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854089) (lf 11544059948) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080969475564863656) (lf 927828392979054622) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709085524113) (lf 129751499767816) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724936103172250566740) (lf 6936804530807277813808) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 828746454143238280) (lf 954870336271843392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638710399019) (lf 1080973873275011116) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007709) (lf 93468420816916) (lf 1007709) (lf 1007709)) (lf 3293455)) (node (node (lf 1035920284480454790) (lf 9664299024) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187618913452080) (lf 16107700288) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 130853829984306) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 131951059632144) (lf 31339370061833) (lf 31339370061833)) (node (lf 614467) (lf 13825441870) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 129755123646526) (lf 16443547813) (lf 16443547813))) (node (node (lf 92919001391241) (lf 878304191582781456) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 927825094444171288) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 131955220774990) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090831) (lf 6494019617145101828134) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 11275305000) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 8707691939896383438856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 1153055656837546032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1548443) (lf 13087244364) (lf 1548443) (lf 1548443)) (node (lf 9224227823600260169882) (lf 900822184887795758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 130852890460196) (lf 1810525) (lf 1810525)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289445) (lf 6862945483724127797272) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026930679425286276) (lf 864791189114060854) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 17181769832) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 107212584878104) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 774706002426953758) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 13154017348) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347121) (lf 8560226090190170095654) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 927833890537193512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 96766553096206) (lf 1777875) (lf 1777875)) (node (lf 14020088513050675347516) (lf 1153051259327840312) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 104464276177038) (lf 684626313297985552) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738356244511) (lf 131956428505134) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 96768432144426) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 58827831877675) (lf 10201169944) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 8265096210403906191418) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 7010528450110397169700) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 1008913529518686238) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 10604183582) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 81372987424776) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 7674692304856976687146) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 107214598504502) (lf 1253401) (lf 1253401)) (node (lf 11511056563710617518104) (lf 113261241024556) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120967257) (lf 6567833601843698991118) (lf 8120967257) (lf 8120967257)) (node (lf 141303419248833) (lf 1153055657777070142) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8412490009117514285188) (lf 1080958478232944656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 12482871354) (lf 12819325087) (lf 12819325087)) (node (lf 1876163) (lf 107763951239216) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350187) (lf 7379562404179991855128) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 105561438748736) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792429645) (lf 1153018272636338212) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1225023080250851336) (lf 900827139401121836) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8855301943827363070096) (lf 86869741076510) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1008921229322158224) (lf 6493992579054663139336) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 134706416615636) (lf 1153022671488221232) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850667656) (lf 107215269593152) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576115755) (lf 927836089560449068) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 107762072190996) (lf 679963) (lf 679963)) (lf 3440913)) (node (node (lf 26940786663461) (lf 16107307024) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691389105) (lf 113263120072776) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 107764488110136) (lf 7047258181) (lf 7047258181)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 1080977169930895376) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 14228095060) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 114362363281476) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 1008913528579162128) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992677) (lf 954846692208443416) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285802504266) (lf 16107143288) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 141303419363565) (lf 7010555472807673069606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855654) (lf 819747499211669544) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 1153024867827154952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872496543862660726840) (lf 1153055656971763762) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 120958896783508) (lf 116561319788628) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723570860077) (lf 102262903357486) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 96768163708966) (lf 6241820749) (lf 6241820749)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 101716705222793) (lf 7379472332187444281368) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302198343) (lf 1080977172481032246) (lf 5302198343) (lf 5302198343)) (node (lf 13282196222757368004680) (lf 17181868148) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1417355) (lf 89620399226904) (lf 1417355) (lf 1417355)) (node (lf 34637770711055) (lf 1008893184392413214) (lf 34637770711055) (lf 34637770711055)) (node (lf 936862535504150670) (lf 2097235) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132506789224625) (lf 6936768498711723900970) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563207) (lf 1335416) (lf 2080563207) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 131952670605352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 107761669537806) (lf 2023635) (lf 2023635)) (node (lf 17249034431) (lf 7674728343549600366652) (lf 17249034431) (lf 17249034431))) (node (node (lf 352291) (lf 86871082516496) (lf 352291) (lf 352291)) (node (lf 34638576148527) (lf 102266795671606) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214430691536) (lf 104465013653546) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195187))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 16107372568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 7600959383852160712768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 9002776810074652622884) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 107212987924510) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766673) (lf 819742001653530654) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 96766150443016) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727597867123) (lf 8707718980185845383210) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428896601853558792) (lf 954870335869190202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 11543707692) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901657) (lf 1153022669206519822) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 9003074065242245660740) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 1008885487811018768) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356260913) (lf 16107651130) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892547) (lf 130853695766576) (lf 1892547) (lf 1892547)) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723179) (lf 864774699392434200) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 927851482454802504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429720636300764741676) (lf 8707691955289546227748) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956873) (lf 1335342) (lf 9731956873) (lf 9731956873)) (node (lf 63225610002451) (lf 92367030173736) (lf 63225610002451) (lf 63225610002451)) (node (lf 1080987069898621072) (lf 6789149491433807593480) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121147507) (lf 1153024870511509552) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080595979) (lf 954873085252239432) (lf 2080595979) (lf 2080595979)) (node (lf 94905178124557991190806554) (lf 12482723886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 130851816718356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178773)) (node (node (lf 31339370061863) (lf 819734302119346192) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197728441) (lf 13422755912) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 134152767569976) (lf 7315693605) (lf 7315693605)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 101716705222823) (lf 131951060025360) (lf 101716705222823) (lf 101716705222823)) (node (lf 46734412128261) (lf 1966200) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 17181474884) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399556) (lf 107212048367632) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 34637904994347) (lf 92369580261406) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 14161313828) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 1153018272770555942) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1243039678253408260) (lf 1597516) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 105015777091763) (lf 900812289551695912) (lf 105015777091763) (lf 105015777091763)) (node (lf 974937) (lf 8560226073697495678984) (lf 974937) (lf 974937)) (node (lf 8389615675) (lf 8781505964177399201848) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613777399830) (lf 16107724920) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557187757) (lf 1008916274136809518) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843421) (lf 104464745218086) (lf 1843421) (lf 1843421)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3309923) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 837753097467314200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 7379562422871689527354) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757367775272) (lf 6936723459416915230756) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1417349) (lf 107212987285534) (lf 1417349) (lf 1417349)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 140750642372676) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 8707655929791062081578) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893319) (lf 1597564) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 927836086473179180) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 130851414065166) (lf 2023575) (lf 2023575)) (node (lf 140754267586798) (lf 9003074060844199149628) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 1400995) (lf 1080956279209656336) (lf 1400995) (lf 1400995)) (node (lf 106115691405495) (lf 113261912113206) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589619408) (lf 129753781469226) (lf 140752589619408) (lf 140752589619408)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (node (lf 129205167038635) (lf 7600878297068635340824) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 927847081589702720) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 6936768495413189017636) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 1008913530189774888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132504104607913) (lf 8264979101420431556638) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353743) (lf 104462731952136) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528306045013) (lf 9003074050948594499626) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330573028832560988168) (lf 900825489529700416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845495894168) (lf 819749698234925100) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 1153035863346249742) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 1153055658985029712) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 100065222246416) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 12885524544) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 104465550524466) (lf 1925283) (lf 1925283)) (lf 3195205))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723173) (lf 900803496411463704) (lf 59927477723173) (lf 59927477723173)) (node (lf 5167996939) (lf 1080987069293789256) (lf 5167996939) (lf 5167996939)) (node (lf 131957302050988) (lf 8707709969688055742500) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11879456905) (lf 13086851118) (lf 11879456905) (lf 11879456905)) (node (lf 11289920815357025861650) (lf 105564391079976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 679955) (lf 7010528434717234380808) (lf 679955) (lf 679955)) (node (lf 7986798647) (lf 1153025970023153712) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269907) (lf 109964249989192) (lf 1269907) (lf 1269907)) (node (lf 103916399648939) (lf 13825065006) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 97867541135396) (lf 1810587) (lf 1810587)) (lf 3326229)) (node (node (lf 57728185999399) (lf 7600896307069098344464) (lf 57728185999399) (lf 57728185999399)) (node (lf 9445602264933595545776) (lf 15033172044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709733) (lf 114361826410556) (lf 15906709733) (lf 15906709733)) (lf 3440973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1080973871395962896) (lf 31338833158153) (lf 31338833158153)) (node (lf 1597507) (lf 123159127523406) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 107764890763326) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454789) (lf 10939924496) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884139) (lf 83571205832728) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535388921925) (lf 16107143244) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493627318318) (lf 8560226089090658467876) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 82814444134824463330082835) (lf 12214255651) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1089971177395601554) (lf 123156577386536) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 6936804508817045258248) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 9003074054247129382960) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 123158389325900) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 1015854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 114360215797796) (lf 1663131) (lf 1663131)) (lf 3490073))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 711652312061558808) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 837769594302578742) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 129757942218856) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 878304192119652376) (lf 1269899) (lf 1269899)) (node (lf 61026184060943) (lf 6715389548831227346974) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858300615) (lf 12348710968) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856721) (lf 7010609516003201613862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117108257235077) (lf 14227767363) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 92367298854952) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 90169483231246) (lf 581655) (lf 581655)) (node (lf 68727329366109) (lf 8707908139066776682552) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421510402190) (lf 83572547584016) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564735) (lf 954876376337989678) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 130853024677926) (lf 1843297) (lf 1843297)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 900822188377571386) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 6567806592340562624548) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863553039) (lf 900827138461597726) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189333009) (lf 116558836432926) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523123217) (lf 6272532570977943535624) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 8707691958588081111082) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 1008913531129298998) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023593) (lf 105564659515436) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 6272640660667535507470) (lf 8120901717) (lf 8120901717)) (node (lf 17248952545) (lf 1153035866567475262) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348923200854310916) (lf 774698305845559312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 12214829110) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 101166881374256) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 7600896311467144855576) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 927847084676726848) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 8707655926492527198244) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 11543273516) (lf 44531361898505) (lf 44531361898505)) (node (lf 1080961228892078224) (lf 1080987066475216926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178546321) (lf 134149546344456) (lf 132505178546321) (lf 132505178546321)) (node (lf 134706416615636) (lf 8560118009296671146032) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972861642219094152) (lf 1008913531800387648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064487979) (lf 900814491527741484) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 96766955749396) (lf 761883) (lf 761883)) (lf 3326223)) (node (node (lf 8486322021408760414342) (lf 113259361976336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691421881) (lf 12885884992) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 17181327410) (lf 1876069) (lf 1876069)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 79172890886160) (lf 57728186064937) (lf 57728186064937)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 130854635290686) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187435657) (lf 878307490117713936) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685025453) (lf 8265096191712208519192) (lf 12685025453) (lf 12685025453)) (node (lf 100344827939109294114947140) (lf 131955623428180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 6936741474914936373286) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 12483584058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930803) (lf 6863008542915004121128) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311307415701) (lf 9002839845076273135624) (lf 119311307415701) (lf 119311307415701)) (node (lf 13872496543863466164280) (lf 8707709977384637136946) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1548437) (lf 1008922877850550356) (lf 1548437) (lf 1548437)) (node (lf 1548349) (lf 927843783054671918) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 134151425392676) (lf 6510321749) (lf 6510321749)) (lf 3440927))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 756688308603781144) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 7822284278442500816950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 134156257230956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624270987) (lf 954870333587488792) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 7600833264370896437278) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717255) (lf 13154115652) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507057660081) (lf 1153055656166457382) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080579607) (lf 15033983072) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925142) (lf 8265096200508301541416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 97866064740366) (lf 1777863) (lf 1777863)) (node (lf 14020088513050675216444) (lf 1153055657374416952) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 855771350710796430) (lf 684626316250775568) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356211759) (lf 16107110446) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457348688) (lf 97867943788586) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506479))) (node (node (node (lf 2617368583) (lf 3162479) (lf 2617368583) (lf 2617368583)) (node (lf 32438747488267) (lf 113259898847256) (lf 32438747488267) (lf 32438747488267)) (node (lf 57729259970569) (lf 1008908579166224442) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 7674611236765148987428) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 87420906365063) (lf 131954482855966) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416572945) (lf 10604216350) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 90169080578056) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 8560136020396645777450) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 107214598537270) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719529) (lf 116559775957036) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 6789194530728616263694) (lf 6510288921) (lf 6510288921)) (node (lf 141303352131776) (lf 9002947964452679057476) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1026913085091496068) (lf 774698308798349328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819292319) (lf 113262180548666) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 114361021104176) (lf 1876131) (lf 1876131)) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416811) (lf 864774696439644184) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 131954817728584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930162339885) (lf 8707664933691781955620) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1225023082331250702) (lf 107213927055404) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1466419) (lf 94569274638376) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 8560027915313891016712) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 134706416615636) (lf 7674692308155511570480) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972878684850651272) (lf 107215269625920) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 67623924949035) (lf 1080980470344876076) (lf 67623924949035) (lf 67623924949035)) (node (lf 1007691) (lf 114359142055956) (lf 1007691) (lf 1007691)) (lf 3457297)) (node (node (lf 31338833174565) (lf 9664659472) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 116561655005256) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 114361557975096) (lf 7047258149) (lf 7047258149)) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 927820696129224720) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 16107962464) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 127556503011396) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379382255801213173892) (lf 131954482741264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 1008889887468552216) (lf 15906218149) (lf 15906218149)) (node (lf 12249124504285802504260) (lf 9127485448) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507192107185) (lf 7674638259462424887334) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243006692703223812) (lf 13423108168) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104730989123407855638) (lf 8264979106917989695528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 8781505937789120135176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496542763149099064) (lf 8707709980683172020280) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 131956429316192) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 954868679756480558) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369941) (lf 97867675353126) (lf 8389369941) (lf 8389369941)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 128105521225897) (lf 774702706844860440) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217785703672605851654) (lf 1080980471015964726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004648) (lf 6272640672762163413028) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1187973) (lf 107212585271320) (lf 1187973) (lf 1187973)) (node (lf 61026049777679) (lf 131951998910494) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074416656526) (lf 2097363) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419117745) (lf 7010555475006696325162) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691241495) (lf 1597560) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 131952670638120) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 114358739402766) (lf 1728663) (lf 1728663)) (node (lf 17249001711) (lf 9002893916859104002108) (lf 17249001711) (lf 17249001711))) (node (node (lf 417827) (lf 1080950781651435536) (lf 417827) (lf 417827)) (node (lf 34638576148511) (lf 105565330604086) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709823844560) (lf 107763548586026) (lf 123709823844560) (lf 123709823844560)) (lf 3227955))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 10201530392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 7822320312737077985344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 1153014974101405732) (lf 7449960491) (lf 7449960491))) (node (node (lf 711647915559436422) (lf 11275624488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132504104607917) (lf 819742001921966110) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573321) (lf 97865662087176) (lf 123709085573321) (lf 123709085573321)) (node (lf 66528306159701) (lf 1153025969620500522) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573011789929414664) (lf 131954483085370) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897448) (lf 11543740460) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272277) (lf 7010609502809062080526) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 1153055658179723332) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 131951059386384) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356228145) (lf 12483231802) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892515) (lf 134152230699056) (lf 1892515) (lf 1892515)) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538393350181) (lf 864774699660869656) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 9002839860469435924516) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11879456911) (lf 548910) (lf 11879456911) (lf 11879456911)) (node (lf 11289668611578869858322) (lf 92367298609192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 696403) (lf 8560036922513145774088) (lf 696403) (lf 696403)) (node (lf 8121147495) (lf 8707718983484380266544) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959676955) (lf 1008916280780783688) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559987) (lf 12885426222) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810643) (lf 91270471270436) (lf 1810643) (lf 1810643)) (lf 3195157)) (node (node (lf 26940786663433) (lf 8264961079325340647440) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728433) (lf 13422788680) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564549) (lf 17181376568) (lf 7852564549) (lf 7852564549)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 1597579) (lf 1597579)) (node (lf 97318121824393) (lf 79173159682064) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681079912863791333380) (lf 1966204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 127557308317776) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 107212048400400) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 1080956280149180446) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 14161330214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363537) (lf 6936804525309719674918) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876947) (lf 13825761358) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 8265042157312772997160) (lf 101717107957927) (lf 101717107957927)) (node (lf 729111) (lf 1153035862943596552) (lf 729111) (lf 729111)) (node (lf 2056435) (lf 9002866893062316474424) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 16107462780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559227) (lf 131954817695790) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 107763280150566) (lf 1810645) (lf 1810645)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3342691) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123428) (lf 927825091356901400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 7822284280641524072506) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 7674593222366639472676) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 94567664795780) (lf 10940039198) (lf 94567664795780) (lf 94567664795780)) (node (lf 26941189365801) (lf 105563719991326) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 140751447679056) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445818464106941382832) (lf 9002803834970951778346) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282175639) (lf 878304194132918326) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 1008900880973807660) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108004269683425430) (lf 134149948997646) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 140754267586750) (lf 1153051259596275772) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1466531) (lf 756683910557270032) (lf 1466531) (lf 1466531)) (node (lf 106115691405471) (lf 116560447045686) (lf 106115691405471) (lf 106115691405471)) (node (lf 843877) (lf 130853293113386) (lf 843877) (lf 843877)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 837764100167843978) (lf 7822239225953552613400) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 105561169952832) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 7010555471708161441828) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764486) (lf 131954482937896) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030800529) (lf 1080969474288910366) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085573265) (lf 107761266884616) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936103172250681444) (lf 1153051258388316202) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330573028832560971784) (lf 900825483422752832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532782744) (lf 837764096744439852) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272217) (lf 1153055654555844622) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 9003074085033454960744) (lf 3227913) (lf 3227913))) (node (node (lf 127005875298439) (lf 102264245534736) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 113262583201856) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 107764085456946) (lf 1990851) (lf 1990851)) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292645) (lf 900803496679899160) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181295691) (lf 131954818121800) (lf 7181295691) (lf 7181295691)) (node (lf 130307833233580) (lf 1153024869706203172) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14026940553) (lf 16107462702) (lf 14026940553) (lf 14026940553)) (node (lf 102816619585683) (lf 109962437656616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 8781415865796572561416) (lf 1745107) (lf 1745107)) (node (lf 2023667) (lf 7674728336952530599984) (lf 2023667) (lf 2023667))) (node (node (lf 1269899) (lf 109964250021960) (lf 1269899) (lf 1269899)) (node (lf 138001394393267) (lf 14227767342) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728715) (lf 101166076067876) (lf 1728715) (lf 1728715)) (lf 3375385)) (node (node (lf 57727112241161) (lf 8264979093723850162192) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1966156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 127555966140476) (lf 16443580645) (lf 16443580645)) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 900799098364952592) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 16107814990) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 114361960628286) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 13087408144) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 7822347312344609701912) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162635) (lf 1080980472626577486) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503516619794991923246) (lf 8707908128071660404772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 16107503656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 7231952413996934955016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440295481) (lf 1153051258790969392) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627467) (lf 16107724876) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 1008906378532012078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 127554355527716) (lf 2056347) (lf 2056347)) (lf 3522841))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222821) (lf 711652312329994264) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276696404162) (lf 837769594571014198) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 130857453863016) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 878307490654584856) (lf 1400971) (lf 1400971)) (node (lf 34637770743847) (lf 6862963501421172195358) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 12751364158) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856689) (lf 9002866883166711824422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295408773) (lf 14228676692) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 8265069178910537269288) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 91268994875406) (lf 974871) (lf 974871)) (node (lf 68727329366077) (lf 9003056044246666379320) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 104464276209814) (lf 6862873421732043227152) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356244535) (lf 1008919572671741998) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 134151559610406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 105563317338136) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259986953) (lf 954865381221695546) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 6789167521225479897124) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43433863667727) (lf 107212987531294) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622097) (lf 123155906297886) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412305) (lf 7010402333927667777544) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1153022671085568042) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 131953610481718) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 109962706092076) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 6936723447322287325198) (lf 5973385241) (lf 5973385241)) (node (lf 17248952513) (lf 9003074061943710777406) (lf 17248952513) (lf 17248952513))) (node (node (lf 774711505958748292) (lf 7600833256674315042832) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911309471) (lf 105565599039546) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 103365904662576) (lf 1925349) (lf 1925349)) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 13745036271623) (lf 13745036271623)) (node (lf 1417261) (lf 7822257240352062128152) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 954868682172563520) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 8781442902787499622436) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 13087637548) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564863632) (lf 131951999516702) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353681) (lf 17180983304) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443654372) (lf 8707691961886615994416) (lf 16443654372) (lf 16443654372))) (node (node (lf 972878684850667668) (lf 131954483134528) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064487963) (lf 900814491796176940) (lf 33539064487963) (lf 33539064487963)) (node (lf 778267) (lf 97866467393556) (lf 778267) (lf 778267)) (lf 3375377)) (node (node (lf 1035927981061849222) (lf 116557896908816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691421873) (lf 12885917760) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315726437) (lf 103366441533496) (lf 7315726437) (lf 7315726437)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 79173159321616) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 16107864148) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 134153170223166) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261177481) (lf 900827137522073616) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812916909) (lf 1080980469002698776) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249052440094493458500) (lf 131956428701792) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175194319) (lf 6789194543922755797030) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 8264961092519480180776) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1153022668803866632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466033208) (lf 8707718984583891894322) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1810581) (lf 131955624009812) (lf 1810581) (lf 1810581)) (node (lf 35738222026797) (lf 1008908577555300398) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321741) (lf 17181212708) (lf 6510321741) (lf 6510321741)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 94568200896536) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276495052932) (lf 1080973873946099766) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738633) (lf 17181802604) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624500363) (lf 131954482806808) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 1080958479172468766) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 15839420524) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419314385) (lf 6567833617236861780010) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691192343) (lf 1966243) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 1080980470076440616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 103363622961166) (lf 2023641) (lf 2023641)) (node (lf 14020088513050138345532) (lf 8707718990081450033212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 303139) (lf 684626316519211024) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 16107143214) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457315920) (lf 101166478721066) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 90067113590792198824411146) (lf 116558433779736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 1008908579434659898) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 8560054952304818077732) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113810124972175) (lf 107212987891742) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 8264961087021922041886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750363153) (lf 91268592222216) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 8707709972986590625834) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301641) (lf 900827140340645946) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 123156845821996) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901705) (lf 7010555459613533536270) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 1153035866970128452) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284114751620) (lf 9664053264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 116560715481146) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 127555160834096) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 7600923333064909127704) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 109959216463944) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 6936804524210208047140) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750792) (lf 131952939393068) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 32439284424723) (lf 11274666024) (lf 32439284424723) (lf 32439284424723)) (node (lf 1080987069898670224) (lf 1153011673687425032) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443539668) (lf 8560136023695180660784) (lf 16443539668) (lf 16443539668))) (node (node (lf 1269787) (lf 109964249628744) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 131952939040812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 127553281785876) (lf 614427) (lf 614427)) (lf 3522833)) (node (node (lf 22542605918217) (lf 9664692240) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 123158724870216) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852630117) (lf 127555697705016) (lf 7852630117) (lf 7852630117)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 1080980468465827856) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336097181701) (lf 15033368672) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274535) (lf 129755526299716) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 79172890550288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488486564) (lf 131951596863512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 9127583752) (lf 1695823) (lf 1695823)) (node (lf 141303419363561) (lf 8560081975002093977638) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981044251920580612) (lf 13423370312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104703966975552176150) (lf 1080966176425066536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 7674728314962298044424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9002857885863061717048) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 123158389522528) (lf 34636696870927) (lf 34636696870927)) (node (lf 1423172670715281452) (lf 1008911876090232878) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8389369933) (lf 101166210285606) (lf 8389369933) (lf 8389369933)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 774702707113295896) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 131953610162230) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 6494001601647080685604) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11611021445) (lf 878294296917508126) (lf 11611021445) (lf 11611021445)) (node (lf 61027123585039) (lf 86869740470302) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071971074416623758) (lf 140749837066296) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818464107210014896) (lf 7674638261661448142890) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893331) (lf 1015843) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 92367299215400) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 127552879132686) (lf 2023623) (lf 2023623)) (node (lf 17249001663) (lf 8560226102284798001212) (lf 17249001663) (lf 17249001663))) (node (node (lf 1351843) (lf 711647914283483152) (lf 1351843) (lf 1351843)) (node (lf 34638576082975) (lf 109963377180726) (lf 34638576082975) (lf 34638576082975)) (node (lf 140752589652184) (lf 114360618450986) (lf 140752589652184) (lf 140752589652184)) (lf 3309875))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 10201563160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485861384) (lf 900825486644019264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 6567833613938326896676) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 13087604776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833297) (lf 837756397210255390) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 101164197019656) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727597867109) (lf 8560172049193664806954) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330573028832560988180) (lf 107214866972730) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532897432) (lf 6863008545114027376684) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368585) (lf 8560136005003482988558) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 8707908152260916215888) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 79172890640400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738222010417) (lf 12483264570) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 17181311024) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 7822320290746845429784) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 1080980472223924296) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 7674692301558441803812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14026940559) (lf 1597486) (lf 14026940559) (lf 14026940559)) (node (lf 11289920815357227327522) (lf 100066832859176) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 680003) (lf 1153012773199069192) (lf 680003) (lf 680003)) (node (lf 8121147447) (lf 8781505959779352690736) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644171) (lf 131954818441288) (lf 3959644171) (lf 3959644171)) (node (lf 105016045559979) (lf 13422362670) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810635) (lf 93469494558756) (lf 1810635) (lf 1810635)) (lf 3277077)) (node (node (lf 57727649128487) (lf 819734305072136208) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197695665) (lf 13825065036) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564517) (lf 104466221613116) (lf 7852564517) (lf 7852564517)) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 86871619387416) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115941660810297348) (lf 1015928) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 129756331606096) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 878288798956634136) (lf 2885804043) (lf 2885804043)) (node (lf 26941189316623) (lf 756691606870229022) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 14161362986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363505) (lf 7674674288259443916838) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408787) (lf 13826023502) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 1080973873006575656) (lf 101717107957911) (lf 101717107957911)) (node (lf 680007) (lf 1153049057083326472) (lf 680007) (lf 680007)) (node (lf 2056427) (lf 1153025970560024632) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777367054) (lf 16107724924) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12685107373) (lf 109959216431150) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 114360350015526) (lf 794719) (lf 794719)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 954846689523777560) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8560036937906308562980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 109961766567966) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 1099008065611399276) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818463007429755056) (lf 1153018273038991402) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546515) (lf 900827140072210486) (lf 10671546515) (lf 10671546515)) (node (lf 66524279136297) (lf 94566053429292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 17181032462) (lf 1777753) (lf 1777753)) (node (lf 140754267521214) (lf 1153055657642852412) (lf 140754267521214) (lf 140754267521214))) (node (node (lf 1351717) (lf 774698303832293392) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 123157516910646) (lf 12953575611) (lf 12953575611)) (node (lf 942183) (lf 134151828045866) (lf 942183) (lf 942183)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578930204834) (lf 819738703387082776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147913) (lf 105561438388288) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 7231916400593078714404) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394254614662) (lf 107213659013160) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607889) (lf 900806795214782494) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595473) (lf 114358336749576) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724918087124272316500) (lf 1153055656434892842) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094462601) (lf 900827140743299136) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 900814488574951468) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 90169885884436) (lf 14564270233) (lf 14564270233)) (node (lf 3293449) (lf 1153055660864077932) (lf 3293449) (lf 3293449))) (node (node (lf 819747502366670982) (lf 105562780467216) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 116561118134336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 114361155321906) (lf 1990819) (lf 1990819)) (lf 3260741))) (node (node (node (lf 92919001325703) (lf 878285499884830736) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686315) (lf 1008889885857775640) (lf 11879686315) (lf 11879686315)) (node (lf 15772278987) (lf 109959485259848) (lf 15772278987) (lf 15772278987)) (node (lf 131957302001836) (lf 8707718976887310499876) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14027202705) (lf 16107724846) (lf 14027202705) (lf 14027202705)) (node (lf 133603213631667) (lf 11274911784) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 6789194527430081380360) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 9002893910262034235440) (lf 16577880247) (lf 16577880247))) (node (node (lf 1532059) (lf 113262784528460) (lf 1532059) (lf 1532059)) (node (lf 105015911276715) (lf 15033172014) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 103365099356196) (lf 2056403) (lf 2056403)) (lf 3408153)) (node (node (lf 31339370061861) (lf 1080966174814453776) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231151792) (lf 983116) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 129754989428796) (lf 15638241477) (lf 15638241477)) (lf 3490125))))) (node (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 900799098633388048) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 13825409102) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 127556100358206) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111941) (lf 878301992559493136) (lf 110512261111941) (lf 110512261111941)) (node (lf 103915728511141) (lf 927825094175735832) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710789) (lf 954876378753957966) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 9003074047650059616292) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 11275272232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762089264516544363790356) (lf 8560117987306438590472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306077753) (lf 1153052358302613552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269909) (lf 13087211596) (lf 1269909) (lf 1269909)) (node (lf 9224218816401005428890) (lf 100063611633710) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867216195738) (lf 129753378816036) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (node (lf 954873085387358340) (lf 7379562420672666271798) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 134155988795496) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 900827138058944536) (lf 1663115) (lf 1663115)) (node (lf 25841409253391) (lf 7379472335485979164702) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 12751462462) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 1153025969352065062) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 954846693886673028) (lf 15033720928) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 1080977171541508136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038938879508502) (lf 93468018163726) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14020088513050675347548) (lf 9003074058645175894072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 104464276209806) (lf 7379382255796850196496) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356244527) (lf 1008922871206674478) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 17181229094) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 25841543503883) (lf 109961363914776) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729796874309) (lf 1008908577555447866) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 6936741473815424745508) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81605370723237347941498886) (lf 954870333990141982) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416605737) (lf 16107421726) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 8781289765007005958152) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 7010609518202224869418) (lf 16846332147) (lf 16846332147))) (node (node (lf 6715326495144419672198) (lf 131954483052598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524279021593) (lf 11543347244) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288969) (lf 6936741461720796839950) (lf 6510288969) (lf 6510288969)) (node (lf 17248821441) (lf 1153051259730493502) (lf 17248821441) (lf 17248821441))) (node (node (lf 1026915284316102818) (lf 8264916043329066860560) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12819325111) (lf 109963645616186) (lf 12819325111) (lf 12819325111)) (node (lf 1990885) (lf 104465416306736) (lf 1990885) (lf 1990885)) (lf 3244349))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055131685) (lf 837753101896597528) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 954868682440998976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478797) (lf 9002803831672416895012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509398537) (lf 837764099630121004) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564830864) (lf 131951999549470) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1080987069898670280) (lf 6125057697579801018376) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443654356) (lf 9002839867066505691184) (lf 16443654356) (lf 16443654356))) (node (node (lf 7969822186296669536392) (lf 105564055994432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 67624059232307) (lf 131952938680364) (lf 67624059232307) (lf 67624059232307)) (node (lf 680011) (lf 101165002326036) (lf 680011) (lf 680011)) (lf 3408145)) (node (node (lf 1384489) (lf 123154966773776) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 13422395464) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852597349) (lf 104465953177656) (lf 7852597349) (lf 7852597349)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 7822347307946563190800) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 14228062292) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 17181425726) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 107212048007184) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906250925) (lf 954846691940007960) (lf 15906250925) (lf 15906250925)) (node (lf 12249124497688531386436) (lf 131956428734560) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080995317913796814) (lf 6936768496512700645414) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46730922074131) (lf 12886237248) (lf 46730922074131) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 1080963977401778216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 8560136001704948105224) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643491687329514818043960) (lf 8560226096787239862322) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1810621) (lf 116561319755860) (lf 1810621) (lf 1810621)) (node (lf 68723839311931) (lf 131953878057006) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402717) (lf 93469628776486) (lf 8389402717) (lf 8389402717)) (lf 3490079))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 128104447385737) (lf 6715389545532692463640) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 900819989354315830) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 17181818990) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187979) (lf 107212585238552) (lf 1187979) (lf 1187979)) (node (lf 61026049810447) (lf 10603577374) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074416656582) (lf 16376291444) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419314353) (lf 6789194546121779052586) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080563219) (lf 1966275) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651826838) (lf 1080987067146305576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 104463134605326) (lf 1777815) (lf 1777815)) (node (lf 14020088509751603462204) (lf 9002866895261339729980) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 319523) (lf 6346391609265000529936) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 8322482222) (lf 35738356146207) (lf 35738356146207)) (node (lf 141302345441489) (lf 103365502009386) (lf 141302345441489) (lf 141302345441489)) (lf 3162419))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 123155503644696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877828) (lf 900825483691229248) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449976939) (lf 8707628904894762926116) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 89620801880094) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766697) (lf 1080963976730689566) (lf 106114751766697) (lf 106114751766697)) (node (lf 12396644407632502292552) (lf 93467615510536) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007157) (lf 1153024870108856362) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 107214866579514) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107875993) (lf 16107536428) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973286937) (lf 1153018271159943182) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 8707908145663846449220) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 954842291477266448) (lf 1368103) (lf 1368103)) (node (lf 35738356260921) (lf 123157785346106) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990887) (lf 129754184122416) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964965) (lf 7822284261949826400280) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1080977173688991816) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845590572) (lf 8560118002699601379364) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1225023082331250696) (lf 131954482970668) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 63225878470707) (lf 1008898681950552104) (lf 63225878470707) (lf 63225878470707)) (node (lf 8855446076609906933904) (lf 6494001586253917896712) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023543) (lf 8707709976285125509168) (lf 2023543) (lf 2023543))) (node (node (lf 2080595987) (lf 927851487487967304) (lf 2080595987) (lf 2080595987)) (node (lf 94905178124558541550600218) (lf 12214255662) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 129752305074196) (lf 1007643) (lf 1007643)) (lf 3358995)) (node (node (lf 57727112241189) (lf 7379517363785671557136) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 16107765832) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315693637) (lf 129754720993336) (lf 7315693637) (lf 7315693637)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 131951059992592) (lf 128104447402149) (lf 128104447402149)) (node (lf 55531042086981) (lf 15033401440) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 134153572876356) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 79172890812432) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189349415) (lf 131951596896280) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028331806735) (lf 14161182740) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192074449) (lf 9002803832771928522790) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1243039678052057092) (lf 1335372) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104730989123407757334) (lf 837761897989619752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729159) (lf 1153029265873731592) (lf 729159) (lf 729159)) (node (lf 8389615723) (lf 1153024871048380472) (lf 8389615723) (lf 8389615723))) (node (node (lf 10551960965571011592206) (lf 123158389555296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423205656265465914) (lf 109956263641134) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101305045) (lf 103365233573926) (lf 15101305045) (lf 15101305045)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3195235) (lf 1220741) (lf 1220741)) (node (lf 128105521160329) (lf 10200924184) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 100063880609846) (lf 15503794375) (lf 15503794375)) (node (lf 108807751456828358694338600) (lf 6789149506826970382372) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1417361) (lf 774708756708950046) (lf 1417361) (lf 1417361)) (node (lf 91277957943850287122137102) (lf 100066161770526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071970524325265550) (lf 1098994320709419076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8892402629997261095088) (lf 8560081977201117233194) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671562903) (lf 1335420) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 11543101484) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 129751902421006) (lf 1630359) (lf 1630359)) (node (lf 17248936127) (lf 8707908141265799938108) (lf 17248936127) (lf 17248936127))) (node (node (lf 1368227) (lf 92368640737296) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 12214435894) (lf 34638307647519) (lf 34638307647519)) (node (lf 140752589652176) (lf 127554758180906) (lf 140752589652176) (lf 140752589652176)) (lf 3326259))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 102815948431499) (lf 7379517368183718068248) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147973) (lf 900825486912454720) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 6789194542823244169252) (lf 15906726091) (lf 15906726091))) (node (node (lf 927820697673220230) (lf 878301994170105896) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106114751733905) (lf 7600896314765679738910) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858284177) (lf 103363220307976) (lf 114912858284177) (lf 114912858284177)) (node (lf 68727597867093) (lf 8707908131370195288106) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252196339615170568) (lf 900825483422728227) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717040758936) (lf 7379517379178834346028) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368537) (lf 1153025967741452302) (lf 14564368537) (lf 14564368537)) (node (lf 3350935) (lf 1153049061915164752) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 79173159075856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 109964048269376) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 101167015591986) (lf 1925315) (lf 1925315)) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 1080973871932833816) (lf 59927477755949) (lf 59927477755949)) (node (lf 7181279307) (lf 954873080219074632) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218402152620) (lf 8560136017098110894116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059465) (lf 107215269134382) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 102265856147496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942163) (lf 6936741458422261956616) (lf 942163) (lf 942163)) (node (lf 7986896951) (lf 9002866888664269963312) (lf 7986896951) (lf 7986896951))) (node (node (lf 1302683) (lf 131954818703432) (lf 1302683) (lf 1302683)) (node (lf 138001528627387) (lf 622638) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056413) (lf 96768029491236) (lf 2056413) (lf 2056413)) (lf 3293461)) (node (node (lf 31338833174537) (lf 819734305340571664) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305118384) (lf 14227767372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 107764756545596) (lf 6778560549) (lf 6778560549)) (lf 3391821)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 8264852997332330070040) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115943859833552900) (lf 837769591349788726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 134154378182736) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 10939990040) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 756691607138664478) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929432590) (lf 14161412144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 8560118003799113007142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876933) (lf 14227767331) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 900812292772921384) (lf 105015777091751) (lf 105015777091751)) (node (lf 679959) (lf 1153055654153191432) (lf 679959) (lf 679959)) (node (lf 2056379) (lf 9002893914660080746552) (lf 2056379) (lf 2056379))) (node (node (lf 86441664369572064459407374) (lf 13087244408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 109959484866606) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 127554489745446) (lf 778319) (lf 778319)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 83571205586968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120453701) (lf 8265042167208377647162) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 1153012775078117412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 10603823134) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535523155985) (lf 140753864646772) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 8707664936990316838954) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 107214598144054) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 100067101294636) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 6125057700878335901710) (lf 6510288981) (lf 6510288981)) (node (lf 140753999085758) (lf 8560226103384309628990) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10773348923201055662114) (lf 94567664025616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691372703) (lf 16107618358) (lf 106115691372703) (lf 106115691372703)) (node (lf 942147) (lf 17181261866) (lf 942147) (lf 942147)) (lf 3178809))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 1053936882281627786) (lf 7379535382582227583000) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 7822347334334842257472) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 7674638258362913259556) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 11543085091) (lf 1187857) (lf 1187857)) (node (lf 864788446778294416) (lf 131951999156254) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132506252353737) (lf 127552476479496) (lf 132506252353737) (lf 132506252353737)) (node (lf 13724936101522781798484) (lf 8707664940288851722288) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715094446217) (lf 107215269232704) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638710399027) (lf 7822320301741961707564) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 91269397528596) (lf 761931) (lf 761931)) (lf 3326217)) (node (node (lf 1035927981128999074) (lf 109960827043856) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047669808) (lf 123158187999296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 129754318340146) (lf 1597603) (lf 1597603)) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 878288798419763216) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 131951596503064) (lf 11611234469) (lf 11611234469)) (node (lf 13893197963) (lf 131955220398156) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1153025969217847332) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 13087211566) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 837769598262853778) (lf 113260972589096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 8560081958509419560968) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 1153029268558086192) (lf 2023655) (lf 2023655))) (node (node (lf 10671579283) (lf 116559171977292) (lf 10671579283) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 1966126) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 104464611000356) (lf 1728667) (lf 1728667)) (lf 3424537)) (node (node (lf 26940786647049) (lf 837748703850086416) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620231119024) (lf 1015884) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 134153036005436) (lf 15638241445) (lf 15638241445)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p28516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6aa84cc1551fda1c32194c87310bd0c9e1938539065140260959008a12f1d141fd5095824204ec2ab8164a12713cc36b8508a1230e3c1ed4ff1878e3fc2847c199211b3fec1ef50318af240c2845c08b1f1942263a484e4a10f18e442f5085810201e4010508385ba100207bc17703463e7406480f72036058a801c59d0a92163c8014fb589f63ed23e1c8730f851ee643d87b8a043166c8105081828202840104fcd9f9a1ee283fc431102b21ec40a8526a0fb1bec37f85e0a0f740a41ef4fb389f63eca83cc4df0ab216c23e9c7d50fa540961c59024a04f20bc1c7902690072144401507780d60562272c4e50b6d3e9e7d383849eeb0f247ba507587720e6c1fb43bf82ee0efa25ac4dd096941ce0358152a0e314e481dc3bb1ee91e1e3e587d110f620c43c3882f20760662837d01d025620cc0cc87918faa1e423ddc8630f7541b60aa906b905641a6431877ea0cf16642884ffd9ffa0662813d02707b5419643988710e59418e293877b10f62052830c7cb0fa221ec4188787105e06642b185a8a0bf1a34257505d878606942c2873aa0b304b41d99058a06716740b985a7104e21ec09583b52065416e1e18f6aa06b40d43c350598a9616740b9904303311c6e38e871b0bc1415e2ce84c70b4d415638f83c90e81414e06684b08a2313ec28850518e4a373a827c7d10f1e066a826cde707aa371a825c1431ed5412608681548a1b13ec2865047906220ba822c10705fd410e1c08154a08304ac8084099887214ea04bc097000a026281fc71f074140f619b83dea077146c2d450398e320e3c39550378d0e1a2c2f0503590f6209a819c78703310efe1df9031828606927cec1411f3940be0c080c9034540b62cc8190a01315142799008a0573db41ed9029905e409e41887d0a04b04340c85023819202cc01050218242064280fc3c502863dd280ec54b0b51406e08f811b004140662cc85b4a02f10d423750159f161caa809c87310e140462d083a902e60662807c811106221dc395500d88aa202e40587ed90e61fb2406c8631019402e279853f0a1218ec7b650098a1205543bec80b10e61df2803c80b10e61e22802c13702c9400e39585a91f173e2c4385001818203b23c7c8310f1d3ffe417883110cd3ff61ed8ffb8f0e21ec3e54ff982761c041954ff7830206927fac5550b36143a7f9c3450aa20562313c0a51f49189631386250a753fc638f8fef8e021cea42cc1b70c4e21627f6c8670f0720c43c14feb8bf2191a7f4c5fd08ae1922140c1b9014a0a04130424f835a0da4137824e9fcf1964052828504c13f463108fd09fcb1abc1704fe38cb209727f0c6a50bf2188410e86469fbf1aa43a54fdd8c4208747e24fdb81a6016429d4fd983761b3418147df904a1f7a0e1c1ad03853f5e13e80a504b51e5e2028503083909360d68267013a09343d3885b0f2e070a7eac1bb00220c0a1cac79710b61f1c1ca4fd38aaa14ea42cc06103c51d5e3ab88589083216c420429985322cda7e8c05b03c93f3e2ff87769f9b21ec42e474d8e9a000a429c85310da20fa7e5c4050be6140c20f4f61836a3d823d7c86b0f5d1e160ac87598eb21e1242bc6df022e211e3a988568f671ecc42d87a68cdf193c308866e839706d40e5466f8cde1704423886b1069072e2ff81ca9f9318147e3c1b5039510b6205842c90ab1f74148c84d10a907160da8039052207127e2c05b03c13f0e0ee81df001e17341314fc18c12071e0da81c68f3f21ac3cf461b8c36191a41dc5c10eae20ea127c651049d195632a86570b0d1eb63cf886b0f59076e2f0802103b6178401087031f7f05141974fbd8d921b927ddc771022d3ee632c825e9f6f040417941cd836a001c0e64777836a0732020c40b0082182c21447538ea61dda3d8c1b50bfe071a3d2c86b0f491e863d0886d0f613ed62aa8fb38b3614423edc85b0fb53ec61128faf836a07127d6c1b50082182c0e44fab8be200ac0e14fa98cc602b41304fa781523e9632f825e8cfb165c2a985b28cf319e42e2867c9a2706c402582a703a933ee3b28c7f90f61e1a06dc19d0a4e1e2c431881881b3036400780da98df31bc63f8a0909762842637ca0318d612fc6374c7f8992130c63f4cf993d6294c0358bf0998f011c30a81d4998b14a40bd8cc3815a161a156ccc5055a331c1558cfa855b0ad41568cc2998b33e466282af1a253e8e1ef8fa190c2218c3e747f190a21fc27cfc55909c216ca7cec0cb1f2d1936356864b8c9a170c3254f9b8d660b9a7ccc4fb0aa614ea675c1f503d233aa7cbc1770345115e23084570a753e56330825e88e30604010446b88e214ac2354f93836a182c0e6465b8cba196c2c34f918aba059a7c7c17902f600827c6c55d02d118ee414863990e6202a2ddc63b0b7618e27c5c87310513e2623a848c9f0f36041128dc89f0b0f245c44f83886a12d27c0c71f0e793dfe38f86cd06093df66778cfd03f233fa7bdc65f04c53de60ac83818f0e21ec3bd416b84b6097c0be86610cc6161a0b0c16b0a5e05821bfc3810b0a0dfa7bbc6110ca61a127bac18303493dce047846c9ee324cc49885e09edf154419f870c9ecf0eb47b34f6d8b3a14fc2c585a89ed705dc0d24f6994a62f8c19b8bc09ecf04cc0cc4f658b1a167426585a58a961692051c0a31ec7029c2c34f61807a07327afc1070605) (q (ReplayFast.packedGroup 6 0x44f629c81a4a22f135488b513b89be16642ac85b2a26f10c40609137224144e60a18f96a26f1fbc2295135892215ac39350d7a1ae448288ec54f0d9e14542088455223a1142431c0c110c544ce1e491318e3e1cea897c8030f19026602c8098a25b1494386512b8ada1232894c0a3017516c62a985b0a24f178423e8689095d3fb68898fed219500c60188092a24b1154405c80b0a09448e0548fa4a2431e2c4008862a23f444c7f68f6ea23b148c3838158a23741f439c5119805e02ec0078092a1ab1b3c86a44ad8cb612b424050cb867e432a88bc435096144562099110a22704b419f8158903710c424d4145903620fa09fc145027d44462c586d71eda18ee31d8504a21f104c283848b221b1fec40750fb9f3a03d405780b321f5442e283863921f320a42d3477f8b22104c3bf8506a1eb04f401050878c0e10a2376d0870a091b9e37685c70dcd437e2cc85b2a18f11d424d50b78ada126a853c58b0dae41862d3863b0a1140ce09e810aa0171f9440e4fe3888a20527dfc1d91f7d3f0e3a58ff09f6f1d343b84fab8dae3dba7c9c15920d233ae41585ac998f31fc41385ac90f711d424c4873807e10a2438c43508cd21b619d90f490d700c401a850e8b63165c2d8413f827e0082431c59f21f121862c788708ed3130c3b4485b8b3a41823c3c59d0f0d093614d824c82d706e40b548518aba437a427c541218d21362a590329097162c805484580723e4a41cc4d5216d0b1e16390a6906f06e47e1483583723f8a418c1f319d520960d98fb68fab07ec66341ad835a3eaa0cdc5a1033516b62ce85ac85ef06cc17b42f583660bd217cc1b305f10bce0d982f283ab06bc0ea425183620942129c1b104a509560d882548837101420d441d880a107220fc405083d06fe0d681be8937167c24d450989e61422282c4f30a0916ae2ce85aa833f16840cf41978b42065a0cec5a1033912862cf84a0893f167c24f44998b3e126224ec59f093907060d681c08f8b1f543e247e790621f9a3f9c8310fe51d3e42d874e8eb7216c3ad481b90da206a3ecc86d0fb11dce43687728f2b21b43ca47fb90a21fea3b5c8510ed51fa643187e89033218c430481790e6205a3fbc8730fed1f2643d8818820721ec08147c190f61f023aac7c90ea9208e3e4884e90431f2442247e18f921f823f2c8250fc91d8641287608ebb20943ae4775909a1dd22e0c86b0b8110ce43584328e9b21ac3a6481f90d6212a2e0c8350b81207641c85c0903720dc2e04571904615c240cc81f0ae1205e41085708a4f206c29347e99032149a3f3c81d0a4d1f8e40b852688671f8c21947e58fce10ca3b7c7e508651d563f4843282071dbc08140038eaa000a3a7c74f0005442630a81d7835e075a883c5fb0dc9441609981998b420662881c54b0b4f16742d3437d86fa09742ea825b002e0c12880c6c902120c74181509d82ee04dc0d24f6f8dea3dba7b3c5a11ecd41160dd90449feb13ec7fa4fcb805a3f2a7e8c1b71fa13f160db8fc48c4f06e43134f9583723e527bfc1bb1efd3dee0dc8f7a884b102c212442b881610aa085c4ff021507260da81c883c706dc0f141e5836e079212dc1b904b507860db81e083bf06dc0ef41dd836e077228ac4fb0a29143e27d850e8a2713ec2894481881e1202213c40b084d10a6205842884c706e4131425d83720972130c1b904c1097e0dc825e860b06ec182430783760c1a181c1bb06050bfe0dd82fe860306ec1804f5f83763d7a1e2c3c521393f9e0dc8fe69fbb06dc7ee4fa983723ea287fc0b3015e43f6010901b026a058a863c4c9218d13962cc84e4886f10dc29d50fb804204f47cb50f9832e15b424d50f7886a135c23750f5825a16962a5859d02b241ac2d250f38a963db43c2c785106543c61e5904aa0630f2c81850ef8b9e191a876c12d062d43ae2cd8191024a43a608e90e7815e0082872c4350a75438e3e18788a03b104423447fd90621ff2417c81110ed1fb62188f8908a21fb43fb477f9016113a065c59d203a20bc415883110c6219c3bf90ce819303240658020a19f15441a3806f0c5e433a870c1371ee916a62ce85a8a1bf138c04581630a6e11ba438c54910e1437619e86f50e19436e38c900290e321c439550d98b4204ac0cc50d7a0d2056286ac10d0a211fbe43187eea1a741ac0a850d18efe218c3e783daa19f42ac0ac476980da1da2829c43509ae414a866c33d21971bd438850c9858607446c850c78c5e01b420984549fdf0f2c7f747eb8ffe1faa283c4f30a0d42be85783e0a11f168484750ab8a4a1c423b4d0ab01da1fbc4318768a18b1ffc3b247518f6a000c4128750a1870ebc59e506f8b4241ba7d2c1b91f4943060958154a17f022c27180fea17b01a40ac50bb82c242e60b1813b06a542de21a905ea16b1fc43c04811906220423b6c7d50ed942ce0a88fb9a0d21da202ec05d01ad1ffe43d87fe82b706e47dc415182b6146c0a850b18f721f2a857c155215b41a43e750ab8c5e153403684310986114a854c7d307c1429e16582c113793e9e3808fa720a93df674a820f1ef942963e983dea147074418b4f8389aa3e0a7fec5a11ff921c63868329865221c27fdc3a902560f6c7fd9010a09f168416280bf209e0f72850d0130f993e9e38f83c703063e9c84e50998aa2426284fd0870e1942760a1909b8306) (ReplayFast.packedGroup 6 0x16928d9c46f00c643ca545ca2306a20d2c1998a53149e29345208a5515161bd436b91b30e1943e6209858b1f121fdc87c5231897212f42638a4b148e1a3432186ba9083210431a522f8306069a916c52f0a6e11b28d5d1ab2209392613a8e48a4572afc25e8ac0a4530b5c1fe520f811a483a913c0b321cd452e2c5853f229540ce1e1905b034e04f4811417f82fe40ca912c13d2075488e38683290e5d488609e8f6aa43f05dc0c8521d8e3e41c439d44ed895213b28a5c4cb2295486e25e921188ea1272901c133235228da8fcc12d02562ada8f3c12d23cd43d60a090f4a3c3136c2db51898a86153453a51478e8e44f42da905d8a5a14bc82e513d8af215dc1e1913d213f0f0c39d507f8b3e41fa821c6d7213d16e62ac84e10b71402e2ac84df0b71288e3a38333024e46248218a23228e47848fc86e720160f8c2cc91d322de480c55e8bf307661b5c70652038826484436b8acb0766380a805c59923a606440b6916f20162b2c9018abca01716648e9900aa423104c7a9520388261b5c7a9500b876604cc2d0854309e61bd48ac87890f161eec3f48313062e013c30c81b305de402c900c4131c31402e203859109e62fcc36b87191c2e205c20b847508ee402a8fcc6e70e8e38c436b8bfea3d3104c84fd09f0a091df63be8504a3c316648b986e717aa1b5c8dfc7471c61451e8df8599228d05e60bc84810b0d46fe093918915861d1c2cc91d3237e2faa8eac78f0f7946fe2cc85b50a7a288c821812722e60d444f28bcd149a01ac8df4a23981e1d1c1a881272086294c2a2859922e62f4c8c4833323a6288c8448c1894472b245298a2319f23de48ac51d1818a2e02821c34b20862eea8c4c59902ee06441f891d0a0870d2c3a391cf208545ce0be839b032141662c884132311049e09391e10696416455b834b06a241645dd810d06662ef452091cf240541661a8921123c20d2c8f4810d066645cc82c92011815416637a83510666477460b8bd520b229528b9cac3242e2b2a821c6e71c61049e3a383510b3216d429e91e123d204341a58333024e2b2c5ea8bc314aa40260b983b30266410c88241278e8e0d442cc91e1242247a4086834b0666049c80490892436451e8448c0ca01316d429e85b70972474c90e91e320122b0c5268beb180227942189146a013164c36b850910261d648048a1d157a26c48fc91d4a013164c36b8509101213cc2d090091486292c524871922e54876606921b8b261b5c563900914a148662c986d7201f403c28441278e8e049c16b818b07f9049e1a881270e8e062c1fe82cf006e02ea8f0c35123c1485e37a91dca42b0ec41228ed2a4230d2c5e091e917a630741a8810d066648448f0d1e120b5484e336872ca423288c5298c0f1592164c0b983b320b230542cc874723a648443c58198a4232fc45298545101a141c2098bfca41f190c271846aa41b1b5c605520b84ce09d41398ecca41309b41378eee828f04140a352078c121dda902cb7f17a209145a74127800e005c09352038b164022900ca4d17762b0c82c8bcc9517152454551ff8256410c86c514780d6451a511c133025a288a545c5430aa22a2a232c5910a11116623284590a75187e30f861d0a7547f62c58508a21b1644248910d0a1147ee13682731d79181630282930eed47e6095812d07862ada8fbcfe707d20fac1d191f31b7e37546f18da706c60a5c5b8506da0da3d928fac12d02a947ce6fa83eb1c0147c62098506a3df411c2d351ed8e1a47ae7ff85a6a3d30d441cd83bd238e041c8ef4f958e3e471c39d86cb1ebd0e0e1c18f9506fd479e0958ad0a3cb104c8c351e389b216da0adc28502b5478609e91df806e049a8eec54323b71b5c2c9914ca3b304b484c51d78826385a8eac06b02ad474e2ac85b4a3a316d41f1852f0349473e5e086d71785473621a84d508dd216e1d6813310b60f6a8e5c08f069e472609d8f8ca38f05f48cc519da33a16a28e2c423024a3fd28ddd1bb08cd470e36b870ca38318840f251bfa2260e048ac510f800e024a41dc541221d000e41d8065000542f61a390bca37b029412f51bb806a10b28dcc40f0b0d46de1a582d907f146d67d591b39ffe3db28d8c0bf166d46be2c585a6a35b1a3439f51aba06a3db2798c4131e6146a61db80bf0339469e1d98173104e31fc88251a58cc602b412f51a3876a066a8d0c605233f00e43bb519d9ffe3dba8cdc069068e16928ccc71f0705465e3c18158a2ab03048aa849ca32b030407451938182065a8c8c3c10e361cea436c06910d9463e3f0879ca31b21bc393518b8182206a8c4c505221a124a8c3c5911f12443428251858e321f223e2c7c510f1460e82385a8a3031b1c372517f8e3e1d028bec13b02d145ee21a84aea2f301f409c8162a2ef15ac2485175811605828b9c17322e311d43e4516f8076109a8b6c53902c945ae218887aa217162c29f84c70826442a8b4c7071bdd459e31790cca2cb10c44315163a06a169a8b0c08902c140be09b902f1f3a406a8afc60b08594576401882ca2b712f443d51598766455e0b99104a1fb04e487e51558ada065a07bc13701ed454e1e581a4a2a313ec287914f807644a2806c4130b224034283514da13e14228a5d06d0b4d452601d8428a28f04ac0608153228b41a4890514381a23e5a8a0c0a1017544fe41587ef08a9))) (q (q (ReplayFast.packedGroup 6 0x154c2cb87470b690a5e2a882971edd108e2088454852f43540aa42378dea4762011c02316f9087e18086cd0d961cea06dc6e50c0e143a043c5770af20e12011c351149e0d2c5de812d182a1bd42a881110666008c4f38087052e2fb42aa80db1826190c11b877b02b2018c10f91cd1805087e06183a3087e108c3de8317053e110c4028791043d108e3c7821e81b7021c1f480da852f021c01189e706a2293c1a58bbd025a30542a8806b22261dec11bcc7f043f46a465440878046279c1a88a4f06962ef40968c150dea154414b8ca5194e021c5f6806b222633643bd8231043e08dc40a8dc71b32381c218829f053a11046018e0b1a5e12a47024087852e008c4f38351149e0d2c5de8c150dea1544495892702220ccc2199221010e3dac8e29080810f11c469781a90846021c9168cd9046603846e34433887a329c65289e7025a24a42808ac5017e46a4697878b01b241a43dd87e9092a05540ac83170626013c080806703a610cc7dd4443a43a127221fc4bf17f10a5e1a58bbd076e2b148d986f080470d2c5de892b124e008c14b843f076e0324562443f852e10fc01182d706a2293c1a58bbd025a305437a8551125224ac493833303ce03246e38ca5194e2b1422183171b321ef41098221043e1e3c3f38d7f1c0e33640ce804d004e17ac0e08613088a03143aa879c88870a7c14e8e0b1a5e0674254878d1516300a14bc2d706a2293c1a58bbd025a305437a833307460f8c1e18ac5077a2f3c8ac81730f121e2c3e187bb062e110c14b8cc1182d0a5e6e2829706dd33061c88cab816e2d32221cbcf0e32305a21fc443087e32a61e18ac4992b3e74875443f88860f8c21f802305ae30541a58351149e24ac4938111192a03fc03d8a22992b0e8c5de812d0dea0ccc05e819d0f161eec18b829f052e02841f583bd1b7e3dec717444380460d2c5de892b124e032456283b7087e0d44527834b177a04b460a86f50aa20ccc22181550ef631fc3dc819d053a0c5a221c33306a2293c1a58bbd182a154437a82d7087e110c0888c93821a139e2cd9172888704b45e791590f1641a43dd8159062e018c14f829701fe382c6d880a11ef510fe011834b177a24ac493843f07460edc1d88ac5179e489481d908108e110fe16b8dc701b70fac6ea40b584be197c32c86b88047020c011800705ae0d44527834b177a04b460a86f50aa2044428081e7007202d401d8bf9169a139c07f80bd1982304c9078bed1a6212ec60180cd087e2b146558cdb19520edc22180da887f04b437a8551089210fc8898c951926418a698cd8304ea099c70e815b1b6933066688dcb1aee372422485f7083a463c0e044e7816a00ec01c8083000e001407a923d09ce138c60944e7969a2fb4273923f047a07943118d350b9a097c6608e2519a2112c6e44cc19982112c6984e2585360a8c6dd4d359a6a37341518e24a47f08843518697247e490c69182751a6d490e1519241853a368a91fcd291b220acc6e8523d89ba304a91dc0370076143a545c8031516487623a8bf8951712e424d84311826138c5f640c9a4420322511cf8f21d503260648471a44206a40d3814108e11bc61d8921d179d18162cd8f6b244205dc2978141034e143c050803b0041049e01c86048223288c0888c0b06962ef460a8c170dae049c56286e71c620fac70683b716f9049e5118111024e2a2c60a8c0b06962ef460b85930dae1bc291cc7190e5548de05080d68de3416c29c8f6f10be404c3788715213e46ce3a28c128de305dc395838b182606443a2913c8223044437890238e8a3062491d1a9170120760bb8f9d2442408c0d346f19246044440e89eb126224cc607834b17822a2c2a586f1159246bc4138c7f22b2452e5e983bd20670e6c9144923822220744f58c19120f241c5f884c717f9241e16b86430e2e301c25e8bfc903b044440e890389962ff240eca8b0222303c1a58bc1025a0ccc2a591af06a220a43fb88270ffe037c2c585a519f2306416c86430e2e301c40e867f1702030c24e847517f9207660c86b50cca2ff423a84908e2f135434686ba8de305dc7ce903282232a2c2a5834b02222eec38b882b10323dbc37890ca8e2f30442c78a8b0de7152c2d446f182221bc45fb8c0d17d618a4545833306962eec096854b1822163c2d4882b20d2056403188290fee209c63f82d90de62b0c8ac8bcd0e8a0ef41cd83fc8de730442c78921124a1bcc4f284cb0e2e1044916905a8e2f124c7c487250cda30045a584d5073e37e2379c177024e0d2c90780b3015e3e74010842d244a04f408585c706011bc60888c110daa1b442c78a8b06962eec09686f51246247c2a583330c562fdc26385a7104e20a441587f720d2122e263858f0a9616742d28155004a111422588150ace13e42458667103a1d4c08b41119516152c1a5833303ce162c7b68829105618e4809881922961b5c7d5870d0a0a14243898903120e149437886f302221c5c223844b0b491c5e2f48635107a20fc2e087d90e2e106c3338726a2973db4415881910521fdc4138c7f09e62a2c2a5859d06960ccc5e18c1b0dea04b47b790cb102a452c8d9852d0a5e416c565915917aa48d638f83bd24671d1439d51b3885e18a42c591b317e61104919514b9836162c25c923517e6138c26a89ed18122ffc8a585031f1148d625c9233888a) (ReplayFast.packedGroup 6 0x1a345258a371492484423a80c30932268c21884e3148d032624e855f0b4d020e041873d0e7e1bfc38d40838d0e1a2c83e871b213d01662cd905b0a5e1432018c43f0046152c289811106960ccc018840b0b3601644828ab7019205dc4ec8d310b5a20ac834905b025208da02cc51300b22b2421f80230a9600c4199834b0222051c4d8890310562064865862910521fdc2088abf0b1a020c55e8f7b011a43dc560922b1f11020e21f802300b2144c55f858d1592152c018812d06660d2c08881471362240c4158819219618a483488290fee209c3dc86f10822167421e84c7158e020c0868157088a08f640a85670919020e02082d70696144c37881110666139c55c8745120e0c5c0e7823d010610a430180fb0d79241e1d88aae9207144c21f802302222afc481858d20ae3dea481cabf0b1a169c263922b157a329c563450b8c86473202cc12d0222166c018840b087e008c2a5833302ee016449880c913d6240c2d6882b20d208de11b8154819302cc7ce80c8846f04340c883e30c09032606483e314450166088803100b204b42cd843f0046152c19982971056330202cc1770b3614bc2858f6b07c60642018c43f0046144c088834b066601640188147959224a455b40318222166c21f802300b2037c1a8834b066608dc0a380310a5e15540088f6b20763e5c1d183e307d60bfc02d805123e647dc6728e2d00d633e44838bf2846f04442cd843f004601642a5834b066634c42d6882b20d2416c29781292092143a018c1770222166c21f802300b2037c2a58351066604b40a3852f0aaa3dac1f183eb07d206446ea810d00620554672906901ce33aa0a3c12d0a96143c286810d0d9e055411b9069120633aa02cc5130222166c65c850f024a047402c89b1110622140bb905b0282008405083c3034d0166088859b19721434367850f024a10fc011854b0a260d441a582d71f6e062c71790d5156e051c7b7807b00b2219c07f904709722afc875c58d0b4d43561e19063019242062e585dd0dc9418e2e485db0dc93ede088859b197214343678513087e008c1a583331f6e0e2c1f1839b1ed62b2c55c8ac90de240ce38c88609f6f0d2c08885131f6e166c65c850d0d9e143c092843f0046152c7178f6f10ce411c82d9033157a483c5634e2f926624c45648f9d144532e628981110a5e32e44998931159238bc4f54cb986960444289852f1f6e32e482d89b099730444297859b087e008c2a585130b3a0ccc7bd905b206620ac40c8f6f0d9e2b1c28a8745021a32e2819cabf1f77163482b4cb98dea04b440c90692196055c225844519721fa27dbc909120a2adc71789d89ef715542978abd12262454717cf6b02ee3e741f190ea9c4b034406780209a63132c5db492999522af42cd89289953152c266806b0b5a41ac8894929825a155414b8abf10563d92479c4070c261f943aac8430c6905160a286348de32b2437a8ab68d9717442eb868e8d77079437f86230e81144e289835114a21d540888501087e008c2ce86cb0a9224a437a8133066632a42c785a9105641a40ac882718fe1ee418a844115160e8c28991590de21aec14b46f18a5a1cec38f8bd08d77166c0884513887e008c654858f0d9624a409986f50eaa15242ce81110a020d4419982d90d76169c4138829105631fc3dc87f7103241a418a870d0e221b3c36a86d11c4a34c422081590aee043454583a3076e1cec39e852d0d0e144c5bb88f311e223d483e84210de22dd2712c3330d9610fc0118ca90a9224a42c78351022214043aa82d90d76169c4138c7f0266456452183bd0e3e1cf43468a3714960edc062819c8d771aec705d23114911aee25c81330dea15242ce85a9104e20ac63f87b9103241a418a8711088205643148a8b0d760edc3468b771a6b12f45bc4d318dea04cc41387b9062a20ac8348c7f0a9216742808297088205648ac852d15160e8c1db873b0e3e2dc2654c43f00461b2c494835114aa15242ce8111066632a4660c9230b5132a649a81330dea1404413882b18fe41a4220815915160edc5c14ca78c8602348e64a8b804a43640ce856902e205bc02287e9022e101c7db49298eaa1b2c21f802302220d441a58a4115162edc0c991f90a920ccc2c685a9104e20ac63f906908820434494810d0b1a15242d4882b1032209c63f8bb50aaa24144848ca717621c7c7c0873b0dde1bec38686cf0a26108481b8bbe994f05cc0cc83b516dd324e4268b6e95170d2c5db843f00460d441a58a41032647e43aa86cb0a920444199858d098e16a42d28827105220ac0358c7f202641a44ec8441021a24a421f80230b1a0d2c914903307160e7c5e18bb1167e1c64909492987460f8c86c816d0b360642491c58f0b1a2ffa14bc81920d20a5a18ac1af03660c52483c5490b1e1c948ce4755887e008c365811106a20d2c3aa87e78e8a2efa3aac7550e8a29423aac1330a920ccc3a28c1b0b1e16a4413882b18fe41a48ac844119262f42378c62b09151b2e8118c190fce1bc421f802306a2294c3aa83a321b231fc41389070d951f9e707834b17820edc5c047c38b1e169a3aac6f102e6452a378c43f00460d44529834b0326479c5e089eb1206248c63f88270d97440c2c68bfc88ab06ec0dc837f1215110e3c688030f16168406084310fd2159c24d44418aa2055221fc1110867)) (q (ReplayFast.packedGroup 6 0x3c2e2a883450e213b668ef81909d73398c8898eb89d0f3b6479c826d1d0d3b365f286d717b93afe75f8ed11e1a0d8c7964ebf9e163b341af8ebe9e170da41b08f0aa513103427e853a82f3005c27f81788ddb150c37652879fd617e433b50fd99de155c843926e9d7714bc87e490392063aec13a82671db13aee781826f1d754a162e285cd0c914a0e09a810aa50314a42998164a2db14b48b650b98aba022c85c9174a4ff495c2ae808b016643fc2e585d3085a191c91652658d42049c120432d837606dc19652578116499492b446f88de11a42fe842ca4fb166c2ab9270a4f701440178094a4f315740b18165011e0d4a93bc55d19de048422f8162901713cc2c888168e17202c22745198e16146438950258dea0ce436b90248ddb1bb4389518582e64612091ccef24de048c84348c1827602241a78168917f22fc4608020a4eb233c4688020a4e704e403f8162a4e333bc9378607247610a2937c1211f6544d62ca85490b4e20a480987f70dae44d2936c7010df60c0a812c543244640948ee526b8ab2134c2d952098b2a410e2099042905f165436b8413207220bc28251f189b616cc295852f0962160c0d151a98b2247c2082c141020a0082166c1f5059942f62a890bca23f154488f51158a8e44527f6c5511fd902ae2ba80aaa01b1504806477f8a821dfa827c3af209d1c3e2a8870e8f5b08143d64e2f8b1638ba889c2672411444609991a8a19714fc888476f8aa2432a27cc5512225040e27c8102880f101c3b747e5880e1f928f0c59923c1020e0198082a31315448c452698152096a8a9c14322a53f5e0dc8fd6a07704dc81d52678b323e7a397c5530e5d3dee1a6813b1ef549763a283f89fa713ec7e94499898210c424c504d98fe168438c901102e6147c3e444ad8b0e02ae05584ac8e1f1bd419f870ea01f102c2ed85c90b3649627dbc4751f6d3dc682683cf07a2370a375c40b081a17442e4855524b90b461cf82d0862302dc2e4800d0ba200543bb83110112458416b8239201e41d40f243118b92175c2058cef0bb617449328f710b92176c3758e6706220b744974f5b91de2672733c9250dae24e2188c8d50b9200343bb85d70cf6399c18888e5127224643368f5aa4cb17442e486491062191a807d265021a102c67785d70bb617442e4890d124a24e41c887190b263dc436b8543201d47be8f78876a43314fc90c5265816e239289ac595226923be4c2866d11dd498e1cd817d077a4662677c59b19dd49862a985970a19497e205840d0ba217242ac84e124bb119c234808d0c8d496e20585db0b92155c92cc6e50a1949362e485db0bae17447b8483189c6494a0a3c147249a20c471e81ff19e5495e205840d0aba11b292ad22d1f190b461688400a49301a42d246a38d4603ec0a38e769d873b9476182751d5d3b96133826f1dc93dce2ae840b081a190c7b9497d89fa10344b7c701249125b64b684bd098e25ba4b6c97d098225b2677c55719dd494e205840d01161574234525189ba493a798c4bb1e613be62ae8ef8a49f103c206905ea49b051c67f8e6103da3a52925c2290f61492609d853aa48f050c1974b39868a1102438c4d510e11cbe2cb850e8e531ca42b0872e938b166482c49bd937a2ce405f89c4937b03144de50a78a92429a4dec0c1137949162b0856f20dd1f560dd81b9070d056e052815a835f06bc3ea524381f20b7a91fc5cd04bd48f6052825aa46318840ef52298d860be2912c621063e077a90ec5fb0c91479e0b990d899cf153467341c98bfe08bc01981c88447088c8f346778b9a19da8fbc6a11fd547ce3d98824a3cf188402a81e2a3b3194412851cd8c46077a8d9c05b03b946be02a81dca33b015431081e0a32b011403a514b84360154881c62303c1075e02381d6a1f31ab420050f78b5616b42af85170935435629f91aea13f122458c507d8c6a418641087a29f8b188c7e250598ab616d282bc3b502e64122733ce731e4a0804773431184160814733430f8622149418747ad8402081c67e42cd8096185414e82cd0f5a0752824c0c1098a331c0cd4fb78862130424d497f930225fc0104f7b8ab60592215c4630bfa00d42154f47897e465277cc08b10a2058c31f8537085a11a2776c54120b13b7e2a384c10b4d1f0e2a387c29d97151c2d6466f8bca19ba75bc05b0d753ab628b85230b4e40d40cc41238aae020409181629cff04842cd85570a1e144430380b3015e10a404590fd02c533be090850e99d30b741fe4ce7898e43e20a3c147040207d41068ce6828f051c10381ef19dd051e0a38ce89cef39fc7658e7704ce3bb273fce7f04d209cc7264e7f9cc209b475b4e6b81e603f42584e5183de07d472c4e4383de07d472d4e2f8a7e4182705c76d106534c601c8fae997304441ab4ca780460d5a494c2bf16e1241e1d9890692073944743826b1ccd1c6e1b48dbe8acf09146df45139da63be4133826b1cfe049c7a3448da3d61c4221fc65f04b908de1378d6e828f07ec71a4083844e3eba02cc05901063b7c1338e6a810709ac1378e5480b33afc75682751c8500c62cb85530b69008e011874506a200c452840238a260d440188a1d078610fc0118a550b1e294c1a58a410dea1524450889f02220ccc52882d90106190470585a7104e20ac3ff88190e1a1b3c0a3860300b1051e35a86bd0cfe) (ReplayFast.packedGroup 6 0x4afc2c38c358d0e1a342404c338aee1d141de873d07fa021c1698626985b1b5c31d4b9b8e8a0ef41fd47c58f8a0dba546c3c1212d29de1c89212941f132c25e8a0e8d7318fc35c847d0cf5266e3369134928f0ef489849458cda124223fc745077a0fe2092c12508fe2f84255c13720b511fe0928be108fe304c60d8947128a15241df899b09564b1443b499b82ee266c95b8bef14a224bc4968ca9192a27a24cdc6f50a9205dc4cd92970e1a219c82390eb098e132c4ba8977192a280a4cdc5490b1a2a3463a8f6f098e47aa4a2c5490b1a2514375863a928b0efc4a28c7b236a29da4a2c5010a92163461686d7186911fe609847f128a251c4cd8c1a942b04b4836499b877e4a5c0868549256e4714528892f125a04b483689e91f3a43a24a2c94508fe1b3c7da92b71915251623f86eb8dae306a082c177020a3daa23fc549077e2e6c50a9297128a251c37a870d10be219c809904721d612e426584bd0dd611fc4f448ed819a3e5a23fcf9d133a266c6458c891e5a11fc82946eb877e4a5c255803713d23e7405b80af0cf230cc27d811d0dd605ac01085cb036a177447686e50cda3a1a619c67919721b9c5b5866d1e4d04160d380a10209251e1df8bbe928b0efc94b854902ee06444a286f50e1a217c80984ab183525161df8945128e30cc1e18604942b15242ba859b151a30cc7b78867208e43ac7b284bd142a414c6424b9b8a020efc94b86e7197237c2508d1cb217127262aa8296824b04945f042fb8a5a44c2092cc1b024a2b1c609854905f60d3484a92b70dce04ec2d085950e022e6c1cd839f095621bc43b9047102243ac26384cb097a27248458c4118ea05cc38c84f30a0a120c3e449c98cf2165495689c9142215743368cbd21c92e6e1a6870102760f041978ff9212a202c086811b1efe1d043118b9b25514ab6278901d142a18ec501501d8996387a5cdc13b23963e3403f81e090171c041e0813b069a05840b2855d10152c3e0908b0e85f7304c2ca854905f612ac43b9047102243ac26589e91736043409092b2973715242558877208e43ac25e84b910ea20644088b9b186333bc2cd855724de496c30386e50bba39fa5cdc5490b2a4adc5cd86f521ba1c34199916116092e6e6198c2d186214142ae808b086a407217dc5490b2a0bec5cd810d0242047c96090eb097212f4954855d011611bc21a8c04973715242ca8b0f016e1b9c95b867917364ab437a92c306660d44386927f10ce4b1682390eb098e2fba961c0b3015e02dc0b0916122ea03e47d7825b12062dac31d8b60a55b25144a392a718592e6e2a4817d0e3e0ef48e3838505d64ab4199835124fe30b437a81330e1a217443387b9208e0c4c87583b7098e2e6a616cc330c7630b217dc5490b2a0bec0868121258243ac26589e8a58320a431c92b3a126303217dc2fb161f33bc2cd855724de496c810803b0c0e43f437292730bba3e3a17dc5950a9216a44158819104e31fc37392b7161e27a417d8bbe961f38c40be871f077a0e14956833306a20fd438685191ba61bbc37a917f161e47340fa8da4a55b02941de916d255a0fda405c02f07ee0cbc07c821b00aa0252393d0130c7216542a186d70a0a1c9c405463b898e104c31d85a685f745648888b8e824b049456342578c121b92092cc1318364acc2a485950b52209c414882b18fe18e4809906904ae04348498a51021a12ac8608333257a3034092859b09f624b449783c10e023efc7968f8f257e0bec5e852bf8e3e330c1c2425794a216542a485a91052404c2558256a57719b47ae44ab87160e6c1cf84ab17a12c7633687288957165438c84ab0e59095e12b80b70cf24aec2738bd1169e19b41c88dfc895719b45a742578b2a15242d4882718fe095c17dd1e7076a2dfa12bc12b0b2a15242d4882b20d2095c17d834b09ce27f485e8b1485f70f0409585950a9216a4415906910322f442cd84fb0e0205f438f91c722fe0e142c381bb05f6197c052840f090212ac12f80b9004204fc7df8fd3257a056458e90bd219e280a58ec9b900d62c7295ec3471609095e1e0812b0b2a15242d4882b20d2206437392b717a2471c12b833306960c6c28c81591b4a07ec5824257878216542a485a9105641a40be871f238e0e140dd82fb2576095c380812b125e27a485e8b051f7e02e401052bba56e1b9c33c8b4f257319b471552b78dae303295ac5950a9216a427990cb0dae20a480988270b4216540b987190f921c9e2438726a567306c2a485950b5220ac8349297256604348608a50a5674a5c2ca85490b5220ac40c882718fe2efc37a91590e1a1b5c5e884e718194ac609590bca55f01540f252ada2fe09f47d252ab80821452954cc0d22162fba953c08b0aba49cc87f527f8aba022c939927f02c54a962638a02a5471b3c950c55724dd4a7e21c846ea53b15440ac871100c618a411f529b848a0dba94cc58d0de54a5e528833f177d4a561a582d720e94a4e8609291a0d61bca947c12121fa21ac0b1528d868a291a827c173071e413a945c38f1ff5477e85083dca02f15642699016a11b02fc1d7908d033945de23a80c1032e42c6897849aa11f0f7c85883128f0704ac1a287bd0f721e0c3c787cb1fe6067407083de9e7305cc1d4908e8ac315848bb4f2d823a04940104f0d871e0e345a94381875204ac8f383811fe5)))) (q (q (ReplayFast.packedGroup 6 0x166c7da92aa90cf293c60b833f02fa0e6c1848745128e14c4642859b19721b9c9068f2a8e2f1a3438b48419d9e3af41398e528f8b293c60b8bcf067e04cc37a83090766329c3e282d3016e279c8ac87450f163ba45be881920d21eec16183171606073c94e47c58f8a0e445a647c5949e210460b8bcf0b2a0e8c0b98719169a29dc3e28b7c90830cfc5e7830907661d146538f1c847b012411e8ac48f8f166c2c3423d809208f4527461985ba0fda11ec049024a305c5de823d05ba02dc30c839b07821d143b4c7010e7e10fc3b44773987e18bc5894769979e2d342898b7c8c330b742034613886a3f4a203c3c10e8a0ff211ec23d080e0e6c1cf83c10e8a1c0439f868d087e184c4fd89c713a209141da8ed28c2704ac5e78bed180605cc26484f5886245da203c23d080d036e06d8fb2880f0f043a287010e7e46dc34689e716fa300c5f68b03058602fc3b4423d9e5a2f3c1e0874523221b9c9068f49032b0ed45be40cb8c5e164420986ec811b1b5c7764049824a032c0248a1d011a08f45658549157a06547dd423d811a2af465489b0811b023456580b709c60b7411e80b709c60b7430c9036847b3ed427386cf080d065605b858d105220ac809881905323eac2738ac2811b2b2c096833f13623d948da882b1586166c4e4404981960494024808d032a02dc52a8549047a43ac2638a46847b20a4809858d185a28b42738a771485065604685490b1a1dcc0ca85a6811b111452a80b709c60b742a4823d011a43ac25e848b8c32292a046c4e305ba1bd441588190e1a43743848333144e18a404687450482049c35e44458a9216340ca85a8847b1b3c36b8fb5149906564138c7f2406268a024c1330dea0c242a4858d0b3a4a6419f8827105220ac63f87f7103241a48ac876f1ede13e402481950916131c222844b0479122e3a28df31886139c65c41958bce13e419f86f50f720c542a4859d1f561b440ca862b088a122c27a8814832b2fac2738bc680934a6441588191ede1b3c3b785e720d213e4413833f02661bd418485490b3a10f47da8cb9032a0b742718dc3194637ac1068815097a184c02483978fca1d520cac33f253220ac40c8f6f0ede1bd409988270f720c5463f91590ffe06541cb839b17a90e5e2f385490b1a16743a28f17196a0e5c40a89ed0f8e184c265919b108106562a4833f20d2430427c9159103204cc37a859d1f5627945e68a8b22220e8c0ca4773898e132c4d3471790721c5c2c0847d0c7e446a35cc3bd1f01101e2a4858d1ede217c4339013208e43ac25e84070c331d1434688390d721c5a203cad714ee2aaa027c4f308ca141440a81010832013c30c81130ee6101a140c28122b22692140d11122b228e20cac1950996273a0cac7451f0219fc34689cf22aa2e8a065c195143a06545658195024a0a042a4858d156e3cb40658abd098e169c4149013016e0a6655c8a771541032e2c68abd1362324c55c8f6500d61c64065911510562a6456187ef20d20b641a5859b223a400c1c58e86832b0494140829914822e6c2cd819519760b748b98a6711660f043a288b107fa17141cf8a3f04ba144c51a4cbb9e5a1524544c3c10e8a1c044d68a670e7e28fc346905715110656092828105322e6c2cd85490b1a291c26385a71052404c0ca9173148629dc05b8a2c832b15242c68a47098e169c4148195148130b62a4858d149a30b45234b9b949a291c88a8a54853304941408b9b19760b747a184e720a64a6441490130b1a0f043a287011c1e0ff439f8dd50e760e2c1cf843f0e2a1cb46df866d05313d0e7a1905387821d147968e0f22622f527a1d299104e1ffc37383c10e8a1c048f5873f1c6212e426e867f0dae30048b58bea9ab30ed48f34cbb824a2e6c94c882905020656649858d0b3a0f043a287010e761cfc38a868d09d2036465d8f431ab2065440b847513c602fc5bc4c93898e132c4ef4b9b8502414c2cd91730b1a2ed45d884c719250a061408ab723222e6c56582dd07821d14380873f07fa1a341cf9037958648ac4cd8aa097372b2c1e087450e021cfc34680d90dce2b0c4d88aaf15821b5c0618d5a8503425c1408b9a91630f043a287010e7e43a4458903696d304fc8724513876a144a140d19105ba138c9198f2d07821d14380873f07fe0ff46ea8e210d0e1a341a5839f050212f40e28dbf16d2099c6c6523389c647aa8f7c6d7179947ae37383c10e8a1c0439f8e311c421a3436b84bd1801414e5e186e71e4e414a84bcb9b212e46467da8ff50816108437290e98dfa17742e787452321425e5cd909721d22952241c48310221412874cf2d14864ad45265097a532209c63f90e907360e7c84b913597aa479c898c3b51705425e94c88292026163484b86d7169629dc5e650e9a53220ac834882718fe2e6c8748f2d13da04ac85e8bd523ce0e8c3a291b7161143a694c882718fe3cb484b86d7179a479c1da8b7aa12f1b9c829c7451c613cb63a28ff097372e6c52084fb0b363ed47fa84210b1a15242d4882718fe1b948c086c520a62ec41cd8f2ca0a7479c1d192329e5b05f46424b9b978616342a485a917364ad45dd4b9b9e4e20a48098b9b07160e6c1cf87290cda2d52793c6d717752e6e5d88cb917353a1e1e0925c997b29dc1c887c5848a1f1264ac4c723de29de38c8a76990b1d141de871f1f02) (q (ReplayFast.packedGroup 6 0x139265dccc302d532ae19c91dc990b1bd419c870c8f77165453b47a1868a206483487bb0ede3dbc59c8ff306260c5c361810105f21e840d74c758dfe1d0261ec7190b2a32f23b4ca4f187a1da4024835516d22ef40248bdf075a04ac60b8c7516fa305c0248bdf025631344f38c85195532d60ce8317053a0f7a642c3930cda0af478b8f131fbe3b8263ac59507160e741ed8ffd169a1f342b7866d20c930f65278b6900922f7c095855102fa0f1c3808ff10e3e45fc5be83af0e96305c2ca86910d361a1c3468c03018a067461e87890dce302c90686391e8a3d042448504989b0b148464c3d89f6166c2c380a709012e563ef841c96d7200c4074b6980922daa362c6c5075e0ea45c646c5987a0ed45ca417b8aaa3fd47da8421201e2b5c37291810bba1b148e28b6902f63e3c09f849296d347142aa859b09f6161c0518b6909012dae5ef8c17149e2f3c3c0c3452515012602487810e8e2712599cf250c5e31d258fcb6b19152c5e2e485d10c892c3e11c8fd104812a5e3258e1a9457172c2e98646938f0cf45de49ad8a8645324a3c4b70d3612c2427c5a102e61c643934781909e1e043738c17241a38c2427c3cd0e8a04923c0c049161e213c0248cef0aae49bc30381210f01213e61880488f03166c1cf89c689170444167840080930124642848b189910962138425008200d42fe82408917122c3c0884f0b322a5c4d6874922760b642db8a7b1456025c358862f00da3472427c2dd152d1e06095848b0572166465a8cbb128e28646458b3300d242f43c087f10ed6213c63d855924d616cc64484b92001251e2cc8749227616dc04b86b1128e2c5c58f8a06996b122c16c8c1a8917122c52a4b1f80d233924a3c9bb163e1a5e0358ce4891732ec65a81110b321d1c8e9809709162ccc3258b1718f5122e3a385990b6a14b44a3811123a616dc25c91e309161a5c2038cb88d2f044404b83e30e7e1a5c5f98b178c5e01bc68e448b825626ec58b8b1f09162ca265dc5992112306a65ac74707fe0f046f98ca3867e2f0a1b8c1b103660dc2649c107060932162198c4c98e707740ef805f0c491cbe2a99067210e1cba32cc45f10d610a2249c4391fa5098632c826080f701ec0ec8238891f123c2af8492989b012460b42fb8e8e0ef417d85b498870ef41fb4b138a86424a57fc17d0e3e0e12252c4a50b0d144e05b867880932bfc28992b7079a064c0248b13237d144e1e68193009216643a485b50a5a16dc25c913b15fe42248f189470a260f340c980490e922c4c7184c2d8e920b4c2004b6b8cda2daa5cdc66d1bdd2c4e3738aff879a064c2198048830f16640c380a30b0e02ec26d848095af17142ea86e49563030424d4a89a57a2942533c051012128fe7918e71040e34223b4c769149d28e611d92af048128d6043917293f71c64222918c8e3b161c38e826084af1b2412b49f38c0227263018514938f46048a84769867e2ef2289c6d7180229345e689e517d604ac245c17309e911162d0918485a3150c2a68c7285330b741fc4049824a012411e8ac515960a644e48a1d0a92043419f8a1513620cfc1848ab9194e1d141688aa1155e19b41228f29106a3b1214cca1d05323cb44e34299956e11144d8874507821c042658f650e7e0a64413867f0d1a148c3ff887b1581111616e85490e02111420342998a920434245829913621d141e082d30ed241b2245c549088b0e7c14cc58d053221dc3a283c1208e1cfc875868d245508f60928049047a144c222848a93a312f4875448b821a273c52a4445939204344e7848b08891c5e3a28716891704344e7874505ba0c242458ca705a1122e2a4858d0915273e0999299067e41ac2204513949e0494024823d0a26272618489c787361d141de8f948a2708f409280490a26043419f813308821dec63f91591899144e527810d0a26271c0be839b241a13ec2cd8c84938f1bd419f81332131144e086833f0aa240245e743f98e8a100211ec049024a08f41fc8513148126961cd8745077a33a2289c125009208f42898f2d0249219e05280ba8a270fe443385490a261d1454483c119d1144e2a4839f14ce28d43a28a8907821c0439f82dd147e10fc289486787f22694433854914861d141e087010e7e1a346748a371496415c4d148678a9216341cf83ef0917219c43b904721d612e426384bd0916291a4d2c3f9134a15242c685a91052404c43382d31d0d26962a4858d073e219c8c1887690cf290c53b8a2c8e2b0b743a283fe87f30fe42a4810d253220ac83490c1068e0ccc796839b15ea0b6423f43f987f24a644138c7f22690fe62a4810d253220ac83490c1068e0ccc4149013104e31fc2c6871517622bd48f38a7705b21d141d18b3f073e0fe238ac549021a4a64415906921820d1c41387ff18fe04ac3a283c10e021cfc39d867f0d1a1c5443391b719d226dc57f84cb22a9219e199838b20060ffc38386991c5108f611e8a4e8943148c250423d824a08f41cd87451e5a0ef435c8ce90d1a27cc5c280d9017e34f23e2d06902ad1da619983f8847b08f43b48745177a2df43e289e707821c0405f8d570e7e1a3406c476985ba101c5de423d873e1d1411e83ef05b237cc1a38b02847b1d1411e876917791f160ca8bce847b0f045de4049809208f456243b187622ac211ec23d0092049443387c49163) (ReplayFast.packedGroup 6 0xebc73d908c8cb70ea476240ad8e0204c409d855d102e05f438f83c722fe2cac51d84fb19de166c0908fb521ca161c32d8421090202b437286c907112cae1a191cb160528ee53183c70e0245fc0988817070228ec59791cb16552cbe3f283af174d1f96597851b0a2e1f9251dc3c70e0245fc0988381102e150c2c88f23160628ec0868b7d229a0b14292908c9e47205c1c08b2f1e3b0ebc5be4b2f859619f429285210fcb31343f28ba486e30dc42c34b25a2fe205c1c08b25075e2bba592cb25165e3c4e34d86e71e812c9625f8b250d1a2cba77bc4bf174b2ea43468ba482cf04840b34eed8d9e4a845314ee989ae2e9a769c08f0a153b1679c8e7b8a4a19f221bc703086d1f9606084750fc9354609980c103392c3619c8bbc90cb0d0c19c8b0c82cf166c2ab90fd10d6059a211c86519de1fc42114b8f8d361da638086ed878e45fa26bc59b0aae048487e886b09ad0e061c089e689af04ec1a78166888b33bc2058e7e870304c440b8381088a0ccc19c908b02762ef2222c131011615740248c3109ae043408f8c170dce302c21a8595241a2c4c8ee84f31806202437786f508ea2ef422291cb179e2c0c7f883c716fa1d2c8bf83af05821a7477b44d7826215740459273124e24ac87f4381902e04c43b4838106660d0c5819161023e305c5f686e71816109c90691d6870304c41c0810d182e1b9c605920d23ba1bb437a84d717790e061c08a6398161b5c60b4a59a1420f621c0c2d10262302c1c086ec90f31bd491146ed8b222fb458184130dd90e0643c8c1717da0e045de47698b36496c49387689497104c79944d7869e37c221ac43509ae11ba51dc13b011e0d3c7c84851a172190c4284879869e458240bc04917bd1ff62ca839324251fce2ca90388ed339fc4f346ed8c5e1bb2098c04902621da23f2c19d225e330a098c187026229523c4c70122fd19f67d1870c826304c40c385990e4e294228fc38f075240e485083da86e31c7c95f83850cc612020ccc2c501d504c63f281871cf60664523851f06e229448c4859502621d0c33e8ff10f12104c282880918fe1ffc5c78a3b222229623c4ca3d14b61d3e16283390266423233eca6514c6104c5c78b6b0a0904c62ca81312071147e28e8a5086e31b5c52641999cf61f940cc8370882b030423a85950b4205cc1d487190336124c3c4851f102d0dc60c38a51030e0dc43a180df0326290c5258ff1018203641aa8a4106723542204c81922590dc68278a36826304c41c783a902e613242ca886f10ee21e463f904d0fe61f4c808819b090e0f7429180e108a106660c38a5109b219f2098d04f0e320e3c1d4817309921654396886f10ee21e463f87c1209a1ff43e9819906e20dbc204847708f20f7409781310592094424787a7082a1d3a73dce7b030e294273dc187197a268a28ec5990a39330e25f849a971f132423a918a8fcb29140c3ccc30fca16640c38727068a04ac5c747e5830e1664393926713d10e0637a9208830f330c1a283810256061c62687e506aa0d140958c4d0b322dfc1a2812b189a037c0c987430a3a03646a880c116f1394e4f68c898dae27923c5cb830b631b5c5bd418787021c7c66183450f160d542d889e9016e02cc0c38c7b963e2ce63738df08b630d142cc81930e86147465e8b3918f603142d84c7b997a27325c4c55320cd2ce62cc851d197a278a3c5c3810e3e05f438083c71fe21d043a1878b070a27a405b86268f170e043c58cc2963f4adc60d478b878e3fc43a1838b073a1e2c3f2cff10e862dfa3c5c34502560ebc1ed8ffd0f961f343e785630ade31fc809881920d206747f98b39018a1e2c08686790b323824397916f163e140c701478b8e56146463d8a191912113426d8e048f070d140958c4d0aa2168437a83ad0f422e243c1878b062e0c4c7b3819d00961b0c2b4816f0182038417c8ff31fda1ed43bd86150fca205270dc3af057a0f7a58ec3931639355e19f8bb2830f061c33e4d1d8b321cbe2a9923b0e5d330e2cc8cc30e4e2f82684c6cf1f6a3b32661c38119860cfc5f08ce91765330e661812b0aa216644ee8be117ae1474264806b1a122f6a674c7431fe1330e65e8be0971f31345bf4b8b89a610d42ac91bb202d16c606c8d5089eb08cc1ad438189ea16c41c08bd497130d140958b8887030d147fd83810b323c3405b89ed00d6306c3938bf297131bd41d687a10efb1f3c1ef45b189ea0d14945812b0b621df493389db189a2dc23bec34525161654095855117122f1c5e6806b08261b5c3be8ff29713276c65e8bd08b6313d42d8834502562e24626928b16e12e269338ce88b6313d466185b1068a4a2c09589fd189a2e3a2d8c59909ea330c1a2928b02561d0c28e85b1097233a46268b89068a04ac626928b00d63fcc3bd8c7f0ffe45945c54ce9868a4a2c4ed4cc389ea32f41a2928b17a114763a191e28927168423a80c1097e45dc0cb851d102e1e2209fcf8f027e1c0424944f589ea2f92393c74320f113d62d08ce909ea2f145ee81730e321c9c3c48cc289eb04ac2cc8bc513ba05cc27a8be095af2b5c5e24cc39986436227ac7430b6241e425c84d917ae13d45ed4d09818210c486b4ce9816e2f945a18bc50f7621bc63f8ad79986479a286c2671cf5061e397855309f616640c385c515ae45242864cc3978a0ed45b94cbd8e86))) (q (q (ReplayFast.packedGroup 6 0x140c89542c7826202b41e6841909460b1a20cd1cb02621b9c05683cd08721064251c18d1421120625e90c688731b5c8658e1f1c6212247158701078e1a448bf441988320d0c58444198b1a15242d488330fa627b458484cb059638846e583df0d3a0e8c3c4413182fa0d74056858d0a9216a441588290c72209c3dc8c7f026213542718419084a0644086804d085f2eec4f28c01075a3542212c0ad07160e740b28bbb09722f0c4cd8b3e883304c40b3cb8f1fe104c61ae855d0dce02b42c685490b5220ac4148639104e1ffc3dc8c7f0262059c086811f009a30441e8808b086a11bc600842f097a11d424d80c50b62387a1e8c58d0a9216a44138c7f1776279480e91110b6101362d084f30a122c4c28386d3080a10645e189350dea0ce41d681331ece0c4c3f4819d02de05c417c804d0ea1059e098817d0dce02b40c8838b02ca2eec0b2858d0a9216a4414901302ce2f0a0b2c5490672216a098c55d015a16342a485a9104e1ffc0b28131023e0b1c045843508de14d42178c01097a21ec33f86ec858f1b9c60882c71c3e0f1c70283af0b610b1e507824d8d1a1da2098d1cb02ca108c09d817d06ba157437380ad0b1a15242d488330fa60f3485c819102c60e2c1ce81c5010a0f841ed80bb10ce0ebc05380a1222e04c45078d6b1c3e360c6da8d3300561b541264165a396157437380ad0b1a15242d488290c720594086811f0a122c4c2838e67082224dc5848343058e27b4045846f087243fa163c4cb059637ac7108dcb02be1abc2354165a39604ec0be855d015a16342a485a910661f4c4149013079a42e40c8816507160e7419983e107b60ebc09881678dae1ca486584891c3d04c61638af2815b04c40568425009f04842cc872f0ab6048467785990b66419c3038659081613ec8e2855b02c604e42cc83d08093013c09880ad0ab616642d9816700920ccc19c8bbb19de04842518034809302b42cc81310ab6012493884248093012409880ad0ab616642d9808f084a13ec8e28cef0242419c93b925b084245e41e8d1810dca17747c78f631d7501260b383d1009e04c4056855b0b3216cc4e2804906a6120432680350dce2cb458f8b32806b33bc87e8121006a0582240c04902ce0d4c09880ad0ab616642d9848119de0484251c45f02c11206024816706a60f4463d4167815a1664098855b0276059c947842587a2013c606442386862c020b3c131015a156c2cc85b3027649dc7cf804f13ca04c4056855b0b3216cc09d927724d60f4402781671916300420a8bcc82cf04c405683d10ab616642d9813b24ee1b9c58f8701195e059c29d43d1826202b43a189c4809f01240568131138a013c065c74317c1013e06580ad026227143a1804f06722efa027c0ad0262156c2cc85b3138a1d0c0658c1b0a86013c27083d117de20bc5e843d18b22150c2cc817d016e2efc37a9025241219b45b0404f815a04c44e28743009e27a2065c0ad026227143a18501163e02b4098813b009e27143a1855b01960ccc1a1816913d2022458240cb884604c405689c5009e0f443a185430ab610945f780cb105e2c5446089fc884b1c0409d89c50e86150c2ad85990b6612e41e3917f0cfe2fbc0658413241239ec2908809101e1ffc3f8887b08a2018c0b4834f1372136c5934423826202b44e28599009e1d0c7cf89e887a31d0c60d404f809e02b409889c50e8601245f0438188ea330a027c131015a013c1a1838106720f421c0c333138a1d0c280855b0b3216cc25c813b02ca05a4373810d023e018c1c086d70e0e2c2480691cb17e50e06380813b01be1404657853b08b613ac21384a71c2e34ec20980bf16e9013e02780ad026227143a186ea809f04c40a4804f070204c405683d1938a1d0c5df4381815a04c44e287430a022c7c28080ad02622714373870102761d0c2c8855b0b3216cc6f88caf069e14ec0b383810c9a389c1e8862f16090f46620851f17e50e0621785910a86156c2d984b924d6116c0b1810d0a124534404852518fe1ffc80882b790c62f2a0b3ccaf0e0205f438f83c70b0e45fc32e84a301461202056c1311dda02b41c08817026205240b3804f24fa302a027c3ad06721bd42a1859123d2013a0b3cbbd015a04c409d83d10666059c60580ad056e0e0402486c5179e2df45f68173017e104c0cd90071cf50f4615b8131015a0e0440b83d1084a0adc0568381102e0124595865b187e104c73d86c5214a204a1e8c0ad0702205c09881e70596196c61f877309921534065806d0e26108c62442b78e0204c409d80ad102e0e041e3917f0cfe0f441998167065e2fb45be8c0b039e104c05f82c5075e0adc73d88110f550f461e381310e0202b440b83810fca0f44212c425058a3ba45774425884a135c1688a3b174d109658d8aef0a9a28ea1e8c701078e1f948bf8ff1015a205c1c080490a022c9458682b9058a0b2477b8aef17322cec5d48ba51e2610941ce869b07a23cc2592c5010e0204c41e387e51fe20d3c5924b0d8a021c041e3917f1fe21d2c373869d1dcd1f968bf8381102e3c743f240ad902e02b45868b2e9cf7150c2c88504809f04cc37a85a10a861644386885d10be31fc3dc8639033a0c5c18980c1009d2cbe0568381102e2ef40998c4d16f902b61c08817015a2df45e7904f182d2cae1628b7c8cb7196c28d8f389477) (ReplayFast.packedGroup 6 0x1340b28bb102f60ccc1a28253a12a290a0bdc3db02db0ebc5b841318cda15843fe40ef826216540268167009215242d48827105220ac4198c7f0f721ffc3fb88190fa605ec1c5839302da03bc15b8f67190a094c2b687250996124215bc54913b205f42cd8191204204345208345025641b2077c3cd03260f1c3808ff122fe1d2c33f868d01de03641d78d2f017e03144f1416d826205ec1c9859502ce01242a485a910661f4c4158819104e1ee463f80df02da094c05b8b3e84a71bd419c83ad02660c5c38883df059a06720b6c3cd078e1c047f8917f0e961a3434d816d075e381425e80b7169105ee098859502ce01242a485a910661f4c41487f7104e1ffc38f804d09f60f340b2817b04a62764265817d0b36161c2398945167e0e747008df916de1d2c35982c51b89094e1e68193078e1c047f8917f0e9619fc34680d901de0ebc1ee8df51a5e0e7415e89bc81df27345bc84cb01dd05ee0248165026216542a485a9105641a441490130e3e013427d817b12122414129817d0b3639fc05b86650b0e29043948657068a4304367867b021a2722129c3cd1212241473f80b706aa290459f8345173505ee0b38131009a0f3418483c70e023fc48bf874b0d1a1a7434886950d36094c0bd8e1d1c120ebc69a80ac82f719b40b683af1bea062c0bd425386ba0b1c334866d0cce0adc0b68171075e38146fa8dc709120b04701803b0082421c6bf8e0d037e1b443c987a50f5e094c17a8db106f23762163ce1d1c120ebc5be84c716e90ade2ca85a10cda05b41d78e05194a381c24284891c0600ec8438e0d0e421c1c2b887d307b505b605b8b3682cf168c024415d8f9e146c204413186ba013402485490b1a16a4413882b106631fc3dc87d302ba04c45e1415d8dea0ce41d6813302ca441418b83df033a0e2c0b6829d20421e8452a40ef81824842026c0ef009a05742ca80490a9216a4413883318fe1f043e98bcd02e60ea41c7871903360f741b7829b16f50576608804d8b22150c07780490b5220a40ae9115109e01345e3415d8b22150c02485a910561fbc4138c7f01de10945ea901122b2148c5e1815d009a2fca0aec543098e442c2098451021a113c031862f02c20d3c58440ef809215242c685a9104e20cc63f87b90fa6057415b80ef0846059c5dd42b798220576024858d0a9216a441588190dce0f340ae86d7222a0f44642804d176904c62d183cd1fe204c43a5415d809201345f984c708260adc5e1815d18350ade2c685490b5220a43fb882718fe44ac7b3415d9fe20f1c5c782c71c09013621e80ad0b1a15242d4882718fe01340ae82b7179a0ea48f38a4c856f02b421e804d02ba1b9c2c685490b5220ac8348819104e1ffc63f8829079a168c21286d72196213c71884110e960f34521834502563fcc6f8870d0a32018c1ad85210c5211ac90784b909aa0adc4ed442594aa41045ea415d8dce16342a485a9105641a44138c7f079a16840ae8c1101de0d542118df11e4e247c52686f5075a04b427c8a8b139d108e19c8bba81df0f342d18fc30dce108c7f88701078e2e3c8bf85b10d1a0ebc0778c00884738c45c78701078e387c8bf8e0d097a1a341d78ba282bb1b9c1e6815d0dae0f441aa8df107ab0ce41a28a4087a3168c36b8e310e962e3c21c415d8dce0f342d183d106ba16342a485a910661f4c4158819104e1ee463f83cd032604c41aa815d1be229548e791f90dea0eb43b787830f420c5c0ce83df1c360b320aec339068a2972098cff10e020f1c5c7917f17061a341d78c0901df12f4702404d8dce02b41e685a307a204c437380ad0b1a15242d488292026209c63f8423009a30445e691591e4e40e2026c0ad0b1a15242d488290c720f3407786d721962c4c4278e3108220434428927907aa1ab4026922d0716057404781651be20d0c58543d58b1a15242d48829109e1b5c80e89da81df02b42c685490b5220cc3b688290c721fdc4138c7f084a14241ea810d0972135427180ee884b2f548ac91ce87ab02b42c685490b5220a431c83cd0a120f540868850884704c437380ad0b1a15242d488330fa6472c212842318222f341d49090884b04ec2ae80ad0b1a15242d488290c720f3421286d71626213c657810d1422058c38090e50a76116c80e8e1f097a27e2212c0ad0a92109426a84e317aa27b4604817307524122212d1cb027602b42c685490b5220ac40c88290c72209c63f83cd084a2844045908b021a0ccc283841117aa11ac8088629215510962c685490b5220cc3e98bd5161227b41d4841986860b2c1ef43d5a03a27b2098c6e7015a0f342d1813107a31d2c58f8e3082cf1bd41d68133062e06741ef829d16f504c61ae86e7015a16342a485a9104e31fc09884d509c6059c212842f009b138c26a84b90aba02b42c685490b5220cc3b6882b105218e43fb88270f7231fc1e6804d021a49e429b80ef0dae432c7188dff08221ab4359846d1ba605741ea8df081df0f3493c85370aba27b4077808f0c8611b42088f89181103be1e6835302c2018c7a380ef05962ca2163c3af170504c6098857506ba1b9c05683cd058e106460883d1031a214220cc0ad0b1a15242d488290c72209c3dc8c7f10560f34026810d10a2106436b901d1c3e12f441c89e2883316342a485a910521fdc4138c7f13da2f0c265901d1ece)) (q (ReplayFast.packedGroup 6 0x44923f6c4bb0fd9251619983de8a13146c28445638ac616aa284c0c10a12127224fc0c1098a25142d583a3104e1d0463f87ff0cfe127a51dc4cd1d95251626285ab128a209a507c5ff1ec127f619a83de93f7474460349cfa08e05ea3bdc77b20d231fc41589ce93f3457424d49bd80d226f24e7c6f30ac643624e4c06b17d5141e2a58506937b0cec0ac499b802a006c20680d3096125163ff8c7f018206740cd8523216d24d6095819c9247152c0bd491f8e422dba460c10d1f6920be2c685a9104e31fc41748699aae291231fd2850d6d18f631f863c8a631c7c0be83851976189c298917e8c7b18f42f0486789fa46e2431cc09018203144eb485b82f62f92428c5c90bb61ba2417c72116e5205e346874a90231c642c7817b0e5b3e2c39647fd9e4e2f0a3f8c7750fb91f9626683d28fab0b241c983e08f57155423346438c86119a3d0d00f0aaa24523c8c3b507662dba23fc2d308fd1e1e266806b1f25127e24f87868f131f6441f4787898a45523c1c0c122aa127e291849e8e4305cc390477380d603b23a8c5630b4d1cbe38083c10e7d1ca638083c123591c8605f91a28e27137482f47099a323a0c0f68ea8887710ec29d46ed82fa1f52375c26f1b5d1b566c681e91b4d1b4601385f103811b163e890471d9519a63c383dc8cbb056c35b4511a3fe43042b192908a1f143c84385108cb710c476588270ffe456a32cd1830fa1195e09983ad033919360568bf887a70ce45da43cf879e0f4c6e2464198fe40422d0cf711be901ee024807b17c9114621884bb08a101ee0248bd900f6168c056456d82660edc8514509900a1e440cb423d8766147a03dc04900f608f2241c3c10e2901ee2b6854900f614240868121023e120c320855d011610d42d086590cb519062b68483073601ec284810d0b1e012432b865b068618e442f86410c9a2694092465b8ada120c03d85090242269460646578ada120c03d850902421682241c07b0a12047c090810d0ada1524241855d011610d432b86d70cb3429c1a184b90c7211bc42f853721160ccc1a6870d0dea2edc25e8bb88caf163c5e68bf7180212f42d3882920261eec05b8b4a8c9b0a645fd46418a920ccc1a6870d0dea2edc31d8bb48a1315b42848049134a14122d0c9a5256d14262b6807b090645d41a88c3124fe138c0598ef8890715b403d80490c8216842418505824a2fea241c0b70b1e152424185a71052404c32b899b0a122f22241c2dd016e163c2a4865709062f9c5e4871907221cac43b88751022206428284470a321c2419986f50c9a2eda241c4f30b1e18ec3368483178d195e5a3863b1689168661880b70a921682320c0b70a921b3c36b92a10b43163c5e68b4b17ee32545f5456d8b1e152403d80490ada2f643738ecd17ba18ec5eb855d01161684086811f214e10d425e8bda8b4302dc4288b430e9619e495d456d8b36496c4878e7e87a31bd40b3407b809201ec11ec81717f101ee024807b07a2064c11e8a488ac31c7c2c343d180f60124522407b8ada01ec02489a5032608f45fd407b8ada01245f0804917b20124488890f0b1e1bcc4159069103220a4095854902fa0f442cd80b3016e2d0c3368561021a04744e7850702a62ecc199834700c62be416d90e700f607643bb8641047d0f463738ecd17ba3dbc1e88bb28ac3404c3fb858f03220e2c394872d1a1215842638bd68adb16842b68a488c9b1d141e083fe8b4316842b68bf88b6304ac7bc81968b4315b42c786f3104e31fc5e491e7076a2dda2b6c56d009215c60c9823c8adb01245228b6900924a644138c7f15ad120e53b89fb090621da28fc58f20dd142638c83910e55141e2c7929289c3150c8e144d78a86164c36b8c85065240e2251c54d22cd128601381c0890b33ec07644798b2611de36b9038809b01341ed4473858a03b222dc38f21b5113e06c8d3c887304348ee442f80b6034a212c4bb22d510262a4817a8687164c58942cd8b2640e2129cc6b0c5e2c82024c04904a62ffa15bc3451ff5094e15b825300922fe45e48549124605ec0b983a9071e1c64413878718fe1f041ee819b06de0a6c5bb42b780920adc37382cc85eb0e3c38c91df0e550b365fb86d71c621d0c5fd42b780621d0c0248bfa84a7012412982b7079a2fe42a4817b104e20cc63f87b90ffe1f4c5bb82cd176e1bd419c813319690b361e387011fe245fc3a5867f0d1a2fd4062819b033a15b425042c7858a27a215bc2b700922ddc5db8339026631344f08cbd17f50ade0248ce917f5094e1d7804916ed05ee2c785a882db163c0b3c54923d90576854886882471a3c8bf40ef8a3644b2026c15d1ff90126077812300922f544f681730752059c60b85490b1a16a44138c7f033602fc5c140498b2a01242a485a9104e20a44198c7f0f82404c3e982b70b2a01242a485a910661f4c09180ef009a276c0b6817b06660ce41a28253176105ee1ef82c516e1048e077804d02ce05ec5ea8c1702e60ea42a4858d0b521e1c4138c7f084a40448ac819b0aae04a45e180bd11822c241a183df18360ae485f812282f7165402485490b52209c414883318fe1f0480987d302f60ade0b983a9071e1c64826901122b240e43dd819b07ba0db41b7847708f204bc36882f705361ecc128417b81de05ec1c980b7168105ee0778595009215242d488330fa6) (ReplayFast.packedGroup 6 0x377c04dc31b03bd017e6b28d5f063648c2021c2210566088c19180431aba357c02f8fe11add017e7ee8d21192e188402f85f124620c7c0f0805500c2332401384591fd235ac6b4844901c6122420d87df0fb61e6c40384d11ae21a6432385c50d1e12c42c081c30e7609941fa82e080870884159822306460a3431081150136077c31085fb0c8e1abc34c8fdd06120c7c21b81e1008601541568025049e18740d98d271b620ad46dd41b3820206cc04a87930f5e0bcc17b824b0b7e1d3230ecd231afe0aac6ba424f9b7e093c6c642ad9996333c156824e886f18842fd86470d321abc7ee86b103c20154672862103c2003c19083090bf6192421e8e210ce200942f7848908361f6c40384371a46362407184d1892e134221bc7df0f361f5c3d78101035a0bcc132835d04b5026e08a8fdd0c4204040d98437195e362c69d805f1fd200ac2f88e17080a116470f8489233a338c022844908361f5c3ef87af0e9a1e6c04d809d035a36f4132825b03be0d74184882488b31ac422c864a886f04547ee8621020217b40ef81e1244a0c24190800f00aa3ab43da87af0fbe1d4c3c984370c3a00ac0d6826504be17149428647087a1abc3cb867199663fa470c461d9932332c7f48025174a045a21bc6c30202187404a8d231afe0aac21b461d9aea18740d68daf04ca0fbc128cfe51b7d017e297832100bd093e04a865104de1e4c3d2824f04a2027469744379a4635fc6ba86510ce1045608a86211fc210da08ac6210bc617f42fd85f91c2a38ac08a8d868ce302741b482550f660be208ac503005a04040ef81e1061201547568ce10f6a1ebc3ef87530f26107408a806f0f5110de32386af1c590a361108223086e365c35f8da1051a17e435286770ce11afe1118221056610dc6cb83ef064635cc17586df1b4a17ec1a9835b0612052409d83310d7e02546c783751fad1afe01581010f261e643d7877505ee045435f85010dd11b7e1108223064635cc01584371b2e0fbc08086df0f261e643d787751d5a0c241ac81491aad1b7e1918d73086e365c1f781ad04ca3f946d34437864635cc015864f0c9610f421b85e30bfa17ec2fc8d9b1b4a3684281861d231e107230ec279035910de64d861d1b4e0fd4357835b0c96191c09d855d086d187642483528bef173c18142238442088c191c5ff00723f1a02fc85903c6017c29d42239ac635dc0158d910c42327c159822104460c24190831b1fd237046e481010bee0c8c6e985fb0c9210f422c8dcb0c3a373c244841b0fae1ebc17b86bf0dc918768fb8dd4864717dc080802b0a061b0c75687b50f6e1ebc3ef87570f263f2c20e86df038610f433686490bf2373a111cd630056188464f83330c52216411181e306ae3344008805f029229dc29d8fe90c92156c2ab8dc90b8e178c2fd85f90606374c6e78dc10a06211c6058c0f17762fac39186f508921232159c2210c3a0acc19181de9a730fc46ea4b958f36140c5ca42b38442357c6c882b30c9e3334012861d0ce2368429a852d0c96191c21e85e30bfe17f42fd8d731b3611a46d28503083a1f7c3cd81ad04ca09e46cb80fd07de0ba2159c2211b2203e4159464f8d5e369a159cd5f0566368c34c884905cd0ace30e82b31b3619c46d085ef005a193c424c3f51b4d19c63528fea8c9f0b9c16f86a50d6209946d08d9d0c9e122433888490fb6106c7e5843d243a3692110c23304423642159c4631c150a8e1518dd1248234e2151cec505460acc6c84ec59a520a7c692409584de06b2003c00f000e025275dcdc503d2365a75bc00f000e024208ac10102293ab636182f68f5317d401581c08ec3031c3b087a899870c346614e7b9c02383c1f28dd49cdf050c2bc85850355387619b8b2c9c370cdc8fa4e0b8bfa1922702c54f20ed380e3a491e296d72bbc5b5849a9baf058c02892369acf359c8228dd69bff1404209916f19b515d626d85749bf303141d7819b1d5a42c26ecc12109cd1c6e707871b1bc5211e08085030d86045442386de9aaf04040894d5183da07fc74c4d358036003405d4d198c0e4522246c549091934261cc8c4299f7132c5cd8cc79c1603aa661c79f0f5e075c2de82f69977150c2a48c0a9973379c6d683691bad32d65de8b7d03a22c0a652cb050c5e2fba64ac6c90601067e0b981330766067a63dc5e50c2a113431a47958bee1e540e046bb9afa099c6d743718e3e0dc2229c6bb1d6e05040d5414d8a9e148c0a68452989315242d64c418aa20d143864c3f869a425214ec1772282068a0e5c03303950756025829d03a92ee672b8e6f03ea38da5d4c177034d2e9e2818bf6974b362c6ae85031b012e8e1e683d51ed11986330825c9737163426585aa9733167c2c691708ee713343b94b8f879a01ea5b4c4cb22c644425a4c6f5067a15b259dcca706a915e638087408aeb03348f885750af212c42b1c5370345157e1a6908a8a1313142af88270ac61422599c13703512cbe225841a965b0e948484b298b324222593d159206a1022592c0550436078258dc74707f51e0e0b983a903351d460ce819b0a361d422afc7ff18fe1e0a284c5ab0b5a157c2844b15998e479a589ccb906a902ae2c180aa961b14fc8fe42d18a920b42577c54123512a2e078927a94ef157493946a381fa1a8a14bc33f052d110e2618442944702cc5114a5d8a82))))) (q (q (q (ReplayFast.packedGroup 6 0xb14261834f246e00148bc855709d2302c5f68bf9017645bc209828b1df50d4e2a685890b362fe460b904318150d3e93c8bed182a0d4c8d98b03196a4a048b68e9d0c5e3a3422c8e9e866b305465d920d19090c6649b89392035057e1a789ec819f163c6084085895643c404286c5026e3e5c22d80cf09d6243c80d9278811f43c493c4085879a1b142ae81371f2e116c06784eb213a05dc047901b200a058c042802125060c6493c408f879a1b142ae813711e243c44828335011e057c1a9850b1259057e0af9278811f06dc2ae81691b2a023c0e888d2866b1574199833502d2023c46946c5826e3e5c066845b009e42741d18753124e244c44188f1078643c4266890f120a0b14362893088b7013c84e840b125633bc1e1893321c224e42df891108b624323a9d0f121c242741e181371f2e033c275901b0efa43c4870909d078604dc7cb80cd0fca163c3a989dd17ae2ecc5f186590a8e133437a816d066640142ab8bdd0c762f623a9c58f026e3e5c06680bd0f4a2e044f58bf1099a1d4a3f2c3c317ca307406689ed21e20e8c1a7cbf317060d3c51d82c520f51ed616286c586721b141ef47a5826e3e5c06680bd213a0e8c3d289db13b20e3c38c86f50672218436792a10b011e962c7840910661f4c3d282c50ea61f941ef47a596e22dbc3c4c33916591df609b8f97019a013c84e83a317da2df44f38bdf179e2ef460a8c170a9a0b141c786f506720f643e788190e1a1b3c950920c8ea70b1437847399f2e005400d80d68e6713446008beb086215340278c0b21d6209c414882b0ffe404c40c887b0e66321433f8bcd0ed22eea268c5950dae30045f584750862012426881371f2e02f424d87ff104e3b7c027920c8e6b11d45b547338fe60b345fb415390121ffc212414da23a04340a881530e0e0532398c43d082613248b78e108e47153436b91e48de3331c2d546e9a0d21df2372c51b02f5093e871824e8dbf05cc28f46bf88661d1c58983fe8c0b0414302468f8c123ef41bf445d8a7611740b44327837606dc19345e98bd22cba327c1830e3e0f241c2461f83be473463a45af9b5237141368d7689d704e48a141a1a1a616a208fc3a7166d03de1c7839316b5013e02789c50e86306202ecacb071e2ae2027c4eb023e013c8708abe809f017402780f680bb13ac08f868f0c9e0ce455f805d176d03de2d784eb023e193c07b82b903420e3c55f8bf7213a1b5c2c983a314b240e20d0c5af09d6047c34780f7138a1d1c0d6855b15aa311402e8f9b183e068421cc6f5087116be08f8bfe89d70124327434f86722f0a173c1331e71047e02789c50b4602b4347864f01ee06b43a387430ab6166417384d309d6047c7cd432d957a104c561411f894a047c56381a1826e40141188162823f1b9c086811f084e0cb41a7909d026e187c7cb87310342248436b8cb7082625d21a7c5af159d0cb608d811f02761c044be834f065a05a403e80b1004116be18485ae89d706b417389c50b4602b42ad8599126e187c56542e7938a1a3c32787470e8606b435f82e70dea0ce418484eb163e49e40868c0d0b2226b2173c9c50e860b9c364c17722a62efa173c68f035a27143a184eb0b4602b407b8747159e472c17346bf826e168c352c0ad158d1a3e07b80fd03591a2609b8f968cef16845f146718c9608cc11a81608cb31b3c95084ec81ef03dc327c9c501971d1c065461f82ee427409b81a3019e1cd439881a101a24a2427f901b004200bc0b145a180f62aea07bc61f01ee168405b88e081ef03dc2d0c5a1138a1d0c163c2c716fd18de4658049133103de30f89c50e86156c2cc81ad01ee02dc5b680491559188603d8b8081ef05dc84e80f70e62219a30fc5a1138a1d0c0d6855b057a0b2430f88fb11fa03dc4e9461f8b420af44e287431756012455945a1809e16822fbc7fd178117d62688aca8b7f399c49945af956e1bc45658ac919562b0a039c7e10ebe01ca2d0c9c50dce374c3a184a68b03394c4f544ed9d9a2f8a250c5f50941134636b8ac2894f2c7c60c44a58d660b920d0c1a10949115e7f88661087e1ce221bc4372416444c75844379cb239e41358e46879f01a42a28f7923cd0c8e1f68f2a86430f043808ff91efe1cea18ec41314b90bde344917a85e700942f3844b0a0610743c48636850f0a1c0414105806e041215ac34d20e90ace4e78876855b1d24805428d8a8e131c3dd8f8b21d5093e38c83912535092e32c83dc84470ce41d583da84430e3c1d383da80bb156c0a187010796454c8188b331fee15fc2d9853b094e0172030c06103c1070e2c7854b0cb238720d6c55b21bd01fe09c807f1f190456096833f02a9026e25e90eb1732209a04cc5a11ee20f3c6f2409581fa13b425485af246e13ac399809880bf1224224841a8087088415982230646010c02f8115038618840ef809b1fba188418d83211af234ac22c8fe9005617c46ee8ddb09120784007805519a61124071841b0fbe1f6c3cd8807035a025426882651b563e946f041c3822a017c6c9864f064635cc64d864b087a092c6d2824f0386366c2fe84570c8e0c7408485f6849f099413c8d9707de0d4c1ad8a1105d1092e32585fb22021b24323861f0aaa1ba20e1c5f100562e540d64115822a3684352828f250d06ce281879710aa1b7204dc6210136328208ac6211fc2) (q (ReplayFast.packedGroup 6 0x421e81190a02109a089c1bd0bc6080c368879b0eba1e643ba810d00c605840a7802b02260004332802b029e080c36887990eea1344300848f052210f401d85f10cca29248b784290cda14042fe86e10e0e11ca300c5030231044e2f1814f040604340318161144e1b443cd875d0fbe1e643ba802b04de09d46d485f10cca044c6db821d1b1e011c03b86010be6017c6da86b114a1180621e8d18822700ac000843d08963464247400180ee000408945f3891e36022f1cd7b04de36b22d7c2650c12467a2abc7e10ebe01da285c8210c6913ae6ba8d8704e235f2268cdbd04de38aa250cc9d04de32b2247ce1504de36ca11bc2371ac111ce6db826f1c4510b601d84291f6a10b222dc45b04f21baa22dcdb904da37f2211c795107d0f760c58d6085f30fbc16f42499c5645a471140e79c6238a43838df281cb0384132824905f2039c1ee818f0312039432a867a87bb16bc13486ba81cb063c07240e7993e099c64c40e58316039c30180e51b02099c6e440e79ac6099c6ae40e58c0217e42f18265005a03946e98d771b9a001c66882070942112c5ca40078a0600b401780bb001e039c3d481e7000e3adc21e81490f2e1fc408c40e78a0600b43cc879b0eea1f7c08c8797029210f404940e584ca19e40c589f30c0618041338ba513ca039c665802f01c9039e07383dc81cb09940c589f30c0618041338ba513ca19e405d80a11a4603941eecd830d4e363217cc24904ca038464e8da91aea09cc6d7818b031e06246b0802b0caa19ec2f185f90c02180c6db8dbd1b66080428181c10f321e6c3ba87df02321e5c0a4843d089644646674249824e038613283dd084632b46dc81b104d2099c6fe8d870316063c01c8d6f225202ec9038017014238ac458845b1a6e457c6ef8e1502021b0c20285f30a0600b44f2811701c21dc43bc8ce10f5e1f843ab81c905f21e5c36e8e23049218ac2e0442384ca09dc13a826b1aea36bc64e80390316063c05d8d612252005c90388b11b7a17b422d8dab084619b48cf8bf70c16140c6d9445b86f61b3418244239ac222c46de847322be36ca1eec2651b52373c64f826f04e235dc6e280390316063c05d8d632252005c1ee84230cd6116a239c503005a116222dc039233e481c2e3860b1ba63724281802d08b237041bd830488b30404361885687bb062c132866d07b9108e0c583dd9ac600e48cf92070c16374c4588ba71b910f667ce922687a7150c36b8b2d1f4232121e8c6f5058a19f214bc12d052d0d4e85683d680cf43f4213400380ce000a1a7c02f0125054e0a98aee866b371c1f98df4865f01ac26180e8863343d429d4163869a1c04197408f8cda123a042c137009e0214047905b17bd023e042804f011e04840868c1721e22ef40b1885f0669058e6058639068630520afc33907b102160478121213a0e8c0af8085095643841a9831917ae2dd44898beb02c62f1c81790d513be20cc16287d307ba0e3c5f9431986a602140478121021a0c645bd88f1205e27342628e2f0f162e0218cc35321c212ac0478121021a0d3c0098019121e248418c890b071e1c6490c893086a743c4255808f0242043400a801b124a24444998909063214fc37a833923b50d3e2558085011e048409b8f97017a42741d1902f069e2f744f282c5098a0a2c402883321ed0d3e047902f010a0d3c1a984bd13c10d4e047810d21aa20a431c8b0d205e0d3c0908580869f12ac09b909d07463e5c05e8085098a4354419834f011e043441486390cb22c321a7c2c505171db43e983df01da0ccc0318f8c810b0214047891d123640bc4f1828b09962fd2145c085123a04dc7cb808f12362de481789e3213a0f0c5ed82c5024230040af8be9017a0e8c86a88330fa61db42398063128a3e320afc08502be023c0908c01021a442c5fa415f826e416c0478121019e3b7c41987d3026e3e5c05e88270ffe3edc0af8c1d122e24cc870808f213a0e8c8178b8117c62f4c4f5838f02f30b141ee415f811e04840678edf10661f4c260843d213a0e8c1e190e121e205e45f28937127240bc0af4179811e048408690a717ba2dec21182211799023e09b905b011d058e25e8be6819f162c067408f826e3e5c05e808f010a2f6c0278bdf21e249e45eb81630ffe209c26087c317c9058e7db8bd8811f04dc84e8163011e0d3c04281371f2e2fac48989150aae39fc6eb408f82f2058c1458137011e2fc2145d09d0b160a2c1a98be717e643c425e86d707a60f445da4353826e0d3e1e592788517021409b808f17d1058e0bc8547010a04dc7cb80bd02c616242cd828b06a6169c41387ff08b243841a74459980e3edc5fe43538982131c5fa434f8a8e10f42d3882920260d3c673863b09a230221a7cbc908f22ffa145c59b087a303c6008bf718221304399416382f2021409b8f97213a0e8c0bb81910516037c266923700a205840b183330aae43c41a78c0f16f61ed45dd434f87160e8c815428ba13a0f2c0bc8085026e3e5c14589e3246e27ac4ec84c100a21bd419c81630aae27942c5858102cd0a2e0bb8191016e43841d04179810a013c09b81771256249c60a90e121e249e45de8bed0dea0ce41a981910516279c7ce80b7244e40fc94181790baa0c02145c177009e305409b90f124f22fb45de86f506720d4c0c88f9701422df40428c0301be) (ReplayFast.packedGroup 6 0xb411b4027836600040038027005200b411b805b04d6089c081405b84d6028c6684027800209ac003826501ca16f430a80271aee364401c8213042a481c6e1810f19a1009e07286150b7a001c132821b004e001c000826b0366039402d86150436011405e861103ce17bc1328d731b1208642f180770836017c3368d830d3e03f417283e50c3a2eb203bc7e10ebe01dc0a7823680b7184430a85ef038e086c0ea8d231ae63624079805b246e12542548d830912017c3ed8807099e168c6c683f30d3a1d2a0eac6150b7a0994013c2250422365401c9207004e36920e3c6150b7a09946bb80a31b2200e40818213240e370c087c0271ba503960f381b3000209ac003826501ca07540878d770146364401c81030426481c6e18dd30e0e0bcc0c58d62821f03940ea8265021e084469280390381043e00380e503aa079c2f780010ca2348c6b980f300b648dc087841b0fbe1d52087c4951a4617bc2448d830c6a12a441e8d89103e1a02072c1e703ae06cc2f78405000206c4003809d1a26071c41e883f10861f643ae841d01ca086c02280770e9a043c1168211046f062c6ae422d8316357a072c1e7000209ac0038d771b22039410a80df232a33420e3c1e7038d08a61f984a48437086c66682111995086e10d82271ae5075e2f7907c83ab079c0eb81bd03660004135800704ca040c0ea80a384ca35dc019822b240e370c0c58dd30146358a0ebc1e7036617bc000865104d606c40038265048e0a9c1548075020618d441f87d9083612240ea80e501f6372a0eac2271a4600bc07c9140820709946658cd1044a00e466a92070316338c66480a38e0e028a03ac5ef080a011c0e3883d107e210c3cf85c10e9a1f643ae81d709ee017c2f4841d00ee01d409682f10dee121c2a2810f01d61d943b587ff020612742b283970a4d071e2f78634836700041358271000e199413284eb1b8a00e40d981e7044e08a41088cd71bf6365c0de82a71a5a070605080f3017506f630a844b0bde41f40d741b38cca001c08984ea814700b42f781bd03661f7c2de88430c61009e38385ef0052083c013841b0cda1b6c42985ba804f1f7c42185ba8003001c1328d75004e36b40008daf007209dc7d88da88003009c6d680a31b66001c6ba81c50456333c00083dc804f028c01380071aea099419981c11f5e071c01e80330bfe358466792551b6e083c0a78a268383001c6ba85af000e35d40e08daf04ee36a41148db71b7a1c943838c1c8383001c6ba80a31b6617bc013843d03ce099401c92071b7a467c2ff8db70e0e16ec41f87d907ba06f601687968147001c6ba804184ca2112013c0071aea099401388451b65009e0038d75004e01040de8225045236dc0518daf199e112c2d78dbd0e4a2fca051cccf0896062c05141bd800e35d4089c2651a61028e6b08ccf1b5a05840a78a468083001c6ba826500723ebc6d482771b5e062c0038d75004e333c6b08001008236ca000c02503ce09940038d750072481c6de85ed01461f743ef87e10eea210c3af81131b5a053c000844b1b6e04662ff919e8227079c109822d1b1e36dc30a844b0c69028e0128265000e35d401c92071b7a17b43cb844b1f9e36da013c0071aea19941328033039236dc2f280271b52481c6de80a303ce08541158d8f1b5a18543838633107a1e7c0ea8d2701e20382051c265010700cc7d74027800e35d41328082800f1994132845b04ea09bc6d48027199e03e4003806787de00ae11882de800f06f42f1827504de36a40138ccf0be21994250845b04ca094411b800701f200bc051400784de19942f882751b52009c66781bd0bc6094411b802b01f21344003806708e6081438381c10f3a2084319860f0c2a2c946c7400784de199422d84d1031e17c413a8da9004e333c12880071b6a08dc01581bd0be614542818489083e1f743ef8dbf0eea1e6c1f981190f520d045ee4067885608d423192a1012d001e11b80f90226134401782650176001c007848f08be019c0494113846e03e401784a108b60994051c0bb031e028c3638113220e36da089c02b040a07043c987af022617f41d08dab06ba0ddc412830b1b610946332818b08b5044e1f98dbe804f09bc332845b004e044c1ee4207861a0d241e682e4804f09d41378da90cca116c1f78265004e08cc12840278cca11cc0de82910be6112c103806304de09d46d485f1004e03f46da846b091231ac16d8b18804f06f42f9844b040e009c22d826505f208646c78615084618d2148c26f04ea36a42f8866508b610a41488149031608dc0a78dad07de18246de860709ea11cc1aa835b061208646c78615008e44243d188210c6a10f48a4460984ea09bc6d4866508b612842148291031608dc0a78dad07de063c3158dab0caa2c24332845b04ea09bc214818b046e1ea43c9879f0522053c6d68da9046608642398d8f008e182488446558076099433683a106f6028c05d8afd05b62fea315c66508b609d41378429031608dc3d487930f5e0404756860986120994332845b04ea09bc214818b046e1ea43ce88211b520a440a78dad07de05241ac8233043211cc6c78c7b1b7e36d407e84a48c0304049144429831610a2148c26f0cca116c1ee85f1052117f61bd83a0852300ec0138291038110a6103820303da36dc0218dac85231e643cd87750eba))) (q (q (ReplayFast.packedGroup 6 0x2402116c1370e7108ae095849284530e9c45c422782e646aa112c71f0b3205f4433421d89c21b5c42f90130599086e0c18866839708bc0e5421981ae3e5a10ac45b09d5084e25c925312d9029e09580a684231664701420f8a5e4062103c5990b6d075e1cf8c2c83ab10c4209847508a21fac24d41c9897610c4279859108261f8c3fb8f88838f0e0c12f85d50605070611c91c1048106ce09681b2837b0cdc19c8a32836701ac2a783370dd205620d8c34516a106be0f58ee2829f2db40568b66828b104c77f4119825a1bd43b78fe309f1043e2ad87492031040e2cc82fa81db26bc4e180ad1395038e02780ed16c603b451880e316860d145b0874300622d7c2a28b5d0b4616640568cbd0b6a2a9c4e0852f21e23dac5b28b57166e0e8c36b83d08203150c36b887881db44ec5a740e58db21b4c0a240e3968a15643a3901881c3110c3f48569232503262a79072818f030426184310256451470240a78a9e01ac89b40a38a82104c25d84310e1502866cf82051ae502762c68b6880ef0d4c70240759d3e0804746407381862aaa038c4130fd9019e27f84fb0afe3b6201fc03f084d017e8d980fe80b704b44de40558ada4754888404783be46cc0ee85d1000a11c2021c4d522f500ee2e78648807305dc14e8037032100be265886c805b05cc2d8402b8a9601a416184c5018603b43b2876b0ffe20b406440279e1a2d02003c031022100061328665000e00041358027005600b464c84eb1aee178c6c0818f0316357402183a1005e0ddc8a780f9199605840a78a490cda2952017c665000e00b4275826500860e841ae8001005609ac6bb85e3004e36040c58d5d031e3264328802f06f6453c06f80f901e603f46658d230c3a360c022814f004a027402082551b121e9c01c875b00e100be003802d0cca13ac1328001005609ac6bb85e3004e36040c58d5d007619446bc81c1005d010e003802d0cca13ac000826b00ea35da017cd7f06d200ba020c09d055e125c3b082548073079c10782e10d323612017cd23013a35fc30e830b23e60952016c02b004e0004135802d008237246f482650072481c70b818b1ad2492c7098707050e336c0b0814f14a500b6013800104e209944228df68057009c000826b04e2001c3328265005613ac6fb8dc5044a3eb2015c02b233e07143058f86805700b42f28d771b0200ec021802f1b0602ec0c7818b014e0284691802b01ca079c10c8d730c2a0a9c0d787a31042011c21e8634808f109c8438b890a1e13c4274852b0d3e12da017c043005e019c665402f80860fbc2f2844d005e348c02a805b1ae6017c6c4804705c9017e3088635107a1e7c15481ae80b7086402d405583ce07ec02d8d72805f018c05e809d008a038c01740438bca037c07c80f301fa332c6918d83013a0114017c02f1b120abc24b8f770086031a017cccb1a4611340178d7304320fbc17080478d3a3632017c61503f618d48308d12805b00b40238d85005e3602021c8230ec500be6bb83ef04661944021802f05d1010e6bb83ef046601546c1806301be03cc691809d008a017c34c8d89055e125c063876310461a1430b818b0085017e02f823307de062c33884612175017e1f784f4808f01cc4228dc8804f0004135800704ca06cc013804700be01cc08c8dcc80e708940e2405f9aee36141f78233005e0b8202ac6b101fa0ba2023c07700c6009c0d9800104d6001c13280e11aee178c6c2810f1aba05840a780471ae608747ee8d230052360c35880fd014500a602280290bde112402f80e300e5011e6ae814f04d635dc01485ef0822101402381f700aa360c224855700bd01566ae814f0d6203f40808d7902062e9402a41038bf63ef2080c1f7029e040408187bf04ca081a081c1031a463f746b981f71985043e0c581b2820706c404e80450e99038603b8027036603840c582650072481c7138ded00c610446b68161029e140c02ac05514990386132811880ef009c0d9800104d6099403b80e119a2492c66f40e184ca07241438dcc80ef001c6658007004e36141328001036609ac6bb823501f201dc051c07505d101de01380071b0a00041358d77005f1abc6c6402d805a35dc66583ef0462490a013c1b3000209ac0038265004e112c223818b005e00ae015802d838a08941158cd0805735dc66583ef005a00aa017c027089606cc000826b000e00bc6ae8cc9050e358a017c007000200bc01381b3088e112c6c1826504d635dc01682291b1900be0138447089606cc208800104d619942d7802f0a0601dc6688dcb01f6038203bc02f050e33543838c0f00ab063c28a402f9ba60a1c671402d81f203f466e4027836600041358007004e00b40e28d76805b009c0d981c5004e18a40d984110002001c132802f1ae6016c691802d055e18746c483e5239a0b7c18f80f901fa178c6658d8308d6083c84f402d8c5201540f08623005901562088005001e015405d80fd1b0611ac2448b96805b00b46c480770912360c07e80a305c503961f782e901471acc6c640778bde106c30886510fae207c341407587e6363202dc0a101e610bc16f83bf236500be000865104d606c4003861500b600bc66581fb03ae06f46898247055201d2017c0070002009c0d9826501f200bc17c8d7a805f00bc30a826503f2075c68991411a45016e00381b3005b) (ReplayFast.packedGroup 6 0x35416d828b1a7a34cc34d86b30ed20794151804911ed026e2ac9018800f001c4868225125622f404d84ab000e048c10d80e712a5086e48e822d000e048c4a684c10862228c49985490b3e254427990d5104e086c143c6f5025a2052091c3bb20e244cc3a285d70ba2048a116c933045a0a1c73342db898a12f4447422d850e08b2166c1d11d5508b609983bb0bb624cc2e486e3245e0efc48e82cb097a08b470f421b877e24ea04dc8bd000e243438f821b0b36176c49985c90dc61c7c10d85890a9216a4878882b10320f242d1891d0816103484e82cb097a3dd42978539226641543a5867f0d361a5432d8467013625c449e8fab12f50b2e4c4893f115246d44c042a98002373a131c3ab207904ce4868007800e493208cc6d71315039e20585db0b921d1489e905d24b103961a684828137102c45488a7116622ac25d86d708263d2a003c0e50266039c04d874909ca003400d800705a602ea003c35d000e0f042eb801b04c604620f0c12b079d04662ed85c9048e1b8c00685d7162616fc0eb867b0eee240c47240078e9216642da852d0a5e16dc2ed801f0ba2005439f869f0d7e0ffc003830503c20cc204dc09b045e046204dc1190a92039c15480e50e8a32c41ae801f0bb60c1c6f18173032624742eb801b0ba2005413180dd03ca36fc69e8da706d60a9c04d88f88553039c072874506ba175c2ed801f00360f0413183050e35039e099811902e6039c4c988ad133a147c1da88fc852325dc31788da81cf039408c85a3015a1d1c0734253931a1b5c4ce40e7848e176c2e486e30b32474c58b80e71c52001c1294133826624ba145c0c1110908662df88850393030469d41338232039448e801f043204cc3a2824882670a2c2058cef0b7e22142a4840b19de20c40998941127e24f42c5863a82671bd4099859f124a24640e489148517043c4954249869a0c8210cc0150232064c00d80df01aa2474060840b19de21442df8d3a823322f410c80e50036005408c824905ba035c1e18ba884930efc82d83c30e8a14bc1ff900f162508de7648eb504e6392a116c01b002a03d406b421981ca08648a388ca843322f4072801b002a0efc08c822d0786403c5d48219022208dc1fb82d701ad08de1c585bf121224ac45089390dea0cfc819421981ca416c29c83c304321b2c39f42198b92174432380e504320f0c82d835d003e176c1df8307079a102c0068015046e024491684ef18de092479f8f551e1e0d7c7ad839f1e6909260928252846f039410c822d201e0f0c1ae801f0bb60efc18385d70036098c2e485d10c8e176c37180e5016e3d6c75f83f1049108b607282298a5e416a072c0e5125d068e19c83de826f43ac86a89808233021445e40e5823243c407241199222493402481371222493448e811901ca068c2a4887f098a16b44149013118a163411641a3881620c490790f100f62274462854913a208a40d1422d91a211dc14388c6834720cc3e9882718fe0d1482083df116a0b0445c4137823204dc072811909fa10342ae896e81cb493408c891101ca04dc89d8f731062250c43288d911220b2c11682e7119104de49592670345039692681191222247409b8909087a0a2c11b81e701ca131443e81c3113503961d283390dea15242cf84030b5a209c41588330f72206483487d3190a1c443c483db0bce22cc09684f91c360c5418b8313004a18541b3836508b20394279858b08f61f2211bc28b0672102c006840d002a0d6404882370aaa11a423686ad1be50a2e19c86f50a92102c006801f081a006c00a84e305161f3c3e88819208e1c447b689d10c521eac4bf428b89c6152414589d112310a2e19c87890dea102c415881920d21c44314846b00c613e44594137a49a0464488891d081633bc7b98831026e08de11b87d1208e3db462484c513c908de19c83a507be1e2444d82cb11b904de2058cef001a007c00d80151282235c443858b098a0b2c2d588330fa604dc20c83a9117d068e205800d081a00542ac823709be0a4209bc177026e42740d183a3017a0a2a128c3a5044d08c6464822f815a260a08cc119125d08662eb85c90ce50466488891d0036005408c8915197a086406a804f0e86176c2e482470dc608bc43e88b3115e22ac44e86d70182356a117c5db0b92091c371822f001a005402780930e8608c43c0887f118e01ac36b8d1e84331d0c00d8015043108c60068015009e024c205889b132208c466d8413131108be21889871132233425d8234843340642978218823324544958919123a151c4e888270ffe3edc05e8c7f0b1a11d42608911045e04641288949074a0aa48ab88cc85531a2445781c3133d09461289139119909460b98df911fd04662a389d1104e1ffc7db80bd105641a440c8829202616342cf82511f2e1a242978143201e046438c838f0e561b5c48481c3115504662a388b312960464279899084a3151c4e888270ffe109433f8fb7017a20cc3e9807b04a22342117c92b12322474488854713a2209c3ff84250cfe3edc41987d308ea130421882a9045e221405e8ab104a31e24484825111790aa644c80c311fd0a767678ef104d63cea148c09108d10a1e2aa900e84ab1b5c4b04251879639ba123c553201d08de205840d0ab2137c321423582e604ac8bb42338a7e18ea118c8b300d625ea117c89b0186)) (q (ReplayFast.packedGroup 6 0x1f3c3dc881920d20c5c7858e1b00b6074c2f386010a161eda074d0b301d110d62ae808b086911860e88ea488bf04e40b441078782041a22dc34d1ff1116670083ed1b89115e1d3817888933ffc6424443896e001a21bc0971a1910be37a833f253910ae061849a852305ac20241338b964204148403380ea04cc0198fc88853131c76541fb9a1607ec75041a18a96068220fc68d019a137425984b50b06158a20ecb0315f6131c57e4237846e107c136841c883f107c73a403b8602171c01d442586a24582211c0b30116157487f8445253d095e2078256883f08dc1348e5e883b3b241338eea8837210420d850d1de1106e8fd82691cd11066206840f095e001a202c437080a106413482771c9d106673182711c81101621b920b04f23ae2201c4af2246469425843dd87ba39b476082671dc10f761ee8eaf04e639121eec26d04d2395a1e8ce331c6a09a471c404b80963a2c1338e8e809709cc1368e888083012c329804084af103412b8006872b1b546ea425789ba12c20fbc25703ed085e0008dee83ef07dc72b42038406085a12ec001052609746e743358d6a138c9424293800236e212ec2671b0d073612e825b0b8a073210bc2171cb5095e7618e4504d639c210bcef304de3aca101c2031cfa099c768420384d639220ffc2170f6107de7728eae837f11d40fb40d5877a0f4406a8df50732383c3a28b4e81ab0ef40ff81e7052638241e8838b04060ef40df8d7f04ae03520dfc3bd037e0e6c6fa42039c1a1c940118b5304030ddc1fb41bf877a0a4c70485f103fe079c1e881be83ff0ef419a8d7f0406371c0ff83950e8a2c120ffc1e9040207fc1ee4203877a0cd46bf83d1072a0fd46f3820306ee2baa101c20503d6080c1eece071b32467466c433587ba0a241ee8395077a0ae419a82931c120f445a9872508090f761e883bd1b8e0f746f383f707322bac3d8820b1c0d0f761de83dd07e2383a1eec3bd052638246fa83fd0e8a0f7420184059f823832201c3bd07fa1d146fa82931c120f74706827f0d1d0f763928c1a85270ef41ee8403052635fa201c3dd072a1d141de83990806381c2fc840507ee008c1de86470c361bfc8bf440586ee0fd47f08de703d63662201c3bd07ba0e646fa83d108060fd46e382010bd606fe1e6835d037d100e6f383f7040a0dda1eec3bd1c1e1d1433c43d187ba0ef41e881271c110f761de8d7f07ba36c4133826d066a0e521eec3bd07a2056c70443d184ca0ef400083dd07a235fc13c83350c4e1ae21e8c00104ca0f421eec00104ca09d46bf83d1814a097c2e2919e872b0ef470741f982fa0e120b1c3c102c5066e1da819a814307e40508d9483f307e46f681eb1b0907e60f781f91af506fe1ca81be810f09f404343cf8afa15e21cbc12516410e0e1bf8fd907090dee4dc84cb16410dde16982cf1609066e05f8173033640d4624436b8dea3c2a182c2c50756423a0dec305037a2d621b3c25d030a097a148d26110e62e2206bc3c9052102a605480d686cb1d0434e873a86bf132c5d0435b920e1e4455b4359951230621a9c3b517010d26206800704320b9434684b6820f041c3974341a19a3f345a442499e923c6c1f88f2e847b05cc11e4107869a058c1248ff907fe041c8a58160864f04ec2af4321874e0eac5d84315874e28da188c3af074e2ae2183c02508b10a0e1418834860b0d140de8a2e860714cc294816885f32d4436b8b4a85ef14cc29480f902d10bce186890485e31acc27842e9899a31aa173c4fb0f8d0b9600a801b01a50b8e8858bf085c3206483490ce85bf104c4ef42db94c63052168cbfb17de13244f442cb8022005c06942a3949228740568a528523060c8cc428b92ca23f41628892849f153c3c341158aa20452017c58d005d058e09d816284671c0422b422f8b1a08ca116c47d05ed07c620781f0815715ec055421ba49e001a10cd251000d084e16282bf1685076e19381da841b152c50a42098d5249920fec54b0a2106160c292be83ef164441d41f19336001a0e4cd2924d236a20d7c1730e420ed412741a782e6163c1c786688303091415d8da8826f04dc0c08e5f03ea3a0a0c0c1ef03d23c0209bcea91d26080471d4133826604dc7be820b041233ca09bc13319e23a341068e9e826704cc09b81f303ea341a09bc13319fa07ec771413383e207e40fb8cfe80eb01d40998bb903e207e47304075826e01d40fe82051d2904de71b8e35041638f2099c1e903de06ba091c5870a66069208cd269034e060412d41118b8e43ba073cf750a72415206ac39b238d028e08c8996800f039c099817d081e13f4003859b0ac1001e49980070222028c091813301aa0f3409b8571059504de1cd817d0bae007c00d83b91db2021c05b825e81ab176c2e486e3000e064c48e801b002a035410c41118246001c11789328147048c0998933123a37640e483110222495c7338137132e262c4c188d912e6165431780a2826f04cc6ec893302460724188811124ae0b447338333042604dc41588190a32269414841c982663764091839b079a001c0c98933123a006c00a80d50392226c448888f13ca0b6c853810d22e630cc09241c98bb617246ec86e31cce0722091c2250265039e003893301ce048c056895e81cf039c4b28123800e012449940e7926604cc0038193123a006c2e8801500f6) (ReplayFast.packedGroup 6 0x23405392b90866129a053c0571922014c2d191470b66023602b8bfa80e714a40b586611989015e02984330dce032c8a3839f0b4632f428e80d900ae2d4c59b82f901da356c05f807280af014c65e91470b46015c0a889e080af014c0658207097210cc04d89c500ae029c52a866d14a6291c0468a4c814f015c28e8053228e032c219839b013603d40ea8553014e1c640b981af04562de20eac5a3015a307202bc51d197a014c8a380cb0136271402b4151936202b44f540a797a62f2c0538bc681eb2b245618ac1157a0cb42a88591018301ac3f6405787a62ff2029c0cb0986014c2728c1900ae032c261805309ca030403d8ada8183015c06584c30dce012426f8e3080af032c2618053203214bc10380f51f2d014e0298c190182014c0ea86e7019627147f88057019627140a841d58196168c4e286a5087d030606589c503a6026c002835501823da467c8d0c8183166405580cb013645bc4e2800503a603040ea83d480af13b42de40538196166483c851d138a168c029835500ae135c5d1845113d6294c5f88c07018e2b22228c45107a5135e4ee8abb0b5e1622228cba30dce02b426f8f2a87a72f9c55f89e11492029c5fa40578196271402983550b3241e4055805722de03041ea8ba303aa30742be8a5283ab0d541e981d487ab0d542d7858687a70f542288a551482290c1e98a4c88a31144209869713c911463738d051e3e01ac2c041d586aa2f5c9468bf30afa135a060cbe713c21a5c52440538b3241e428e89c50b463fc40e9843f08a2030402981d513ca2b0c52680a71801014e0298c1c83ab16ec05681d4818303044ee41d595762b2c4d881d51571114655e8bc717ae2fc45f98781148d10fe5fe8bd917fe15fc5244431887e155a11ac413097638420eac06b043903065228abb17ae03045ed40718a8201c2060c06b0862030411a81d518750a1e2cf828681c349845c48411021a0384228428788620a1a2f0cc1d15962fcc0538c088b83129c71844d794f629e452b8a5f09ae29d22decb130b5e3caa194c6d70b26138419492388987032c01841519fe21b9c253835517463caa070d0b502a1032609580c8814f10c4261859f0aa204ac06080c7014e448438280e080ef0cdc09683a500ed15c603d8be28aa7164c2b840518aa621ac02880928ac3012460c4305860a21ba02bd13b0009014e5e989eb15922ff420a8c0680a3014c02b8f98800b001400a834e800b0d3c2b08005002601442a7421d8aa20d1423c821d10ee14948cb457999462952065c579019516ee50e80ad149116ce0568aca8b63156c8be45af90d23da22b6c56d17c516ae87a8f6a8b132f5c5ed80c71489161e2768b388b0b448c91745838dea43b21d0c0b7074115fe5e48781157d15f63738cd51be233e42c086d7139115ee50e804914a515e63a1804f14a230641a2855107160124563817722a615ec5df8bd1074a1bd40d984e9021a15e22bdc5990155048e0918a94829f053c55645798d9e2e24253457384ca0e82091ca21015a29fa055c1770e3e0f24073812301562ea2252c10d215d108621084a480e3164403845718b2a2fda2b6cabb015a2f622b4c5991ed614bc2d94565940231542648c5a8a2314444d0426f9e9e3a041378ed48ac70d3404842ff8b86173433d409d8a920272084c10905fd124e206840f09251586007910e8abf3aec6be431984ca097a158c58f10990aae18c8fda854f39b40f68e9a854b0a9c1558d45054a351a155c2b105563a2a153cd531d460a9c763455983ba077c007923e8aaf3e04330873c8a9f43d47cb45478476188c51c45459afa09d46fe453b84fa46f229ac27f0c4d14ce29982e989960ba2299d2a5141114ae30191488a4f12bc564451b949e0cdc5de451984ca02ea211c4e3084514464d580ad1351143e53e8a1f015a2a4a286c0011bf9020e0f98e3e807b020c7d7803d02c1142e91e841a89ff0fd470044a589aa129430944fd8186126a27bc26504ce46846be44f58dea0ce433e44eb89d627b2277c7d3044513ae5e18a5500b62e0a0aec15d0e1913a61ed8fa11881069e1d481a689bf17d456444d187de34e2033c57300cd116e1e0845a87131c7c1c4422d89aa08b2267c68b0d0e1a3400385e0898312ec7c4414d8a9a053225ac5010e6111762ae845c812b1a7c04a44b3887a37fa080c5930201061e0a48186850f15441434235897e08d2023c1b7008d12c625d8722814f130c05344af868a2872256c3cd06aa0f546f244a58a6a1bf489344a18c9201d224ec339156d060e0c1871f078a12b43b4432f89364314197443b8e0610ea24dc4750935110e206840f0885126e25d881a892f0e9c17a4495897a486c8ae85aa892712c4003448f8a9e06ca0eac54109760752243c59f22e1120e2098db2885713142154379875e0af412543758aba3b4a195c37506f20caa23ec2bd055111ee21884bb0e6911de1d5902a82d304e403c8168865b0cb455f40618a76189403044738d1a3e0a160c3ab058227f2238c43109761dfa236c46d058a0b2459e446d93aa0af44e5446b8e021c7c1e3836488d31c041e5924688cf44cc1e4853921350e261e4818307110d26207834888c740540bd42f385e63522182c51b0c81074e7f7858522a506ce19b90d11c35016e1628551068a0eac09686f503660f7c182867d0f96)))) (q (q (q (ReplayFast.packedGroup 6 0x78460540878a0a306201ac0a106ee021c1cf8055006a12ac0b18c1505ca0b0c3738a6306463c6a0b1c4ab00aa0e7c01a80a105a6021c1e681118a0a2f445648bc1181e0d6c11340a1873e01540504035a54200d4810908120c60b32050c0a120461002050c4010e8a0f342824087810e0b3c0b1408782c60ddc169805502fa0e7c931871f077a09fc1c2808704f63d7c08880a085cb271c60a407d80fa117a16fc40d081e001c1728946854f0a9c681425987320962156c2ad08d10b0e18d8ad906362e341db8c20855b1da47e283c4850b0154169842e84b3015423f419f80a62c6a0b1c0551a1101860b1807f0aba440c1e7806083371174325413f824a282204ecac50c9a305202ac023069602dc09f819f0046015409f809d06ae043c54c8b03136e2bdc57e8b0715da132c0cd419f873e025e169840680ab02dc09f82d3073e1d14203805503ce027412c819f143630dc04b8bae84b3079c4da8ab5012e2b4a0cfc09d027e0b4c02a839f080e1d1412c819f1baa0b0c5c1419f850a27dc3de87b90f1e21740cf84a3017a218c2398a0684b3079c61289ff1722025e0e8825880ab015409f82d3073e101c04b81e706ae043c60a810f0c9a2b1204bc40703ce0d5c04b89eb0e8a37541618b80812f025c4d8874506920ab49508cef2042420468c82cd824247141d842ad8dce17d478482c3155d025e04b8409104e31fc8ac891e812f1d141a4809724fa1b9c4f2858122de3d4c16f89e0812f157404b92a1204204848e290810761025e0f386e70b0232fc63989d9059a273202ac055027e0b4c1cf809d03ce05241ab835306be0ab43a4809700620ff43738bd323de0c7c7848d1f03e63aaa1a9c54b02f620ac8348bd313b64ac455c4055813a01541a68a4280ab02745d8833317a6276c55c86f500aa2dc209fc13f010a0efc59d434b877e02141ab413f827e0e5c1a58b07087e04fc1cb809d016e0d34529843306662f4c56489eb181e0d4c0f0443f827e324409f839706962c1c09f8397069a02dc1998a53182a163c60a8ac909ca27aa09fc0b7027e10cc373813f094e46fa09fc13f079a0fa60928c82827f10fc1cb83e906660e7c1a5813f158a0ccc1cf834b0c9a04fe563858f0b3604ac28386f301620434415819120d202e409f824f13d104fe23090bd11a6235409f8afa88c3220c442813f13bd0fa61f48396887f0e5c1a5834d066610fc52a8c8f159604ac64590f3161201a44f6443f813a0e5c1a5833317a20fa46098ac70b1e1bcc2618829087e01a4580884f15f910fe4f2884f13c10fa61a68a50872f008c1ab839f072e4a846779021024242048318607017245241d8ca771f1d0e5e04e8bbf17a22b1c1d986e70b821b9c1f584a71c190d7e56c8c4b015a311a18dc31b159a0ed45c2431b87660ec2157cb0b069a28a2142c9d713ee2d2450d410383a2040a12cc2c301df03bc74c41039d2220dc8e691b31d663bd41578d4c81df20dc8e691b31d7a3c1c1578d4e810709640778d5101050276081809c84b303bc67681e919e903be6808d511cd1027607783bd013a0e64142825907f90a163a28c8d15c602b4640427f83be07742e78fd4813b0274077c3bf2076329a04ec0ef159603bc1f4809d00460ccc79680b716122864095835f190503be13f83e9013a008c1998f2d016e2a6c572858f0a9626c4034817b034220ac086881920d2139c0ac84df01dd09fe1f4858f013a0ee40be802307320ccc1e6871f24c63cb47f8838506360fd42618507021a02dc273828504fe10fc1cb8b30887f1b9c03484d70b0207cc6d243e9813a0d341e68f2d06f62a521afc58d09fd027604e8149194d027604e8399077a0fa43f383fc813b0d7c05b83bd0e3e008c30f809d136a2ad45128a9f15d207446ec85f521921b9c1fa8eaa813b008c21f8b3515e626ec04e8b22887f0ef438f861f06ae37645c183b703a210fc37390c90b02118227fc4cb2491135e2af90511ba511861db846086bf0d7c1f4c3e904b1021e1cc808722e509660be83990e3e0e1412c853a86bf02dc1af437b824a29fa1afc02307320ccc1ab8dd906be163c1de84d707fa15243a2837b0b4e20ac40c8bbf0dea1384580435f87320ef438f861f07fa1d145df84ff06be43245c0435f8dea155c3c5835f02d9155e37381d10586015426f8e9689ff279450b86f509c221743dc89d3169226ca26bca9d15e2135c58844e580d2130a26bc3b701a9018609d870100c2058a268cca51831130e2a5812b0f0a1bca24ac8cf11a213342628add0e2e2b82231cbb122222dc2228c721170d0f4626883d2861b37cc6f1830d1b4d0cb65e98ca9178d036e29686fb01b5073e1e881cf06590ace1598bfc838f071c1c14441a39a48c435a443f87ea3a9a217c3c324b90f4e27f8dc487a304b4217433981ce1614327408d8b1e023218ec59106390cb619f8582860f2e8c2d740f180a640b2059c0fb01e2124c05980af0a9d0ace2c684948097012c1e8403383ce00ca12ec555052d08ae22084f91eda0c1a103c58f08c505462c7815083ab0f9412e4151856648e20a6c06b0299053e1d2833907b504c65cd8f8b1736132c41487f7026103d6164824a81b3102481487d481971b3c46040a7886236c2046c72d0811015e0008e2c80a7168c029839f228e015c0a78053073e015c33c84330dce) (ReplayFast.packedGroup 6 0x94516854b16a202545a0838b056e06c40aa8b3f074a053c37a902b03661f3c3e884e91696043440c9069208e1b3c7da876f09f216b42268b44812b0254013802516a60e6c5a1838b145a152c0d8817b10661f4c07b83e0812b0254516802516a6009c2a5817b10661f4c1cd8b43004a0e2c0aa8b51167e088c59b4095804a0e6c013807b16a6163c5a1838b145a1bcc41987d30362430c1ed402596a600945a5809501aa26fc4708444804b0094516811701aa26fa08bc11f11c2045a08fc5010b92175c006840b000e08647ad8675086a23ac70a841311d1045e08b8027109604345a88b47222a4a9c5a241178a020be2076c5490892102206ac0d5010a025206ac11701aa067c0ac40d581aa2d645508117004a28cc0be802720422d2c7b6882718fe03b206acaa1022e047c5a180d5167e0edc59b411f967e1d3c59b41179542009c08b8b4116a62d4420491a7167d045e04a8b4116a62d3c0838b430092045a083c745020d045e06f802708da069a076d111166d0256516802581da02540be835d004a0f1c3b4811715fe448c32f8fa702de13ec08f416f96a61b9c17c8d3b23622a820acc0e31685047e2cd836681db2d44076811f00f60554012411f81da2d0c04a802511023e9c02489ae81db025401283b9032d02560768095168103b6012811f01da2d0a08fcb41023e00940138b530dbe05568788aa08283409c0bd411f823e2d02099c7d304c5009659f802716a600948da8b50822f06ec0dc88e70e3e0e1a022c3c9103900960a08b43066e04b4013854b1696166c0128177032204340998154804b2a840a08b43066e04b4013854b075a1dec0fe8159004a2d4c0bd851f104e05c40b78c7f022e195c3b8804511be238c3a64133a0d220ac09941bd9ab22cda0a0c141037a2d540f4809596a6009c04a86de837b06f40f4cb51167e078655080270a96416c2978b5302f646d44158b4b0b360a5a0dec141004e2d0411e8b5282832d4c5a880270a9605ec41590690282043408a8b3e8283009c2739173169646d46198bbe826705ec5a940f7937e084c59b40ed877e2a82013cb4d01da2d0c01380e396a201245504027809e16645a9805303ae05dc87880e3032206f4086802716b62d6407b83a5091e28ca013cb53004e0d0c90b880d16aa21d423c40ed969a2d4c21987470dce0be47184095876a2cda013cb4b012a009c2ba800701c610f4029813301c33e745114027804e26fa04acb4b004e168c076843300f62a82013c59700a60784013925b01c222dc09080951a390386013859700a60502013c0e3086628b45a1834500d6153421e81e101be2d4c0138aad0a3a2aa4555859501c21b3c88f8aa319d22cdc5528213092d009e029800503ae009c66b41e18b4602b45a341d780a607561e4833883971f2c3e887ff208e43da0cfc3c10736065e57f86270ed1058e14e826904ee3b6a0a0c121243d04fe01a923d03a9049615482690525048e6c68e7b04ce36fa050c3f501420446088827304f2373a088cd7704ee361a050c54507a1025e91e8404812348f473b407d9d423b9c0f481f303ea39cc68581cb1e49008645d88bd004100d605b803480df04ac2b792450542065a02ac0550a66279a02ac2e900dd011e2428934806b015402380350782067a030c55b00fa406a023c047006a0efc0308ac880df31e42648c8080c301840238c1480c3011c60e8061008e05241cf8035012e0f042c7805507ee024416789eb00d20d642614061808e00d402a8061212a294a030c39f006a0f0402a83f7059e011c529880b00c22ff4607810d05c5019e7da814d1579011e01a839f079a011c04b83e8808f00d41cf83cd008e025c0928c80808f011c01a839f00aa0f341e08a8d07ee024409284f118d614cc167862f152d011e01a839f00aa0efc1e683c1151a0fdc048813f024a0b3c6408adf00c2163c1bd834709c900d601a804700aa075c5df4047806a451c01a806701421d1c0a4839f00aa026c0378046814300d402a81d70b46013c0914067806a168c050851100aa075c1cf84330e8e026c0338a028143013c01a4095859a4082048c055040101be0f3833b00d210da033c055008e122c19d806f086d011e02a8377080100d60338047006a02e405884fb0786416c5d4852f0a6e14e48078931055500d60238c15008e307401a80470122294c2a5817b104e31fc04a89f502c62b4204ac035008e02445298bd3047a2b22048c2591831011e033803502220e7c05c80b109f601541e1828520b62ea41fb852f0a6e14e40a082cf06ee0a24147900f0556011c04880a1145642041538a3f012a1c9449b411182222b14326811182220e7c5df805505a60fe2088c067022207840fd85490b3626d46548ae715ba0b4c2aa8495052e33aa0fdc59b13621524654817b1056097455e41e180ce0cfc02a8df30e8a306c19f85490b3608f40bd85071056043414b84e713d215541964111806a287401a8a550a9205ec81a811082c71144611411185020f3412c837a81430d1c19e8a40812b07ec792406781420ddc1698035073e01541e6806707f60ef41e1811080cf028413e828901720ddc16782d3006a0e7c03383cd07da2bfc08881771752416c91080471db2299c29785370a7215dc3a0809508de192c26882d10e110446088850f0586279c1af82e5158a)) (q (ReplayFast.packedGroup 6 0x158456340558f961f4463f90470dca067200dc00700f202047c7801a802b00545f2808515962e3c60e4021873a009200fc0cf182212e427184dd21aa2fcc5ff8c091052104c3fb84c0802b00541a68bc318360b74010801f134a2f52010c08515960d345e18351161200d4012839b07c62f545c183b30576040a00acc1b021e305c16e8b8300422c2400a8bc303a202145658035004a0aec01e8937088a304429f8c1d06820cf472b8e8d235e1eb200ad09518220c9c5f9854100422c2402a8f7b02c2305c00a8c1c80ab001c02a89370236489a02ad09500f205842d8810d182e3044193809317e500860038035126e0b5c21280890042046c030805503b2489a030c089006a211416b8425004207fc92a8bf31ec2171c2e1806103ca0ad4649845a80c3001c21281211822043449b800f00c2305c049d10b17fd0156044842505ae090402a8b0f01fe062c87c40558112109416b8035004a0704007818b031a144c1818290803f24dc2228c11010a2b2c1ae804f182e09445f2801f1835008611f8a0f0471007e01a802506120b743a2840106a22e0c58481d1057603ba00dd283244d0056031808b17e618bc5ff84290826131c89f400d825a0cfc11540079266028c205801b0042001c4c4896b113633bc807859b048e22cc2aa8997012a0d147b2897b049e20ac29288190fde41a40a68c40800f028c123892b0146102c67788a1002a24cc00f800d11ea0084051840910661db43e98177201e1554297852d0bb6177c2e483450442001c44484cf20a9001e499834511ea001c02d82c507be0e8c0d580bd0ee62534126893c802b006c488400d8042028c2058cef001a005480785550126007c00d80bb1116257402a88a48177028c2058cef004224cc0068015201e1554049801f00922274461887f00ab0b7c34b40218432007e00f801b1266028c003900f0a5e23b403d88ca803f028c2058cef0146091c00d80a30e96403c051840b001a17442e480150aaa024c02a864509e23d5c7a68d1b089625da00dc01b0146091c05d81248037028c2058cef114202ec051859b0816003400f801b002a03dc4159069019a045c8318515021a22140648020822f1e8405140cd8146403c2aa8915126603dc4158035004a028c06682e120d2166c20590630a2a043408a891911aa24241469295121903de066840912650336066894b077e0d244ce40cd8146403c2aa897b081633bc4598933000e103c2068ca9133a1c4c44d40bb814608a480740a3819a056405185c90bb61b8c71840a38146001c07b80bb162e497c26981f108321cdc2b440bb81ee028c2e48007171625dc05180f7130a08944ce80bb12a60e3c05180530bb61724371840b131a056452540f7814603dc2ed85c90dc6001c20584d908321a545c5814502aa045c0b1816523ae02dc4474165816e22320b1c0b713c9055600380a309b2037c0f88053003e16640d681771db105162e480a3000e136420c8695171603dc4c8898912f602dc25a889a822f02dc644889881ef02ec05185c9000e103c2eb840d004a19ec07b84d90806106434e847d11e903de2e485d70cf6009405d80a300a6001c207840d1eb634d426d841911ea1cdc15e8e6b0b3214c408b8eee8177028c05d896b0e8e028c00391e1017605544b540bb81ee056405d80f704aa25a207bc0cd12ca17242eb86730146176c371803511de1d1c7ae40cd8146147400340a3800e103c0b180a3019a25ac4b4896112be1b5c117895d1072058c4b280cd91ea058c003840b081e10340b7817102ca26444c480cd11360b1407b84b70926251c88b869f028a25ea07bc163014605940b78171019a226c4c484cb058a03dc05e86f0819b033412b416582e205bc051816517ee1b5c2a4800702f603b4414893f202611e4126894e82cb05c40b78007081e059402185bf014603dc2a484190972169c41588191052404c3f98c85032208bc4a88769128106464a68769127905960b281719272175c0b881630e96172433980a302de152407b85db0dc6001c2058049131a05644c288cb1ea63d7424485a71eb220a4254901308ce11e44a940cd800e003400f801b002a033403d927482e3110c0038171019a18da0b8c163014603dc1458443017a106425c86f1112505be4cc80a3131e261c003840f02ca010c4bc85bf045d0596346800681ef162c2c789908147058c4c581651122265405189630bb6172437180070816103c4c1899311ea0b1407b816f02e220e410d897305e2104c77e4171800e102c7a9848908263d6426a897281ef176c2e486e302e203dc78441718d4e086a0b7c5db0b921b8c7ae8f030d66086a0b2c007024a033412b899282c7175c01a801b02aa02ec2e4867504be00942ed86e3000e0034207840d1cd616fc3bb890282b3094c4cc4155806a34d205dc035001a006c10c80ba824b08c44ca4047817e011a08fc38f08ad045e1c9838d12a903de35586930831038e092850c81ab058c14e8ebd04e23c1204ac99709962622013c0011bfa36bc27b8dc4804b2d4401280d5167e02540428aa10716009c0b28b4307362d4c5938b4081ab2d4c0128095010a0e2c01380e316a22d0c2a4839b187e2d0417c8150812b02540138a2d16822d442a580d516862d4c0bd882718fe03dc59f83bf037a2a8207bcb53004e08f40f040d5804e) (ReplayFast.packedGroup 6 0x1c1ec4073800e038202fc0071c49012e00384208087001c2a74041800e43d201ec0070c7900ee00387168037001c0824015800e2072009c00721f5003e0098351001d004e00a80131609005661880131602269400782dd18621b9c1a68013029200d401280150052006c583402987222bda00dc7450dae3c241998035004a3cf41f182490862087c76e8f1106d209ac08082ae801f001c01d811b0016489c0258043002600d4012800f00fe05a403c855b003610040228029024e0984104805e8053012c00d80430126011401a80410079006e01d812102d214b4294807900fe04e4007804b0086052401a802505ae0b7412d803d033619e407980fd007e134400d826f1e6e355479a80291a1d012e0c5803b82c203e4025805300e600ea025c00b02c202cc01a842522ea010c0098025002a027457b8afd051a2bea021c007002600d4012839b02fa010c212816122e603c48ba807901f603e42bb83f70dda489c09a810b007a0df40254043806a010c16e867905ae00f41cd80af031a0bdc0b580a280bf1a9c025c41d046d010e1cd8c42808345840c582988077001c2ad90df02d203ec87f401b80363a141368ed6803709e41388e4c80270114072803b05ba079c01a8025008601d4009805f0835004e03a80430076006c1ae82dd006a009420d80130d4608dc02581e701be1a843488e77028e07d40f7808b151639046a080411cc9010e0f380351a6100ee0f380351a62079c01a855900ea0b74021803b07fa00d4012808301221a8405040918c4e1972041c6ad01f6051a01dc2dd03ce00d41f5815b014a189c01d825e80870b740f38035007a010a03ac39b003500ee19a80b48037024401d807507e200d416e81e70316006c04b80828037001c00592a701f6006c18085c70b9e1754324867b0d79025e0ef82ff0881024603a81e7038901d60f380351a6201d416e80350a16009203ac03b07d60b740f38035004a037c02f80750116024c35086a7106a1a4409b8091009607d45458e4303de39447208d411cca0d840204093806a025c012407585ba00d40a3923d0d42004a02fd1b3235e156407f86a7002500ee16e81e7006a00f401d8043a106010c1fb403b806a079c01e82dd000e002c0f3818b084605848d7801b007601d2021c035004a0f9c02183b9064e48f400983dd0d421a9c2958e7700ea08dc102820b064a39747208e591caa111c1b18bc68087010c04580b10b96174c0db84a080870f9c01a805f0146029412f85cd00861ab40494043806a097c331865f01fe1adc93492852076010c03f80dc80bf1a84353805f00e902c6045807907ce00d407d80b1002e02ec051825f0cbe18fa05dc6a103ba01d2058c00700f2421405280130d420bfc0f18074814700d410a8024812b014c16d409383be01d2044c0070b55021e910837302fd016601a8025024600ce6c6826d1b7d00761cd8035023100667d480a50312063c38e400b8016243c00c890b003a021c45d8033010a241444f81c3126d006602c8018810f01244984059837206ec1c4401d803a249a019c701036e06ec1e58143066100760298033009e007444f8937121624c41c78781117643c425640338e3e1bb200ec00b121d006649880491175004e14a84050049002e2ec8013010e0fc42e583f3006a06d40db800b0cea1a8411d803311a5002e00385d9003a004c04383f1001600642e585dd07ce076c1f98035004a06e40da81bb03ee0164101830b1209021e00385d9003a004c04483ef001600642e585dd07ca076c0438904811306d40db8089072a234a044c023006a004c1ff83a3036a0e2c01281b90245021e0db81bb061901ce01a80250bb206e40da85cb00e5004e0098035004a17640dc81b50b9619d410a4013806a00942ec81b9036a172c49b801305ba01ce33d8404802700d401280190376004c44188f1057e01cc485845507720eec48288bb01a602fc04381d111a6008c16c82f31a95021e0dc81b5036e350c6a2826d1a7d01ce4418035004a23c415f81b9036a002c0db8013072209147458e471d620b6446981d103d607b44828ec10ac633da030c0b1004901160228c1300c22f843a380350b324064219809b05f630345f78073240a2fec8b7848280c301840038087008a304c029892d228e2f84027808121e204340828ba306aa0f246f282c717a2359c1c68dc306c6009413e8dac810f001c0228c1300a624b40438ac70aea301493380e117de2fec8b790fb181a104c25d86e7094e3d2a043cc1900f601146098035004a1d1c21985b9181a2fbc5fd8413183619e437384a70cda45bc7a840818b32014c90f4045810e2f840408ac70126294404482c713d20114606859b09f62dfc04a8bd117f6060c5cd8bbf026620ca04ac087012a2f82044c089000e028c602892d1f3a23b409e92268147021c5f08b7f01460b1c15e80b7816e0092051c007008a303449680bb13d2028c73f8a508147028c5df8b7f010e2f842a582630fa2411c4e88bfa8177028c5df8b7f010e2f8406184c50126072c1318a50814702048788ac6812b02240428a5121e22efc0e18c1a808b0224003808717c20254163892d010a294460d90f1177e070c0228bd0812b3db441987d316fe021c5f08089010a294413186c881270214044cac7010315840404087879a02062d1808680c3))) (q (q (ReplayFast.packedGroup 6 0x65400c400d8002014c1cd8bcf001a00941df801d16fa48545de40199c1e0036000805307862b14000805316fa0004029839b179e05cc1d18025182e30f45fc4001801a006402689dd0002014c38f8b73004200ec5f18be50b1e10244138c7f01e501be24f8bda8043003400c8b73001a006402689dd0002008405a805300de44cc82a874b102e1a6c34e8bdb098a372a037c001079214e47b5404d801a0064026857100750136006801921e2021403a83d480330e6c000c00117a602bc5ea8409105641a400c803b077e02141e1905b1676290c09480a7019e276a00cc045015e00045e98745004a2f54204882b20d20134521812b014e276c16e8dd5104e31fc1c58b7100de02343328018814f009485e804515ee1d1416c89291ba90136057800117a62f54204882718fe003c4ed8045020e118a000c0af004a000460e804d13d6029c07b81af1701029e00080af004a30741c580850786294c00e854b0171013600080af001e294c2a58025183a0e2c408866d17f9000605780250716152402680cd102200ec00083c30039013605780a7001e009402680b11676011438a8283019204fa058c02501e20fc405840f18782033a026c00f009a0f04067802507de008c58481811705033e38a8044809b009459d8579009a36b2053c0af014e00ec1df80850786416c59d801d0212033c2bc8cb8819f02bc053803b078600742a48025071602e60008810814f0334057802513da2e0c1da8245057e02fc05c83e507e6029a066c0af02e61524012838b0e321024408882700021f0402282430e8a0dbc1d180cc815f00345e280af007615cc0068be317ca15241c5840902a220ac27687ef20d2033c5eb80f1098e2f62078c59b010a29140a680b713b9033e2cd8085148a155414b90f1176502be0068be300f627745e28549105e2f6202bc54b162901361228b82803332cc00c8056801b033c010800d183a163c026803b071603c4607853f015d03c60068c1d009a00ec06780210716163c05780e78016152c529844517fa04c44f540cf801a30742c7804d00760f341c5857317a60ea438c86df14a6027c60792a10d9e081c182872a813f1c640d381730752163c29f8f6d04a220440a8882718fe1f0482690110f060db41b7809f025e0a6c75687b323b102be1bc8b80809b0034042804d181e0f341c590f117820c1c23b8b80809b01d400689eb001a0214529854b079a0e2c5c082c521e22f0418383ab07ae1f44823817b1839003607880cf01ce003407d838b009a248c41987d307c20b140578b7081fb3ed45e340e7801a03ec1c5804d019e248c41987d307c20b141ed83a3038603668258b6e819f02bc1c5800d17aa033c41987d308ae2e0a067c5491981013600680fb01e202140268a430042036452a404d81e2021407d854914aa0c540a0400d81f60f341c580af001a00ec03d89db07523fec0b9902b1346013495189e4801b003404280fb21e22cec03a85490716033c37385a91be220cc3fe84ef0f15003604289a3001a43c44ec400d815e276c07d8549071604b40e183a50dea06cc0a784e9205604343e587cf0fa21b3c4f28fb50f722064834904713be0c4c1b5862d001902be024803b010a008407d83cd00a6407c59d8df30792039c3a58691175202bc10b40fb81e20f3404290f1060d03c6024803a810f14fc2a58a4c807703f429080f700a600ec07d857307162b145658abb159203c407c8ff10ed2205c5608087155e19fc09d84092006209c419856b0ffe1f4c24c842b07c22af44d88333211503f607b8053007603ec2b9838b158a2aec56480f101f23fc43b480870e961a4434e87010a9204ec0ae833306560aa207dc02115962ae438c80f100a62b141c58ac901f2400a078c0f700a603c456240f780760f041cd8ab9004a01143a28aaf019a159a078c0f1159100ee0298ac5157e163455b838b0076009455d802115962ae40e18a1d01ee20a4809923901f31b3c95084de81ef02dc0298ac5173626c201dc0f7073600ea07bcabf01ee19b456540f795762afc55b8053158a002c1c58ac9093a2b2c0788131020226c42228ac280772ae40298ac5157e1634005804515962b242a4828d0f762af443b90470b4e132c91589b105ba00ea078c0f117ca2b2c52a834500f604ac4f68c4d170503c6078857b148903c6204882718fe163c02980f1157601ec4ee8ad70e3e2dcc079d11117663fc43808769093e205c5ed40f18092102441987d307160d141f080f100420af455740f18092102441987d307160d141ed8311155d021e010839b010e2f8c5b980b513ba407c2d0408780420af45c0901f00922aba03ac00b0b36062c03a817f010e03c41df8c95060214542e3842c81e3062c0058075010e0e82077c0530a362f7a072c3af017e01540bc401984ca0062070c26503a900d613281d6804b00d401240dd84ca4502069c265038d029e13280a6819b099421840c984ca073205dc265247902e613281c8816b0994109403984ca00e2059c265233d02c61328232815f099489140a381720092050c27d0049025e16a802480e312ec209859109e601c47c487f50ff241fc406814b15dd024e1d581a2812301fc6e28d771fce09b46d4408b94860e4452a4083806a009403fc1111bfa35f413a8dc480f300d435c868704bd001e003860480eb) (ReplayFast.packedGroup 6 0x1d142008407167500562808be30dce13b403d822f15762f5c878841f09c60c1c59d8bdb097a3c82007c00f010a19dc02280850019004e00d89cd002628dc0078b73010a00d2009c01516fa006c4e6801316e62ca40224013802a2df400d89cd0002002c9338b7516ee00dc03980810aea004c5bd803f046a2de201bc01b139a00d65578b8f1701005601d8b73003627345c18923104e31fc00a904103862abc8788b6e8037006c5be8035004a2ddc0268f65104e31fc03080a316e6002c01b8b7120822abc04483a300862e0a01bc03500c2028c0058037155e01047ba4037803600dc5be401b8b462ddc00d803d155d00d60258aaf006a006e06f801b0089012e028803596fa012c5be8b770076021451b854b16e600d45b8838d0b1a03d41d183a501b101462d18b77007b02b45c04035807a00d45be403d80762dcc1648085146e2ddc5cd8cfb106602f43e983c5007a2dba00acb710016014455783c90029014601d8620809b28dc042804b806e2aba021c54b02820d145c04037807600da01ecb73066e0f841c98b828077011401d8aaf07862ea405e800116ee02141df8b3b0c320fdc4e682b919f500ee0228745004a00045c18e0107222dc435c89a50cfe1a344e6850916f100de5b98193008a003601d8043007a00dc01d80490b1e00341c983790a7e039c607400d80922f045fe800d017e02dc4f5400d8092003460383af0cae015463f82c1104e2c1c491842914a60dd45f8403d806e00ec024803d071e012c126876913f6301c33f82b2809701245e9403d806e00ec01e804380922e0201ec0490b1e002c00083af01ca00f452989eb088a37d460783c70a7e2f4c1bc809e807b0ebc02486df1246209c63f893517a609344fd403b959200dc01d868d155e102441987d31052404c2c7803d0ed22ae481c822101f2149a01dc0370016000401d8aaf007a0f1c7f88769238e2bfc34a869105fa133c0218ac30dce432c20885350c19010e0be84fb0b360dc201ec40910661f4c41590691032209c3dc8ab70756024c07682c1057203e454c8b3b039e287201dc037081220cc3e988292026163c55c903901f212bc1108aae806f00dc565403989962ffa01bc0491839003623a84bd075e0314006819d0ea2148c4fc4021845a13ec2aa861308761bf4025803d10e100762cb805080371d0c002c01b0006020408681770b3200c42da85b723c6416429784b91f2e069405e83a3003a00144f28bf7004200dc5428a91093620143e980ab03a6299451e8a5b071e0b140af403780d60d1407440218062001489d8bea800b00742cc808120b2006c001810d2276001401089a7068a281c90b81d313dd00860bb85990b6a14bc0d28f97017a16dc25c8081021a44ec0108343101e20343b5887508f206647c240218b32416489d8a7b0b3216d42978f97017a16dc25c853d0102043489d81d3173e30bc1628e1b1f7203aa002c01d0b32020401b913b20b2001401884270036000c01092010b324164040810d00720d0c34b880d10ea02ac23c8a608073166482c86971505008600e801b00060084506859920b226a41a28081021a485c0e989f0804316642da852f1f2e02f404091e3021a2bbc40487ff0936278a00ec081006e16642da852f1f2e037405e913b20b200142db84b90a7a478c018801b0006043400e80390076008450589ab1426225444b841300e211c40df8153230e1b04337403ba276166400d800323c631f401cc0310b3241642da852f1f2e02f400e80050b6e12e429e8081021a014c2a9803918da2814638847500761d9c07582c5173900ee3fb8639092211943928e0080730084505847b1425008601086971501008657788090ffe126c543806b096500764f28a8f18ee2fdc1978c868037166402980250e92083c01c4003800631a400d804d18c9006e0018c5b0b2a44ec62a89670aca27740408037021a14045778413084e203c3fd808f1f120184630804309b203440d68a71069e01ac68a40038102043401d89dd00ea0d0c40484f32276000c62787430a3a013c0e98c5914d60a1c6144003a276277401d80750006006c209913b010200dc4ee80750a02109c3a1851d009e00840028d168037147462840038102043403a83430c72217c409875910121ee436b85930a8613cc89d8599097e12c423a918712b6255c4ac910d082e1d0c055804f03a6006c3338c3914d2309c1d18719067e04b437a83130e1e121c0ab801d05de0bb40ba800280eb0134040810d22762fdc62987430a3a013c0e9854d18be2e4c5378c2b09fa01ac19f812d0f8a200201dc03b18ce01363a180308077277489d854318ae317428e804f0b22104c63180c114e50086628806b14d9006657c8b07144e2bd44db805b15d9003663f88270f1a200c4e88517090100060008053182a0004029800d17be00640248ac480330004029800d17be0214527801913ce43c45de802106ba305402d8b7c80430034029800117be00644f38b2b0002014c5e790f1182e30541c5800100a600345ef8085149e00644f38bbd074a03bc1eb87cf20d201dc5f685510dea0ca408a84f50196302a00ec6f90c2a0c5a00cc053000200345ef808502ee0e2c5be9153177a03bc1d5807517f20f6c3e69013016e0004029800d17be305c04a8b1c801b01143a2800100a60e6c5e7800d158a)) (q (ReplayFast.packedGroup 6 0x341bf80051ebe28d4001400d80060b64012811300060fb41d1800900b1002e003800900160014001800f01be000400682b905b2004c22c837f04fe0a94165817d0705003600080090006009c012400780060094004800f00260afc0068001000d0036093800900060094000874501aa000c004802500020b6408982148013000c012800f01be0014000815b014a02ec18c85c5016601fc0be85190012034c1f6800c8017000400c8002800f085404886a900663802002c003077e00140038003001e004c05f874901be08442274005813a000c083800f000e000c0128001006e004c15f80bf00160ccc01183d30e8a3cb4008872f000a022c33f8069005600b45e5400b8006000454640078006001c56287490136001c56280030e922af4018800b1532003c0368ac90c5e2afc2648ac309be0c72003c00f0006002c54c801506660d3450e8069000d005600b801500162a64007806300d201b450e91c91579005e0058a99002e28741a38ac8802f041c00140158006001c0838a1c800f002c54c8ac91596003c2a5858f02f60684415810d20d2001c85e400b8006000416c80231d0d001e095812900060efc0058ac9002a2b0c00b8ac1000e008455e4017800604ac1df800f098a2b2c2cd812b0a4a10240b6882b0d9e1fbc03340158256000c1df8ac90a4a003c2808015098a2b2c26f816c802b000c1df8ac100231d143944007801e13340a48003004a00040088007002a005c00e8013057e006a00ec00f19522b2200dc3b7008d005e0a480010006001c0088ab717621e4402b401580061d1400784cd087a052406f872f00261a3400a8bcb05622b02002c0291611000e002801717be003c06f8003000a15b400bc00517c6005c5d9801b21e22aea00dc0050026003c3808be50b1e10244138c7f0e422f1438f824d00dd005e0028be30a92004c00780171576444463f882710b5005e0028be30dea0c242a4859d001e02145228307025a32a45eb8bd9099616345cd802f041a12340b385a5104e20a408685e70d9e01943fb8fb517ba13cc28188151f1223ca007c01b002e001465e8bdf003a2f740078bd8803b001400d80170002002c03986768037005c16e802500021d1420080230226106c0ad808280330214003c17700161d1482d83c3227a04f40038ed8802f27b400289dd00021d140088013004a00044ed8391048a02ec76740118e8a05f438f83bd24c648d41c2926d002e01e2006ce011c5a09e46c64005800200640088005203e2cec00f4005800a003404e4011801a001460a8019149e0d140008bcf182e00441c7801d0b361b9c531801b1e2900760068005182a00645278345182e0044000800b003a43c4039921f177a10e4605401d801a00144f38bf9002600140068c170b2a00645278bcf071e30541a280110aa2002c16283a704420bd43e587cf0d9e48343ff87ef20d20074601868d006a2fb4264814c806b3ed48e28f83023a017a00ec2c509fa030c5f683811f6a148c2524019800a00340428ac500923052002c00d009e32f43a180050546013c65e851d0e8600142cc8727002a000400c89b1157a2b24293806b006a2ae402e821d1e2e34445618b3b0e02007201accbd0e86001400c8ac913620d74674801300b62ada00cc04f197a14743a180050b321c9c00a83cd003200d46038bfd17e210540638bd319d20c1a01accbd003204ac1a28c4d002500661e689eb030e278200aca550bc227b2008ca4f158a4a2c5e7400d801a02140088b3b21e20032008c015001a02140088019006e05ec41987d30072290c4ed8bd3068a00ec01a83e0807300e41d38012807700540088019071e276c0068085148600dc0bd882b20d200ec8788bb0807703b408a8ca90d9e47bc08680fc8073006400a800d010a00dc0bd88330fa6004401c838f1486276c5e98345006a0f7a01cc019001a021401b817b10661f4c2c7824b07b600e41a28019002a0034042803702f620cc3e9801117a627ac08f8012807300340428015006a268a01bc54b0a92294a00cc00d00320f2c0a181a9017a021452a854b002a27b401c85ad10661db40758035858a004a00ccbc3001a021452a854b002a27b401c85ad002a27b400982c5001a021452a801117aa0e9419b907a80230034042801500020d7400c801109d63072008c71f02fa0054000800d01ae0f2400884fb0b360b9c0c28019006a30d48bf40358df63d7c06d40198792193c380824d006d0046000800d0792193c2c78015010e16a441987d3006a0044899917f0d1a1a5400c8037878a0ab47df80a88033004c1e480010c9e1c7c0be835d079a0c1c2298037003214d42a340119056206400080d705d60f2432783cd0a721bbc380926d21360c1c008803b015220cc3e988270f721a3400983ab061e0f7c14f8f1880772f042708bba806f1b9c16085f700f900d6000864f079a0ae4235830707c20e4c050401f8e3e0f247ba80990a720d9200ac00100160034039808521e2107c00a8035003e00dc07083c9012e026200fca551786302419b84bd003e37aa01bc013001a43c41908035000202140058073010e0f3418386e7028237c48f78bd2806b0034042801ba1e22cea00ac00d21e2021459d800d010a00048788a49176e0cdc00983ab001601cc0438de707922f240a08bfe801f003c00a800105ba) (ReplayFast.packedGroup 1 0x2280050016002400180250002038c003827304d2049c6ba40079b5209b40938d76800b001c0048001001a0dfc00286cd03f1001600080070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28516 : (runProg 6 (evenMask 217) (s28516,get4 s28516 0) p28516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28516 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,(R Z4865 u124 124),Z1002,Z1002⟩,⟨(R Z1677 u80 80),(R (R Z5632 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2553 113),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z178,Z3990,Z178,Z178⟩,⟨(R u70 Z1129 70),(R (R Z5033 u102 102) u124 124),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z1939 u102 102),(R (R Z5828 u56 56) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2808 u56 56) u63 63),Z7469,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4416 u87 87) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1302 u90 90),(R (R Z5346 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2155,(R Z6828 u64 64),Z2155,Z2155⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7673,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4628 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1514,(R (R (R (R Z5518 u26 26) u87 87) u90 90) u124 124),Z1514,Z1514⟩,⟨(R u109 Z2325 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,(R Z4933 u56 56),Z1024,Z1024⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4072 u26 26) u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1156,(R (R Z5209 u26 26) u90 90),Z1156,Z1156⟩,⟨Z2022,(R (R Z6250 u16 16) u80 80),Z2022,Z2022⟩,⟨Z2877,Z7529,Z2877,Z2877⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4446 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1394,(R (R Z5393 u56 56) u102 102),Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R (R Z7037 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3163,Z7757,Z3163,Z3163⟩⟩,⟨⟨Z764,Z4734,Z764,Z764⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R (R Z5562 u56 56) u87 87) u102 102),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7316 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z4979 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1843,(R Z5721 u56 56),Z1843,Z1843⟩,⟨Z2667,Z7411,Z2667,Z2667⟩⟩,⟨⟨Z309,Z4208,Z309,Z309⟩,⟨Z1206,(R (R Z5240 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2054,(R (R Z6732 u16 16) u80 80),Z2054,Z2054⟩,⟨(R u49 Z2895 49),Z7588,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4492,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1430,(R (R Z5432 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2244 43),Z7070,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7806,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R Z907 u26 26),Z4804,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u127 Z1605 127),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u49 Z2505 49),(R (R Z7332 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,(R Z5004 u102 102),Z1093,Z1093⟩,⟨Z1877,(R Z5771 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z7429,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z359,(R (R Z4318 u26 26) u90 90),Z359,Z359⟩,⟨(R Z1249 u87 87),(R Z5296 u126 126),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2093,(R (R Z6775 u16 16) u80 80),Z2093,Z2093⟩,⟨(R Z2972 u26 26),Z7643,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z612 u80 80),Z4568,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1468,(R Z5477 u56 56),Z1468,Z1468⟩,⟨(R u45 Z2300 45),(R (R Z7175 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3388⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4830 u26 26) u90 90) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z5613 u26 26) u56 56) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7350 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,(R (R Z4879 u56 56) u102 102),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7373 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z184,Z4008,Z184,Z184⟩,⟨(R u70 Z1133 70),(R Z5040 u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(R (R Z5848 u56 56) u126 126),Z1955,Z1955⟩,⟨Z2816,Z7489,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4424 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1360,Z1360⟩,⟨Z2178,Z6844,Z2178,Z2178⟩,⟨(R Z3073 u64 64),(R Z7687 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4644 u102 102) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1518,(R Z5533 u87 87),Z1518,Z1518⟩,⟨Z2329,(R (R Z7304 u16 16) u80 80),Z2329,Z2329⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,Z4941,Z1028,Z1028⟩,⟨(R Z1780 u102 102),(R Z5664 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2628,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,(R Z5214 u102 102),Z1161,Z1161⟩,⟨Z2032,(R (R Z6265 u16 16) u80 80),Z2032,Z2032⟩,⟨Z2881,Z7552,Z2881,Z2881⟩⟩,⟨⟨Z512,(R (R Z4451 u26 26) u90 90),Z512,Z512⟩,⟨Z1408,(R Z5401 u126 126),Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3180 u64 64),(R Z7765 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z4743 u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1575,(R (R Z5577 u56 56) u87 87),Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7320 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1051,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1051,Z1051⟩,⟨Z1850,Z5738,Z1850,Z1850⟩,⟨(R Z2678 u124 124),Z7415,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,Z4236,Z328,Z328⟩,⟨Z1215,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1215,Z1215⟩,⟨Z2062,(R (R Z6748 u16 16) u80 80),Z2062,Z2062⟩,⟨(R u113 Z2928 113),Z7599,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R Z4504 u124 124),Z565,Z565⟩,⟨(R Z1434 u26 26),(R (R Z5436 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2248 43),Z7107,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3310,(R Z7817 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z932,(R Z4809 u56 56),Z932,Z932⟩,⟨(R u127 Z1614 127),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2509 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3613⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨Z1097,Z5012,Z1097,Z1097⟩,⟨Z1885,(R (R Z5786 u124 124) u126 126),Z1885,Z1885⟩,⟨Z2751,(R Z7433 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4336,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1253,(R (R Z5310 u124 124) u126 126),Z1253,Z1253⟩,⟨(R Z2097 u102 102),Z6781,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7651 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4580 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1477,(R Z5492 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2308 45),(R (R Z7181 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3394⟩,⟨⟨Z990,(R (R (R Z4834 u26 26) u56 56) u90 90),Z990,Z990⟩,⟨Z1656,(R (R Z5618 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u49 Z2525 49),(R (R Z7355 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z4885 u56 56),Z1016,Z1016⟩,⟨Z1731,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z7377 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z4032,Z188,Z188⟩,⟨(R u70 Z1138 70),(R Z5045 u126 126),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1967 u6 6),(R (R (R Z5869 u56 56) u124 124) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2868,Z7504,Z2868,Z2868⟩⟩,⟨⟨Z474,(R (R Z4432 u26 26) u90 90),Z474,Z474⟩,⟨Z1382,(R Z5360 u124 124),Z1382,Z1382⟩,⟨Z2204,(R Z6855 u64 64),Z2204,Z2204⟩,⟨(R Z3077 u64 64),(R Z7732 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4688 u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1528,(R (R Z5540 u87 87) u126 126),Z1528,Z1528⟩,⟨(R u45 Z2334 45),(R (R Z7308 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z4957,Z1032,Z1032⟩,⟨(R u43 Z1789 43),(R Z5689 u56 56),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u56 56),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4114 u126 126),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1165,(R Z5230 u87 87),Z1165,Z1165⟩,⟨(R Z2044 u111 111),(R (R (R Z6289 u16 16) u64 64) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2885,Z7569,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1412,(R (R Z5412 u56 56) u124 124),Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R (R Z7061 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 Z3241 127),Z7776,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4771 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1583,(R (R Z5587 u26 26) u90 90),Z1583,Z1583⟩,⟨(R Z2482 u111 111),(R (R Z7324 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R (R (R Z4987 u26 26) u56 56) u90 90),Z1065,Z1065⟩,⟨Z1859,Z5754,Z1859,Z1859⟩,⟨(R u49 Z2688 49),Z7421,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,(R Z4248 u126 126),Z344,Z344⟩,⟨Z1241,(R Z5255 u124 124),Z1241,Z1241⟩,⟨(R Z2072 u56 56),(R (R Z6767 u16 16) u80 80),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2947,Z7608,Z2947,Z2947⟩⟩,⟨⟨(R Z586 u16 16),Z4532,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1456,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2252 43),(R Z7136 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3325,Z7828,Z3325,Z3325⟩⟩,⟨⟨Z941,(R Z4821 u87 87),Z941,Z941⟩,⟨Z1627,(R (R (R Z5604 u26 26) u56 56) u90 90),Z1627,Z1627⟩,⟨(R u113 Z2513 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3618⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨Z1104,(R Z5018 u124 124),Z1104,Z1104⟩,⟨Z1889,(R Z5799 u124 124),Z1889,Z1889⟩,⟨(R Z2757 u56 56),Z7449,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u70 Z380 70),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1270,(R (R Z5337 u87 87) u124 124),Z1270,Z1270⟩,⟨(R Z2101 u102 102),Z6796,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u43 Z3002 43),(R Z7659 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4600,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1492,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R (R Z7185 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3412⟩,⟨⟨Z994,(R Z4841 u102 102),Z994,Z994⟩,⟨Z1664,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1664,Z1664⟩,⟨(R u49 Z2529 49),(R (R Z7360 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1020,(R (R Z4899 u56 56) u126 126),Z1020,Z1020⟩,⟨Z1749,(R (R (R (R Z5647 u26 26) u56 56) u90 90) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z193,(R Z4040 u124 124),Z193,Z193⟩,⟨Z1150,(R (R Z5195 u26 26) u90 90),Z1150,Z1150⟩,⟨Z2017,(R (R Z6234 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2873,(R Z7511 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R (R Z4440 u26 26) u90 90) u102 102),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1387,(R Z5382 u102 102),Z1387,Z1387⟩,⟨(R u43 Z2213 43),Z6869,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3115 45),Z7745,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4712 u56 56) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1547,(R Z5554 u87 87),Z1547,Z1547⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7312 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3773,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1036,(R Z4968 u87 87),Z1036,Z1036⟩,⟨(R u107 Z1819 107),Z5708,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2653 u56 56),Z7402,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4200 u87 87),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1201,(R (R Z5236 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2049,(R Z6649 u64 64),Z2049,Z2049⟩,⟨Z2890,Z7574,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1420,(R Z5424 u87 87),Z1420,Z1420⟩,⟨(R u107 Z2240 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7792,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4795 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1599,(R (R Z5591 u26 26) u90 90),Z1599,Z1599⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7328 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1077,Z4995,Z1077,Z1077⟩,⟨Z1869,(R Z5761 u102 102),Z1869,Z1869⟩,⟨(R u113 Z2714 113),Z7425,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4296,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1245,Z5263,Z1245,Z1245⟩,⟨Z2083,(R (R Z6771 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2960,Z7628,Z2960,Z2960⟩⟩,⟨⟨(R Z590 u16 16),Z4554,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5451 u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2273 107),(R Z7162 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3339,(R Z7842 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z970,(R (R Z4826 u26 26) u90 90),Z970,Z970⟩,⟨(R Z1647 u64 64),(R (R (R Z5609 u26 26) u90 90) u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,⟨Z1113,(R Z5026 u124 124),Z1113,Z1113⟩,⟨(R u45 Z1899 45),(R Z5807 u56 56),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7457,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z391 70),(R (R Z4392 u87 87) u102 102),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R Z1279 u26 26),(R (R Z5342 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6810,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3019 43),(R Z7666 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4612 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1497,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1497,Z1497⟩,⟨(R u109 Z2317 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3420⟩,⟨⟨Z998,Z4852,Z998,Z998⟩,⟨Z1673,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1673,Z1673⟩,⟨(R u113 Z2549 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z4872 u56 56),Z1003,Z1003⟩,⟨Z1678,(R (R Z5633 u26 26) u90 90),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R (R Z7370 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z179,(R (R Z3998 u26 26) u90 90),Z179,Z179⟩,⟨Z1130,(R (R Z5034 u102 102) u126 126),Z1130,Z1130⟩,⟨Z1944,(R (R (R Z5833 u56 56) u102 102) u126 126),Z1944,Z1944⟩,⟨(R (R Z2809 u56 56) u63 63),Z7474,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z429,(R (R Z4421 u26 26) u90 90),Z429,Z429⟩,⟨(R Z1304 u90 90),(R (R Z5347 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,Z6839,Z2175,Z2175⟩,⟨(R u107 Z3045 107),Z7683,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4632 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1515,(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),Z1515,Z1515⟩,⟨(R u109 Z2326 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3437⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z1025,(R Z4934 u124 124),Z1025,Z1025⟩,⟨Z1772,(R Z5660 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2614 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4080,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1158,Z5210,Z1158,Z1158⟩,⟨Z2023,(R (R Z6253 u16 16) u80 80),Z2023,Z2023⟩,⟨Z2878,Z7531,Z2878,Z2878⟩⟩,⟨⟨Z500,(R (R Z4447 u26 26) u90 90),Z500,Z500⟩,⟨Z1395,(R (R Z5395 u102 102) u126 126),Z1395,Z1395⟩,⟨(R u43 Z2223 43),(R (R Z7053 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3175,Z7759,Z3175,Z3175⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4738 u26 26) u90 90),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1572,(R Z5566 u87 87),Z1572,Z1572⟩,⟨Z2435,(R (R Z7317 u16 16) u80 80),Z2435,Z2435⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1042,(R (R Z4980 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1844,(R Z5723 u126 126),Z1844,Z1844⟩,⟨Z2673,Z7412,Z2673,Z2673⟩⟩,⟨⟨Z310,Z4220,Z310,Z310⟩,⟨Z1207,(R (R Z5241 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2056,Z6735,Z2056,Z2056⟩,⟨(R u49 Z2902 49),Z7593,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4496,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1431,(R (R Z5433 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2245 43),Z7082,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u127 Z3298 127),(R Z7807 u64 64),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4805 u102 102),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u127 Z1608 127),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2506 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1094 u87 87),Z5005,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R Z5772 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7430,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,(R (R Z4319 u26 26) u90 90),Z360,Z360⟩,⟨(R Z1250 u87 87),(R Z5303 u56 56),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2094,(R (R Z6777 u16 16) u80 80),Z2094,Z2094⟩,⟨(R (R Z2993 u124 124) u126 126),Z7647,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),Z4572,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1471,(R Z5478 u124 124),Z1471,Z1471⟩,⟨(R u45 Z2301 45),(R (R Z7176 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3390⟩,⟨⟨Z986,(R (R Z4831 u26 26) u90 90),Z986,Z986⟩,⟨Z1652,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1652,Z1652⟩,⟨Z2522,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1007,(R (R Z4880 u102 102) u124 124),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5638 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7374 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z185,Z4012,Z185,Z185⟩,⟨(R u70 Z1135 70),Z5042,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1964,(R (R Z5858 u56 56) u126 126),Z1964,Z1964⟩,⟨(R u127 Z2818 127),Z7492,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z455,(R (R Z4426 u26 26) u90 90),Z455,Z455⟩,⟨Z1361,Z5352,Z1361,Z1361⟩,⟨Z2196,Z6846,Z2196,Z2196⟩,⟨(R Z3074 u64 64),Z7701,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4676,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1519,(R Z5535 u87 87),Z1519,Z1519⟩,⟨(R u45 Z2330 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z4950 u126 126),Z1029,Z1029⟩,⟨Z1781,Z5666,Z1781,Z1781⟩,⟨Z2636,(R (R Z7393 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1162,Z5215,Z1162,Z1162⟩,⟨Z2034,(R (R Z6267 u16 16) u80 80),Z2034,Z2034⟩,⟨Z2882,(R Z7566 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4452 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1409,Z5403,Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3181 u64 64),(R Z7768 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4748 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1577,(R (R (R Z5581 u56 56) u87 87) u124 124),Z1577,Z1577⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7321 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1056,(R (R Z4984 u26 26) u90 90),Z1056,Z1056⟩,⟨Z1853,(R Z5744 u124 124),Z1853,Z1853⟩,⟨(R Z2679 u124 124),Z7417,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z331,(R Z4240 u56 56),Z331,Z331⟩,⟨Z1218,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1218,Z1218⟩,⟨Z2064,(R (R Z6764 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u113 Z2934 113),Z7600,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R Z4508 u126 126),Z567,Z567⟩,⟨Z1444,(R (R Z5437 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2249 43),Z7108,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7821,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4810 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u127 Z1617 127),(R (R Z5601 u26 26) u90 90),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2510 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3614⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z1099,(R Z5013 u102 102),Z1099,Z1099⟩,⟨Z1886,(R (R Z5792 u56 56) u102 102),Z1886,Z1886⟩,⟨Z2753,Z7440,Z2753,Z2753⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4340 u102 102),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1254,(R (R Z5314 u26 26) u90 90),Z1254,Z1254⟩,⟨(R Z2098 u102 102),Z6788,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7654,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4584 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1484,(R Z5495 u56 56),Z1484,Z1484⟩,⟨(R u45 Z2309 45),(R (R Z7182 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3395⟩,⟨⟨Z991,(R (R (R Z4835 u26 26) u90 90) u124 124),Z991,Z991⟩,⟨Z1658,(R (R Z5619 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u49 Z2526 49),(R (R Z7356 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1017,(R Z4886 u124 124),Z1017,Z1017⟩,⟨Z1742,(R (R (R Z5643 u26 26) u56 56) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2578 49),(R (R Z7378 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z189,(R Z4036 u56 56),Z189,Z189⟩,⟨(R u70 Z1140 70),(R Z5048 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1969 u6 6),(R (R Z5965 u16 16) u80 80),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2870,Z7506,Z2870,Z2870⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4434 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨Z2205,Z6860,Z2205,Z2205⟩,⟨(R Z3078 u64 64),Z7737,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z724,(R Z4696 u56 56),Z724,Z724⟩,⟨Z1534,(R Z5545 u87 87),Z1534,Z1534⟩,⟨(R u45 Z2335 45),(R (R Z7309 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1033,(R Z4963 u124 124),Z1033,Z1033⟩,⟨Z1807,(R Z5694 u56 56),Z1807,Z1807⟩,⟨(R Z2650 u56 56),Z7398,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4116 u126 126),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1167,(R (R Z5231 u56 56) u87 87),Z1167,Z1167⟩,⟨(R Z2046 u111 111),(R (R (R Z6290 u16 16) u64 64) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2886,Z7570,Z2886,Z2886⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4460 u26 26) u90 90) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1413,(R (R Z5413 u56 56) u126 126),Z1413,Z1413⟩,⟨(R u107 Z2234 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 Z3242 127),Z7780,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4780 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1584,(R (R Z5588 u26 26) u90 90),Z1584,Z1584⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7325 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1067,(R (R (R Z4988 u26 26) u90 90) u124 124),Z1067,Z1067⟩,⟨Z1862,Z5755,Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R Z7422 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4262 u26 26) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1242,(R Z5256 u126 126),Z1242,Z1242⟩,⟨Z2080,(R (R Z6768 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2949,(R Z7611 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z587 u16 16),(R Z4540 u56 56),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z5441 u26 26) u90 90) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),Z7137,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,(R Z7832 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z954,(R (R Z4822 u56 56) u87 87),Z954,Z954⟩,⟨Z1630,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2514 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3619⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,⟨Z1106,(R Z5019 u126 126),Z1106,Z1106⟩,⟨Z1890,Z5802,Z1890,Z1890⟩,⟨(R (R Z2781 u102 102) u126 126),Z7451,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z382 70),(R (R (R Z4371 u26 26) u87 87) u90 90),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R Z1275 u26 26),(R (R Z5338 u87 87) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6801,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3007 43),Z7663,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u45 Z634 45),Z4604,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1493,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1493,Z1493⟩,⟨(R u109 Z2314 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3413⟩,⟨⟨Z995,Z4844,Z995,Z995⟩,⟨Z1666,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1666,Z1666⟩,⟨(R u49 Z2530 49),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1021,(R (R Z4901 u124 124) u126 126),Z1021,Z1021⟩,⟨Z1754,(R (R (R (R Z5648 u26 26) u56 56) u90 90) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z7383 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,(R Z4044 u126 126),Z194,Z194⟩,⟨Z1151,(R Z5204 u56 56),Z1151,Z1151⟩,⟨Z2018,(R (R Z6238 u16 16) u80 80),Z2018,Z2018⟩,⟨Z2874,Z7522,Z2874,Z2874⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4442 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1388,Z5385,Z1388,Z1388⟩,⟨(R u43 Z2214 43),(R Z6873 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7746,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4714 u56 56) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1548 78),(R (R Z5555 u56 56) u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7313 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3774,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,(R Z4972 u87 87),Z1037,Z1037⟩,⟨(R u107 Z1827 107),Z5711,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2654 u56 56),Z7405,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4202 u26 26) u90 90),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1202,(R (R Z5237 u26 26) u90 90),Z1202,Z1202⟩,⟨Z2050,(R Z6669 u64 64),Z2050,Z2050⟩,⟨Z2891,Z7576,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z548 107),Z4472,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1421,(R Z5426 u87 87),Z1421,Z1421⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7066 u16 16) u80 80),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7793 u64 64),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4797 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1601,(R (R Z5592 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u49 Z2490 49),(R (R Z7329 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1089 u87 87),Z4996,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,(R (R Z5765 u102 102) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2718 113),Z7426,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4300 u56 56),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1246,(R Z5273 u56 56),Z1246,Z1246⟩,⟨Z2084,(R (R Z6772 u16 16) u80 80),Z2084,Z2084⟩,⟨(R Z2968 u26 26),(R Z7629 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z591 u16 16),Z4555,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5461 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R Z7172 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨Z982,(R (R Z4827 u26 26) u90 90),Z982,Z982⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5610 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7346 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3635⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,⟨Z1122,(R Z5027 u126 126),Z1122,Z1122⟩,⟨(R u45 Z1904 45),(R (R Z5812 u56 56) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7460 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4406 u56 56) u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1292,(R (R Z5343 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6815,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7667,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4616 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1499,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1499,Z1499⟩,⟨(R u109 Z2322 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3432⟩,⟨⟨Z999,Z4854,Z999,Z999⟩,⟨(R Z1674 u80 80),(R (R (R (R Z5628 u26 26) u56 56) u90 90) u102 102),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z4873 u124 124),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5634 u26 26) u56 56) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7371 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,(R (R Z4000 u26 26) u90 90),Z182,Z182⟩,⟨(R u70 Z1131 70),Z5036,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1946,(R Z5839 u56 56),Z1946,Z1946⟩,⟨(R Z2810 u56 56),Z7479,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4422 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5348 u26 26) u56 56) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2176,Z6841,Z2176,Z2176⟩,⟨Z3061,(R Z7684 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4636 u56 56) u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1516,(R Z5527 u87 87),Z1516,Z1516⟩,⟨(R u109 Z2327 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,(R Z4935 u126 126),Z1026,Z1026⟩,⟨(R Z1778 u102 102),(R Z5661 u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4084,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1159,Z5211,Z1159,Z1159⟩,⟨Z2026,(R (R Z6261 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2879,Z7544,Z2879,Z2879⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4448 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1397,Z5398,Z1397,Z1397⟩,⟨(R u43 Z2224 43),(R (R Z7054 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3176,Z7761,Z3176,Z3176⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4740,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1573,(R Z5567 u87 87),Z1573,Z1573⟩,⟨(R Z2456 u64 64),(R (R Z7318 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1044,(R (R Z4981 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1847,(R Z5726 u102 102),Z1847,Z1847⟩,⟨(R Z2675 u124 124),Z7413,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z320,(R Z4224 u102 102),Z320,Z320⟩,⟨Z1209,(R (R Z5242 u26 26) u90 90),Z1209,Z1209⟩,⟨Z2058,Z6740,Z2058,Z2058⟩,⟨(R u113 Z2921 113),(R Z7596 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4498 u56 56),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,(R (R Z5434 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u43 Z2246 43),Z7086,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 Z3299 127),Z7813,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z930 u90 90),Z4806,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1610,(R (R Z5598 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩⟩,⟨⟨⟨Z146,Z3862,Z146,Z146⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨Z1880,(R Z5776 u124 124),Z1880,Z1880⟩,⟨Z2734,Z7431,Z2734,Z2734⟩⟩,⟨⟨Z363,(R (R Z4320 u26 26) u90 90),Z363,Z363⟩,⟨(R Z1251 u87 87),(R (R Z5307 u56 56) u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2095,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2095,Z2095⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7648,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4576 u56 56),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1472,(R Z5479 u126 126),Z1472,Z1472⟩,⟨(R u45 Z2305 45),(R (R Z7177 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3392⟩,⟨⟨(R Z988 u87 87),(R (R Z4832 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1653,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1653,Z1653⟩,⟨(R u49 Z2523 49),(R (R Z7353 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R Z4881 u102 102) u126 126),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5639 u26 26) u56 56) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,(R (R Z7375 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z186,Z4016,Z186,Z186⟩,⟨Z1136,(R Z5043 u56 56),Z1136,Z1136⟩,⟨(R Z1965 u6 6),(R (R Z5863 u56 56) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u127 Z2821 127),Z7502,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z459,(R (R Z4428 u26 26) u90 90),Z459,Z459⟩,⟨Z1362,Z5358,Z1362,Z1362⟩,⟨Z2202,(R Z6847 u64 64),Z2202,Z2202⟩,⟨(R Z3075 u64 64),Z7708,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4680 u56 56),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1521,(R Z5537 u87 87),Z1521,Z1521⟩,⟨(R u45 Z2331 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R (R Z4953 u26 26) u90 90),Z1030,Z1030⟩,⟨(R Z1782 u102 102),(R Z5676 u56 56),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2642,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,(R Z5218 u56 56),Z1163,Z1163⟩,⟨Z2038,(R (R Z6278 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2883,Z7567,Z2883,Z2883⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4454 u26 26) u56 56) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,(R Z5404 u56 56),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R (R Z7059 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3182 u64 64),Z7772,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4749 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R (R (R Z5582 u56 56) u87 87) u126 126),Z1578,Z1578⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7322 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1063,(R (R Z4985 u26 26) u90 90),Z1063,Z1063⟩,⟨Z1856,(R Z5745 u126 126),Z1856,Z1856⟩,⟨(R Z2680 u124 124),Z7418,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z335,(R Z4244 u124 124),Z335,Z335⟩,⟨(R Z1224 u56 56),Z5253,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2067,(R (R Z6765 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u113 Z2937 113),Z7601,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z573,Z4520,Z573,Z573⟩,⟨Z1445,(R (R Z5438 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2250 43),Z7110,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3317,(R Z7822 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4813 u26 26) u87 87) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,(R (R Z5602 u26 26) u90 90),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z1100,Z5014,Z1100,Z1100⟩,⟨Z1887,(R (R Z5793 u102 102) u124 124),Z1887,Z1887⟩,⟨Z2754,Z7444,Z2754,Z2754⟩⟩,⟨⟨(R Z378 u16 16),(R Z4354 u56 56),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1266,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1266,Z1266⟩,⟨(R Z2099 u102 102),(R Z6792 u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7655,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z618,(R Z4592 u102 102),Z618,Z618⟩,⟨Z1489,(R (R Z5503 u56 56) u124 124),Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R (R Z7183 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3399⟩,⟨⟨Z992,(R (R (R Z4836 u26 26) u90 90) u126 126),Z992,Z992⟩,⟨Z1660,(R (R Z5620 u26 26) u90 90),Z1660,Z1660⟩,⟨(R u49 Z2527 49),(R (R Z7357 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z4890 u56 56),Z1018,Z1018⟩,⟨Z1744,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1744,Z1744⟩,⟨(R u49 Z2579 49),(R (R Z7379 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,(R Z4037 u124 124),Z190,Z190⟩,⟨Z1143,(R (R Z5051 u56 56) u124 124),Z1143,Z1143⟩,⟨Z1996,(R (R Z5967 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2871,Z7507,Z2871,Z2871⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4436 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1384,(R Z5369 u56 56),Z1384,Z1384⟩,⟨Z2206,Z6863,Z2206,Z2206⟩,⟨Z3105,Z7739,Z3105,Z3105⟩⟩,⟨⟨Z738,(R Z4700 u124 124),Z738,Z738⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5546 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2337 45),(R (R Z7310 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1034,(R Z4964 u126 126),Z1034,Z1034⟩,⟨(R u107 Z1815 107),(R (R Z5703 u56 56) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2651 u56 56),Z7399,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u70 Z285 70),Z4192,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1168,(R (R Z5233 u87 87) u126 126),Z1168,Z1168⟩,⟨(R Z2047 u111 111),(R Z6565 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2888,Z7572,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4461 u26 26) u90 90) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,(R (R Z5415 u124 124) u126 126),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 Z3244 127),Z7782,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4782 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1586,(R (R Z5589 u26 26) u90 90),Z1586,Z1586⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7326 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1068,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1068,Z1068⟩,⟨Z1863,(R Z5758 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2712 113),Z7423,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,(R (R Z4264 u26 26) u90 90),Z348,Z348⟩,⟨Z1243,(R Z5260 u102 102),Z1243,Z1243⟩,⟨Z2081,(R (R Z6769 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2957,Z7613,Z2957,Z2957⟩⟩,⟨⟨(R Z588 u16 16),(R Z4548 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5443,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),Z7140,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3327,Z7833,Z3327,Z3327⟩⟩,⟨⟨Z959,(R (R Z4823 u87 87) u124 124),Z959,Z959⟩,⟨Z1636,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2515 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z1108,Z5023,Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R Z5803 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2782 u126 126),Z7455,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u70 Z383 70),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1276 u26 26),(R (R Z5340 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6805 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u43 Z3009 43),Z7664,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4606 u56 56),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1494,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1494,Z1494⟩,⟨(R u109 Z2315 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3417⟩,⟨⟨Z996,(R Z4846 u124 124),Z996,Z996⟩,⟨Z1669,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1669,Z1669⟩,⟨(R u49 Z2531 49),(R (R Z7362 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,(R (R Z4924 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1755,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R (R Z7384 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4056,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1154,(R Z5205 u124 124),Z1154,Z1154⟩,⟨Z2020,(R (R Z6242 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2875,Z7525,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4444 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1389,(R Z5386 u56 56),Z1389,Z1389⟩,⟨(R u43 Z2216 43),(R Z6877 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7747 u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4716 u56 56) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u78 Z1553 78),(R (R Z5556 u87 87) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7314 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z4973 u87 87),Z1038,Z1038⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨Z2660,Z7406,Z2660,Z2660⟩⟩,⟨⟨Z300,(R (R Z4204 u26 26) u90 90),Z300,Z300⟩,⟨Z1203,(R (R Z5238 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2051,Z6694,Z2051,Z2051⟩,⟨Z2892,(R Z7577 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z551 107),Z4480,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1422,(R (R Z5428 u87 87) u124 124),Z1422,Z1422⟩,⟨Z2242,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7796 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩,⟨⟨Z883,(R Z4799 u87 87),Z883,Z883⟩,⟨(R u127 Z1602 127),(R (R Z5593 u26 26) u90 90),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2496 49),(R (R Z7330 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1090 u87 87),(R Z5000 u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1873,(R (R Z5766 u102 102) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7427,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4308 u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1247,(R Z5283 u126 126),Z1247,Z1247⟩,⟨Z2085,(R (R Z6773 u16 16) u80 80),Z2085,Z2085⟩,⟨(R Z2970 u26 26),(R Z7632 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z599,Z4556,Z599,Z599⟩,⟨Z1466,(R Z5473 u102 102),Z1466,Z1466⟩,⟨(R u107 Z2277 107),(R (R Z7173 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3357,(R Z7851 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4828 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5611 u26 26) u90 90),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩,⟨⟨⟨Z175,Z3976,Z175,Z175⟩,⟨(R u70 Z1124 70),(R Z5031 u102 102),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1930 109),(R (R Z5814 u124 124) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7464,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4408 u56 56) u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1293,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6819,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7671,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4624 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1503,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1503,Z1503⟩,⟨(R u109 Z2323 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨Z1000,(R Z4855 u56 56),Z1000,Z1000⟩,⟨(R Z1675 u80 80),(R (R (R (R Z5629 u26 26) u90 90) u102 102) u124 124),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2551 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z4874 u126 126),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7372 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z183,Z4004,Z183,Z183⟩,⟨Z1132,(R Z5039 u124 124),Z1132,Z1132⟩,⟨Z1949,(R Z5840 u124 124),Z1949,Z1949⟩,⟨(R u127 Z2815 127),Z7484,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4423 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1306,Z1306⟩,⟨Z2177,Z6843,Z2177,Z2177⟩,⟨Z3067,(R Z7686 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4640 u102 102) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1517,(R (R Z5529 u87 87) u124 124),Z1517,Z1517⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7303 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R (R Z4939 u26 26) u90 90),Z1027,Z1027⟩,⟨(R Z1779 u102 102),Z5663,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4088,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1160,Z5213,Z1160,Z1160⟩,⟨Z2029,(R (R Z6263 u16 16) u80 80),Z2029,Z2029⟩,⟨Z2880,(R Z7545 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4450 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1407,(R Z5399 u56 56),Z1407,Z1407⟩,⟨(R u43 Z2225 43),(R (R Z7055 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3179 u64 64),Z7764,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4742,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1574,(R Z5572 u87 87),Z1574,Z1574⟩,⟨(R Z2457 u16 16),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1045,(R (R Z4982 u26 26) u90 90),Z1045,Z1045⟩,⟨Z1849,(R Z5727 u102 102),Z1849,Z1849⟩,⟨(R Z2676 u124 124),Z7414,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z323,Z4232,Z323,Z323⟩,⟨Z1212,(R (R (R Z5243 u26 26) u56 56) u90 90),Z1212,Z1212⟩,⟨Z2060,Z6745,Z2060,Z2060⟩,⟨(R u113 Z2924 113),Z7597,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z559,(R Z4500 u56 56),Z559,Z559⟩,⟨Z1433,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1433,Z1433⟩,⟨(R u43 Z2247 43),Z7098,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 Z3300 127),(R Z7814 u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z931 u90 90),Z4808,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u127 Z1611 127),(R (R Z5599 u26 26) u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2508 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3601⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨Z1096,(R Z5010 u126 126),Z1096,Z1096⟩,⟨Z1884,(R Z5777 u126 126),Z1884,Z1884⟩,⟨Z2742,Z7432,Z2742,Z2742⟩⟩,⟨⟨Z372,Z4326,Z372,Z372⟩,⟨(R Z1252 u87 87),(R (R Z5308 u56 56) u126 126),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R Z2096 u102 102),Z6779,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7650,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z615,(R Z4578 u124 124),Z615,Z615⟩,⟨Z1473,(R (R Z5484 u56 56) u102 102),Z1473,Z1473⟩,⟨(R u45 Z2306 45),(R (R Z7178 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3393⟩,⟨⟨Z989,(R (R Z4833 u26 26) u90 90),Z989,Z989⟩,⟨Z1655,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2524 49),(R (R Z7354 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,Z4883,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z187,(R Z4020 u102 102),Z187,Z187⟩,⟨(R u70 Z1137 70),(R Z5044 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1966 u6 6),(R (R Z5864 u56 56) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2836 u87 87),Z7503,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z463,(R (R Z4430 u26 26) u90 90),Z463,Z463⟩,⟨Z1381,(R Z5359 u56 56),Z1381,Z1381⟩,⟨Z2203,Z6851,Z2203,Z2203⟩,⟨Z3076,Z7718,Z3076,Z3076⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4684 u124 124),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1523,(R (R Z5538 u56 56) u87 87),Z1523,Z1523⟩,⟨(R u45 Z2332 45),(R (R Z7307 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3762,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1031,Z4954,Z1031,Z1031⟩,⟨Z1784,(R Z5678 u126 126),Z1784,Z1784⟩,⟨Z2648,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4112 u124 124),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1164,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1164,Z1164⟩,⟨(R Z2043 u111 111),(R (R Z6286 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2884,Z7568,Z2884,Z2884⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4456 u26 26) u56 56) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1411,(R Z5408 u56 56),Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3184 u64 64),Z7774,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4769,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,(R (R (R Z5584 u87 87) u124 124) u126 126),Z1580,Z1580⟩,⟨Z2478,(R (R Z7323 u16 16) u80 80),Z2478,Z2478⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z4986 u26 26) u90 90),Z1064,Z1064⟩,⟨Z1858,(R Z5753 u102 102),Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z7419,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,(R Z4246 u126 126),Z341,Z341⟩,⟨Z1238,(R Z5254 u56 56),Z1238,Z1238⟩,⟨(R Z2070 u56 56),(R (R Z6766 u16 16) u80 80),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2946,(R Z7604 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z579,(R Z4524 u102 102),Z579,Z579⟩,⟨Z1447,(R (R (R Z5439 u26 26) u56 56) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2251 43),(R Z7117 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3321,Z7823,Z3321,Z3321⟩⟩,⟨⟨Z936,(R Z4820 u87 87),Z936,Z936⟩,⟨Z1626,(R (R Z5603 u26 26) u90 90),Z1626,Z1626⟩,⟨(R u113 Z2512 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z1102,Z5015,Z1102,Z1102⟩,⟨Z1888,(R Z5798 u56 56),Z1888,Z1888⟩,⟨(R Z2756 u56 56),Z7448,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4356 u56 56),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1267,(R Z5335 u87 87),Z1267,Z1267⟩,⟨Z2100,Z6794,Z2100,Z2100⟩,⟨Z2999,Z7656,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z631 45),Z4596,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1490,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1490,Z1490⟩,⟨(R u45 Z2311 45),(R (R Z7184 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3401⟩,⟨⟨Z993,Z4840,Z993,Z993⟩,⟨Z1662,(R (R (R Z5621 u26 26) u56 56) u90 90),Z1662,Z1662⟩,⟨(R u49 Z2528 49),(R (R Z7358 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z4898 u56 56) u124 124),Z1019,Z1019⟩,⟨Z1748,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1748,Z1748⟩,⟨(R u49 Z2588 49),(R (R Z7381 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,(R Z4039 u124 124),Z192,Z192⟩,⟨Z1149,(R (R Z5052 u56 56) u126 126),Z1149,Z1149⟩,⟨Z2006,(R (R Z6170 u16 16) u80 80),Z2006,Z2006⟩,⟨Z2872,Z7510,Z2872,Z2872⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z4438 u26 26) u90 90) u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1385,(R Z5371 u126 126),Z1385,Z1385⟩,⟨(R u43 Z2212 43),(R Z6868 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3113 45),(R Z7740 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4704 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5551 u87 87) u102 102),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2356 109),(R (R Z7311 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3767,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,(R (R (R Z4966 u26 26) u87 87) u90 90),Z1035,Z1035⟩,⟨(R u107 Z1818 107),(R (R Z5705 u124 124) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2652,Z7401,Z2652,Z2652⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4194,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1173,(R (R Z5235 u26 26) u90 90),Z1173,Z1173⟩,⟨(R Z2048 u111 111),Z6646,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2889,Z7573,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 Z3246 127),Z7787,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4786 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R (R (R Z5590 u26 26) u90 90) u102 102),Z1589,Z1589⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7327 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,Z4993,Z1076,Z1076⟩,⟨Z1866,(R Z5759 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2713 113),Z7424,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4268,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1244,Z5261,Z1244,Z1244⟩,⟨Z2082,(R (R Z6770 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2958,Z7623,Z2958,Z2958⟩⟩,⟨⟨Z589,Z4553,Z589,Z589⟩,⟨(R (R Z1463 u90 90) u124 124),Z5445,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),(R Z7151 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3328,(R Z7836 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z960,(R (R Z4824 u87 87) u126 126),Z960,Z960⟩,⟨(R Z1646 u16 16),(R (R Z5608 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2516 113),(R (R Z7343 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3632⟩⟩,⟨⟨⟨Z165,Z3878,Z165,Z165⟩,⟨Z1110,(R Z5025 u56 56),Z1110,Z1110⟩,⟨(R u45 Z1898 45),(R Z5804 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2783 u102 102),Z7456,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z386,(R Z4384 u87 87),Z386,Z386⟩,⟨(R Z1278 u26 26),(R (R Z5341 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6809,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u43 Z3015 43),Z7665,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4608 u56 56),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1496,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1496,Z1496⟩,⟨(R u109 Z2316 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3418⟩,⟨⟨Z997,(R Z4847 u126 126),Z997,Z997⟩,⟨(R Z1672 u80 80),(R (R (R Z5626 u26 26) u90 90) u102 102),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z7363 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨Z1756,(R Z5655 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R (R Z7386 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4070 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,(R Z5206 u126 126),Z1155,Z1155⟩,⟨Z2021,(R (R Z6246 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2876,Z7526,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4445 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1391,(R Z5388 u126 126),Z1391,Z1391⟩,⟨(R u43 Z2218 43),(R Z6883 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7752,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z750,(R (R Z4724 u124 124) u126 126),Z750,Z750⟩,⟨(R u78 Z1559 78),(R (R Z5557 u87 87) u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7315 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1040,(R (R Z4977 u87 87) u126 126),Z1040,Z1040⟩,⟨Z1838,Z5720,Z1838,Z1838⟩,⟨Z2666,(R Z7410 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z308,Z4206,Z308,Z308⟩,⟨Z1204,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1204,Z1204⟩,⟨Z2053,(R Z6710 u64 64),Z2053,Z2053⟩,⟨Z2893,Z7584,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),(R Z4484 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1423,(R (R Z5431 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z7068,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z7803,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4800 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1604,(R (R (R Z5594 u26 26) u56 56) u90 90),Z1604,Z1604⟩,⟨(R u49 Z2502 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5003,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,Z5768,Z1876,Z1876⟩,⟨(R u113 Z2720 113),Z7428,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,(R (R Z4317 u26 26) u90 90),Z353,Z353⟩,⟨(R Z1248 u87 87),(R (R Z5288 u56 56) u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2092,(R (R Z6774 u16 16) u80 80),Z2092,Z2092⟩,⟨(R Z2971 u26 26),Z7639,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z605,(R Z4560 u102 102),Z605,Z605⟩,⟨Z1467,Z5475,Z1467,Z1467⟩,⟨(R u45 Z2299 45),(R (R Z7174 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩,⟨⟨(R Z984 u87 87),(R (R Z4829 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5612 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3639⟩⟩,⟨⟨⟨Z176,Z3984,Z176,Z176⟩,⟨(R u70 Z1127 70),(R (R Z5032 u56 56) u102 102),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1931 109),(R (R Z5819 u56 56) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R Z7467 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4412 u87 87) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1301 u90 90),(R (R Z5345 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6824,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7672 u64 64),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4626 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1513,(R (R (R (R Z5517 u26 26) u56 56) u87 87) u90 90),Z1513,Z1513⟩,⟨(R u109 Z2324 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3434⟩,⟨⟨Z1001,(R Z4857 u126 126),Z1001,Z1001⟩,⟨(R Z1676 u80 80),(R (R (R (R Z5630 u26 26) u90 90) u102 102) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2552 113),(R (R Z7368 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28516 ok28516)
