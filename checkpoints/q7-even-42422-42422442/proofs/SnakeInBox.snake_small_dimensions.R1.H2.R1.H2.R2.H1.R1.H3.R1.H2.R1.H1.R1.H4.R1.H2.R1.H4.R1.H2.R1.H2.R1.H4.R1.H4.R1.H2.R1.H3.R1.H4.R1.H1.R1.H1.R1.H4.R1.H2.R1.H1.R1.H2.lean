import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s27665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 7379517368183718068248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 127558314950704) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 140748494602276) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 878307491057238046) (lf 110511187370119) (lf 110511187370119)) (node (lf 6862972516324592599178) (lf 8264979101420431556638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11953940559313576148996) (lf 140746615554056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 828755793683021866) (lf 15906676909) (lf 15906676909))) (node (node (lf 9346855575561) (lf 1008919579315667022) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 8264925065921484406828) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129756131049668) (lf 1062942977795899404) (lf 129756131049668) (lf 129756131049668)) (node (lf 208914457788476) (lf 134155988697136) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 972878684850651272) (lf 819734305474789392) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558553) (lf 7600977394952135344186) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 1153051256509267982) (lf 1827033) (lf 1827033)) (node (lf 3277107) (lf 1153051259596275772) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 8265006119719660945432) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705567) (lf 134155385421886) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241445) (lf 1153029267752779812) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 878301994438541356) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 918821193858514974) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874309) (lf 7674701293364533772296) (lf 57729796874309) (lf 57729796874309)) (node (lf 17248936173) (lf 8560145027595900534826) (lf 17248936173) (lf 17248936173))) (node (node (lf 5436219409) (lf 7379382255796850196496) (lf 5436219409) (lf 5436219409)) (node (lf 133603213631667) (lf 864785694911365164) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 140749434142732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3547567) (lf 1153029268692303922) (lf 3547567) (lf 3547567))) (node (node (lf 1540250) (lf 900799098364952592) (lf 1540250) (lf 1540250)) (node (lf 864792845495894168) (lf 918839885556187200) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901657) (lf 801722100888240148) (lf 8120901657) (lf 8120901657)) (node (lf 3195205) (lf 8781695128555888640080) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 900827137522073616) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 6346436652957855711262) (lf 57728186064937) (lf 57728186064937)) (node (lf 864796144299327646) (lf 140746615259144) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781927) (lf 1098971778707177510) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270329483268) (lf 107214061633582) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 129753983303844) (lf 774711503340535848) (lf 129753983303844) (lf 129753983303844)) (node (lf 7969930299079227113608) (lf 855761998686830604) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846332147) (lf 828760191729549360) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220755) (lf 711647914417700880) (lf 1220755) (lf 1220755)) (node (lf 1387141674337337364) (lf 7527109347266800336942) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 14027448521) (lf 140750239547404) (lf 14027448521) (lf 14027448521)) (node (lf 3408153) (lf 1153025970560024632) (lf 3408153) (lf 3408153))) (node (node (lf 6509813785) (lf 7084261376612771282968) (lf 6509813785) (lf 6509813785)) (node (lf 105016045559987) (lf 1008919574282502222) (lf 105016045559987) (lf 105016045559987)) (node (lf 1663131) (lf 1153025968144105492) (lf 1663131) (lf 1663131)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 864780748853870616) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 774706005782396958) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 141300197744829) (lf 6789149491433807593480) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449960491) (lf 7231970444888118886438) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124972175) (lf 1008911880586788928) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810471) (lf 837761898123837480) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710733) (lf 1062939679260966924) (lf 59928551710733) (lf 59928551710733)) (node (lf 1693419988264484952) (lf 1044938474622779440) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282224791) (lf 7600833256674315042832) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 837769594705231926) (lf 105015642841239) (lf 105015642841239)) (node (lf 16443449493) (lf 6789149494732342476814) (lf 16443449493) (lf 16443449493)) (node (lf 3227943) (lf 1153025970828460092) (lf 3227943) (lf 3227943))) (node (node (lf 1400995) (lf 6715389545532692463640) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 1044957720103157796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909264) (lf 6567806592340562624548) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211625)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 100616656707719) (lf 819738703118647320) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956091) (lf 140752455090226) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990819) (lf 6936804524210208047140) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 927848736225869854) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913991695749628042) (lf 7527136360068471586846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490495621) (lf 7674674271766769500168) (lf 13490495621) (lf 13490495621)) (node (lf 69826438094895) (lf 1062942977795948586) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1140973577) (lf 123156242038880) (lf 1140973577) (lf 1140973577)) (node (lf 35737416622097) (lf 7084369473998944649260) (lf 35737416622097) (lf 35737416622097)) (node (lf 100949364644900102929465414) (lf 101158828245004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 14093884494345342271550) (lf 134156391399472) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1302683) (lf 8264979093723850162192) (lf 1302683) (lf 1302683)) (node (lf 4362543145) (lf 927843786276061242) (lf 4362543145) (lf 4362543145)) (node (lf 2023647) (lf 738671705970737172) (lf 2023647) (lf 2023647)) (node (lf 3359031) (lf 1098986073969164350) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 734170311808974864) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 8265042148516679974936) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216607263) (lf 140753462091886) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443547845) (lf 1153035864822644772) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 918828887084204067) (lf 10403045515) (lf 10403045515)) (node (lf 59927477755949) (lf 1008893186003435550) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135164195684672269221896) (lf 8560226073697495678984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17248936145) (lf 8560172049193664806954) (lf 17248936145) (lf 17248936145))) (node (node (lf 13959831694) (lf 684626316653428752) (lf 13959831694) (lf 13959831694)) (node (lf 1089973376418857106) (lf 7600977387255553949740) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53331750412365) (lf 134152767078412) (lf 53331750412365) (lf 53331750412365)) (node (lf 3293449) (lf 1099005864373452850) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 918813497277120528) (lf 4228112411) (lf 4228112411)) (node (lf 105565532782744) (lf 1008911877701107776) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272265) (lf 134150351093780) (lf 15101272265) (lf 15101272265)) (node (lf 3375433) (lf 1153052360450097232) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1105927) (lf 1008885487811190800) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 1152999579059339272) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004680) (lf 882796790993518630) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43433863553039) (lf 107214598504502) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349415) (lf 7527055300772736909352) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 81367081844748) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1126035163149394098) (lf 134152364376112) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 1220741) (lf 6862945479326081286160) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 1044949469739221004) (lf 14027432137) (lf 14027432137)) (node (lf 3359007) (lf 1098992670636376120) (lf 3359007) (lf 3359007))) (node (node (lf 4362280977) (lf 8264852997332330070040) (lf 4362280977) (lf 4362280977)) (node (lf 103916399648923) (lf 122604673695752) (lf 103916399648923) (lf 103916399648923)) (node (lf 794717) (lf 1098992668220456980) (lf 794717) (lf 794717)) (lf 3490139))) (node (node (node (lf 22541666230281) (lf 927848735823216664) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841543503883) (lf 8264925058224903012382) (lf 25841543503883) (lf 25841543503883)) (node (lf 1153027620231151800) (lf 1153012773199069192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846282987) (lf 1153024869840420902) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198697611) (lf 105564056043584) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904807) (lf 864783495888109608) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551661581) (lf 765703198936973324) (lf 59928551661581) (lf 59928551661581)) (node (lf 1693419987324829752) (lf 1044939574134423600) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 3825410069) (lf 6715398548333900709904) (lf 3825410069) (lf 3825410069)) (node (lf 135802505322663) (lf 864791192469504054) (lf 135802505322663) (lf 135802505322663)) (node (lf 16376332436) (lf 846754799298150414) (lf 16376332436) (lf 16376332436)) (node (lf 3162411) (lf 8781532987974186729532) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 7600833261072361553944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575931) (lf 122606686961702) (lf 4362575931) (lf 4362575931)) (node (lf 843877) (lf 8560054952304818077732) (lf 843877) (lf 843877)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 7527109335172172431384) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356146207) (lf 140749837066296) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047258181) (lf 1098979475154468900) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 107212987940894) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 864777998329970718) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302198343) (lf 1153022668803866632) (lf 5302198343) (lf 5302198343)) (node (lf 13503584176538181550126) (lf 8560090984400371990570) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 13087260792) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681343016) (lf 8264979109117012951084) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644899552838074382) (lf 127550328537100) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 3187075) (lf 7674674294856513683506) (lf 3187075) (lf 3187075))) (node (node (lf 10671579283) (lf 7527136352371890192400) (lf 10671579283) (lf 10671579283)) (node (lf 8120639529) (lf 7527172407557188288576) (lf 8120639529) (lf 8120639529)) (node (lf 2023575) (lf 1153011674492731412) (lf 2023575) (lf 2023575)) (node (lf 3391803) (lf 1099009163713691710) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 878288798419763216) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 918817894920978456) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372719) (lf 639585914816921608) (lf 106115691372719) (lf 106115691372719)) (node (lf 7449944167) (lf 1153051257985663012) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 819750800632234030) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 6715389554328785485864) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 1153035862943596552) (lf 128107132035271) (lf 128107132035271)) (node (lf 17248886993) (lf 1153035865225297962) (lf 17248886993) (lf 17248886993))) (node (node (lf 10403094675) (lf 6715326490739862650896) (lf 10403094675) (lf 10403094675)) (node (lf 4094058533) (lf 1008900882987483180) (lf 4094058533) (lf 4094058533)) (node (lf 53331750412305) (lf 936852081955274764) (lf 53331750412305) (lf 53331750412305)) (node (lf 3244301) (lf 1153052358436831282) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 1008885489422041104) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064487979) (lf 8265069196502723313736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 8707664924895688933396) (lf 1007709) (lf 1007709)) (node (lf 3391821) (lf 1153052362060709992) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617434119) (lf 107212048367632) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 6420241643651337650206) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592313) (lf 6125057697579801018376) (lf 4362592313) (lf 4362592313)) (node (lf 13282196222757233557544) (lf 134151559053350) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 81605370723245044590043146) (lf 1008908582051905594) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 34637904994343) (lf 6863008542915004121128) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893214411) (lf 140747420631052) (lf 13893214411) (lf 13893214411)) (node (lf 8121147447) (lf 882806686598234160) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691241495) (lf 756683910288834576) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957911) (lf 864786794020339758) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432081) (lf 134155988697100) (lf 14027432081) (lf 14027432081)) (node (lf 3277089) (lf 1153049060304551992) (lf 3277089) (lf 3277089))) (node (node (lf 1297071879068254224) (lf 6420223625954293252120) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 105015911211163) (lf 122606552645644) (lf 105015911211163) (lf 105015911211163)) (node (lf 1040479) (lf 1153051256911921172) (lf 1040479) (lf 1040479)) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 1008913529116033048) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 7084369466302363254814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 565315) (lf 8707628889501600137224) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 8560226090190170095654) (lf 15772246187) (lf 15772246187))) (node (node (lf 113811198828687) (lf 1008916280780783688) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746027) (lf 918826691014000680) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947084) (lf 1044926379994693644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523833403) (lf 936856480001851440) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715094446217) (lf 783705508053106704) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 1008906380142968886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729159) (lf 7231952417295469838350) (lf 729159) (lf 729159)) (node (lf 3326251) (lf 8707800054874742849596) (lf 3326251) (lf 3326251))) (node (node (lf 774711505958748292) (lf 6715398552731947221016) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 532541) (lf 140748629205030) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 801730896981262372) (lf 1892581) (lf 1892581)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 837753102030815256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 140750105501756) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778560549) (lf 1153024869706203172) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 837761900606865448) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 900806795349000222) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893165191) (lf 8707709954294892953608) (lf 13893165191) (lf 13893165191)) (node (lf 16040911023) (lf 8707691958588081111082) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 6420151563962208682000) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 7527136367765052981292) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405532684431) (lf 936846584397053964) (lf 131405532684431) (lf 131405532684431)) (node (lf 3252619) (lf 8707709977384637136946) (lf 3252619) (lf 3252619))) (node (node (lf 12550627467) (lf 864770301748576272) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719529) (lf 900825487046672448) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 7010528441314304147476) (lf 8120967257) (lf 8120967257)) (node (lf 3375425) (lf 1153049061109858372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 878304191582781456) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 927825094578389016) (lf 31338833158153) (lf 31338833158153)) (node (lf 105015911309471) (lf 846751500762972168) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577798375) (lf 765703199339659302) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797105876965343236) (lf 878307492130979886) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884139) (lf 7527046293573482151976) (lf 130304812884139) (lf 130304812884139)) (node (lf 128106595131529) (lf 1153052355618258952) (lf 128106595131529) (lf 128106595131529)) (node (lf 140753462165712) (lf 1099008062859870250) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 801725406134829203) (lf 7526983229984559317008) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094107669) (lf 7527091332868290822190) (lf 4094107669) (lf 4094107669)) (node (lf 53331750363153) (lf 140750105313292) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162383) (lf 8707709980683172020280) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552427150) (lf 6346391613663047041048) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94902964506261946789871642) (lf 927853681880711244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007643) (lf 1153022669609173012) (lf 1007643) (lf 1007643)) (node (lf 3440975) (lf 140753864867950) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355786375) (lf 878296495538143256) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 7379472335485979164702) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362575921) (lf 8560027915313891016712) (lf 4362575921) (lf 4362575921)) (node (lf 1049465172316979368) (lf 7010591501604692099110) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365063) (lf 900825489529700416) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123601455) (lf 819747499614322728) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772246155) (lf 828752495148040204) (lf 15772246155) (lf 15772246155)) (node (lf 16577781943) (lf 140749836845104) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 6862963493724590800912) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 1008901982499110958) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206673) (lf 140753461166092) (lf 15101206673) (lf 15101206673)) (node (lf 3309861) (lf 140753864425528) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 8264898033328603856920) (lf 352291) (lf 352291)) (node (lf 7010609527555859234970) (lf 140752454844436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826975) (lf 7674593222366639472676) (lf 1826975) (lf 1826975)) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 107212585287704) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 7084387480700872769566) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 855758700152225800) (lf 1630403) (lf 1630403)) (node (lf 7315497005) (lf 1153051258119880742) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581174410) (lf 109964250038344) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384938639) (lf 92367433433128) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 801734195516096524) (lf 130305886871749) (lf 130305886871749)) (node (lf 208915397443676) (lf 1044949469739221040) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 828746454143238280) (lf 7527091316375616405520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543159) (lf 8265006138411358617658) (lf 4362543159) (lf 4362543159)) (node (lf 974931) (lf 8707709957593427836942) (lf 974931) (lf 974931)) (node (lf 3260721) (lf 1099005865044541500) (lf 3260721) (lf 3260721))) (node (node (lf 1026915284114751620) (lf 783709906099617816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559227) (lf 140752455024682) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 936838887815643172) (lf 1876131) (lf 1876131)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 7527091320773662916632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356244535) (lf 17181696048) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925315) (lf 7674647265562168016932) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 900809546275553310) (lf 110512261111943) (lf 110512261111943)) (node (lf 8633913991695816810658) (lf 837756400163045406) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 11953940561512599404548) (lf 7674647250169005228040) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906480301) (lf 846770192460939306) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140973581) (lf 113262784872526) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664227982) (lf 783720901215895596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 129756332400836) (lf 134151827439628) (lf 129756332400836) (lf 129756332400836)) (node (lf 14093884496544902529118) (lf 140753058463792) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 7084387473004291375120) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 8265060181606887161914) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 1099009160492466190) (lf 1777863) (lf 1777863)) (node (lf 3391797) (lf 1153052359107919932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 864774699392434200) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638307647519) (lf 140752455188542) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443613413) (lf 8560226089090658467876) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 837764099630121004) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 8265069173412979130398) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 1153025967338799112) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960209) (lf 8707718980185845383210) (lf 16040960209) (lf 16040960209))) (node (node (lf 114908697059465) (lf 7526956208386795044880) (lf 114908697059465) (lf 114908697059465)) (node (lf 837769598262853778) (lf 7527172396562072010796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092016033906830) (lf 846777889042399244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3178761) (lf 8560226096787239862322) (lf 3178761) (lf 3178761))) (node (node (lf 12617728148) (lf 900799098767605776) (lf 12617728148) (lf 12617728148)) (node (lf 105565532897448) (lf 8265069192104676802624) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843417) (lf 828743699055116308) (lf 1843417) (lf 1843417)) (node (lf 3227973) (lf 1099005866386718800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 918813493921603600) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 6715371534432717832222) (lf 57727649128457) (lf 57727649128457)) (node (lf 864796144299262110) (lf 639585917098639368) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15503777959) (lf 1153014974235623462) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 878304194132918326) (lf 1171471) (lf 1171471)) (node (lf 129754989961386) (lf 6715398561528040243240) (lf 129754989961386) (lf 129754989961386)) (node (lf 8560226109437932765320) (lf 140747017928716) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662515) (lf 936846584397054000) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876933) (lf 6346436645261274316816) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 7600896323561772761134) (lf 1499191) (lf 1499191)) (node (lf 15101206735) (lf 1044942872669356044) (lf 15101206735) (lf 15101206735)) (node (lf 3424537) (lf 8560172056890246201400) (lf 3424537) (lf 3424537))) (node (node (lf 4362330129) (lf 7379409281792660979736) (lf 4362330129) (lf 4362330129)) (node (lf 105016045559979) (lf 1008919574685155406) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056347) (lf 1153029266679037972) (lf 2056347) (lf 2056347)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 6715398556030482104350) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 141300197744825) (lf 6936723444023752441864) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040960235) (lf 8560136018197622521894) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198713999) (lf 1008913531800387648) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585067) (lf 7379562412976084877352) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 1071946878649925644) (lf 59928820162629) (lf 59928820162629)) (node (lf 1693419988264484920) (lf 1062952873400696880) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12282159239) (lf 8264916043329066860560) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 7527136373262611120182) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443285653) (lf 6789167509130851991566) (lf 16443285653) (lf 16443285653)) (node (lf 3260711) (lf 7674728343549600366652) (lf 3260711) (lf 3260711))) (node (node (lf 1466531) (lf 6862963498122637312024) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 1062972118612672548) (lf 1548349) (lf 1548349)) (node (lf 123709958062288) (lf 6789167521225479897124) (lf 123709958062288) (lf 123709958062288)) (lf 3228009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 819738703521300504) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356211759) (lf 1044957721445335096) (lf 35738356211759) (lf 35738356211759)) (node (lf 8929278100447367282850) (lf 7674674287159932289060) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 1008913529518686238) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7600923336363444011038) (lf 1417261) (lf 1417261)) (node (lf 15369609413) (lf 8560117987306438590472) (lf 15369609413) (lf 15369609413)) (node (lf 13503584176538450182190) (lf 134151827488810) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 26939175854089) (lf 123158389522528) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 8264961094718503436332) (lf 35737416605713) (lf 35737416605713)) (node (lf 100948774286038799349235726) (lf 103358119936012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 115457101795695841518534718) (lf 140753461166128) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269907) (lf 837748703581650960) (lf 1269907) (lf 1269907)) (node (lf 4362543129) (lf 1008908579166224442) (lf 4362543129) (lf 4362543129)) (node (lf 1826967) (lf 6567779561946705330196) (lf 1826967) (lf 1826967)) (node (lf 3408183) (lf 1153035866567475262) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 684626312694005776) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 900803496411463704) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405495) (lf 17181868115) (lf 106115691405495) (lf 106115691405495)) (node (lf 16443547813) (lf 8781695104366632828964) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 918828892922937388) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 1008893186406088734) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877768) (lf 8707800026287440527368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17248919785) (lf 8707746001783609655338) (lf 17248919785) (lf 17248919785))) (node (node (lf 114358941237384) (lf 6198817656675055681552) (lf 114358941237384) (lf 114358941237384)) (node (lf 4094107699) (lf 8265060173910305767468) (lf 4094107699) (lf 4094107699)) (node (lf 44535523155985) (lf 140749836845068) (lf 44535523155985) (lf 44535523155985)) (node (lf 3326217) (lf 1153049059901898802) (lf 3326217) (lf 3326217))) (node (node (lf 4228112399) (lf 8265069165716397735952) (lf 4228112399) (lf 4228112399)) (node (lf 1531963) (lf 1008911878103760960) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 140747420860436) (lf 15101272217) (lf 15101272217)) (node (lf 3408201) (lf 140753864622160) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1006706695) (lf 1008913528579162128) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 8264898036627138740254) (lf 128104447402149) (lf 128104447402149)) (node (lf 35738356260913) (lf 6272559592575707807752) (lf 35738356260913) (lf 35738356260913)) (node (lf 13282196222757368004648) (lf 936839987327270950) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 43433863667727) (lf 878307492936286266) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994347) (lf 8264925063722461151272) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 936830091722391564) (lf 1663051) (lf 1663051)) (node (lf 16443654372) (lf 140749434142768) (lf 16443654372) (lf 16443654372))) (node (node (lf 1237015) (lf 7084306408210998558736) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7527136368864564609070) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912724066449) (lf 134154377887756) (lf 114912724066449) (lf 114912724066449)) (node (lf 3408159) (lf 1153035866164822072) (lf 3408159) (lf 3408159))) (node (node (lf 6509764625) (lf 711652312061558808) (lf 6509764625) (lf 6509764625)) (node (lf 103916399583387) (lf 1004403881100640264) (lf 103916399583387) (lf 103916399583387)) (node (lf 761933) (lf 1153035863748902932) (lf 761933) (lf 761933)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 1008889885857439768) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747488267) (lf 783713204634501150) (lf 32438747488267) (lf 32438747488267)) (node (lf 140750441922748) (lf 765686706665242632) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040943819) (lf 1153025969352065062) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 107215269642304) (lf 96217938911367) (lf 96217938911367)) (node (lf 96218744414351) (lf 8265042157312772997160) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468941) (lf 91262686642188) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056315) (lf 1062953972912341040) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 6862972500923845558288) (lf 31337759285257) (lf 31337759285257)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154915709076) (lf 855761998687109134) (lf 134154915709076) (lf 134154915709076)) (node (lf 3195179) (lf 1098986073834946620) (lf 3195179) (lf 3195179))) (node (node (lf 95119098552453) (lf 8264916047727113371672) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094124077) (lf 1004403883113906214) (lf 4094124077) (lf 4094124077)) (node (lf 876645) (lf 8707628904894762926116) (lf 876645) (lf 876645)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 7600896311467144855576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956079) (lf 140749837164600) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047258149) (lf 1153022670682914852) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 774711505823563816) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 7527172388865490616350) (lf 59926672416811) (lf 59926672416811)) (node (lf 4899528711) (lf 7231970428395444469768) (lf 4899528711) (lf 4899528711)) (node (lf 16040943823) (lf 8707664936990316838954) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175837705) (lf 5829855753602429288464) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215841098488869093392) (lf 837764096744439852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858300559) (lf 129749620228108) (lf 114912858300559) (lf 114912858300559)) (node (lf 3195139) (lf 8707691962986127622194) (lf 3195139) (lf 3195139))) (node (node (lf 10671579275) (lf 7600923328666862616592) (lf 10671579275) (lf 10671579275)) (node (lf 8120639513) (lf 7600959383852160712768) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568620961942) (lf 1153012774004375572) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3440955) (lf 1153052359242137662) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 783705504496336912) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 918817895323631640) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691372703) (lf 738665108095467528) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274535) (lf 1099009161968861220) (lf 7047274535) (lf 7047274535))) (node (node (lf 909820593553129611) (lf 878301994572759086) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59927477723149) (lf 6862963506918730334248) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455614601) (lf 1099005861554880520) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753462198504) (lf 8707908131370195288106) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12013707411) (lf 6862900443329807499280) (lf 12013707411) (lf 12013707411)) (node (lf 4094058517) (lf 94566456688684) (lf 4094058517) (lf 4094058517)) (node (lf 53331750395977) (lf 1044938474622779404) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260685) (lf 140753864376370) (lf 3260685) (lf 3260685))) (node (node (lf 999886538786652302) (lf 1008885489824694288) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576115755) (lf 1008916275747618888) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 1153019371074240532) (lf 761883) (lf 761883)) (node (lf 3490125) (lf 140753864818792) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 79173293465616) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 6715389548831227346974) (lf 101716168319113) (lf 101716168319113)) (node (lf 4362592305) (lf 738665108900970504) (lf 4362592305) (lf 4362592305)) (node (lf 15638257833) (lf 140748628820006) (lf 15638257833) (lf 15638257833))) (node (node (lf 87420906365067) (lf 1008913531397734458) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189316623) (lf 7084369471799921393704) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 765702099425329164) (lf 13758980235) (lf 13758980235)) (node (lf 8523800691) (lf 1044936275599491120) (lf 8523800691) (lf 8523800691))) (node (node (lf 10268893331) (lf 756683910691487760) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 864786794422992942) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 140753058463756) (lf 15101206729) (lf 15101206729)) (node (lf 3178789) (lf 1099008063799394360) (lf 3178789) (lf 3178789))) (node (node (lf 1297089473536049168) (lf 6715371531134182948888) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 138001528610987) (lf 17180549132) (lf 138001528610987) (lf 138001528610987)) (node (lf 778271) (lf 140753864130580) (lf 778271) (lf 778271)) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 89620399194136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 8264961087021922041886) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 581699) (lf 1153014972222357512) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1153035864956862502) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 109962102505544) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 927833890268758056) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 134151558971404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846315707) (lf 1044942872669356080) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307280490633) (lf 783705508455759888) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 1008906380545622070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 8560117990604973473806) (lf 974937) (lf 974937)) (node (lf 3178801) (lf 1153035866433257532) (lf 3178801) (lf 3178801))) (node (node (lf 1026915284316102818) (lf 6862972505321892069400) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 4362575917) (lf 140752454991910) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 828752495148138532) (lf 1925349) (lf 1925349)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7379562404179991855128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 140750105600060) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906709733) (lf 8707718976887310499876) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 92369916461096) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 7600977379558972555294) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503777927) (lf 8781496930589865377800) (lf 15503777927) (lf 15503777927)) (node (lf 16040714415) (lf 1153022671085568042) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398541) (lf 6715299469142098378768) (lf 44533509398541) (lf 44533509398541)) (node (lf 3959873587) (lf 7600923344060025405484) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 1044932977064558604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3285391) (lf 1153024870645727282) (lf 3285391) (lf 3285391))) (node (node (lf 12684845205) (lf 7527172381168909221904) (lf 12684845205) (lf 12684845205)) (node (lf 106115288719513) (lf 7600977398250670227520) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 7674611227969055965204) (lf 6510288921) (lf 6510288921)) (node (lf 3522881) (lf 1153051260133146692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 864770297789153296) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 1008889887468552216) (lf 57728185999397) (lf 57728185999397)) (node (lf 105015911243935) (lf 855758700151930888) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257831) (lf 6567806593440074252326) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 900827139535339566) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 7600833269868454576168) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 140753864032264) (lf 128107668971721) (lf 128107668971721)) (node (lf 140753327947984) (lf 1153051258388316202) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1220629) (lf 7600770206279531741200) (lf 1220629) (lf 1220629)) (node (lf 3825508373) (lf 7600878309163263246382) (lf 3825508373) (lf 3825508373)) (node (lf 12396576851988690042896) (lf 1044939574134423564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211535) (lf 1098981675519934520) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140077751713934) (lf 6420178589958019465240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550665770) (lf 1008918474770874444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608356753915930) (lf 7674692292762348781588) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457359))) (node (node (node (lf 10134610055) (lf 819744752580083736) (lf 10134610055) (lf 10134610055)) (node (lf 828755251310133384) (lf 7527046288075924013086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4362543153) (lf 8707601867903835865096) (lf 4362543153) (lf 4362543153)) (node (lf 1925227) (lf 8560118003799113007142) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387271) (lf 900827140743299136) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060943) (lf 7084387486198430908456) (lf 61026184060943) (lf 61026184060943)) (node (lf 8634004080183119200394) (lf 846766893925957644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805928259766) (lf 855787287454646320) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10671546515) (lf 7084324422609508073488) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 95665968316462) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265082710607389065360) (lf 17181868044) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326245) (lf 7231979464182001549372) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 756688308335345688) (lf 417827) (lf 417827)) (node (lf 9224227824150620029098) (lf 1004393987374891044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 8560036937906308562980) (lf 1843297) (lf 1843297)) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 774708756708950046) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167038635) (lf 7379535385880762466334) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 936823494652854280) (lf 1663171) (lf 1663171)) (node (lf 13429720636300764741676) (lf 1099009162103078950) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7600842271574581174406) (lf 1008918477656555596) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458745999) (lf 6715398563727063498796) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 828755793682972684) (lf 130306155323589) (lf 130306155323589)) (node (lf 208915397443644) (lf 134154377887792) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 972861642219094152) (lf 7600878292670588829712) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655849) (lf 864793391090106426) (lf 3825655849) (lf 3825655849)) (node (lf 974919) (lf 1153024868229808142) (lf 974919) (lf 974919)) (node (lf 3309873) (lf 1153049060572987452) (lf 3309873) (lf 3309873))) (node (node (lf 30239724216359) (lf 783709906502271000) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685107373) (lf 122607492284464) (lf 12685107373) (lf 12685107373)) (node (lf 1925351) (lf 1044925280483147812) (lf 1925351) (lf 1925351)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 7600878297068635340824) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244527) (lf 1062972119552196658) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925283) (lf 8707664933691781955620) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 900827138461597726) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 837756400565698590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758963909) (lf 1153019370268934152) (lf 13758963909) (lf 13758963909)) (node (lf 1067481769849749676) (lf 882798990016774186) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854093) (lf 113260637438030) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 783720901618548780) (lf 26941189365777) (lf 26941189365777)) (node (lf 1695823) (lf 140748897206284) (lf 1695823) (lf 1695823)) (node (lf 14093884496544902398014) (lf 134156257165360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3959676955) (lf 7527109330774125920272) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136297) (lf 918836587021303866) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 140753864081422) (lf 2023641) (lf 2023641)) (node (lf 3424565) (lf 140753864458300) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 864774699795087384) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672815) (lf 140752455336016) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906676933) (lf 8781587017975575740452) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 864785697394393132) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 927828392710619166) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 7674728314962298044424) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936169) (lf 1098982774092054570) (lf 17248936169) (lf 17248936169))) (node (node (lf 9731948680) (lf 8264825971336519286800) (lf 9731948680) (lf 9731948680)) (node (lf 1089973376620322978) (lf 7600959372857044434988) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1712209) (lf 1044936275599491084) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 1153035865762168882) (lf 3211529) (lf 3211529))) (node (node (lf 1540244) (lf 8265060158517142978576) (lf 1540244) (lf 1540244)) (node (lf 105565532897432) (lf 927847084408291392) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777865) (lf 936830091722620948) (lf 1777865) (lf 1777865)) (node (lf 3293509) (lf 1153049061915164752) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 918841536031588368) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 6862945487022662680606) (lf 57728185999369) (lf 57728185999369)) (node (lf 864796144030826654) (lf 6936615357632695353352) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 828753594659766310) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 1008906383028650038) (lf 25840603766799) (lf 25840603766799)) (node (lf 129754989961380) (lf 6862972514117985091624) (lf 129754989961380) (lf 129754989961380)) (node (lf 8560262138234951729288) (lf 738671705165299724) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577880243) (lf 1044932977064558640) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253525) (lf 6420223621556246741008) (lf 1253525) (lf 1253525)) (node (lf 34638441930791) (lf 8264979110216524578862) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573265) (lf 134153572483084) (lf 123709085573265) (lf 123709085573265)) (node (lf 3490073) (lf 1153029269094957112) (lf 3490073) (lf 3490073))) (node (node (lf 6509813777) (lf 7526983234382605828120) (lf 6509813777) (lf 6509813777)) (node (lf 138001528627387) (lf 123153759010912) (lf 138001528627387) (lf 138001528627387)) (node (lf 137453853294746) (lf 8560226080294565445652) (lf 137453853294746) (lf 137453853294746)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 900827138058944536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 6862972508620426952734) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 7674593206973476683784) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 8707709970787567370278) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 105564055994432) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049810447) (lf 8265006128515753967656) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 134151424737292) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693419988264353848) (lf 134153035546672) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1253401) (lf 774698308798349328) (lf 1253401) (lf 1253401)) (node (lf 135801968418983) (lf 8265006136212335362102) (lf 135801968418983) (lf 135801968418983)) (node (lf 16376332484) (lf 8560054940210190172174) (lf 16376332484) (lf 16376332484)) (node (lf 3309863) (lf 8560172059089269456956) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 4362575931) (lf 134155385208868) (lf 4362575931) (lf 4362575931)) (node (lf 140752589668568) (lf 6936741473815424745508) (lf 140752589668568) (lf 140752589668568)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 7084387477402337886232) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211743) (lf 1062972119954849848) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 107212987891742) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 8265006123018195828766) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758931077) (lf 8707691939896383438856) (lf 13758931077) (lf 13758931077)) (node (lf 13503516619794991923246) (lf 140748897255466) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473615) (lf 123156242088032) (lf 3288473615) (lf 3288473615)) (node (lf 35737416572945) (lf 819749698234925100) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644900102929465358) (lf 104457765781516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248821441) (lf 17181868080) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269899) (lf 837748703984304144) (lf 1269899) (lf 1269899)) (node (lf 8120705081) (lf 1008908579568877626) (lf 8120705081) (lf 8120705081)) (node (lf 2023623) (lf 7674584206371291693076) (lf 2023623) (lf 2023623)) (node (lf 3424567) (lf 1153049060707205182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 878285499884830736) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 900803496814116888) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405487) (lf 17181868127) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369543845) (lf 1153049058962374692) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 86869875294238) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 8781587002582412951560) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709713) (lf 1153029268155433002) (lf 15906709713) (lf 15906709713))) (node (node (lf 13959831688) (lf 6346391609265000529936) (lf 13959831688) (lf 13959831688)) (node (lf 3825623077) (lf 8265069181109560524844) (lf 3825623077) (lf 3825623077)) (node (lf 53331750412361) (lf 855787287454646284) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 1099008063396741170) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572064459407374) (lf 927820696129224720) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 105561572966464) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 6936777493816350752788) (lf 14564270233) (lf 14564270233)) (node (lf 3424585) (lf 1153051262549065832) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 89619862323216) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 756691606870229022) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592317) (lf 7674512142180183867400) (lf 4362592317) (lf 4362592317)) (node (lf 13282128667113555558440) (lf 1044926379994775590) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81604190059559036492267526) (lf 900827140340645946) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189349391) (lf 783718702192640040) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 1062930883167813644) (lf 5302231115) (lf 5302231115)) (node (lf 2023543) (lf 846777889042399280) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 7527028265980833103888) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091763) (lf 7600923345159537033262) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101206733) (lf 140751447654412) (lf 15101206733) (lf 15101206733)) (node (lf 3473695) (lf 8781695115361749106744) (lf 3473695) (lf 3473695))) (node (node (lf 6510092313) (lf 711652312464211992) (lf 6510092313) (lf 6510092313)) (node (lf 138001394393259) (lf 1004417075240370184) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 1153049057888632852) (lf 794719) (lf 794719)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 1008895936929988632) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 783713205037154334) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140750441922744) (lf 6789167505832317108232) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943787) (lf 8560172046994641551398) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955783) (lf 918844288233209928) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384971431) (lf 900812292504485928) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 828753594659684364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1040507) (lf 134153169780784) (lf 1040507) (lf 1040507))) (node (node (lf 3825410057) (lf 7084333429808762830864) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925158) (lf 8265060179407863906358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16376168596) (lf 140747018207246) (lf 16376168596) (lf 16376168596)) (node (lf 3244331) (lf 1153029269363392572) (lf 3244331) (lf 3244331))) (node (node (lf 125905692598437) (lf 774702706844860440) (lf 125905692598437) (lf 125905692598437)) (node (lf 499771) (lf 1044957720237375526) (lf 499771) (lf 499771)) (node (lf 876647) (lf 1098971778572959780) (lf 876647) (lf 876647)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 8264979098121896673304) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823350956063) (lf 140752455139384) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693637) (lf 8707709969688055742500) (lf 7315693637) (lf 7315693637))) (node (node (lf 6198790635083801870468) (lf 878296496611885096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 7600959365160463040542) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 7674692286165279014920) (lf 13893181639) (lf 13893181639)) (node (lf 16040943791) (lf 1153019372550635562) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 6198790635077291409424) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132681342992) (lf 837764097147093036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131405666967695) (lf 16374956044) (lf 131405666967695) (lf 131405666967695)) (node (lf 3219847) (lf 1153022671622438962) (lf 3219847) (lf 3219847))) (node (node (lf 12550660251) (lf 8265006115321614434320) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023577) (lf 8265042170506912530496) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 765693303735009300) (lf 1777753) (lf 1777753)) (node (lf 3522875) (lf 140753864474686) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 819734301515366416) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 8265069170114444247064) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691307167) (lf 74770012012552) (lf 106115691307167) (lf 106115691307167)) (node (lf 7449927719) (lf 1153052357497307172) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 837765199141748782) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059301) (lf 7084324435803647606824) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035269) (lf 1153049057083326472) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723298000) (lf 1099005863836581930) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013723795) (lf 7084261372214724771856) (lf 12013723795) (lf 12013723795)) (node (lf 3422855189) (lf 6863008546213539004462) (lf 3422855189) (lf 3422855189)) (node (lf 44535388905489) (lf 1062952873400696844) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293453) (lf 7010609525898806263864) (lf 3293453) (lf 3293453))) (node (node (lf 999903581552459926) (lf 79173293899792) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 32439015923739) (lf 1008916276150272072) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007691) (lf 7674674278363839266836) (lf 1007691) (lf 1007691)) (node (lf 3359055) (lf 1153052362329145452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 878288798956634136) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 6862963501421172195358) (lf 128105521160357) (lf 128105521160357)) (node (lf 35738222010417) (lf 6789140484234552836104) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241449) (lf 8560090982201348735014) (lf 15638241449) (lf 15638241449))) (node (node (lf 96216999387275) (lf 107214866939962) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060967) (lf 8264961092519480180776) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772278987) (lf 90163174998028) (lf 15772278987) (lf 15772278987)) (node (lf 8523800631) (lf 1062950674377408560) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671562903) (lf 6420241635954756255760) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 8265060175009817395246) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 134156257165324) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195173) (lf 1153051259327840312) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 6862945483724127797272) (lf 303139) (lf 303139)) (node (lf 102816351084699) (lf 17180647436) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 747687701318516772) (lf 1843423) (lf 1843423)) (lf 3514795))) (node (node (node (lf 79791760605869320014209030) (lf 107212585238552) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816082665643) (lf 819742001653530654) (lf 102816082665643) (lf 102816082665643)) (node (lf 614467) (lf 828737101985349640) (lf 614467) (lf 614467)) (node (lf 7315742797) (lf 1099005863568146470) (lf 7315742797) (lf 7315742797))) (node (node (lf 7600770206283894702214) (lf 109964249989192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 1008898683561574440) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 140748628738060) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250171) (lf 1062957271447273520) (lf 16846250171) (lf 16846250171))) (node (node (lf 119309428007061) (lf 6863008529720864587792) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 7527136375461634375738) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 8707691943194918322190) (lf 729111) (lf 729111)) (node (lf 3211569) (lf 8707908141265799938108) (lf 3211569) (lf 3211569))) (node (node (lf 8412490009117514285188) (lf 7084333434206809341976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499757) (lf 140748897542186) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 846766893926055972) (lf 1990885) (lf 1990885)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 7527136356769936703512) (lf 1384489) (lf 1384489)) (node (lf 34638576082975) (lf 140752455172156) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443580645) (lf 1153025969217847332) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399558) (lf 107213658980392) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 8265060166213724373022) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486430125394151096454) (lf 1098981672298709000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1076488969238724782) (lf 8707709972986590625834) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 6862873421732043227152) (lf 3288473609) (lf 3288473609)) (node (lf 7717969971) (lf 8265006130714777223212) (lf 7717969971) (lf 7717969971)) (node (lf 8191291231262545068174) (lf 1062947375842476044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 3293443) (lf 1153025970157371442) (lf 3293443) (lf 3293443))) (node (node (lf 1261716) (lf 7600959357463881646096) (lf 1261716) (lf 1261716)) (node (lf 101717107875993) (lf 8265060184905422045248) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901705) (lf 8707628896098669903892) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 1153052359644790852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 878307490117713936) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 1008889887871205400) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015642808479) (lf 936823494652559368) (lf 105015642808479) (lf 105015642808479)) (node (lf 16040911047) (lf 6789167522324991524902) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270329483274) (lf 927848737299611694) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103365704237220) (lf 8264916056523206393896) (lf 103365704237220) (lf 103365704237220)) (node (lf 128107132035209) (lf 78068546912268) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990771) (lf 1099009162371514410) (lf 1990771) (lf 1990771))) (node (node (lf 10268876947) (lf 8264852992934283558928) (lf 10268876947) (lf 10268876947)) (node (lf 4093943829) (lf 8264961095818015064110) (lf 4093943829) (lf 4093943829)) (node (lf 14027448525) (lf 1062953972912341004) (lf 14027448525) (lf 14027448525)) (node (lf 3293455) (lf 1153024871048380472) (lf 3293455) (lf 3293455))) (node (node (lf 2080579601) (lf 6715326495137909162008) (lf 2080579601) (lf 2080579601)) (node (lf 94905178124558541550665754) (lf 1008918475173527628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056415) (lf 8707709960891962720276) (lf 2056415) (lf 2056415)) (lf 3211601))) (node (node (node (lf 11208351879) (lf 837759151089598488) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 8264916051025648255006) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 11806208975238779568176) (lf 1153011673687425032) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449976939) (lf 1098979475288686630) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431687) (lf 918841539252813888) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770743847) (lf 8264979106917989695528) (lf 34637770743847) (lf 34637770743847)) (node (lf 1679437) (lf 855774093314916364) (lf 1679437) (lf 1679437)) (node (lf 66528440295481) (lf 882808885621522480) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282159251) (lf 7379472327789397770256) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 7084387493895012302902) (lf 135802102669479) (lf 135802102669479)) (node (lf 680003) (lf 1153002877996924942) (lf 680003) (lf 680003)) (node (lf 3162407) (lf 8707718990081450033212) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 756688308737998872) (lf 1351843) (lf 1351843)) (node (lf 9224227824150620029082) (lf 122606552743972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 1153012775078117412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342691))) (node (node (node (lf 110510650499207) (lf 878296495940796446) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816082649227) (lf 7527109338470707314718) (lf 102816082649227) (lf 102816082649227)) (node (lf 1613893) (lf 1044909887320358920) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 140753864278054) (lf 15906726093) (lf 15906726093))) (node (node (lf 7600842271574514024582) (lf 1008918479804039244) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664260774) (lf 6862972516317008347180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114362968260804) (lf 846770192460890124) (lf 114362968260804) (lf 114362968260804)) (node (lf 208915397312572) (lf 140751447654448) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 972878684850667668) (lf 8264961079325340647440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825655833) (lf 864793391492759610) (lf 3825655833) (lf 3825655833)) (node (lf 974871) (lf 8560145012202737745934) (lf 974871) (lf 974871)) (node (lf 3326257) (lf 8781713131959281877052) (lf 3326257) (lf 3326257))) (node (node (lf 88858040197222780681601030) (lf 6863008534118911098904) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559213) (lf 122607894986800) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1062939679261065252) (lf 1990887) (lf 1990887)) (lf 3375481))))) (node (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 8264961083723387158552) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244511) (lf 134155385323570) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990851) (lf 1153019372147982372) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 918841536971112478) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 7379562407478526738462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15369576645) (lf 7010591485112017682440) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 1044928579018031146) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 113262784921678) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622121) (lf 6863008545114027376684) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 97859890708492) (lf 61028331806735) (lf 61028331806735)) (node (lf 14093884496544365527102) (lf 140753326932016) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3959644171) (lf 7600896307069098344464) (lf 3959644171) (lf 3959644171)) (node (lf 66524279136281) (lf 8265069188806141919290) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 6272631656766815633428) (lf 1777815) (lf 1777815)) (node (lf 3506485) (lf 8560172060188781084734) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 7527172385566955733016) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672799) (lf 134155989672040) (lf 69823216672799) (lf 69823216672799)) (node (lf 15906676901) (lf 1098992669294198820) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885804043) (lf 878307491996762156) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350157) (lf 927828393113272350) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874249) (lf 1153029265873731592) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927441) (lf 1153025969620500522) (lf 16040927441) (lf 16040927441))) (node (node (lf 114358941237384) (lf 684626316250775568) (lf 114358941237384) (lf 114358941237384)) (node (lf 1089971177395601554) (lf 8265042159511796252716) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523156041) (lf 1062950674377408524) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227913) (lf 8781695112063214223410) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 918813496874467344) (lf 1302559) (lf 1302559)) (node (lf 101717040758936) (lf 927847084810944576) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777817) (lf 1062930883168043028) (lf 1777817) (lf 1777817)) (node (lf 3342661) (lf 1153051260938453072) (lf 3342661) (lf 3342661)))) (node (node (node (lf 882795696851320965) (lf 927820693310562320) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 101716168335525) (lf 7084306415907579953182) (lf 101716168335525) (lf 101716168335525)) (node (lf 860289795624386718) (lf 7674485120582419595272) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66527500509225) (lf 846767993437683750) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789811215) (lf 1008913531129298998) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 765693303332175884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846315699) (lf 1062947375842476080) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876933) (lf 6715371526736136437776) (lf 10268876933) (lf 10268876933)) (node (lf 34638307680295) (lf 837765196658720814) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 140750642249740) (lf 14027448465) (lf 14027448465)) (node (lf 3522841) (lf 8560226100085774745656) (lf 3522841) (lf 3522841))) (node (node (lf 6510092319) (lf 7600770210677578252312) (lf 6510092319) (lf 6510092319)) (node (lf 103916399648939) (lf 1004392885984198664) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 8781587009179482718228) (lf 6510321741) (lf 6510321741)) (lf 3391835))) (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 7084333437505344225310) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115624304824) (lf 8560036922513145774088) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726059) (lf 1098981674311974950) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 107215269593152) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049777679) (lf 864783495485456424) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 140748494503948) (lf 59928820162573) (lf 59928820162573)) (node (lf 13872496543862660726840) (lf 140750105313328) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1677893641) (lf 774698309201002512) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 864791192066850870) (lf 105015642742935) (lf 105015642742935)) (node (lf 14497120404) (lf 828740400520232974) (lf 14497120404) (lf 14497120404)) (node (lf 3326247) (lf 8707746011679214305340) (lf 3326247) (lf 3326247))) (node (node (lf 3020234789) (lf 7379472332187444281368) (lf 3020234789) (lf 3020234789)) (node (lf 35738222026797) (lf 140752454975524) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668560) (lf 7231889378995314442276) (lf 140752589668560) (lf 140752589668560)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 7379535382582227583000) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956087) (lf 134155385372728) (lf 69823350956087) (lf 69823350956087)) (node (lf 7315726437) (lf 8707691955289546227748) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 89620801896478) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350187) (lf 864777997927317534) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412634141899923931268) (lf 1098979473275420680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503584176538449985582) (lf 7674647268860702900266) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 44533509398543) (lf 123158389571680) (lf 44533509398543) (lf 44533509398543)) (node (lf 91880723694654925561987088) (lf 819749698637578284) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644900102929432590) (lf 107756703318028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248813248) (lf 7010591508201761865778) (lf 17248813248) (lf 17248813248))) (node (node (lf 1532059) (lf 7379562399781945344016) (lf 1532059) (lf 1532059)) (node (lf 3825541145) (lf 102263038083130) (lf 3825541145) (lf 3825541145)) (node (lf 1630359) (lf 8707601874500905631764) (lf 1630359) (lf 1630359)) (node (lf 3359035) (lf 1099008064202047550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 711647910458277904) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 8265060162915189489688) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405471) (lf 17181868255) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 1099008062457217060) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723173) (lf 6420241649148895789096) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 1098992667415150600) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248919761) (lf 8560226092389193351210) (lf 17248919761) (lf 17248919761))) (node (node (lf 3422724115) (lf 6420178585559972954128) (lf 3422724115) (lf 3422724115)) (node (lf 3825623061) (lf 1008900882584829996) (lf 3825623061) (lf 3825623061)) (node (lf 44535523123217) (lf 882808885621522444) (lf 44535523123217) (lf 44535523123217)) (node (lf 3195149) (lf 1153051258925187122) (lf 3195149) (lf 3195149))) (node (node (lf 105014032031887) (lf 927820696531877904) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399019) (lf 8265060189303468556360) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 7674647256766074994708) (lf 761931) (lf 761931)) (node (lf 3457353) (lf 1099009166532264040) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617368583) (lf 79172890812432) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 756691607272882206) (lf 128105521160359) (lf 128105521160359)) (node (lf 35738356228145) (lf 1153002877594271752) (lf 35738356228145) (lf 35738356228145)) (node (lf 13282196222757367775272) (lf 1062940778772693030) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81605370723237347941498886) (lf 927848738104918074) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026184060971) (lf 783718702595293224) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167996939) (lf 134150350864396) (lf 5167996939) (lf 5167996939)) (node (lf 8523817079) (lf 855785088431358000) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691192343) (lf 8264898028930557345808) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 8265006131814288850990) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 1071984262045827084) (lf 123709085556881) (lf 123709085556881)) (node (lf 3490079) (lf 1099005864776106040) (lf 3490079) (lf 3490079))) (node (node (lf 6510092305) (lf 6346436649659320827928) (lf 6510092305) (lf 6510092305)) (node (lf 105015911276715) (lf 1044957718224109576) (lf 105015911276715) (lf 105015911276715)) (node (lf 778319) (lf 1099008061383475220) (lf 778319) (lf 778319)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 1008889885857701912) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 6863008537417445982238) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140750441906360) (lf 7674611221371986198536) (lf 140750441906360) (lf 140750441906360)) (node (lf 16846250155) (lf 1153029267886997542) (lf 16846250155) (lf 16846250155))) (node (node (lf 113811198697607) (lf 1008916278633300040) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015105904783) (lf 8265060171711282511912) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344237589254090412032012) (lf 846767993437601804) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007675) (lf 140750239547440) (lf 1007675) (lf 1007675))) (node (node (lf 84628054252196339615170568) (lf 8264925050528321617936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 8265069186607118663734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729171) (lf 1153019370671587342) (lf 729171) (lf 729171)) (node (lf 3309867) (lf 8560226102284798001212) (lf 3309867) (lf 3309867))) (node (node (lf 125905424130181) (lf 774702707247513624) (lf 125905424130181) (lf 125905424130181)) (node (lf 4094124077) (lf 140748629106726) (lf 4094124077) (lf 4094124077)) (node (lf 106994141370981130044981282) (lf 1153014974101405732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 837753101628162072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 1062972120223285308) (lf 34638576148527) (lf 34638576148527)) (node (lf 7315693605) (lf 1098981674177757220) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 819747502097350696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 8265042151815214858270) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 8560136001704948105224) (lf 13490512007) (lf 13490512007)) (node (lf 16040911055) (lf 8560118005998136262698) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 6346364587667236257808) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 7379562415175108132908) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 131405532717199) (lf 17180262412) (lf 131405532717199) (lf 131405532717199)) (node (lf 3227907) (lf 7010609522600271380530) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 864770301345923088) (lf 12550627475) (lf 12550627475)) (node (lf 66524279021593) (lf 900825486644019264) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288969) (lf 6789167512429386874900) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 837748700024881168) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 927825094175735832) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911309487) (lf 828737101985054728) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040927463) (lf 140753864261668) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 878304193596047406) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 7379472340983537303592) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 1153051256106614792) (lf 114912455598217) (lf 114912455598217)) (node (lf 140753462198480) (lf 1153049059365027882) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12013756563) (lf 7379409277394614468624) (lf 12013756563) (lf 12013756563)) (node (lf 4094107685) (lf 7084369475098456277038) (lf 4094107685) (lf 4094107685)) (node (lf 53331750395921) (lf 134153035546636) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326221) (lf 7231970454783723536440) (lf 3326221) (lf 3326221))) (node (node (lf 999903581552459918) (lf 6198817661073102192664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 67623924949035) (lf 8265069198701746569292) (lf 67623924949035) (lf 67623924949035)) (node (lf 614427) (lf 8707691946493453205524) (lf 614427) (lf 614427)) (node (lf 3408207) (lf 140753864851564) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 774708756306296856) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 7084324430306089467934) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362575929) (lf 7674584199774221926408) (lf 4362575929) (lf 4362575929)) (node (lf 15638012073) (lf 1153019372282200102) (lf 15638012073) (lf 15638012073))) (node (node (lf 113809185431691) (lf 107214866989114) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994319) (lf 819747499211669544) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 801730896981164044) (lf 13893197963) (lf 13893197963)) (node (lf 16577880247) (lf 134152767078448) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 6715389541134645952528) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091735) (lf 1008901982096457774) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027399313) (lf 140753326931980) (lf 14027399313) (lf 14027399313)) (node (lf 3227941) (lf 1153052358839484472) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 138001260109995) (lf 17181696012) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 6789149506826970382372) (lf 1827023) (lf 1827023)) (lf 3162467))) (node (node (node (lf 79791760605869320014209028) (lf 89620399243288) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 96218878664843) (lf 819742002056183838) (lf 96218878664843) (lf 96218878664843)) (node (lf 1614019) (lf 846751500763267080) (lf 1614019) (lf 1614019)) (node (lf 7315693645) (lf 1153049059096592422) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842263877932630150) (lf 109962102554696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 1008898683964227624) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 93461709930508) (lf 130306155323595) (lf 130306155323595)) (node (lf 138004951548090) (lf 140750642249776) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 119309428007049) (lf 7084369458605781860368) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515577) (lf 7600923351756606799930) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 1153022669206519822) (lf 680007) (lf 680007)) (node (lf 3244337) (lf 8781695117560772362300) (lf 3244337) (lf 3244337))) (node (node (lf 1026913085091496068) (lf 8264925054926368129048) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115557187757) (lf 140748897640490) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876163) (lf 855774093315014692) (lf 1876163) (lf 1876163)) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 7600923333064909127704) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705583) (lf 1044957721847988286) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241477) (lf 8781532974780047196196) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399556) (lf 819749701120606252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 918821193455861790) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 1153024867827154952) (lf 1646665) (lf 1646665)) (node (lf 16040960233) (lf 1153024870108856362) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398537) (lf 7084234350616960499728) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031319406406267060242) (lf 864785694508711980) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297806) (lf 134152364376076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3350935) (lf 8560172053591711318066) (lf 3350935) (lf 3350935))) (node (node (lf 12617728148) (lf 8265042144118633463824) (lf 12617728148) (lf 12617728148)) (node (lf 106115288604825) (lf 918839885153534016) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 1153014973027663892) (lf 5973286937) (lf 5973286937)) (node (lf 3178821) (lf 140753864523844) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 900799095143686160) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061833) (lf 83571340410904) (lf 31339370061833) (lf 31339370061833)) (node (lf 864796144299327662) (lf 1062924286097981448) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 16040911015) (lf 8707628905994274553894) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270128132100) (lf 1008913530592428078) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 774711502937882664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769540) (lf 828740400519954444) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577896691) (lf 140753864310826) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 711647914015047696) (lf 10268876947) (lf 10268876947)) (node (lf 1387141674337452052) (lf 7084387489496965791790) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 114912858316945) (lf 134153169780748) (lf 114912858316945) (lf 114912858316945)) (node (lf 3375385) (lf 1098982775031578680) (lf 3375385) (lf 3375385))) (node (node (lf 4362330137) (lf 6862900447727854010392) (lf 4362330137) (lf 4362330137)) (node (lf 94905178124558541550600218) (lf 112158642733132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826971) (lf 1153024868632461332) (lf 1826971) (lf 1826971)) (lf 3359063))) (node (node (node (lf 13355835527) (lf 878304192119652376) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 774706005379743774) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115691421881) (lf 747672308155727880) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742763) (lf 1153022670817132582) (lf 7315742763) (lf 7315742763))) (node (node (lf 96217938927759) (lf 927848738507571264) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 837761897721184296) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 1044925280483049484) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500640313) (lf 936852081955274800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10671546503) (lf 7527046280379342618640) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 8264979114614571089974) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564237461) (lf 1153011674090078222) (lf 14564237461) (lf 14564237461)) (node (lf 3211559) (lf 1098982775300014140) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 9224227824150619963546) (lf 1004403882979688484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441489) (lf 765702099828031524) (lf 141302345441489) (lf 141302345441489)) (lf 3178857))) (node (node (node (lf 92919001325703) (lf 878304192522305566) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167055019) (lf 7600896314765679738910) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681079912863791333380) (lf 1062924286098276360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726061) (lf 801734195516145706) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 112163273244748) (lf 1187857) (lf 1187857)) (node (lf 1071952929991475342) (lf 7527055302971760164908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 129756332400842) (lf 1044928579017981964) (lf 129756332400842) (lf 129756332400842)) (node (lf 1711434935858593852) (lf 1062977062656868400) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 972878684850667656) (lf 819734305072136208) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8120639543) (lf 8265042167208377647162) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038938879508502) (lf 1153025967741452302) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3227955) (lf 1099008064067829820) (lf 3227955) (lf 3227955))) (node (node (lf 88859811120685952419553314) (lf 7084369463003828371480) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105565801365676) (lf 122608297689136) (lf 105565801365676) (lf 105565801365676)) (node (lf 1892547) (lf 134151424835620) (lf 1892547) (lf 1892547)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p27665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31bc8249065063a1dac38a875f0402001c3cf8cab0c1e1f723cfc24718ca09546548633043a18f40f78c6f20ca1dac38a875f0402001c3b687190fb218bc6419049063a0aec64a8333189a32bc82d86110bde19843cf8caca033045c05d479f8d4232c20f7c71b04aa32a41238c650c6618f43178c83043a31ec0ee9053001e0044014804503de010461e8ca5189a11c43088333192a1e7c637904b208a406418e876d09ba13a438c8cab0fb217bc32d86848f3f329430884710c6622a433382870d0a0f0c26e8ca1068e07fc3ae87110f3e120a454cca5187a32ac28184e91151414e0ee90628ec31c643b047dda0c2197c3b887638bde1c7c3ee471b98f61c6c8298c6e8e370a2c0ee906320e20a2c12a8ca9048e3194319863d0c5e320c10e8c7b03ba07bc0208c3d189a0aac153812f195632546578667050e0f0c65083470d9607fc35e87630e360c7a838c28b18f6077400781f9202330f431382ab195518f63178c8318f60774163863d051641bc644824720223192837c1dd065e41a66269069195d18f63178c8303ba18f46378ff5048e092c6448ca906560cbc64a8c4d195e010431581f9057630f465580a50c1e197c13987690e221fa433d906d89d2416e2b18ca48c7b0b1c63d81dd20b632848358c89048e095463282d505a632b4623866d01560a2414283c3195e18f415b87f5987a325410e8c7b20da11643fa506d88c61aea3facc7b074a11140b281a7022e0c640e887790ea31fd43a8506b83ba0cac1978c95189a32bc15a9069808218ac0fc463da0b6328463d8bcd07863254195833319123134123825506ae0d6463282d505a632b462385198ac2158c2c984c308f2017c28c863d0939416e1638c7b03ba0b6416882d7195a3194623866d048e02ac644828506560ad464a462f83ba18bc626804120b6418e82c81f8a027404c63750618cbe09ba82dc62f189a077482d9061191241241a19062a0cf116418850618c5e31340ee906120c7417c7de5061a0b631bc83190650ed21c443b9906120ce0fec64a50678516087463d8455062141968238c7aa0c731bc8318c7aa0c318bc626813303ba4182831cff505960d7c6505049a09231ba82dc62f189a04cc0ee905b20c34094657505b856a07b41e783d707aa09d413c827b20b6417e3618caea0bb1d744058772a0b731ec64a8ca1089632bc24dc1dd1f7a32840998041179a126c108905188f61712108c60b004e084430580270db2058c1b9449b83ba3ef4099804118f62f34123839906a20d4c63282d10ac222e42c9860b0936009a317c62f18de414482bd05720b318ac657505783ba07e4007801120ae0ca43008286a0af04ec1e383d5034540e661e800f18f6077415382ab192a32ac1e39038a0a70a4461e462f8c5e0d0c8289053195d41563b98312a0a7077431586c303f20044193462f8c5e41460f6904f995e413636186ca8c5f412c6448339192a18bc657504b84ca412610e8c7b048e09546328ff5195218cc0ff875f0e2a1dac823cc3d208b0294148826c8c5f087463d81dd0c561b0c0fc8011002a00a40229025187a32941e080a505223284165826d0ed21dac38887150ee61d7c3178c65048e322480bc44f062118be0ff862f0c6a405c3058cad09d2198c65550438ebe1e06406876a8e371c6c3c05041831e0f7281fc1dd03f140f681a872ca07711dc022862d091d40e63338286a06f077431081f2a06b202c3b4503389a613fa818c651034540be05f902d8fde1cd63e58734a05716942b450298e62409e3fd87a2a04b1b0c1945023814a0a7c05f502183ba07c280fc1dd008a18b40fa501d8fda22ae3fd8756915322ac19783351912315c0fc81f318f6095412388a91951406e33880b1050d404e1e38c94a01718ac3618329002207e2454d01318ca19141158ab90c660b1c45488ab002200a40f78c3d2016406463782f30d6a199c3425019814a405c388875d0ed207fc136834306360eac1918c82a02f1cb405f50158e321f642f7501398ca22ac57f90119fea0b4c16a8c47195a02ac3368284a01f19ec3b4880b0fd140361918325002217d40fc500b987a311c093810512bd40262d185e28e9320743a440fb8b8213f207cc0f9002e03ea803cc57192a0cf4626500583c6062c0c78328a00701343198200a003078c3288027026606727ffc5811ffb06347fdc0b10b893fe6055866705113fde40287f90f5d3fd66328c7b059231ba2aac5d50b5215542f14ff381b23fba7f8c22b043e31627f7c18903653fb62eb8fde9fd71bd4379860a9fab3f540dd84c98326009a261c4c90b06130a7f4c1dd0c5a07e27f3c66b0cd217127f2c6bf0d9519460c5818d004d193e32885e90c9d3f8e0c980b29fc3204c3e744ef899a13ba7efc4950a413f7662f8c75045e31f27edc66d05113f663a787d510493f5e1408285031e19bc0c0c6710b8905e60c0858702f11ef61e580af050d0f6e3d0880d0f790f661ed85c307b13f560ad819103753f4e17c821a9fa306540da4fcf86360d227e6c5a1070e1b927e4cfc91f973f2c55481c313613f2e0e381cf127d3f265478ba9038a265a7e1cfc3151e2ea40e08a229f873f0c55481bf14753f1e0c481b49f8b3f141c5837d16cd3f16511837914113f0e0e681c713953f0630285f31f7f01040fc4fbd82660c9a7ddc1d503d1) (q (ReplayFast.packedGroup 6 0x1e0048c83000e315c198832d192a32242328cb098cb17f43654c4d8c021b2a3b4c2b907fd002665680091912001c62b8769200e31ba3b4cc65194231ec16583ab18f6001c62b828d0012322411981d5067631346578fbf201a07a43a9880b0ed2411a808c6230d094036003902f18ad31960048c89000e315c1e08c64a01702bc2e25007878e3192656c0091912001c62b833b189a32bc24dc1e309350b9633082e5014e09c2654c1330647078c1914c65866e3252623c063042d30f62f6867a890711c42748482959340d43a947a583c61b0c19347578f961e9231cc27b0ea514662fa86010d09112e31186ca879f1874365426d8c72182a0fcc497004d00de05280be801331ec0038c570012087c632821d069e078c11b8ca90c760864030806300322f3419385f50d8a164c1d385ad0cb1002663d81e3000e315c0ea8519069e112c1d583cf058e07e4637828d200e402c10c824f159232a401b86bd04da1d4c40587690fae403400480a7195a0be4623426d800e315c0ea8c3c806f001c62b828d058e078c0ea8fbd0eae3134656803705f207a46238753014e202c3b4826ca017001c62b85fd0c7e18ec6568ca90c261d5a803d05f200d07e663d851908960f3c163800718ae0ba41e38ca1192a0a840fc43cf87560d3c0f1800718ae417c80382130436093c31f8ca9195a184c3ab8c6f078e0f3c64a8ca105420b640fc475783c6001c62b81d5051a0b3c330826f0eda1fec3ab81e9006e3ef46265007869e3fd60f18019064d002633086310011112e28c834f201507e6803844b0eaa07e4188451998f6078c6328519058e0b4c7fa82d505a2311c6568ca1015619b41e782888a3331ec0038c5703aa1464405875320222b2461ecc3d03d1401e0038c5707c60a84657800718ae07547df81e9200e40be30c905a9f7f001c62b8c3d806630f228ccc6518f63efc28c50138146041405b4fbf8ed21d740f1800718ae07541a18fbf069a07f42f485ed0c6a32840008005009e32b4623901103d209c43aa8c6f101a19b417980ab0eea0a241e38c9508960c42808c00718ae0a8c61e451983c6146482f83268a331da463d81e3026640bc28c800718ae4044150828d202540461d5800718ae07541379010a05f001c62b81330ed21d746328c7b03aa17b4100800520160eac806901198de0f1c803500d83aa0a34136500b83c614627dfc00718ae07541a1834f18ca087c0ff4cab8c3a4132652c5a50b252b26306904e9153018c10c400984e200242f747e38ff61f8a0cbc199032e009a3fac49f09ba40ea397c80d0e5d1fc640e87fc8bf70bac02e82850bf6086a3eec75d10161dcc18747138e26002a3ecc66f0b891e8e82e83168f3f07747df474789f21712390c7210e8d1dfe3bf87fb0ed907de0ee862103ed1c6e018871a8ed7189c38fc1dd03ed1c6e08b80b68e33017c2c9471580c6164a0f7c65f03b2029427481ee8e23017410b44558e5e07e6406877483e718ac0f8c1dd03e507be8078270800f07740f88007075607e422a828b20b207dc0088caf03de409415b82bb190631bc1d88c948c5f00d405284e9205e19ea22ac1f918f607740f9862719561c6431741f983e2001c1d5845503f232248378c83195e077480541f988aa07c400383ab03ba32bc31581f9002201048128c4d19060ccc64a871118de0ecc650845f07fd1c460ee81f1000e0eac31581f9002240946418041189a30f4022800f18f60a1c3338cab055622a232dc1dd2019146682f8324893704cc8124455995e115464181ed2099115622a8c6f051607c4003831b0762325415d8c3d1956029432f849b191232bc1978c4d03e20a2c22a8007063631bc1d88c95187a029415d8cab0cbe0ecc6508c7b03ba2f34836865b049632a4307867b0fd21c443b48271059a0b3c6238cad00ba18fc7e9836706d2146232dcc6f0cbe08746328ff504e21da43b587110e2a1fa43af81ff0bd219ea24dcc6f043a091c12a8c651fea32a431981ff208609c222ac1f1000e0ad41f68c9487ab1c7c3f8427b90161d720f8cc7b03ba075c0ec81db18ca31bc64181f1048e322432d81ed056a325419c8455189a32bc09990250d8609e413d8275079e0f5c1ea849a8cb7076c64181d918de077482b906883e3076463781dd03e218bc31382b703e507c60ed8c8303b231bc0ee828b207207c2003cc7b03ba001c32d828b202207ca38cc2ab1879196e00381dd0cb6189c0f981f70576010464a8c4d066632bc8268c828cb7001c317463d83ba011431681f68c5f32bc0f7ccab18f6077431581f303ee004400a8029008a010461e8ca50a06313427481ef0cb6197432f8cad18de0ad464a83390666322464186c3204a0c9c30583cf04ea0d3c31b8ca118ca32a411582d1159107be655861509d211c433d87ed0e321e8c241400798f608743178c830c7a001c644832b065e41ac8378c95189a32bc637828b0576419461e8cab0ed21dac32f87110e2a1dcc3f4875f20da0c4433d83790bd2183c0ff8ca904963192003c63d0c5e320c38d81ef000e0ad415b8c7b04aa32a464a824718ca18cc10e87d903fe1d74388879e8fb331ec12a8ca9192a091c6328633043a0d0c1a38ca10f3e1c443ae87d90402013c62347d984aa0bbc3fa479f8ee6419a003c71b04aa32a41238c650c6618f43178c83043a) (ReplayFast.packedGroup 6 0x1e9a39ec7cb0e791ca63e587288bdf202c2f747c790161fca39cc80b0e7117be3eb85ee8f8b1f6c2f745bb8f9216ea3e1c7c50b751f063e385ba8aff1f042bf47178f8615fa005c717001541be319820383ae080a812c01f06510c9e361813506a20c9a80dc189201305540da47098ba21c227e6c6d11f993fe62a0906e85cb0764172471183be1c427f9c5d91fe53fbe2ec8fee9fb707847fc4fbd83c64092402c1e11fb51ef60f087bc83eb07740fa421983be086210dc1df04350a060f082808bcf17542f345e38baa178a10bc1df042d08560ef82148427077c10944db88f6136a247c477091d14762eb851c893b11e424e428983c20a22141c1e105050a1e0f08286850b0784142451f8bae147a28dc5d70a3514862eb85208a47175c291432983c60ca2193c1e3064d0c960f183248ff3078c7de41b98bb206e20d9c5d9036506d62ec81b48f5f078480d46e782a605ea1cbd09b13ca1e3458f83972112256c8558b170c8e16842ea8b210d9e1b9c40287f90f5e2b0458d8543201142ae2ea85a90aa6178a854c03f09f9429e0c481bb82c210f42ec81baa14b10047e3c5d91f8d428e8308026a143065421d81b78bb206da84fcab90dc9426e4f2909b16394276033816ea1372c7c3c683970382295c0c481a107c62c8484cc5c90dda1b3c84050978d6204b284ac1490339424e2c8817ca123175c24a8592a11f05f40bf813f112941862ec9060a11b19cc281502f902e1ece3ea87b289df124427784a9205e1ec2842c0d301b2009a840c59910221bf2839c7ff0dc11f4e3e9845c8f5b200c3d6506f8d363f7a595c5271655206e40e85d110361c1282dc6f10ba2106c36a8704a00f17548404385870a1b443734fdf8bb203c47ef45e58baa179238ec00b0f961c727eec17902f605641d14fd18baa16ac2f247b5903a1ed263dc1e120b52b06323859d00da124429784aa957f176463d4abd8bb23f4255bce4d048a3f72408c6e506db0db44084ab58e8a1b921b6c8130ffd0dae1b5859106d9290637783ed0df9273e83986e0928705140ac85a702f9224e2ec90068f1b224c520878d139e070455e81bd128606fc55a8ab38baa1c34840478d8f1a2af42ea85ab0bca2acc3868ab495671e3455e85d50b56178c4498a4103864212558c65103391e362d3878c955f14940964895810a01e4013478d912629040e38ab50f1a0e6c0ac814502f9224e3c68abf0bb2062483c8161036a2ad4837840115662b042e886cf0de21c1440d881d0ffa224c4e785a1072a1b92449cab1157a17643c68161031206d42008ac10ba22afc3679079156a41bc55986f10e0a206c40e8799087a2abc44988950b56178c55b894306122aec1f19087871a1172841c38d0dc92ade2ec818903663fcc0698123208e05ea558c5d90f1a05840c49079156a06cc4498895039a073c4e789431fe6034c823819c8fe3061483f478d956e2afc55886d10fe229040a8878d07c60fe4559837f063610640c286ef20ff0d24836c3bd0f161e4640987908f1b1fc45208abf15621b443c689cf1f9a1ff440e881b1582413e376904e8f1b2ac43f88a4102a22afc56086ed084e413c41088030f1a41b48294789903a1e22836c18f1f9e2aca3f8c7f115813c3e18d8f0e8fe32adc55f8ab10da241b455e9083139e053c83f83f91566106c7e787f11f9941fe55b9083139e2afc55886d11f9a1ff440e881b20fe1004386846aa10706242ec81550b563f1c2f28461034141b637685d103122afc55886d12106273c0e5894320da1c14843881aa0db176483650838b922afc37685d10bb22ac436881551f8e1004382881b103a203c55d83e30df92aee0c490528fe31fc43c44ab9a0b21ff23dfc81d0f7e15fa2f0c5d50aa616a42f0479b8f3a1e6a55bcab5156e29040df81c3038e273c4a18abd0b5617542ac85e2956f2ac455a85d921062af484489430392273c2d581550bc63fbc06185250a8615342a98ac115762ae455b85d10dda124426690570a16422e41187bb8ff21eea844c55918dd421e40e87fd1f9942162ac8942a107176455a8893112a07340e789cf128605547f98fef01a6169c82383a302f93f3e368837f1f9d42062ac85e6a0ff174455f86d10dda1c12825cfeb209541f6215907b87f2119a83cc18920c9412e21b83dd07be0c84825507781ca009a83ac5470a4141ce2bd84aaa0e317642178fd0a0df10e47e8506d880210940db80df155d41ae1a4906990061e323a1c7d110061d0a644c141004d1f4e644881a813f1f543e9409d813a003404f43e98dde0fa437e506786fa0d22832c5d9086605840da5063831206827f9c15f1fe541860c980d30365417e1f88c82a0b7199c1425059903a206a82bc5d10daa103c3825053828a067a827c5d10daa109c382504b84fe182a824c6d5081e3f82823c143027a009a81cc81310210cfe18d833ea05f204c3d5500d86360ef2803c43902c23f427f0c5d10dda320c3828fbf9022204c40f4caf82aa05f2656cfe110211d3e3ea874e99431f4c3ea8806991320743cc4c838dda1bf263dc1551fa131be2ea900883d300e40f44c578b4a159a3aec4850acd190e039875d10161c8a320c6430c82164a454c1df0c8622a2623c1df07460d742c98643188d2f363008605026e0ca23a2c80700131f543a24007800e2f3465890090e1d))) (q (q (ReplayFast.packedGroup 6 0x44e2822c6cf208946762e385dca33717e48ccc6090d95465e35d85150d654656020856ca32701040228566a323063c0d0518f8d86112a83bd16b20ea3f1c0c481b70292057c83b518d8d9618a42b3518b8dda1b9455c8702a313163c0af851d230f135c013475d8b4a1d72332c66509b543260a481a4a1471a2424884cd21461c2a842d16b210931ae63581671b290f7e1ef90c907b1461632881a0a10b4214264d16b037206dc0af84c8a307035406d8026a30306340c5917f810e01ec013517d8dde1bf28bdc54b025916d637c80b50b6945e60489166a2ef17d419251758a8e45ce0708128a2e31f243ad516f8a96130a8b6c9bf038a24728a2c091228945ae0c8815b036945a61fa91658cf245928b3c557025904e60c88138a0db06141f686ef20d94596372836d0e01458e0c4819ea2c31934039915f8e521f928aec1910b89456e1828d0aa16b057c85a515981be06da836c31b083241b47e744a98f5212a28abc0f1036d3f3e0a88fcea21f12ec8875155863610641f68f16a2a7063c1fc819ea2a30ff41624fcf88323f3a8a7c5c9221116ee2dd8816a29b345414b8e8aa2970a8c71b514991561cc28a3c6790dfd451632b8557098537961f69098852b37948a282951d060ab467b5145851a0a8c1508cfc852b0a5414b8d0a9bcb37946fa8cd50536377a6f2d14519a60a9c6f2514585220a3c66d5143851a0a8c6815141808244fe315903ea27b28f455581bd136544ee071812aa2731b5450444bba0d2208482d44b1897612c42c95137955a070451f513583b20a340f45133852a0a8474651179c6e445c7c2481b90361772898ca0714e606f44be512f950228540de8988a2431b3c3688980a23f448488f512d9e1a04346c2512b86da320a84fc6ed213e1c12894c09f0bb9449e3728ca10bb9449636786d11415448e36786d116e5448689089cb038a28ea890c1cb037a2aa288fc927127e07044d8511d801e0a122f3c5430bcd446e0c7911987f2068288bc3311e65445613a83dea22711942f251118a9a179a887c41b1f9d0cfe1f6833ea21b170c0cf510b9f9a2ae482d510990222902835c6d520d620823c0c7810ee9441e244814918ad44161ea867a9037206c3e651038aa2049a880c00f012d43fe05580268bf702ac2fd50fd8c6217ba87dc66d05da0a1287cc6f1083e1c1287bc5370a722c8a87ac20d004d43ce36786e4a1e340a423f50ef846a3b62876c7a70eb543ae312848e8327064c07381b2a1d312742c950e7818e229a872c6ef0f85438e2d590e18a9a178a86fc6d50aff15fc41050dd877a1e563ca8818a1b71b0436550c582ae02621cbc397028a431286cc37f0dc9435e24a851aa1ab055c0bd45b58b6a13c2869c4cd0f8543462a884fea19f170427f50038922400a866c0dd004d431e07280eb004d1e7602e879c870b191c1c249cf80da191c4e74b21811a05e258fc15520c23fcc8234b1d86421b2258dc6d521612c660aa8fee962f1c3c7ac4a578b2205fa4f2c15502fd256e02b825c914b0e4c3724397872e256c4f281cb163a22941cb895b13ca072c58e8a570b2a167c2f18553162d295e4f2839712b606f452b818903962c748558b17163e31bc2a6854316322c6c24884cd16421bb436783930dca1ff43da90590a16431c38250cb829e0df40b750c98d8e1fe2863c0c3080206da286c50d104543160ce81a52187063c1ff50c180a6025a85fc57d0dc91a4e2da870289ab182c26a86930a3514363dd850ca17b1bb43678702a17300ec04b45179fce145c26d4b0989a613f2453c4910a15200e0b18802872f0e5c58488a58a4a31ba1cbc397163a2c2429288a5114e42e458b852d16363226096807b010e322285dc6ed0df142e61cb8b090a4a4206048812c99131944094819d01ae3222584d0810ab22c22851d08b0a112c264f28b1d0382295c5848b1e8f131e247e74b098312166c45288a70b9217743e8909520ea1f2c0a090a31f9a2c2285bc50f21161c1a3e2c7c51fdd42d60ad8026a1671b3c858c6ed0e0906560d98195087d428e7f98161214542be314848ea10331bc45288a7163a420452b81891fe641d484a8141004e034c09450ad80ce04b284dc4cd0a15423e3098fbaa10307044f250758312067209cc15b02711f16061850a8e3b1c743e250458de21c127f4c0451fd1400e26685089fe3010c2474fd7840a0daa7eac4f70b89002e00587309fa71d6439a80c0903b00ec01f85669027058c406c0590b25202e020856a9007057401348018b4e423a3fdc5c921011fde2ec8fd48fe707847eb41ef853e07ba3f5c5d720e907a630c81e88bf707842fd44838c2a120a3f3c2291fe11f6e11890028fab076482241fd83ae07f23cec1df1fa50c7e0ed831e8403075c10041ff83ae07fa138c1d904e109ce0ec827284df0764137447f88e211fa240c4710901142e2e7850a8bbb17342ee47058ba21c120d6c5d303591c1e2e887068e071744381470b8ba21c2a288c5cf0a21143e2e7850e8a13173c284450d8b9e14323cac79d0f2916ee3ea85ba8e2f1f5438b400b8ff6002a393c7fb0e4d1c4e40687128f4320343d04755901a1d523ebc80d0fd515fe401857e8f97200c400478590061e123e0c8130f811ec640987b08f07204c3c147c3903a1f0a3c7c81d0f1d1e5e3cb87f68f931e5c3f347a78f2e) (ReplayFast.packedGroup 6 0x12dc0bd52838e0a1bc41f2831b0dd3207c3c883bc80ef154c2f1407580ea000403b46e38dc615cc37452818d9e172c1f88fe0a1cb061487251c198be49ec8e090aea4ff0e740bf527d82ae02040bd527b828a15a293cc43b157949de36784151fc149d629989c30a4a14a44e380e30d363fb2939c161087a3f1a2c1c917038626e21f3c30b07ce11722a2c5450bc6160c2c3851d0b8206ca938c403081229da937d26f0386071c492526f9392073c489520f81b601ec0924bdb83be2f6a80ec2b12039423e115908ea3171b3c8c5478b86361e2a906c40f241d302e605920c9c170a4470551dd84764772936c15b0365415e376905698170b1c60540e789ae039a0f4c1d503d1120e01a8482a4d7055483851878b46159a382c6f108121b3c38245218a42147c24c91868a1314b424885088a2f1714056851690231b3c4088c82a4b311dc30385f724b13cde79c8d2309d23cda8acc18922b1380e0c48e02a12f425c130526988ee11ec2a884fca4cf1abc09647018b961c04932c3e30349498e81c8c82a4c3168c2b2525f88ee497630385f70b46496292dc4770c0e17dc2d392598d96159292bc6f70b8949568e292538f9e492e81c8a4098a3314442581bd10e131460e081c510591f9e628924b0fce376c11a8c6687a30f442e252518c3e3a641528e808c3f0a3414c8ed4857f187c15f4c5f8b4e317a927cd091a4e0a4c67d524d8aae0252925cc5118fa37ec1118e4ca493070443a46fb838a20f22dcc0d709ae14721ddc205086e0dca1dcc3bb0b720ee22d8c6fb0b621c028e4c0ab0cda4722583c42708422c1a923c53517291a660e2891e8d2b1a6434a860aa48b44f4921c1c5038224a2920c1c512e903f6006800f01f948fe0e089d69e27013c78947db83ae1f6a5e4c05701292f1e5e38bc8a47b06fc0e389eaa4772ff41558c0ca4730d54222523786aa48d631d8214a46708dc151878ca4631754387522f8c42095c01e81f4a42f094490b522d882a102453e51158e521d625f0c29123a52f3e2df85bd22292f1e5e38bcf046a2f825e3c237178d48ae31f82188ef31de418a4c018862119a5e4cbdd179208f4600522980ae014c17f50f584ee43d2913c941080e2632904d209152148862108b5c83df18540f752178c76015c10c52058cbe09c2605c5d917be302c214841f14f1302e2ec8a91083a2df25e3c243178d2fae31f821497bf48145ef4b4d88522df2063cb4d018e25b25f4c65d0cf52f7e2ec8bdf168e10545324bdf8bb2101c2048a6c97b718ec90b4bcb98162f6c5e58bfd044208e45f44bdb981608745ee8bdf044e08fc5ed9221178d2f2e10e821f046608d45f5922117952fa610e8c0b17d248845e4522580ae085a911c0570425488602b921f8c76085a5f6d21f24422f6c11b8beca44308ac10f8be0a43f2f74600822517d14876080804b00e1486e20a840f081229ba90cd149016d485e10b801d0c15485639a80b6a427108457452118812293a907c427083629e2906c5d9167e299c2108b52a41701348fa520988322df2903c63f042d0d161a281fea40b17642098411080a2a12901c04d04054806253864ca3df0bb48f751ff8cc209c28fec6310c9947ee02782e723e947e620a8ae09e23001478851f782da01c28fac635040147ce05391cca3e319848e551ef8bae19b431f869ca3db02ac40251eba0b21c1a8f4c64d23cf1f243b351e5922a292c4db81cb125524568f281c1038a24528f2c9d9037a253a8f1c0a7059a472e8e5830ea3c32b7452281c113a9477e31f87109ddb045c8e94ebd80ba03f2605cebd18162ff411b8bde9d7b3af4600823b17b93af6119824117c10b8e75e8eed1d160b8c7844f919c223d3c11b8ed69d7b3af47c882cf1d493af616582d91d79477611b823d18e9476e05582eb0509476601a847f205202e28ebc02d1f754756031805d0a39407630b91d1203a19ea8e9c0a5239947460198fbaa39f12dc81d51cd8cc20b3c18991cb8f0209c2847c04f211d47261798284a38f0c4c22a80baa11f18cc789c2d306263c4682e8200987b17a461e4e0b814a0b241384e03886a45626e2c6890e0d36d6248852d0a1536366c68db51c160cd47884daf86760cbc6f84d8d9b1a36bc19d8e029b1b0cb41978d8c9b7736ec19d832f1c0936ee70783351e25039e0738fe28b2f0a2c6d28dbb1b8a0aec6c68ccb006608dc84741318b2e14b42ee40a9826202a401351c58b2e470e2e485dc8ae3208c41287bb013e14242b885dca383169c042814702f546fe0a2819c9beb342c6fa82b11dc5187e1628282897300fc30f84b9091d46f648d81c5137946ee15b91a2a3730e441bf839313a5469e8d38a3b06fa2dc28d3c37f0726281a62fc1450acd314e20c8f1c98a3314c11b822b04863142629cc53047a089462f4c53a34e314a8dbce01055a345a8dacdff055a34528d9c03b013546c644f831b114544be897916da2da072c0e08932a35f3b2c76c832f065a3c346d591411c0138be6728e2f055637fa8d6ce0119ce0aac71851ab8f5e19b43de85c4a3533a9c77782911a8101fe045807f004d469e1188dd49f9f2e2c18d8b708f1706147e784190f1546968d28cd7051a341a8d2c297052237c26f0ccf91cfe0a8c6f051a38c4e07c23c5c78b0f220ee23cec63f0f3946868a48fbaa33f168c2f25139a24a)) (q (ReplayFast.packedGroup 6 0x171c25f909f10be2174408918b0dca1004214814902820fd4343880713e6278c04f919d21ea14a48b680e31425198e1bb85990b8e04ec26e83e307fa119470b8817102a027c3c287cb233a14941a086e30c8a1ae435d86630d0a188c78692331ab5275606b90cc87bb07041ee91d50dda1b3c2cc85c7097e45b423384011e6e206c1c885250a6627548408c56a3ab166443c887724864b440a48547230a037409443dd8b32171c1f183fd1c2e203c40b9059013e4674292852907ba42cc210842922da284c4f9916981c604a270bca411eb6278a1eec5c707ba04ec1c889ef259227660f388150f0a0d021eec59913de490c4ee8f5b25a2205c2a3809f025a4674048853318ad0eee0d483bb140e28f425f8a1507f2063c21592a713b2052493889eb204219e41fa81e71c2a385c31183dc897f172c95643bb897e06a213ec3bb040a15941b5825d064218b413e869505f944ee13a92b09eb719e41fa85b0897f446c25f47958be21c7a26fc62b0e3d12fe2e591690b9634b489d813b0f2a12fc600839906ee10c42e5814d0b4204ec26f8f5b0842462c46988d10d0e05240a0918501b643d27adc5a1171a2bdc52083ed102e205400487850f9605bc95783409a5b2d7c9568b72897f12fc89e84df86ee172c0a685a102763cdc5b98b8d073229041f684df15ee205c40a846306aa00243c28e6902de088c1a044df8b96174c0c286ef148244241f6880f0af234b47af87c30ac6137c7ad513da27a10842148b44a27b2e3420e8b58897f119c2238467080216841c984bf07da2e3479bc6cf213d12fe1c9846f0b96168479d88110ac6243c4868f37029246142b086af0d56475424b84be8f2b1e541f692cca27704ec1f183fd0f2b172c0a685a10ba60e4c4088b8d0f2a061488486ef148215e440788170f860024266816f178644f4033913aa55340ac95452dd9d3e3a341508deea31b41b450a41a9835246344e492db22a62a0296dc39325b316842e583ed10222aaa8c6c1a9231a28f42e592ad22a628528c6c1a90b42174c2e5918d035606941f183f9072620445c681850dde2904884880f0af21f0c26584cd1786151c3ca92d78d36038c28f4795830a2d6420e8794a3ab0e4c2e585a10ba62e345da890f121a06143778a412212203c40a85790f861f2c26584cd0dc62f0c32286470a8e461457b91d500f60e6413052cd87ea2c42963c5d7092a32928c6c5cb22a645a689792ad227944a68c685688f2b1bbc2e58b310f2a2d6285dc209004d29ee0778026835306a436890bb14f60dfc2cc85c7035645a44dc4a7b8356454c53d50bb835207040d586d10b32171c86c87fd20b2413c1bf916913dd42462998537124129ee2e38fcd0ffa1ffc82c90390e02416c85d4701950a4b0c53041a98b32171c0d4870114f6270c29985dd0f9e40e40d5915313724b0c4df4a7b8e0206a42cc85c722a629ec29985dd0f9e40e40d58a4121762a1253dca7b15320fb41c988108e0306a40e085990b8e454c62b85330bba1f3c81c8701148219e40d589e298af171c50792ad1459256e31583dc890f256c13141ab87fa06920d4c1a9035626f442a85990b8e441c2d2902b18ae121c36592c70aae454c8489129137d4b1e2e38913258e14dc4df9265a4a61772894ca412252271a0d5c1a90356441c2d2902b18ae11dc24392cd22a6155c2cc85c70d9642441c9926525ab171c5428aa725a744a452052cda056315c24392c70b32171c1c992c10d9e4b2e884916ca4cb499440841ab8726454c53785990b8e44243678a7683534b2c96681c1220e16948158c5722a611dc24385570b32171c2e686cb21224b4436786ed255a284c26685290bba206c3e681ab03521ed43e185770a154b462e392c9147244a640b85292251424636b860921214b3e1fa8e16a59b454c0e089fd0b8e29044079059257e282a965c5c7257640ac62b8487258e45b492192ada55a2902964ca4114314b1e1fc818f08560f7285dd0bb14a91e5696183ef04ce1e52962c41f10354b0e37792bc8c1719fc305495b92b6025a960c1cb12814aee0e292ba8f2b1e541df52bf8842411287ac30321ea0c0295ec3ef228d42ee33c90baa577070448d52b98cf202d427852b781c23fba86cc6d121b14ad602b8098a123125484885b910054ace31586caa5630f641a782fca55f08f437152ad901e108482c90b28f63172c52045b5a0721ec42e586790b694aae0a281a487bb436c365832107b94aa681d856c84ff169c93d427d83c209fc13e8210a54f0e6483e43bb8b0a161c1dd52a5828a4a3c40e817aa4e3063c1fd81a096c310342038b60a437486c9388a84a5470fc437e52a1801a003c079529f8282052401346e18dc24a761b686f8a5371b443678b68a53306340d05297850e17cc81f529588f2164a949ca0d14f206f44c146e7952228940de8998827f169c09f86e6a5234a4478186ad1e0d4a4635886af1dfd4a3e62f85a7215e49ea77acf451eaa13a46954e859d0a0aac1488eaa9d0b3bd414f8e84a1271614849513b8a8e44ea946cca31f1a08f470e528b831a135c0595289999a33141528cc89e6b078c0ef83709db73b6c22b845b1dcd3b6e76c84591e79114679a845708a2116c76d4f35a5123b3c22c8f34a513114c2268ecca4e3101c93852878b5a05ec0be809307454a162d68c5f028a) (ReplayFast.packedGroup 6 0x16d43db881f209e27fc3708a1f144a13cc50d46e18a6a133487344f38a6a0e5c2da87ab0ffe19e405a86ed0d9e16742e583f510221b844e784f306ee19144eb847d234e08148c3914504b9428e373891f13ea28943738a1b0a6a1b3c37684292146287c96ac54318dd4b4637392c3897e2892958c3510b254a4e2d1856883f311e40fc5277a07216c2373c1bf0dcd3fee33985b08dcf3fec373919093cf172c40846e787263fec1fd8397211216840d386e70b9619e437686cf13cd499e39787249ff706fc7fd51a78a861a6c35a518b851a38627fdc5cb034e422494992ad0dcd2f3e37686ef16f912c67fd87f2886f1b441c186e486cb172c96143638fb60134321406580ca009a06ec0dd06c6281c0498a21081a4a0451e4363a53a03748d381bf0b42024c5b286d10dca1ffc81c8f5b24e20e5a06ec09301ba28842e583f124ee28f206ec1bf0126499c06e929c860710dc18140dd8b42024c06e8f371755037604984010b9616843878bab0d9e1bb48c588110852279c34383e307ea2d3c339839704ea2f3c1ec82fd25621acc35b8365040a083c1b18f590c3a12c432c40659006082403d80dd09320192966c805219606342e252cba5962de420a8b8ca597101c2108baaa5930fc41f68b78a583161c92c52af9c6e374c19a8f32a53b024c94e83f1255d31962f88c64a577200c85d52afa53a172c93b81bf14794a765bc84bf1755499e1c683931441437686e8a408257499c1604093825648cc04952758bfe181c36d9294a4af181c301847b24ad499623d84d7208d48ce3868fd0a3ab05641b951b986e60dac36b8328a2cf023c8b3507da20e49f45584093825613748dc812b0b4e05148ea80929a5b2f9c5ec83351811024e2e584dd0256024c62f85a724f618a40a29153251e40ec95292ab0d9600fc0ac85fd02f241f4696865908be4a340d451b9828a169c8dc91d5a20e49f462f85a724f618a40a2925b15631b2c3048ab0a373051462f928f255600fc23281788127051462f839f02f2024c01f928ea33b010438f518d85de3f6a8a2c041069544ee2f985f50ded44960998328890f121c0418262a2270a8c69a4ab58b422ad486650f5842608540308640a1cb12dc40e848ea19b16840a6816ea19702c414450bb892e3292856c7af0b894276333828684b701ec104825aa10307740f082bca0fb41f4210841916e541f65c6842716bd412e2c2858706e1083610683749c2f144c2e24dbb87260dfc5054db787fa1c342374db18b0a161c1b74d8f8b0e16141b88f3521751b0636086f6989b17cc6264a0587fa4642500c6c10dee17cc86d49fd80a602524f4c6d10d9e2b624ecc36b06e6057419446f9a2260692279c5cb09e640bc37c495b9b7636dc6c7832d1b61245637786ed1719223e2c085c490df1b0c959456d8c4618942b6431d834e0c72095c1a7025621ae386919e8777174c87241a9a0da2b72095c1a9063a04ac1dd4807899a14a434485710e11198e02980d5253d04ae095911b0cc51c0681c8f5a8cc716642e38663137e1b441bf91088cc71b442e387010276198a33bc6670505198e2cc8fcd100e027c004919d21961494856412b8256446c2cc85c7137e273433189130a6e4992331c6cf0b32171c520880f102e416404f90f9233a49d44dd412ba23604ac33186cf0b32171c33b46638dda1b3c2cc85c707263cdc88487fb0dca279c20083e307ea201c33984670292295404f8399058a467431e871f09c6139c3158d44825704ac33147018b320e4c965467794de19d61c991088cc7171c2cc839322122a12095c12b25810f760e58930825715f42cc85c702760f74448888f150a0e4c52092d5102e151c0048149230a05bc06e806702550f7609d83fd072615f42cc85c70e024b5440b85470012427409643bb93920eec1c386d1068616842e591091f9a2a043fe87ff07f2063c82c9039155642cc7ad8425080229741ef8a68877729cc1dd813b08560fe4953846714960ddc331927114b90eee4e492db15010c761dd83dd063917be294919c87bb0f740e085990bde1956213837f1e6d17be368837f0dca1ffc81c92711eb627ba1eec3dd20da45b21eec1c10b32171c0a886d107ba109c82786ed103e209440d90390e9e149470b812907fa030c0d6818303410f760e0906d14310c7618e83ba8697189c81f431d82a21b441a185cb07ba21ac437918d147a109c82786ed103e208481c87cb20d2469c84f86e306920d2c37c859d063a18cc33b86750bde1f7c326821d03f608ac1d389f7085a3b3a1eec3dd1f9a1ff43ff90592072413c7ad927116610f7636883870b420f74213909e87bb41b45c643bb83520eec1ee81c10caa4aea1efc27507bd195632a8a0b0dda44941fc85990b8e245423384011e6e206c8dc85250a6614a45008a05228a195c04884950abe131a48ac37721320fd493889e08cab27f425f8a0a87bb06a41dd81c1122a0f7213ec27d0caa194c825427d840a09f44ad825c922b04ec4ec891520f9279e94e86e4922b1b3c1bb839908560fe42cc8f370dca42648c58429100e0fd4343809f233a149429985370a52279c48a913b1231279e93889df13ce27a40718fec922b071448a891718af0e4433149d9827641f41bb839913ba198c93889ee8cc70fd44ec8f5a87bb07041ee83770732198c8ea86cf0b32)))) (q (q (q (ReplayFast.packedGroup 6 0x70450e40d781ae122c06b916704fa12fc06b8baf24fa152c13e84bf01ae0e6c1cf8b6d15de0e143fe9059209e2ef22a5c07704fa035c25f8b9d11c2238c86a427d84fa122c06b45218856119a13ec0d722ce09f406b927d0b920e7c1cd837718be09fc947903b0c52319400680850cb2086409687e70a4a27a4372427d81ae09f4245cc5f04fe496c86a848b23310c761c8852084fb035c13e80d700ee17242cc8c5f04fe169c83e90af238249f4042815906ee04b429285dd0dca1f3c368903914822d720f3c6670f79035e03b81e7031e035c18e911914410c760f3818f2232079c0c7807701ae12fc5ce81a107c60e4c0ce88e311c2154409d812d0252019c02990cd253e1d0426990391ff6434206bc1e7223607040f3807724f6063c18e8a1d03420f8c2a890950282218c43085c9025a04a42a5805314364a7c26980d725d2191c50f431d8276218c43085c90b32063c84a814124e20e5c7ad8817102a027c3e585dd21b21494299852913fe286c50f84950b72019462b89d683cf15ec2b6831d145e15442bd856d142a0c74517886d10e2079c096812900a61cfc0d0819d07fa27ac029886d10e2198c94f89f7161202ac20e82670ac63afc2308ea48e7f170485486508adb079c2bd831d0e7e216c2b6454b8a9612148bd807d1612009a42dc141029217242a89269025a04a4029885b14824ab440b809f120a2172509c5c121a124162428b0910ee4a7a42ec8770aa204b40948053236649a46448a2d026228e242dd2690aa2172442e8027230a2c2426980d707c612148688a13141e19cc323d08d026115b60ce818b031a1704934875d0aa24344323812d0ada006c0f180130c12217404d86cb20da15a46c7885a918b17040d046478c8e2026096805302511cfe2e48a11255a28ca2bdc1c1063a4a6c2bd88c48e4318f428045af8ce6493c14f82ab1d0115ee09d83930aa249a4096812900ce030c02990cd156a1cfc3a087210af61b3c3da903910121b8c3228b8d07da29042d885af0ce6434435a84d309a21a1c94f85111209231618e81e703824a6c0ce818b031a1704934875d0aa24344096812909fa15b40298b17091a400404d860911a21b2c8368569118a363e1cc8d8ea5370e4c2d08b83177a38262108f36962f048c02986478b82194424684fc83cf0c7403b81e71442287403b886310c2191c1c88b168c8f01dc50685c9148220543e5880f0dde0fb443188610ff61b8c2bc83bb09964a7450d8647162f4a6c4eb41e780ee0c740e092c907262e7447188e125360ea457292bb02922c5c3b5868307fe0e5c0f38e08962f4aec2a885030ac62c5a95dc55125754a762a5848509f90c7618e8077253a4b0c506529d83824a72974c67321a14b9e094812d01aa014c01343858b3a0e12972c55102594b8e2a78c6ea5bf40b433d52778bee009a8b7c411166912262a88488a13f1544094453f89a214fc27f508da4ee1f3a244c19d230204b2023c489103a464c02350038a4e400a3d6c18f20a5148632386e280ef423403b838d0a42070c0e392df0f5a427c410859d0f961b8c322916f134a267c970c48518bd45be2ce925b25c245bc47790d4a2df1214047916ea5c341f45d752df838e070c84680770a422ef44d9890d121e4352846d2df07e201dc0d381c7037e49bc51e87ad213e207c2ce9039145216c4242854b21194b7e03b8521038e06fc517407780ee4b6e2a68c6e80ef422429092db0b5601dc0e189a91336167484f52db838606fc491509f871a427a86ad1bf0b4e051462f818d03161234013889521a94b462a88502a57706740d285c121354a96371836d0b614a6e2a8812d010e01ec32881a1033a4a7c269909aa24f441c95d929ea1370ffc558c68309fd1eae2e486e58b32449a2e9c275058115be2ba87aa8a43071c29040dd8a52426a049c0dd097e16ac0a284dd18be178c2b4862921ca05ec0ac817906ee14840498ab1237e06940c1818f07c6174c2a1929b0b962f3c37e880f102a1f2c372856f0b3a1f0c2668b92956316ac0a284dd18be178c2b4862921ca11dc88385ab02f6055c558527d98be4a3c0a2803f02f1148629092a501ba12fc2d585e30ab246fc0c7927d038641b44c652a581ba12fc2d585e30aa613740ac92a4a443109c910527d8386260284fc6cf082a427a6b6cd17190204046b6527b831e0672891c5ad028a441c93e8c5f08ee448a8d3c39115c9451e1fd81a4a24719448df43f38b960fcc8a350e78b960fa225fc0dd21ce12fc891907d98be169c0a2927b24b618a483e51238a422ed2873c0dd0b3a12fc1c690e7234e448c37287ff207209f45c685cb20bd469e24f815909ba2eaa873c49f01261c3c06e81a709ba0eac2038c5f0b4e051493d8bab207618a436581590d8642fe22090a39e3a370419a8e1c9757169c95244bf812603745d584bf16f209f60c791be81bb024c13e80dc939f1d843984811840a097a2dac67109b509f613e81c30b691eb620a90b28f571f2c85f45b584fa1b9c84489290a431054940427da15609f2279c52b0a1509f637390892146247c9688a0d09e60fec51286cf143614d42ce818f10c2218c0cf81490282148450f86e10f721eec3e587ad10461b944e790b3209e0ddc4eb840104fa27fa290c1410292150c34d852101de03a494f44f38dce289450d8535072e) (ReplayFast.packedGroup 6 0x1e4a531c89516a5103649a80931321102e206840b14de1014531440b8806102c5324c43a05202fa581c109020630d2580c4a523b11036203840c896713a48ec449d853e377a02cc4b300b2127257fcc43022232f2528cb3f14ce106459b41af835e385a4aacb0112aa2c0c4ef49558b56438457f85e30bca1564386895514a20e5a31cc02d240618e47dd44b1831e0f342584c47a1ea0d6c62347038c2e0ac48e8468d85aa1a32286c6890192143438150e58e1a178286ec70d22211d362bb92be897712ec1a446e986361ba482d474ba0b615de40f85c9249515c634484cd0ae23712288c74b0e9a1f043dd85770a2143162078f369fbb018c10b4f138da2302a6c6c6ef06360fb486e4af98b56178a17dc2fb0d7110e621c901a95e705847e3485b903a216a578c16103692bb6142842d050d2b36175863b0e2122762c3835b113909ce052865f04e522a63418502913b22a410c80610b2506560ca84448f4b18d410f8f128ecf491c4ca46f9856e48ba2f3c17103491306017911500e507e63b38771015308040028270810316b40fc80270102130203ec12d025206840d2808900fa02a22aac3fd20c5153e38685e68a8b10d48ab43278a8a254419389db03922b9c37c886b15e9151637c8af5064e276c3d28ae70aaa2bb40df8a4d0a8a2bcc2a78af10a4e133424885590bc62be42c386ed1fde3f1c06180df0802142c44e8acc8a9f1be457a832713b61e9457381bf149a15547f981890a9e06748d9812c913b422c6e247a58df22acc57a46f98b920c9c4ed81cb12a2070452681cd15ce380c566907915ae227444d86f907c60ff41fc878d15be1bbc18d841704ce0ee43c7880f257a3f8c57846f9864e276c0e08a4d039625447f9889d11364612314c5c924a51236925881e864f0c9c970889b113a435462f848d028a169c314817d218a05e2314c89b113a0c9c86a8951260605142d383a3195e29340e286f915e90c9e13f8c5f0c5205142d387a515ea3f449828c6f21ca05ec0ac8155064e2b5c5268fdd24de118c232915515bd1e9644e889b0f4a0564981930112a11e9613f81450b4e226c56b87a5074649bc6578adf149a0c6c20c81c512a2448c8e08327034a119422f8f1c8f4b317c31e8af104fe18a40a285a702fa05e493e8153011e43943d289510a6e3632982c27f18be18a40a285a702f243946375303a5fe29348b181c315cd4c062d3912321aa470297fc14520e949be0a291528b07160c0e481bf125936e66dc833b066a3c526dccdb9065a36ca34cc223046a394a19ec397039207344b14333a4de270434c8a2086634bfc1988d910666381a198c33d066236ca97fce191b7e0cd478d52fd993e12947b652fb801e4bea956c42d25594bee055916ea5f3234c463890b20da222a88ad11503d14bde36887aa978f43d410a863b178d4bd60558288a5e71dac1619020a4ef077493b871ea5e33bbc735822b0452087c7c68ca31c3a4bbe01e81f6a5db02ac140518d8d860c92558c18502a210640d644d189a214f45584fe3a23617640c48ff320c6380c0ce929f07fa034c2698fe325761712080c04b005604040394cdb99b60b148c682bc99b701043b5871f058617cc05582ef05110ab61568cda868b089c1a252eb8cde0a1a828c5d9031241420a1c1430349458e1cd8942995f406c8b1845f195d03ce28d851f093203ca974c23723a1444e02782d3040137d602b824901350abe6f98e0d0456375a0dbc189036d0ab615782ad0542444a156c2af1a260ab46fa42af855e0ac41528d0a99b74ba466d8cd5056637d266dc2a919b54ba66fe8ce1054e3852874c64121d14b2600e801b0032003407791830ab54b0e224838d1f894aee3378282a55b0fdc233529d9ba63d6419d8e36a233062488c454581c21512936c61b0cb11c26384908b0a21486e30e8c650cb14626008800f078e0ad414386010651453e252847e960b0adc1a5421b86460c9400c85fd04352c0e844895515fb467c38681c9072d294658281c913be11248a78a5102aa2bf49408b0295fb10042048abd15f9453e1cb8077160519c63388284981716648a74ab99572415a5c4cb890842101c5d34b8996ee10545c4473f8e7e486a58ec6d716392f7e5ef8c0a8323064493650cb8ce2432a8c2d0c92309056e0ad918889df149c277500d8832403294dc6b909f61aca8fcc6830a01466635886ab0a0545ee341854909fd45be161876b0579336e1558cdaa1a318843cf50cd8dda1bfa854cb09253d42368c18126a0fb0e4c1bf89fea0573d142528f50a003161c1ba4b5d883a2d727fdc42921653fae2e48a4089e319e42784fd985363a326c7c5c90dfd32266f78e31053e339a641c5c91905315e268851e96c332b437f430b86160c343c6420f841e0bf253dc48d0acd03a60748a7a8a973fac2e24495892a152a5a9d18302492ad655a881e969317040ce4b179fb206b2403c5c7100d2bbe0a2817894af161452b4ab58f220efa4f4c5331691275e1c9839113ad241625880af05090c0e1028302881b10348b7486d862641740fe485d880e47e242dc567215e15a23f5c09315dd1d0631e82c4828f010481040478b5a051c023473f882a2d82323c093144d16e6114920a8af74a7c815456d8082137a2a5c0e30d361faa25fc6250c46159206bd08901ad0e1620e8b5284fb)) (q (ReplayFast.packedGroup 6 0x169446d813124f222e2279c89324e910ee23b8c5f09e610ec8ac87a889e7073c92c85a50b0e11dc62f84f320a21bac2f785990bee1b3c2e488071176429440d48078262201c420926911d9220692d85ef24be22a42fb485190a22202454c88b10aa17242cc88a90bba1f443e588910d9e2292467c7ff2072417a464c1bf10bd23060e6885e917f10b483d4851839a21522f7d25b24be242c43a801511aa07040e6888d11ce025e21792c11f8d005604b80150bee17bc48588bf111a496c43a885120f2232437792691c0623fc46084170ae2244245fc0970bde242c92d924890a3072c42845ef802a48cc04b8875002a025c3868903200e17ba425c6cf0b321bc49624097a4be025c92d884b117e142e04988fc812f16642ed925b109617dc0e08c51012e142a45fd26918a1212e92d884a915314c4294883124d2221a431c1cb1115212e48188550b4200542fb884b1062072c92f888a909749a444385cb15664b4c445482d84aa46723d4c1cd039e20b23ccc8cf10e100565ab80148c5338c46ab82971d75005692f80148bdf21440de888c8a1749a4433401590c617dc00a88f511e2166447c8705104a027c2f788ed24d2073c42044f3839a21e204bc6290bdd00562fb8097002912ae74f8ee705263e0204bc52d0b92495200ac01511fa49a404b43e78aa222a204bc8fd1216218c42584ab012e2cf43cc40979096242c011801d07ce22fc07b8405012e0e0c463815903863fbc44543e791ba242c487840909e6231c1c1809787ce025a279c43d203512ae0e48870812f2d044574015921617dc248886308ee1374293850b1096156c2558015094a025c0858ef0812f212c2fb84cd12162d6427940158bee13742ad8527002a007492d8097000d12ae293859d09222d6c25587a9167b416459e4b5b909611dc0358c5f10e1142e29384cd1216124406b888b25823fbc061850b16b31eec4118b3d8e0a243a46ec1c3111520f659e883c90c7240c46e883d11ce22040e2886311c52376473890311b92d5e2d292589687461c8a0926091bb035c44046fd8dfa40e483948638bb6024c46e81bd0a9a2be44314b4188ee11ec8fc4b3d8396218a59dcfc7264a3fba483c19b0b89240e1d589018c06181c46fc6f720a1233e0e4884a90d3053c86f905a8bef11dc92e925b10d217dc46f81cd120122262d385668bef497c48085f708ee317c92c88690b0e070483888888bef233c30385f70d96240c23b926112020fb4483839324b621a2483c9032132241a59cc25725dd2cd62de85928d23199c8ed468f8d1e17b4348460b8d02182a57dc2b5078e4a5a4f8c11b063125ae12984de916b197c70548b198ee1d2e0868c448867342466c828d19f5056e435815b085e10d4219896b168a072c28489f2886714242198435116a22c44f8874b13f522c60ad84351162056c21984350802072c8338968916b10cc21a8b3d16b22d5c88589f69163072c4b9415b886a056c5598b57086a056c5598b59116210cc59e8401116716841c38f36916310d428489fb085e27cc21989f108020fb4246c6f120b61ba440f85b32495056e284842f086a10040ad85c9116227cc4fd848d163522c621a842f02b622c45a3837d16b522c60ad84011636209404f86d50dda166c2e4881b0a4a10d42179067116e22d47f19173168217bc5a1415b8a1210cc21a89f10b3610bc59a88b3116217240c48ff3230a42547f183fd16722bec0ad8cad06c9056e45988b10bba17bc292815b16752d6e7898b5aa2ef075c31a8762917b45dc38f48bb917614b445e415ba56e03840ad532d807a026a995c41b20cf1b54833532990461eec801422184423b4a833d05b104241a40a7831b20cd4a0e2079282a64f024c4b2532581be10fa991c15524f143de07890a09d43070c1cb4d7d837a27b26b2cd65059a0b5c7504d659afa0b2c6b250e9a32644fa6b9ce5b1ae60b7c74b47158e2a43a24aed0f712be14cc4ae418183020f8283fc15120fd4c860518e16a63f17f436c832906dd3fde0178ff6a63b06f452e531b9cb608dc7224beb86aa2faa98cc43520ed41fe18d818507da41fa595c5fd0cb11fc618d87f096472c8c2968b2a96472c9c2948b22a62f27bc0e08a60a62b06fc4f651d587820c92079c0f301f1295e52b91d4a627169c2b251e9846218cc252861523d21f6a101c04d0c6608c41015311896e4a3c04b530f82e20ea2986c03f21d54c2e272811513354c266268684a60f4514954530389ca266a95ed2bd177a4c0c51981c918de15644d4530380ee4bfc55052bd80ee2a840c481cd237e28ca876c619090243b40f450b9a17206728cac04523294ae685a8592a4a70234092450f892214bc28752479f7e1c1a85bc689216d1a4e26692b88a1305142d38cae826304c434487cd0f6a41643498508a3cf14bc45351c185563262403c413100d455e801850b05b6100422e45718b8e14a42b8514f83122c7c0ce5115a1aa448c947470b883e1a24378870aa223231428050f583c6077c1b54ff78c22453a70bc111016d02a631a866105c202a26efc20123ce192a6c6c05d05d6084a65ec7af0cce402c1434ac1865a3cb23c9c65f014a02fc81e827089e33d6c05a902f09e11e2620c8d8c8adf3fdc56043bd8dde0fc41c6831b0da20ef42d992a32212203c2ba8788877b1b441de907f0ade) (ReplayFast.packedGroup 6 0xaac73f4cd59d16340c666c2ab1d7130361498d54980b3014148829f1b4d30166648293199923b67269189207d16be2d788ec97fb43a42b24bfb851a0a8c68242979c023a3414b8d16893b377c5fd82b109392fee66a829919ed2f769288bdc97c733941488dec97bb378c1498e0e97a32f745f18bd096c336e45b08d9097c72f8c1528c05065a30325f1cbfd065a2fea5eed23b1b422f8c1558bdc9b430cb41588c0498a72984587831b18a536266c48da11b460cd47604da186760cb46d04d899be636bc6c44cdd99ba343274ccce71c020a446f7423b847637ca741c2ab1c1d39362f985f5204a0a1a6ccc267083e3662725d1af1d360a446954e31849640da711c03d204134f619283230c02007c143461f8c3e3a0262dc29119a130ce62d82a5055630ca62dcc5b054630fa66ecd3d054a337256cd1ad054a0a8c6ab4a4980d62922568c64124491436266850c8e4317043904acf808244942fa871e958b0dfc7874131a2d605840dc8131263e1c42561cad115862b1420d8ace95a32b4420f841715b12b46568842515c1021604281789c1b383411c823f1bf5383676982351c19381e06490b69bfb1a0c2a882c3219613fa6fcd0851beb062484a407f873e01fc0bc4deb82aa05ea0adc15b2011377e4758dfd1d120a5c68948f9865a38da199c33311f2377c0e581bd1519377e19981c911f12d761e188c98f7a42b2205c40b11922d7420b842314f12d765ae8a709bb73b5c764832d1bfd376636188b89baf49847f8929291f30ccc47c81cd037e24f247cc995038224d2179c2f300a6145409188f89bab185401a847e91f302ac07b472591f21c9211ec613047a3eea170c0a504460a5c170436380560d8a67dc24b0d25338631382bb0f3d1e06149810b059a0f243c0831299b33d8478d83b31d3d2d86709832f1c0d0df65b085dc867f0df419f4cd3840a0dd2663c04f0c660b4c6ef4cad8b4e44a23e9c7d31635319e17792ec98c30bac9764c458226030255cc2d515712fae0828bbf85b60c4a22ac45506252d6e30a8b5696b31cd408b80c096af1974274867a967b08ac48742f7848e0bda1a2c2d106892c76307867a95f709249124abf8bda382a55cc63503fd1e5e33089e50c621dc43cb868a956f48543b74a51859e47c24f2c2cf23fd275e167866104e21dbc39a901892d71e9c39b80c0929b09ec2dc47dd8b720b5411487dc83ef09540fb4911849a2f22487c6332225240e30982250c661932480c07311ff001405b45b985aa16e247ec2c7062514ee025810b00e50f6e23f83db0a7523e639780b8819f141c8fd87650e7a033a47ac4a309ca253432b899a91e30a3c69a429d85160a4c3cf8cc685370a6c4788cf7053a342a478c2b3053e3a0a14dcd131d120a6c77145af8b5e493c1488e9891db16bc76a48eb91d60a8c15582911bd523ae4738ce1051a3402473c293054a334a46ed03b0ada159246ac8d51741236e3ef87e104f61cbc8378001017d138e2718d471f2e139c7cd48d789464c2a271c4e31f4e13946ab44e389c613a46a648d5a57a2efa469c59d1e6d0f4e1e8835885c31984170920b208609c21e8c3d307a12336015811500e509b636b826c91970d7c17a821a886710cc4658df30522378a465c2a3052e3a02240c4a5090122762c8889c9193102c52848c78056487221bc5cb086d00e601c90ec91870dfc78948c185464ba21e4c293079122ee8c48afa85ef0bdc5f548b9869a475245bc03d1be922a61279236879f1afc1e748a5807a25aa0f3c2b903cd16d605885b48ce302c4338488186120c141cb4211a1ea0842438c66d2599121e0068486907316844524807871a275a37dc5c1237d1bce20a92208a1f422c28746db8de62c72349c2f923bd17fe30b8fba87930b340539204826f0f2409b8fbc855f0abc2ff8df90456388a2ffc225043e3be2157ce711c9608dc6ec423b9c1e0aac66c422d845a08ec55b8241047e319a11dc22d18c239141218e5a845b08b411d82290456322a11dc22d18ea08c4769422d844e08bc1168c7c844308ec11082af044e08bc6fd423b8bfe4c6c119823b1c9917fe6eb8dd50482376a110c21f044a08822fbc5d90b8917be333901080470784007802301561322279d091124a14d4514443b8c2e475a21bc52b0d250e0e00a931886b30bcc8f6413182c246e204bc31120ba07fa00ac0972236005204bc131012e497c4714097812e01dc2f741318bde025c06b81c70df5005604b801502620d640dac4770e1a06d44694359812e17bc06b80151196025c0e18838826300541ac8131012e234c4658fd111910d6600a81311196071c04b4131802a04c4469809708ee06d60e08c5f10bd04c65598097002a3f4441c81bd10bd025e44089011102025c92f81310bde06d443885a111c60d6446384371572243a1acc893110106d644085d902aa06d41ac85ab09e50d6644081b524d6055409885d90bde238c4878893157e231c93a84010706165479b41b5910204c400a88d30bfe05542ec85ab252a181c36d85e3031205542ec85ab252a008c00e81b5036610f41ac80f702462792098c8810876496c2f780150bee2d5c04b885f119a41e446186d1039620e40988e03116d04c62e4813111ad1bae368814f0f7d10ee44080150876232c92d88c0887717bc2fb843b11d61b3c2e492590b0e))) (q (q (ReplayFast.packedGroup 6 0x30747c082ab15ca3dcc4cd8f6d20763864162823508761d643aa87350eea02dc18980a1014a0b1c3f98e9e9337327c155802b022611f427486151336030497e87371ef60f543538b571f052b9669c8ee71f020aac08984e712ba266c16284a315c944ce2509132a27b03048168be8a267139430891d89603183c2748b00a217432487550ed89ce13947c0930d1ed9434e08e8ee6a10f139c2748f7320ff12dc7b64b659f060bcc6bd4ae5a0763db20e9d19103a5032606489c283f72d945a781fb15c90db61b692a283270e2c0c94bbb953a035c5dd505584f64152821d08f1cd13c4e2ab812883a7418c0e94c1b8be6467260cd10b1af52f0630891fc94931c14413879b210d1fae16a8e688ef34bf47bd466f8cde4bd2323c0df02510c36995897c83a7074c18640c98c8e28aa063c0c7138601b44db40c780d22922062c0c9018e03140658992819324d454580c914cd1d3e0de899686cb2ef40498bc4861b467c18692cb21a63d847e18fc91212242c220815926010c365468aab15523c4c7738edb20fe2a34199893d061a0e7452541d3a33e1d3c0e990ed1dce306460d846b08620d943bc87c1977a100c5b64779830a024c5e28b710de2416c2e5881f0f82132c2668df317810d963f5913283a72aa45558a9d15021d3c77382c7089211ac2009045103e40e482180ff03a61d441b28778a0873b9c49e87eb822e34e23a7d13d17ba3d842238ee708de0e6c1aa83990e9e39a48218af4864f1fac193513d97ba2a0454e8aab155241143d8c81f20721ec2821c22b043e08a47bd90431c3144ce4d880931349442e0868ee6a1eb28740498a22a1df249c0498922a1db2e0c0498b8aa1d3024c4d44b55a6562dc23a7c093177a2e0c5178b550de241140c2814d103e20943c8874f077e06b41668ee6a1bf199c865900b0511434e04980d7134a070c5ce50b7a16e024c88f50b7934a06f451750ad81262ea2852c9390392271284ac1bf038627cc4935093943a06f44c85091881224ca5c2c5cb2199101e8488ba1080e2e12848c41508422dd23ecd0cb0fb1422e1778f60a10b40f44f2507f81ae2a3454e845325011bde33786f6a0f7008c84e507396f6035c53c5071903a097a833c2291bb93a0e1518e82901707cc405902097972f2c74e4fbf9f7e2c6a82ec5a71fd243a4989458d884a2c6a256c4ad194915a62d3858d0ad114861fb85208e131bb43778b8e8adf107c6e2431d8ade0c72344c6890e1141460648522a0872ce464f503785623c1a67ec803258d25be76583351c010c2600a80e119f90c1e87582c482ff05fc4b78309060e253a819c6a9024d409637785bb148127c620492808d1b0aac4f844198832409231cc6350d19088e11186388dd31bc437449db8892276a817c60f17d1239e15588e689031844240423d805a08f26eac4e91ba917be15c85ee9183184c46047f188321fc2278c5cb09e14096377907e89630fec25841af8bae06ba374c41b0dd1406610e92f0891349a424446e782ca1b9a375c5a10dd5401e311930893e701dc48944d58db213522c6c6c31959152e209840913e513562c686d709a906660cc84d30a9531260828c4896873fa45a14d7f9dde04146bf4fdd8aa240ca453d1930581148e26688a688f311e423d85229f4f058c10483708a3700542a3851a914f149c4534f1388821cfc7b04f0f85da1a726e2c68926523712405cfe910153bc68bb875a9d9b297c5528dd7153d3b0600a91829d73173c869417f861a0c2456541578c9e457c03a407982ae01e40bf4e9d8b2619047ee4af1887a2bc2722c73d019938f67b0844f1e79383e15c86769c0b0a3c773419386f2281a076c19301da009a6f9c54725ad37c668b8cc3021e3532003c535000d37b601e82bc8a1f1c2c34480c90a1d378e7de8f8486fb172437783ed06f9148e29180148aef15dc8224403884206143788de2877b100c1de4de387da1ba26f0c40115e5375e21b902f07e50bd617a87108e2b0d9c1b487148263224c0984d738852032c85b48dda326237426f92a89acf17e48cd8dd69ac30884116803d0ed50b7e6b982df1ac638f48478e8085bf35846b382df1c89358616482cd1ac1276e403838b0712276a6efc1cd10ed335e4038fc485434b3c66b82a1054634da66bd1b51dc92b0666b8b2b054a2b0266bc32d1c5d23e647c8f329657335c6f882ab1c0917d62fa8b2a96430e7c59048f991f23d626dcd1a51bc136be2198ddb065a2f8a487c22b05a61e8c4874da7809a18cc8b04cfd88f633f2147c28f1d3e0a9c682428f85220a3c69c4da39b4639ac1658e429b470b241688ea69b431a5417e4239847232441198c80847308e48774d23a5ba348c8c58ee69a4744cc1478e008a3711e423d851b00292ca65948d231a120aa46934d2385660a9c76a4b299d9a348c1558f38964b1adc31b86ba96472c8c5968b290a662c9267ec4790a3a0052636cc6d236e0a841538ce698db34e470c82a31dcd1a5634d80150d292f76636913d14d2107c55548f1824e0d6435b429b85362f7467e829111e133f65ee8e9d054e34025eec2a905560a4c67e451d8a8e147230fcbdd0c3d365e01e834a98db44f45404c4ba18e132230fc61f1be523ae0ac8fd7040a46e41b981332125059e475816702d231b2475cc4b02da365a24ec8eb0939314e6298b149b23) (ReplayFast.packedGroup 6 0x3cf237cc63f0cda145434e46d397d216e481786151cd23dec7b68f850496011426f44699dce38f423483968cb3434c64f41d3993e3b9c0d184dd1c3200b411a86d31a7231b46f181131eda030427c87310e6a22ac3bd88c11ef6074c16cc69f1f05074e0898be11d3e30740e983131af60b1c16c86588da7327c7738e19046a00b40d184dd1f020a942ff87590e6a311469c423d805a486411e4649a06a2792259c615096517b67738e9f1a4647ca29dc2370592184c31989030fbe1f8413d8755040200047dd435d805e184429d915f23f90b961ae8592859f0b24319864d0f9207e20e9c10b177d068e69c82e5093e074c7b682cf0da612dc01f84b91ee63dec0d18b051d3e0294773811b0c9238148e68f830dca0c4c3bb87730fc640d413885eb0bda1932372c2cd059235ec73482490d251b4e0e98f6d059e068c0228ee7160a0a3c69c82e5059e074c7b681a3008a2c1474f80a5193e3b9c324811303ba00ac23b849f016e1cc4393807300923e142b190308c9308743b541a383a63db47c2856306621b0c80281a2887700ac99092670a750b3e0e98f6d05ca0b3c25b84b90d750b3e7c081d31eda11dc172849f1a72327c01582cf03ba01147738113055610ec6bd86491ee612d47bd82430c1e369c734805d20624a7c05582c31fd1192664f8d3905ca074c7b68f81059e3b9c155843b1af6044c316804503ba00ac23b849f09ce030439887270e3e3fa410e82c3119a02ac024929f206113061458fe88877074c7b6862d008a34e401582e5093e4c8439887270202087438f42cf993e00ac24f8e1905623b9c089823508761d6439a87291201074e1728d3909821e9c01e8ee711fa3e041a582e50982127c3d38d391dce23f47c086f9097a3dec308852508e2074c6218e9f03b202944b585c70d463e0c16786610c6227943cb876d0fc640548fe86490da609043724c438c4e199c15b86848df33b9c69c8f7302361be41458e05245e3dec35c91332392028c6bd46f989ca046c01a8afb018217ac308872d1ef640d437c87eb1d3d23f624f90870c2a375415586970eae2bec4b581050fde3dcc0528d7b11fa3a7a083c0a3020d1e9e2608d3905ca127c70c86190f4e3e047738c6d15f63dcc25e8f7b118208dc3ad87c91e212bee01a811b09ca43c40604107820e44ca4b5c035188611fa3d3ce19006a127c8438dd505621d5c3d387ef0e6e030405f80a501463a7c6bd88fd02323dca47ec4bd05e63dec8178f82898311f4172849f1a72327c773811309821a5c7c0896b1c0a43ac47e84c292d734e4172849f1dce327c08986971f02130401a896b15f63dec12186111fb61cc480980b71af6001405280731d3e1cac15b91c90f9247f47c14fdb84861f8c788d1fd16471a8c7c14afb9a720b94773849f193e13044b581130d2e1ab47c0496b893e327c08986971f0200d423e8f730986139406087310e5a409c81a847f0bd61fac74f88fd8cae46ea3f5c0a51c1609c473482c7059a18ec12587111af51a5e01a82ab09d225ac6ea44c19a723b9c08980351c3231b411a81e909821d6400292148c6f01040d24513822a13948ec42e59a723b9c47e82e51eda40ec01f84b91c3231b49478f7b006623043ac873520261a5c6bd8f7302464302172c8fd1dce34e431b8513007a0b941a5c28b06950b9601e8afb1ee61ab43518f7b1f062c8c3968735206a1dec08b82e51af6014c3f58b57824602623f5c21d04921fac18942e58c4e0b9416d8e9f06260adc10e81f4964718c401e8035202635ec0298123013208741248e6905aa045c05b8f1106252bee01a90ed0d2e1cc43969027206a2bec7bd8611094211fa57dc69f0df23e0c4cdce9f12bb02944f245138c6e34e401a88fd1dce074c2ed8c1d1c3231b430d87590eaa1cd43ba90130d2e35ec7b981230d5a1a8c2ad8f7b1f06144c11b811706262f8416382d91d3e19667ed83d11ec1186e70c81e91182087410f8f7b1cd2186c31d86588d2f046c87680c08c6f34e401a88fd1dce3e0415584e90c6e3dcc4ae899b1f02185477382ab006a074c2ed855b164635ec08290130e6e0f545ab8f830d4e1a5c34d8f7b15f6410a591c03d00a6465c12b809892bb34e47c084e91dce0aac01a82c512ba266e07f80c10e62409c241495d9f0213a477382ab022e257a31bcd391f0213a430a8ee7055600d447e81d30bb6046c89e80c11f061cc445590271baa12847bd8637167234e47738f810556386416281e91646087410f869b244a39a247ec95d1eda442c64f8ee712ba3db481d8e19046a31b423b88fd1a7200ac0898c1d1f020b1421d87590e6a404c05b8d7b0142029474f81a503c2010c0a091830fe525764ae8f73193e3b9c69c899b1f0243ae35686a31ef62b947c14de39a7200ac77381131c3231b411a8619234203024cdcf730056044c155861509d203043988737204e0f547fb8b571ef61a9c7c1495d955e23f67738d39193e044c0e98c1d133625747b986ad0d463dec7c1824317c23a7c5728f6d2076189470c8c6d1fe2230488681a30eaa063c3ba88fd21bd2b96121811317c23a7c333802b094a18448fe8da70fc21f9473487550e5223040808e191af60adc8ed495d9dce34e40898ae51eda40ec31290eb18da3fc4008895d228e378c1984ae589464c0a4cdcd39193e00ac773811303a6)) (q (ReplayFast.packedGroup 6 0x22c40e981091ad1197608591e280ab01544064315809a0c5231cc1f1204217cc88e461b8bb20cca30bc6171eca129c64946178942128c64b45ed869a10fa2f0c32d067636b227cc80713b60e3c51144f78c66184c325917123a113d6319864a8957436c2e2409b802e003c04d447f894a1a5a13cc279216911a6145828288ab3fa4888443b97122a2a1e8c5d925710e0685a8fee823f047c0898d3086bb19b431f8f0e866300f45e440c190060dc205ec0450a01000e05e80030181094607a82510e310c5e0a887f0862b00ac03942f7822634d216ccfd10bc2027216bc76101a1094602d80f4815340d405441d3823a1d2a0d1c2e91151065e0908f7081a30b548fa40bf893e123a05cc4a506b900de01b914923a100de01980368093068c26e8c1d1dce02e402481971ee602fc0e9803d0c4e03447bd8251051607d410e824904a639a416b8f6d09f234e4147811b239235ec59e82d304f61dcc18b8e3d05e20f4433b42d78c661844250864d0fbe1f8413d87a1167a11fc6bd8001239213d2128cee7032e3dcc0688f7b03a602fc02480b90346137469c811b04a23a7c37280a5017a1cb439a90350ef61f54189821d045609047348f3d00ae48ac17b834f19b10946313803d056e47240fa8d7b0492410a0e9cc6d1c323b9c0688f7b032e3dcc0d184dd05ad043e2f58e0a81a302fc34f8048817f012405c80bf0516365c63640bf832e3dcc7738f830346137405f8e9f1a72046c05280d113c902fe05f8049017200f458240d186621dba05fc1971ee63b9c0d184dd1c320b6470c81971ee63b9c7c180bf1af6043c06887a51cd103460cb8f731dce386405f8d7b021e3e0c05c863b242e094491280d10bda0c0411983551e7903467c18ee71af60b6c0cb8f730a0e043c0d184dd05d23d8469c80a3017a1cb439a87390f8e1dec068868f082a0c5205fc1971ee63b9c7c181a309ba02fc734821f05aa34e4019811b08aa030205fcf8301723b9c0d184dd017e3a7c69c803303a5065e05c8197009200f41a58049164601240cb8627017200f40d18d3909f63db401a84f71dce137460e81d31d3e199c15b81f5043a09241298e6908d20b541e8828718ce02846bd8105238d074e05289d6832f01240d18c6d1c3234e427d8f6d006a3b9c26e81d31ef6065c46041d38092068c6368d3909f63db401a80b91dce137425e861b032f2d643ac40bf84a22b32024c0b91dce068c26e8f81017e077401e83811ef6183c0248f731a72140c155811b08ee10ec7c181d31cd208ac319908f03f235ec74f805306b2065c0d0443b8c1e40bc89e87ef00060cc639a80bc83a73e0477382490d2618fc6bd922505da3a7c25581d280933e041c08f7b0c1e3b9c05f80b90346137469c82ab087601247c183311cd208ac31981f91d3e0bcc6bd85ff820a423a198c03d00ae09242a8809880933e040d180b9017e0e0469c843b1dce0aac7bd84dd0cba18c481787e90fde0f5413d90350f8e1cd43be83311cd208ac16a8b3d015218e455c868b06220c4c1008d7b1d3e141420780ff009202ac84580f6866300f40d184dd00ae092419880991af603fc05180bc887702e477388fd20fd0f4e1459020870302fc59c80b88663014c5ab42d99ef60b5e69c811b00663f4c46041f98cbe0b2488281f8817f3e0477380bf1ee6386415286170346137469c82c5023600cc060913d0e621cdc7c184ff11560f5426987030cf6087c32f8e6921f63a7a0e9c65f201e0f2205fcf811dce386415281a309ba34e4162803303a639a416b8f7b046e230480e87590cba197c39a8f831d3e02fc05090fa83a700cc77382a50c2e02e40d184dd043e17fc3a987590eb640d439a83d5116a074a16bc0b9097a386477382a500ae485c128878d04663cf41a781010661074e8098be916ca3a7a080c171236502e677381a309ba327c16b83d305160e047b9811f1a720a3c33380b91ef6090c25381011af647248ed8f831cd20b541b141018056028c39281008173327c77381d305ae0f4c14583811ee60a3c7188e6905b208a402681a31a7200ac08f84dd0b720b543af876504f61cbc39487730172233418b80a10146128c63d8d7b1eda0bbc80f82551c790e0659181a31a7213ec7b68ae507010f4e16b81d3193e3b9c0d184dd07a63dcc08f8d3900560304398872d0e6a1f8c3b08727206a1dec34686911ef6090c253864f0632233421d8075072a01346bd8f3d1cd21a9e12386928d230b5c0d181d31dce327c1e98d39005613747b9811f01821cc43b0872d206a1a7c346cd39193e3b9c7c185b91cd2266c7c18ee7193e3dcc08f82b70d2235ec0938c570a0e258227ac20105923a7a1e9c1a309ba13ec7b68d39005e044c0608731204e3fdc1c0c6ad1ef50b5e0e98c9f1dce068c26e8f811a7200ac155811301821cc439687370e6a1f8c3b090270e4e40d41ea877b07a63a7c16b8f730a0630f41c08f7b0c1e090c90043819a720aac01581a309ba044c060873707aa1cb439887e30ec2409c39387350ef640d41e98e9f05ae3dcc61e804509ea39a4026822924061a34038838103ee3cf227ac24b0c790f4e155865f0fd62c747bd42d789ba0aac3698f83022630743538f7b0c1e090c7fb8c3d06260c647b6864b09ea0b5c734911305a235ec1e98f6085af0b1c37c8d7b118e0b5c1ca8f6105ee) (ReplayFast.packedGroup 6 0x16ac004827f18be207425b854d215d160e844868d0b052036004801ba156006a346d0ab003a05548718baa803b42ac00490890037062400d801d2171006e0c490b90d1a003400d805307011ece3d9891e8fd7174443447c5939a024c51947b5a0fa3f123d9c393132d1ec61c98a8e8adf1bc42b747a58f4a2c0c57f47a5823a043408b8c308f2f108420f8a668eab1e945d6474f81560bac75e47258e4a045c08e8c3a8e97291c9098ada8e4b34340888c788df3229c08b811d186d103620689968de71bc455a4675a1262a22278c4f124122da22a5c36d13310c3e3bd830e86db0db449a44f18de613c22a1cccb066a3462286c3351e4513c69068a7089db285c03b89be8963105484840ed82c23cd407681b2886f257c993892c87e706fc3aa4395872a207a1dfc1c9137d0e5681c8b8480df06fc54f400980de1c340048395151e06241df91bf14450efe03780090e1a0e5454792db173e42ac5cb8bad0dda31bc2ac85430d5e265c5d2806b077e0fec5bd932b16ce49cc5798b51080237121dfc397168619e46198c7e872b01bc3868009175a0f8c1ca8a2315f242ac2a685590a862e5c5cf8997174a172c37092630f6d0e56037870d001231bc2ac874e801301bc38685db072a00245128af90a9a4bfc3d240098bb6168496d87a5174242ac0c485cb1732422463789990a4a150c0ce806b174e0e4c09d84cd09e20e5c1fd8b7d1482442440b857d001205ba1cac06f0e1a0e5457c854d25fe42ac36785db077a0fec9828bab06ee052c0ac83bf012629e48878a70877f2a245ba841916c50ef686191be872b1f1c367806f0e1a17541ca90ab03124b6c1f983bd07f6495c37683bf18de359c2928543086e12c427687b1216643e482d840115e62cda276cb770a1a2cfa258cb7517222e6c5a58491083e381a21bc6cf20ee100439243bf8b4226441df8982877b1c34037839525b60fcc0c490ab0baa0e5c1de85430d5e00541ff8b431ace067424e8141029212c41e18c4a87e742ac36783e3123e286c50e859d0b960fcc1cb83fb141a2904884880f06fe41644ff8de121650fce33c8b85101e205c82c87b3216610dc2008a1f0a861d2a1dec74b08021e9a1cac6cf00de1c342ed83bd07f64b6c3d185a1072a2a2453c83bf8b9619d21dec06f0e1a176c1f1839725b610341de8a890cf22e1440b87b3086e4b5454543bd8bb60e56049909286db10844c1406f80de0db41ca8af90ab226d40e192ff15590e56037836d0f2e1f1c4da436d80de42ac1b68af90a9a15642a192ff07c60e541fd83bd237e2eac0c1815903862a0c3748a74877b24fc4c584030fd625fa1cacaf90a4a1bb41ca81c31d990e564d689a712ca13342e583f30cf2205c3d984ed08fa317a1b6c7c706da42ac037870d072a31bc2a685430d5e072400a86ed134e26844d683bd07f6262c204932b1b8a25fc9398970877b21342ea896516860ffc406849c872b42ac37683e3124e28ac637854d0a8628c451b85cb1bae27b41fd8a17081237144fc9273209228221b6c06f0f8e1c62185c6ed0d9e0db4841406f877e06248df8395077e42ac386838d18de14942a685590a861abc35888d5077a0fec44983a50a962d0c18582631346259c4a9806f0df1152e4f78a391252133427843bd91aa0e341f183bd0b4207242e589a3131a26bc52091090922133440791210f6a05843e243bd8b960e3450c8a2d14720ef45208491099a282c407881924e62bcc3da879b22ae27ea1cac7c7077e42ac3868c6f0a9a150c35885df072a152c1fd889325860e94185cb4304c60c2c453cc75022234222a5c1c9002a17546b3854b114e0ddc40392c304c21c5457948a7a502229a2a5c40120ee152a453ca271422167445843958d9e0f8c1ca88932586229c2d088a90b96233c41c48a9a18a25e2453c9230fe2246a1cac3e3114e16841ca88a91163102479b48a98d9e261441c85cb2255229e48e89f11245203625883c320ed1f564e68755839225021dfd0ab0e1a176c1df875515f216ac292854d0ab2150c46a80931532250455384cd063a13c45278a6107f62a141de8a7702b249fa3aac3bf00ee1d543e389408eab0efc03b8754877f42ac38683e30d9e1f5457c85ab0a9a1abc3768077175646fc94781590306063c39f83ff21663f84453881f0b9609943c883bf14f91fc62e590488fd705645d547d58f8e160e03b86ed0d9e0f8c637854d0a8642942c183fb0faa07244f889be8fab27c4499458380ee42942c187d51bae07244e347d580ee0e344f9892d127216842e591648f8f156409647a78d9e1c9639290b28f4b2a440498ba08f4743d44e04797839228fa3aac1c913991d2e7e385870bc51c9641087cb10711c6638c81c90386272a38cc927037e24fa37cc3a9100e315464682b1186d01a637c806900da28aa37cc9a100de249a348d0ef1225185e30b86908dcb3f1c19942e586b60b92369c1cd15c519de33b85330a522e4a240c02f090113265a589e9169d09e601e812c832b0784264819504f210fa09ac13506451a467b78c95094a3d8a347c03d0e3d02d605a915a8543188c150468d802e4402345c01106450a0e21584310505047e345868d1dbe047c64a468d822a046c63b468b9a16047c61c4677972a149c5d144bd849612f401e92b48cdb1aec17986b283a70b543d185b88213))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeec1fe9063018d0e9e4b489b2818f0e9c1cd9131074e0ff41ee80c7155622cc20083de818f0f741c381bd24e2031a1eec3a70736272493883f6874f0e9c1ee841687bf01a423343a787be07041c3859900d2072c4a083a71e6e4ab408443df8736108c1bf83df0831108e1cd89a2882f0e6c8de43bb8736447a1d3c8c313590e6e1fe92aa86cb0e441bd8b7085b31f641444109821224bc2128428841b26044a0842312e5050e29c91c48213109c214407d86ca2aaa034c3fd20c604240a181ab07fa420450280690342233c0d08183073232a40a09299219204ec559837700fa0fb40d48499041a29d484c8a76841b230c20b41a983520fdc1b287c116a906a61f681c1077644e43748c0b141101f603e82d880d304241068a050212050c5598069136d050e1fe9081035628141cf8143027a05c40d4916f024a04b4235835925f61abc28d8a630512306c8a842d994de2a0c368887e835306ac1fe8a0502e212c2084c06903520e641fe8a0506ee0e6c2a7870d0bca0b642358595080210c407c83a70a1e0fb4084450f941e25421d3cadf1e6e2b821cdc06903520e6c1cc83a707fa1d0419343a78bb647920d4ca0506ee06a41cf83a7083221ac24ccaa915562a042ba8a728833176c511912e874f06a41cf8a05074e21ac1fb81bd13f50e9e1bb916d0382266a15fc5f303da0afa0d4c069140a0e9c91981a9149a292c52188c3148906a620c8ad503522bd220cc1c50f6901a6034821d083208361fe9081035628148649299028206848b785bf0b82170c106915121be10c46f9846b002a1abc97343bb8b9206143778a3f10f228cc7f58c0b101e15e475c83bb219246140a08a39099612644ea851c80fb27740e08a171432217c50886cf0f561494299807c883301a410e83a707fa42040d5821d140a050c09e817122de049409684b125f636341ac846b0a361ac453187e718360a221fbca15147a100c50340c7838226cc4c4841912f901a64e9821d07fa28143a0850f06ee26f41cd80c707da01a44358aa880d3087485b90e50e1a0b6403440c787ee087432c83ed0d22439438682d9018e327a348c9c925b22a7232cc21d0d221c3416c83ed0cb11a460de89e887ef087434883f71362439438682d907da01a60348c9e87ef16841fb86cf1e6e442421085cb127126f6287821d06ee0e9c9198a2716e22aa47e789bd1789289e91987c114e615d455547c181261f024fdc9fb1361143e1bb850f0736288e4cd81cb1336176c88f81c11bca25024cdc5db1336447c0e28de51399266e4938de51251143e10e8377074e143c4cd81c514ea2ab41f686e90306414a4cdc97f127e100c4da450f8b921664511850f1335288e0e285990b9244848844a13942e26fc50a809321ba28424e9c86b140a274c1cd912e93a708741fe8a050e8227744e9924114dd27765c58a8101262e0a4e9c37713a626b64c58933135a26324e9c9d30a6e071497b8a8293a7071453e47418d061d0488849b7a3c226dc4e981c115aa4cac57b49d394864cac52749b793a626dc20189dc8bbb17242cd85dc841b05041cc863d09be467493b8acf0aca17cc0b18585051210c41064a0f925638244a94417874e0c6c1f68a1308c6455478b888d082e45fc5a98a6a90ff2a0443f87ab117b45fc557407d80fa283a3c4c1850f111a2e34588bc862f1bc436a831694273c6c6548dbe867f04ec19f43b19e3a0ec475344198daa10622bac41b221e15d479b49fb931224f4836897c93e7010c183469993f627cc34c90668f8b1f1451f4a0b9dde328c0898d4093f727cc62e821f18d127ce64086991c0127c66f6916e93d328ec4e48093145d25a64d885a11e6d084e10a82130bfa3fd2193c32714950f760e083dc885325a4214893093cf27340e2892893af1b3c41c49bd82a2109c835904e935b166432a49a7a4462f1a1fbd0e912810f7e2cc818f07ee26f44e68f37084a454c20083df1375268e2cc8655248526868e08c769337230c53b48f58a6647123dac949128e230c4a844b199b60492183d03b060d0afe34082be86db12c41b644f7844a13da27cc21d09f1144e2518512807f00fc988453b851a14ea14ec2ab0539178696187b4866f0cdc2f040b9848602e2475c2ab16b50cc61248330913b162c44e48e78516392a0ccc0210331045608a88f4846308c46d346f5873a23aa0c0c6f503010a7614e88e692e308746b0436384620d8a4b5d14317c525861158cc692bf03c400a90c692030a5484e82ac91fb14cc4c748cf8d06284a2dbc5b723cd1fde0e387f6919b073c4d148b18a6e212a346c2ab0d1922a656c91ad206e345a14bc29717f63a623cbc4090f2d229e68282b11bdd1fde0e689be8e87078487f87f68bbb05bc3a185dc90d314e429b8b908c3f0e943da861e909b0e94961861e903306f44c7454d9a2e153478347d59892310239fcca7188213a465b454d89d23bda004c009233d143e367910889e31cfc278401d9a823e2c08d8eee80371b3c2874009a112153496d87d5003a1c3400485db00361e8a3ead08902ca007438680090bb60f8c00d92db081a1d540de8a8f0f622a242d089e68e8b053c2d0816f0b071d1486c401d8a9a422400e8583212a1f52037c06f1461160e8448582901b09dc945468d856237da2d5c159073a05f22c1c54d101a1c642c1854d95f2) (ReplayFast.packedGroup 6 0x4240e08a5f0d9e2954172c393181508be0a58109039607041048397125a0624832911905ca255a0a1c209072e4a64084818920ca3fcc0cf8309253e4464451932b113d042608489ed0286052c0848209072e446c3a689e28287042442b885904120e5c0a589b90312419498c89e113be446421289e30aee27b2084c209072e052c284916324de04240e28a5314aa416c40f88252072027c1178a5b25c2050c52c422f8296171c520410998be11dc104839724de458c0a285a7045e2c1c084889f12ae43548918b2111ba0cdc3c6410984120e5c9379163045e2c1c0a8833f12b206144ac905b104241a436a814504fe41748c6831b0dd20d241f18108867f1b54104839724de458c0a28c5f16421e3480f83372362228c1bd84ba866f05145908c5f08ee09fc2d390d52246445493e885b2192119422f921b251908be62f847704120e5c93791630a1205142d3887b14a6295449690d50836448c88a93011642237493e90c9026a119422f90a28413052c22481cd039e071c19b8209045d0cde19f885910ae26e448b889307fe0cda19fcc5f02b211dc19f887b260224b219fc89307fe2aea117ca5313c2227c450914f12ad082682b881f2072052c2e4905e8297052c104822e864f0ddc233422f829608bc1cb8b33036a27b41938a5f0312419488c833d961a4cac5894327864e052c0da8d7c864f052c117839715660c9c0a5800920c610da193c14b045e43741cb422f829608bc193833d12ca156457c9314867b070c193c22f14be06ac0a542e5a656256215fc009232108be104814a82df00240d0414b857e2cbc0a58a5d247a0e5c88d8b1113d616841c98e091661052e17282bf13d60e4c83a822f00ce04ec2d0814b02c205bc2c18b0a845f22b4457822f12c641d47f9929f01a60492172cfc708020afc4f587a716610afe97f8b2f14ba08bc06b8962845f0b941cb822f03120afc19382e501fe22b4457833d13d62c640aa9009018610fc07280eb01e2411c5968b2f16620afc58883271616416c41187bb05ca0e5c94392830b6e2c9a193c2bf16220b941cb8b3108120c9c52e818915e22cbc4aa8705071a2204413879b07ca1172193cea105cb0afc58882e513d60c9c5858b2f0b4241b486c8a5d0ffe41d43c1833e864f0b944f5907926390b96172850914b90b9615f8b11165e41b48b18b0a857f446c1cb822f057e27ac991895511022cc40c79009080210e4585839706f20fc43e942bf81fe0cf488c931c845f070c52e420d88421bcc82242098356168c8708c6f0412176c2ac843684130024955820915fa06ac4dc420980ee21ac1cb41b580124aaa0d5c00920c506a6426861e82bb08bc27a413d80c60b92060c6d90bfa0dcc1b883c12249026e21886f480fb0acc78340699fd24b42032cfe917f9006e00d83fd21020fdc1fe801b00d2119c200908108de06ac032809b07be030460092a7073637f403e89e9253205043d3890b230a45fc104909681830ff400d806908ce4204032809b07be49c497c8447241e4612032c3fd003642041fb927107fa006c0348467080242040d5839b013604f460080c10dda05740d4859b07ba29ac44690c9253205046fe8065153e15c455241a9939615dc4df415d81821bb403483fd0036026c1cd81ab08ce11bc938813d1802100484081c121924a640a08dfd02ba21d44fc8a3100ca15c451b415d8dda172400d85990d9e15dc0da88bd10350306938809b00360ff4034839b0356119c09e8c01057e42040ae81c1150a2ab444880c1230a3f9424d8fa682bb172400d81ab07fa420443c8a3f143216645208817013e4a640a088bd238504f64629081088e483c6f980152309026e1ef801b00d2026c0ae83fd035622fc70187411802119c8408cdb096200ec4ee832706ca04f424c8185035105761ef809b003601a41fe846f035622fc70187411802119c66d813b096200ec200812900ce27c429285570d5e0ba44f991510ada04f42b2820d0b2a1c2489b85c9103615f489c86d502ba1772106c59923861f3482c90b31b760e3c4db413d83560ff409e820c87bf01a46db409b803601a41cd83fd0356119c2aa83df0a42336c789809a87ef0c2419b43df80d20ff42339271088d0e3e72e8ed7043e08a41158e11191e2ce47a743398b36470a19bcff32309026e04d84b0841b006c034846724a60834092432b81c63b0204dc09b13e20a2433385f30d1e0b12106d08122de09dc17782f108f222520aec393071e2b5a084c33706720cac6c540c78212083200dc0691b6e031c8b1801b20f2447a074d2c702ba441c1ef80e910190f7e8838cfc81830e4c1f68f3a8037006c06383fd20f20f7c20080c100fa42cc41087cb22c6275c4f440c1818e41e400d83fd07be10ac0348c010802172406083f7038a072c4e289cd137622c44df43f787ee07044a0857712650fde48e83a78aee24a2060d163018d006e1fe81a10b8216fc0d2929924e2031c0348c0120f20f7c20083f722c61a0c2688b4121020b1488884ff058601042af852505121c545e680c10d9a105c20c83a7037a2aac54b8a691502006c55143a787260e9a20cca29147a284c51a89f70036249220bc59923861f343e890590f9642cc41c89e687ef0ff40d085c122f50f761c98f36818f01a46db80c6877735b43ea810b0226330a063c3fd20c6)) (q (ReplayFast.packedGroup 6 0x19c614592ea8cc70a2c95d44d189a2042232dccdb0211196614586708ca30a2c89f412b8256042231cc28b228918a693881088c3f0a2c94b460b851648ba304c28b2355165e2cb81088c0f0a2c8e44605851646ba301c28b234517ee14591408bf30a2c2fd45f785161e7a2eec28b203d16de14587ae8b570a2c32d45a185163f0215dc2bb021107ae0f581088b370a2c81f458385161ef215cc2b902110ade15b8108856b0ad4084427784ee04220f8c28b03e107d614581f485030a2c140457b8cfe04222bac683021115c61458684850f0a2c143428585160a12162c2c5021107b60f681088aab1a0408442bd857a0422231c28b0fe50ffe14583fe84eb09d408442c18742049412982c087bb337434683dc85a30954129824705163fa4024846307ea06948a091451ef232747728e671ebe3dac7bf82d123d101261fa804887cb0a441f240a984f602a2161c639058508360c2820c8a37004c28d4015802a37e2117c015045d03a600a80e88a9f00543a140ed802a03b20cac01503290f4600a83d0870300541c044d5802a135203fc01500fd09b600a826c8a8b00543054539802a42d2290c0152229147600a857a81030054040451b802a3f8a289c0152601143e00a908c8a1700548c04509802a449a27ac0150cc513ce00a929e8977005440144b1802a461224cc015163d122e00a880089130054823447b802a1942013c015004d115600a80130ac642a214cc62919120a64453439f8036004c670848923450cfe0d2914508a90cde36786ed07ea0cfa042c337073e021219bc48b066d11e600a90d4866f00542d3801b066e004c405822f04fe46fc8038c4d0f7a1272042c145002a0214009911488ef006c1c1833688df3bfc77082b31a210ac61588e2e88d7006c24e833686f70dec1c88b66833300540cc43858f2e0e145484459a47e291a22bc80713b62b9a223c11b17c110de7008ed9065a3b2a215cc1517ce0cb460444299f3e356c65d8fab1d7e1864052851288473394694832d1a3d106e5f38bd70546300a20bcdb91b1210cc196832f082d106671882fc882f361c1488cc4882713cc5174411853e345214ec41108260cbc14e8d948827364467c4411980a0a4c14f832f1a0d0d8e74282911dd6393c63f8eff05ba04441b143e59d123aac7518e3f18e23acc1f28d0086c712941b143df8b5e0fec19783de87fb3d4c6e7832f1e590fee7638d1d05223a4a1f5cdd1065e3cba1f2c117094a0b441b143df980a36721eece1b19ba0a8c77543bd96563b1c1518d1c86e70fe400d818900460dca1dcc5bf03390ac61dc82a305623c121dccd55054a34521cdcddb15823a0c69443979b5e36e21c7ce39055633a21c1c96b229a37fa1b9c7af25d617da1b2c0151fe6418494f41e185820422009c01306ca078447241e39f7e320a0f0c01306ca0dcc430839303c2176c0ee81e323361c3c474911707c642621b9c6090bf21b2c13f436586ca05140f083730616377a1b9c36503c205140e6887286cb07841b281cd0c1232b443b436583c20c2c0e68609195a21ca185c5c90b320c2a146c15906e908461f28a4883c3004c10888e1121a07840ee8021051a04241fd82c111a20d9434188fa86cb10249408908851b004c10881e103ba1c3c14b421180120082012c3f10fe100860f081dd21020a540844013802a18140128365051a119400980210bf21824230821103c207740ef81e307f20dcc35586a104ba25c417e889b11322b0c5628896851b006c19b86090bf21b2c0f081dd1e1a3afc1468e3686e7006c19b81e103ba12721b2c1e103ba006c14a8336869300540f090fe8587468c14d426787f604220c1d05b103e1e4420d801b066e0fac18d82c30772060c133815a85870fac3744015802a0b0c23b8c5f24be0d243cc88e2869311dc62f80150f5211dc62f8015058620f200ac3730586005423b8c5f24b2497c2c392b706c90b0e161925f07060dcc1a442c380360cdc23b85db18be49642d28383071e2194161926910ce23d438087ce871f0e0c92c858700360cdc1c787cf207211dc62f85db03820b0c00a9269256e3d6c443438fa4b216942c380150382072c1c78841256e22121c7d2590b0e005447a838f24d24adc443438f86e621121c1c6030c0e446446f4373802a11dc23d853d09f90d961a4836501ae21421b2d24911190a3e1478e048693242c285888a86130c2422c845b1e710c2677184571da90b0e628883110c62152147c28f1fb2345a14dc29b058604220a5c14b14ca2d1c20a8b3e8297052c2088b4c82972a142098a788213052c19b8397039e0c240848966866f0cdc1848109029641e44b38b0f039627bc9358364866f0c24084814b06e607144b3430982120d240a28c5f04fe169c82e8477061232bc8b1926f164246343c68383071e08bc89190d5066e49f4200846518a50e3e0a585c911461e2444f43838692051418485a7195e0dce0848a6086130d240a58397038e0ef418443498692042498b814a869304240a58349072e41e488c8b0f06cb2c544618b32869304240a581cd13dd0cf619581248613418c864887d10f64452117d0c9222908262d381450b55050e0c4854507050426117810904120e5c184818920ca050c1fc833d06121bb40a5814307c60424367833f87261fea184c3090412446c1cb43098296) (ReplayFast.packedGroup 6 0x10f45de8a2f26562db217dc3d1001214947ef80f116320724209419381c603a404480090aea26920c0c95f070103a6071808f004a02240e780e90aea24e2074c0e3011e022433983e30aea099c4c286ef1b1e203c82c92731352415c4bc40e3811e0094044801d0a4a004c07180e90a6e06047f690d71fbe03bc2e081cd122649940ce418181d214a429b808f004a0224292867307c624ec133845d24e60bec0c0897a81d3023c01280890a4a19cc00483e3003603a41e281890b96099c4c486ef0dfe203c82c84bf20ae2bc44be40e984ce006c004852b011e19cc1f180e907f62f0c2e58189219a203c82c905715e22dba074c0e3011e00940048ff915022aac20492811551038e04780250112007415c800901c603a429a852b152e2ec413380f116fe2ed41808b19087a28a49958b6a81d30224047800901c6009400e85250572006c1e2899f0a4e099c4d5898901e212fc1808b19087a0c3449240e3804a14dc2948533133a24dc0788b19039a2482047c0890012006c04780e30ece14dc47e40e3811e006c004801d0112155433980e3132a14ac5d18ff9215a2a32071c01b0a4a14dc29489931fda030c00d8ff9126a004c1f1826713061bbc6c7880f0e922ac44bb84d501d1023e00d8009011215d45ce899110d214c45cd8ff9038a2a22044c0090036023c04480e30aea2e72071c08f0112149400480250c8e15d454e4089803a149415c80e3025a004c914808908f604a427a819c81c7149400d808f01c600943238009152e149c8b483fa81c71494004801b01c645a433b40e3811e007429286730036038c34486b881c700241f186450cae2ea48d392a4811f064c29985290a4a191c004801b011e038c8b486770382459c50f40e395161254543408f8c8e00940e68129025a038c54a808f138d064e2928647003615d40c98a89039a27148b381291526038c2968a9a832715d400d802501ae2e7a00ec69b0d0e149433983e3003615d4133801d0326101c29b852913262e9c5e78b850c8e203c21d91ea880f064c29283e317362dd45d085310de226446c78647101e2a2482c84070e0d064e2928025032614a429884791352191c550447987c61bb46c7880f20b21c1c91684090c8e26120c9c3e308f22ee45c085c9032511e6012852507c614dc2e382fb08ba064e376819288bb29fc323898685f726bc3238aa6803b099c2ba86870ce600241f1801b0d3e1a8400e847917462e1c5e185cb122a064e204924721990076292800907c60f445de8b83173a191c3768409134a1c1c00e882705f610f43cd8df11632064c08d845c88f3002413386870a4a006c29584cd08f219dc5bc8995179e172c3238a8d030a4b2c09480c309a606b40a691671441134e2e7851088f3099c3398025097e1bb423c44bf80122aac32389b288f3009400483e3170a203c82c8707080210244c4915915011046096894487f70024551802517450f460048a9d004a2e721e2c009127a00944ca4395878e1c0213ec27d17390d962fd819c804b071c0124317840a0bfa012c077034e112400480251f850b7e1aa82fe804b0024009802516e205642898009034e3f2a160c5fb053109e603b8b8a804b09e41338379034e004c00483e305be0c5c0e381c3037e262450a8479004a0b0216fc009038e01dc5e2427988920ffc0c78077034e00248df8fc2841f004c15c820f0a8906c6626828683530524279838100be0f420c0c39520b504260c0870881c32d2428040df99aa104478240d99cfe0fec14f8d0681a7154409480df01a618f41f340d381be034c00880d90aa2177428140d98c4e07d42ba40d381be034c06c855103ba009c02283e70c06140a06fc1a90aa2037c35a825725c9037e2a881a900d2037c592801b25c61c3a06fc5510212037c070869c8213034c06c866b0cd204220d4c5750aa209e41a541958e1e0a3a084c5d922ba0774013804509f902ce30884a5046100560098015031246fc2698ff322ea17640d3819d06ca13cc2c381610362198c08485c5078a02cc28d814307fd02ce0098015031206741b281b11fe613cc0d3917509a637d48df858702c2198c08480b3003609dc0ca41098aae004c27980a101fe16d426c81a9097e006c09291b3043a1e6408481e1239e095c45b85e105be1ea439c8e811a123b540f78ed08e730c4c3b987750e721cbc3cf47a99ae235d465f81ef1ac51e7e0668001009e404c6764799843a006c35186af087e0bfc12685e11eae3a6c8e68ed8897f019425f849c83530fe413384bf00ca06a2331c013002a06240ce8365036204a225fc4bf0ae1146e2e280b3078a198a269c1891fe6004c2ec8551033a146c27980d309a602cc2e283cd21351a26004870e85871b5434442c180122eea084c2c102110a2e14582c28f230a2c47645198516146220cc28b08310cfe145833e81d303a4084478d85162402034c28b00d1019614580648f1327cc084401b80360422183c30702111e0e46781088ba7174c084428385160a0a0cac19502111d36145907a8e870a2c71147418516393238ac28b21a11c2614589048e030a2c69e46f58516232236cc28b16b91b461458cbc8d9b0a2c633469185163182346c28b213915162a28108828f0a2c0a343e787ce0422342c28b260d1a0e14590068d030a2c80841f3851607ca33fc28b15d9))) (q (q (ReplayFast.packedGroup 6 0xae400a8037008e064c2b1815504ce052a0aacee91a763e1c00e82de827f17642de85bf24720f845ef8c1e810300540408c65042d02062aa86cb00ae01742b18015057219cc2fe821506aa020435186af25223ec46a98eb707762f82040c575002a0ae409380811aca1e94208408189863be46888ef311ae31f2023c01505761aac31d8047180610dc786824f113a486c1e790bb042d011e009863b0a8a1aac35681930aaa15ec00a801b008e087410a9225042e1c44136800d002e0064031816301ca158c11c8013243602041d440e58db61b2459a8fef088603941b740478d56064c00a82bb0036011c47c8c2f049e311c072c1750751011e00d863b0d561ab40c980150026158c01f824f24360ea49128217008e04fc00b8080807f0c0401f8f24806f064c00a82b90576006c1708525006e1a7c35580e5043e05542b181a906030bfc1968d21003a3c8217fcf45003a34aa0d4c3cf0036064c2aa80130012436c2b0813904b205141d2812d0c360ccc4838161035202b47f74139803604e40c94155801223e473e81551f7205c412c82d515962b1c0e689d0843f039435581930576006c10f8233043a1a649878e5e81cb039417dc6ab03260aec00d821d086e4c3c34c40e58d561a7c0c982b91d1a394c7858f0d0152158c3a981e91ded00de1708193057203947628d111d0e0cb47808ed30ac63bcc30c84e5006e0aec087c01b021d039617081930576006c0728e5519e20cb473a8e5b0ac639b400e810f843a4c3c3f340e585c2064c15c821f05f6046c00e80e505920c4c3bb8773115640d4087401d8236139400e81e885f7087c0c982b919fe35442b18d43226a1d4c0548d4f0d42354a170c2fb05c235243578d5285f71ab43558efd1ce61aac34f86ad03260ae410f8fab1f523ac42b180a91f2e1d4c89a42e18ce60b849488ef885c30b8473886af1ced0b8615c821f05bf0b7c7d28eb70d46029408b91cd1f610b7e35786a11d5e3bb47d042198942184457d4213822602da0c9d0750036099c00a82bb00121c3c221817d0326428a107c0090e1e34b2103c0090e1e4aba0a5c14b070a1e5c202802514d9064e2298385029506461a7821282ab3ee475f8d5b1cfa0b8465d410f821e4742080c35506b61b92075cbdf0886308a073c6bf089502263629124802b15d400a403f865a3d2a00ed1490005005601f85550026005434a86c30d461a8434f801d058e0aec7d28e291a9a3bf411b80e6802b022401f82b9002a0d3c1a682fc802b00fc00a801b0202006c01f80eb0d860054004870f1f2a099c278410187821102075c089007e155415c80130036151445c8da1041e081c1d14089807e1554826803f003a0aec08086af0d420554099808906521fe41e0820e8113022415c81010d420aec00e86af02aa00fc00d923104ce03aa0aace271b920cec7a440eba452004c099803b01d6009a080c089007e007415c82bb00264a746178fab026600ec3519229004e099c89280eb8d8e32a448380ad06020d7c17f40e98aaa4132044c00900361c3c01f8555209a0aec004801b007e0054009929d026609fc0a4833d066500fe15d80890d5e03a45b08101007e022435682bb003603ac0aa417d92de36aa0aac01b074a040607480890d5e005415d801b04ce02340ac92851755023627890be807f022407486af05762d8400d81550d460ae4914808d007e317a046c123011a04041d141558d46005415c800900360ccc133812302aa0e84080c2df060103a60a2826701121a8c00a82b90012006c074922902020ccc0aac12306020c5c2204101807649348d940e981120054004801b01d20cca075c811075103a600980090aae049496480d509e5022e01d810102e24932044c01d0572022c07480890a860644075817d0ea61d6435090350e6a05546cd895d1b8d064676183351b4905f6044801d01d2150c04582b901d61d6439a8dcb02ab0cd474780a50e3503ae1f188c10a1a165a044c2bb003a00240448e2881d303ac2bd82670d82066c0458015003a002400d814502aa1ae4612851701d105560a2801505720aec009800900360ccc09584f50251022e00e82bb0d5638a4355801d01161aac34f801d057205546a68eb11dfa3ea40bdc11717c10556355801d1dfa0874355801d003608cc7a58139828a0ea2075c01d0012006c3878faa81d304a419940e7822e0c4c3bb88ab11823e8a072cea90ac63ad2071c2431c19005600a82bb0012006c07186ad0d5e099c939918d064632a409a916b03222cec46580f10ab64a1c07283a1253903961d2825c81c7005400e80a104ce49cc8c68faa81430024044c01b0e1d005600d8689002a03c407286650576006c2bd80e30112099c2ec9273074a0282044c0e501d6004c0aa9273091204e40be817b0112257a071c0f101ca19942ec858724f249cc05085a7074902865b088f90d82241a00ac01b214e2c641d2801b00121c3c15d88f9031206742b190a100360aec15c90a716323fbc0db815f0b22163c2c3801d0026002421b85e118ca06a400a8f4b1aee0284073810d0d461ab42ad82ff098a1e6410c408f9c52022e6e583351e49022604583a2803b0ae4004801b003a022404780e301d2064c2ba83d104ce2e0c17d8bb70a5e15ec5d7830d01d6039426d85550bb2062400984ab0a390c3600483011632) (ReplayFast.packedGroup 6 0xc840199018806f0074009803f0a8a1b1c36186c50d561a7c3568575002a0ae415d801b253a30bc09982670336241c654804708860d841af81b3006e02b433280ed0076010c2144047803a0aec3558013007e1514361929d003600541338ca9008e04c40a58f94808f0aec355801d002600fc2a286c3253a006c15c80150aea1ab434f8fab1e1a1554004821d0cae011c7f882ff08b60b8c264403f8d5600742aa80150576006c2fe86530d96099c01cd125064a4a741d4834d1f2a00ce80d814a803b00cc01c80590c7e1a7c35082bb003a00fc35180150af61a742828193011623e42b18e2d19ce38a4710811b094200d430880948073006c00482bb002a0074019803f0116064c2aa857b043a0184071806302c600e2031cc5904823152030c21d002618ec5ed921f246a1c44031806104da03942b08bca80b3002400d870f05760ae402c801d1bdd016600e82bb014238d415d801d0142338c0c98e330ac600fc15c86af0d56389402c8e2a8143007415d8009003602843878ce6814305ec01f409589ca0f6a045c377003a064c09d867307c60d043c288150b61016610c811b1bce474c70f403f803a0aec004801b0e1e3802019c03305760ae400e803f008f1aac34f8ce71bde38040bd8e34807f00cc17d80330d561a7c00e857505720aec6738def1c6a1a6408b80a513ca12e43b78e210e6a00d405b4033857600cc01f82208067007401982bb19be37ec08b82b91bd22f8471686a11c5500fe15d810f032500de7098ddd19ce37bc7008e35022e089c5f0403380660d0c322801d03260ae415d8009003600dc02381710fce00fa023c01b006e0ea410e80330686007415c82bb001200fe3878ddd19ce37bc70086330592045c82a81fe806f00cc322801d0576002400d822104ba00dc01f815908ad00fe0c9801306e2030436b85448067191400e81930576002400d803304ba00dc0a28cd6806f006c3878e1280670e8c1d2817104bd007615d801b003a191401f80470066097c1d183430066007402380370c26002400d870f1cfa18cc1118cba8067064c0a28033007e002400d81010749011e019803f032600ec0b88911003a011c01f819302e200cc01b85550aea0ae402c86a10116356c00e8633046e00fc01b82b9003623043a9827b074a0d0c75f82c903fd022e01b8e7c80b301647208cf31cf6029409c88c080b308dc0b8803b0c26006c02c81e923a235146818ff1093e14ea02cc6330ea61d6c13d87c9167a193424f83a521820d0c55c8d82808f00dc00e86130572011c7458d151e12394411280a90ea64742019c03f032601640238033043a025415c82bb0036022a04ac059006e3c32023c0370d423c32019c01d0c2601642ba8555032602542ab8ff1008e1d6439a803701fe0ae47458d15014a00cc05b4095803a191405086b881174c3c095405980b200dc0508d5a80b3007411b80ff006e184c15c8009003600cc8e887590e6a02dc052870f1d7d00fe15d8037014223e201cc70f11f100de05080370326158c00e861303aa0ae401f80470ea6112c35e80391d1a3bdc785866108e243f201cc5630d46016401c8ef680b33bdc2508efc807f31940738059006e064c2b1801d0c2619142bd801505720aec09e809501163e74351803f1d5a351c7cb824d014a046c11e8ca6827b3ab46a380a523a204e656489e481cf016401b801d0c26075400a82b908e207a43ad87c901ce18c48fe84a518ca112c35e87630cc231cc74a9225065a093474d40e7806e07a43ac875700b2064c2b1801d0c8a15ec00a82bb18ca025404580390902039c25086a3007e093465840e79e6232e4196824d1ead02562eb869d1851022e10b82150ac204f40aa40598012006c387844b0d7a0aec00e864500b2097400d803701ce064c2b18613057210dc01f86a3028a022c66b8e5f1e8a3a6c7ab847103d21984778408b802a006c1b8836b02c2022a02cc00900361c3c073819305760074322813904be05c42aa90db012a31942b08037003605c41d288130c8a004c133890709e6135c00d83a50af6005415c80090d3a1ae402c859302c20d5c0a583331f263a9c7778d4101fe2f8204ac01b074a00542ec858b06ea022e1338442810339ac27b8d40808f07a48e88d0e806f039c0c98563003a191400a82b90576006c10e8237044a00dc72482210fce2fb471c8ceb0ac205c401d80a50742204c0458095055e03fc8994037846e087400d80370ac2311c4d385bd0b7e0d541f08bdf17fd00de10e816323b900760c9801505720aec00d8037008e007410e8081027e058c7068c8b046631f20b1cc65244904fe09f8561188d0206040821d1e023e446138235188e32cc0b983a8803b00dc023801d02c63e8c3578fb282c700dc023801d1aa23c0415c8eb502362f847d786a11f6502061968f28803b00dc02381930572158c040801d065a346c78f8ec51d22058c05281e90d461d4c3248f26803b3b4c7a18d251d2e07a4052801d0ea63d1c81a86a313ca3d320b1cf231a363c7c00e8ec482ab004c030805704c615843208e9d0d7e1512040c037008e064c00a82b90026006c040813f02aa018c030820b0a8a1afc2b0859282ab006c00a803702c605541aa8267087d058e2bd82670d81055600d82b9002a00dc023813f0326004c0aa81b7120e02b427941558036)) (q (ReplayFast.packedGroup 6 0x58c0bf893282c7053c4ba842702c505fe80d840102c7053c4ba80f107c6078a0adc81f2072320a09cc0f102ca07344c181390035053e0ad814f130603c4185898a82b7053c078815b02c61b3c172416381e207344cb415b829e0544078800907c64bfc4a18fc906ee42620a8c0f1124e0c2c48f414fa0f2006c8b180f10272053c21081c10aee249a0a7c0f112260cdc49f413981e2247419b898a81e3002409c892501e20fe44ca83c5112625f4207814e81e3002409c892501e226241ff932b12fa41e449e8421029f1e9c4d841398012169c0a2813907f232bc4c4893d0806458c4be4139828a41d41e240f180120f8c00d8267132a262420480f1091a25f2078c00900360f140c48267131226542048af113621e9c09c8925041205fa065c1850e16032c58b40dd909e214c36781630b32053c41d80f101ba17342ae847322c620d40a88717104a49bc82d8836829f03740e3816281e303740b181c1105503760b1814f1076076406e883710a603c4423882f08e611d480d8b1908724c8c20080c3106a0b0c41940dd829e20ec0b185c902b620ac0c180f1108e058c417847308ea2c6406180dd1b6a210c970883e83071edc81c83e882b7053c0fc883a829f20bc42781630b32056c0a7885282b7058c83c8835031217342ae847302b620ac37587fd1f9903c64298163109e166441781890aba11cc0c1883301e22c640dd882b106a1fac87b88368307213c0b18599105e053c185883a829f058c2ae847320f220d40c1814f1055060e83c883524d6060c41b414f829e173436a84250afe2c6a0fcc1cd02c507660e6882a82c7213c4248163035620ba0b1c16300ee20ea0b1c86b1091042e16683c90216012c722876e82430484333801b02c60fe42f785190ae21a3431286f71ffe15920b1c01b02c6048433382a10ae1058e090866702c6006a090c1210036038c0fc41d783ae07640ed8e3a83f30694090c01b0242018434241f383e634a2090c01b02420e0a0f9cccf065e347a0f4d14b1ab5075607d81b188d6119435586af003606c4094812d00a611dc8c7812108aa105a0d9ca010b8906c60d881450ad2105a0d8c009223e10cc1c18391231e04848f28417090e11520b4cbdd225e06c40d981cb02d225046cc892e8367273420f89ba8363108492141af902e027c8e14023957a008c29c41a9834246440c68280832718dc0fa417b807611ea0bac627008207d20b9c2b31869059e33381638c4e15c203ecee700fa345a0aac6ad019104fe97980fa816700bc059413d85a2006a09cc4090421030636380c0826b0a0c00d41318f220ad2095c49d03c104863418014821f1a0400a41018cfe006a07dc295057903b623d81a081d30e1c3a240e7852607e2072c22b059d032615682c480df0afc0d59089036a01bc22485db0e32024c0648409077e0db2064c06f25021c62037d0ab25b606ac0da800900de4644916406f80de03243d389c4819301bc1c685db082a06fc46980c881c70a6c31c829481b315d428140c187ae1bda056c0ad1a2a04846a540ad8232045c77d40a980a60d22036c1eb0589001e036800681431a3415b4095809a190c2dc4061812a00441bb8651007a13042fd886f0152028403083df0d060e7c0508c5f06ee02b406040c79b3e0cbc74a40c188da067435780fa815b0fe41bb800908021184302808120ea0a440b3911f225e045c1d38924815313042fd85670b2a160462f862b21b63134437809500220ddc32881f31b62412c36c820507be1a0c054927b07fd02a61bb83df007a130400483f920f211841cf92a1033a1e942e084fd0c0a0204292829102ce44bc1be8924812b0254328800f117600441bb84c103e63134143828507863f5c03080a198be178204ac673002217ec315886f05390206690832f19a101fe2c2900080c3194400783f9036100461b28651007a003c00684c103e6170409b801103ce4acc28c84fd0d5e1a8c2a8853d01020184236824707320bf403280f70b0e1e940dc80c72351018622f88e680231944008800f03e617ec0ee808100fe020432885c1017a04dc01e84c103e617ec62685830b5e091c232839904aa117c8d4809500c2036474280a106c63a22050c29f071e13a463583471405025604a8d570526341204ac2ab07c9022e2e185bf07961822040c18f07fd0186328803d186a17ec6648029001e07cc2608d0f08e2344c30a92b30c021af43618d0703b60cbc0978d0904aa091c6888ceb00c2013431982c7050a33dc32f82690e39018e129874280c322942608c3523d2343a02cc19b02c249cc0d990cb0cde241a023c6070251010e27c8456807f0f34338403397ca0cb4603401d9e3a37041978f40802b00748c78033002a006c01f82670012052c3878f94807f00cc00e82671f8e058409a40399c3a02047c6403786be086a019c01b00121c3c01982bb003a006c00a83c1087e0d341af825d088606242ec83610aea03a401c929d0d8e241c0d980ad0a2e19940d786b88067007400a801b006e00cc1e085ec806700dc009803f0a8a1aac34f86ad003a005415c801b0086016402383a505721a7c355801b002a0074009803f0a8a00dc356804300b2099c019404786a20c8402340599dde3e2c7c98d41088e3a9a021c21d00860e841a8834f06424064023cfc70295010e10e83a3069e) (ReplayFast.packedGroup 6 0x1bcc82d40f18036021414540e38142021423382e90352006a06fc01b0bf60fd47bf40ad98fe05b476a40a1810a0a6c04dc085003606940d0818f0b7e170c36880e28047008c3a6408b834246440c680a0810b1a2400d808500c204c467085f707f2066c06f40858d1202b40d3800907c606c413280850136022c88f83f9225e0834922409b82421a2405681a70475022e0908689015a069c0d8801b02d2011c1fc85510b6e066c0d981331f7a0ac2023c0470d6902163448121015a069c0d8846101160fe400d8525010a071400483e301362f145c5842107b9026e0e2852504ca069c078820d0dda277429e8549170e2dfc248831d0b3a35cc56e8655168a026c5af40f184ca2e343c5916316e5021604280f102a226d41fc85c90b3226340d78162811702b4344801b0242069c0d881690d6a022c8df41218d1202b40d381b103ce46fc34480ad034e06c40f381210cfa1abc00d83f90b6e0a1c27e80170156121409490b90f4a050c0e08150815b1a241fc81310d12006c0cd80ad00c233842fb80df81be16dc89d888f00c902b6098868908ca118400d80ad02b63f1c1b9815f08d60e5c09086af08a9056e056813103361a2400d81b10b6e056c0d9c68908ca006c090839b17a206ca0adc689003606c42db80ad026211940ad85010ac60e6a0adc689036202b4098846500361abc3468b090156158c84f8ddb0846045c0ad40ad82621a2400d849b224a32a4300907903620a1c15880ab02421abc84f80ad02b504c6344846100360754098837302570934095413183aa1a24232801b053a01840f9801b0262093214ec1d50d1208ee232801b03620ac400d823b209a0f1c3a0423b8476006a0eac689053a41d40ea81e703390a7600d8061232a0d2a14aca8d067223d450d4137826e0672113c009044d0a4e26f92b3001a17f410b4227844e0f4401281cd13890a361ff80148513062437d85c485072f34144426d813e1e1a098c3c70261096e3a5802504674844522418181460332058c25b050600540b4842b11f218747f2856321b6317c483856103c205040a482670036004c86580b1030213cc02a823284b70a0c1338015003605a400980091952126c04491250d8e30bc13f81e104da016427985090666096c2fa4285802a0782141c169253a32ac0b48b6084fb1854274823d8cf640b400141698d1205a400d846507f21aac11e812b07362f4411d85b70c3a436c483423d8d56119400d816900c21c540f9416999561a2400d83f90d5605a409882b082d31a24355846107f2119400d8cab001204ac59c8715098216ac0bc90790b5e1ac4352812d083205a413e40df99aa037c11e8c0c850311ec0ce427d85c63e247c78ea503de34fa136cffd03c1098e221814b1841084e015821283e70ff40f982ab04c63b5a126c061049a037a11dc23b1b1100ce0198c0e84d32b6413482ab054e3e040308fb684d3355c1548d3900c2356a11dc26912b608ec59582ab065e4a22134c2a3054a349c19683bc84c736a41978ec8849b018411e8c0d00c2335211ec291199900fe0f3803f0c0e3f5435c4239824a1e940c1c183004a056a11bc2470ad908ce004833302820cf2008c14500220e94004927304660cca11ac4bb06e908ce0a08149028a00441d48c4d0012004c907833d065613cc129909f021e1c3c09588a904ed00466268377003600441fc86c108ca106c37a8296844f09f4544410987860f1c1e58108804300242ea86290342170c112863700120684010847b0ab22022112c2bd21be0322111c11d0165087e06085c484372de40e28a78842308442ed821b25b6103210dc1ab042108563d683328423060c0d28997028a1ecc10a8211130508564ca83ed21322662108c1832321082e2f9828684130db4913854a83f3443482041e3839e07660e6814e837706ec1c4838d06f22b5a0ddc37b15ce0dfc56941ad95ce2ba4523820d15b5060e078899882ff0e8c14683a882b703c44a04151801203c44d941439252060c48f801b07ea060c48f801b01e205440a1867912464b6c492815b085a06b20adc183123e006c0a1867912464b6c492891d02b6060c48f905b123641e449392bf1225050e0c1891f02a220a42d8880f20b205fc48e8927257e050c489417f82a2060c48f842d0306247c078817f124a06b64938327213105fe0c1817f123d05464948151123e060e0a7806f124905460a8886b124905fe00d80f125b61c3449181210cf23e020a8c01b07ea249c49489191906203c82c858d1ff6246c83c8912829f053c1858926829f03c455d81c7061624fa09cc05508f503c609c83f9027203c40a78151123e099c19b899682a303c40a781cd02a1053e0bf814f027203c41858183087224fa0c1c0f107c605fc2e49049061625fa0bfc14f02720fe407883e3126a10e480d89770802078a0a7c0f107c6320c40b809f101e4164078813907f200942e486ed00120f8c4cb870f0b321b3c85e91c30dfa1a1c29286450d7104e607883e30ba2053c09c86f102fe10840c286e90b92058c40788170e92416404f90b10e0e15f42b985790d0e06b48e187c30186141c29284cb0a3e25ea0bfc14f02fe060c48d80f1039a25dc00d833712fd060e0a7817f126204e4078901b080215dc4bf417f82720f8c82d86e9103e16cc81c816387c645f209cc139123a)))) (q (q (q (ReplayFast.packedGroup 6 0x14401e84df010a3c3402a803d011e014438f860d022e0164274808500a218f401e84df1f3d016632f823c80ab00f402884df001e021475f4051807a023c00a8b3900ce003c042821d04a6092402a80591d6e2fd45fb8ebb1d1a390c3078633022e116c18c87770eea1f8c3b0872f0c9619341bf86df0dba41bc000800500a2124c05d87bf09ce13a4254405984a60154124821d007a023c00a8b39010a01fc7818e531e0e18cc32f80590c1e023433d87e90fda1fbc13d87e30e6a192c1bf906f0002408a047c34b004501fe03f82c905220054052825300aa087459c80850012023c7d685ff0c663604060827113ca17ac7da809709ba02bc27181230a2a156c24f864d0fbe1f2413d877d016103063b690350ec21dcc058c1ff06f20c4204bc63301620c4404b877706fe1f8c0ae40b1871a0de446d815c815f005459c808509ba473c35d408f80fe0b24148825300aa092410e8b39010a016445a876d0ee240d43b083d50ee60c441bc81ff0bd2023461e407f8522005412980550492087459c80851cee39e4307865f00b2023433d83d50efa01fa046c65f053e1374273903b239e127c7d28e7301ca3bf203fc11708b60c6202ccb39053e021410e824900b23bdc7cc8e6f0c1e22d4164876d206a1f8c3b9815d071a0c4202cc29f0cbe18543174055801e021476c8e9b052200540f08f55007a2ce47a880550e3e18f42f88f4503de0b2416392251cbd01567aa860f0cbe08741248e5f0c660394073849f09ba40ec77a403984a61a3a019c015001e02147db8ebf1ab63e7c32f811704f9008e007812a803f0a44786400f8046099c0074011806a120c81480b6801f00cc0088023003602140758055001e007c0c5819b0071007e042802300aa006c008803301d6003c0a590cb0b8a28047ca400f8312406c16c83a5002e003c00f81610a9d0156042802300360044075803321960ad421f8443069a062402c85c51402081a019c01100460ad400a801b010a02c4359805510e217642c48263006647bc080844480ab00440118015010a0ad405886b3100a02bc2de8055140223e2032c0af05050156865821e8073008c15a801b010a110c0a58f951f7a428a008c01104fe00e41638023056a005400d808507520e9410e820506863c347db8d5b1c6e39f402a870306b21d4c7dc827b157101566c28f0d225a39f4027886c8023008c00a808500aa1acc17682f10072004413b82b50036019409b801300fe44a435f817f20e208d2032c023056a006c8c680e30749015601c801100460ad400d80850c3a436c826820f00aa0e94144808c80ab008c00d803900220ad430e904d041e00fc32b8259049e0f3c042814702fa0ddc13b801500260e7402a807f06ea08d40b08a7b00ca23c4047811b030501960428023056a428c0be86450036002429284531f860ccc11380d70dc6328414a40558046006c177843d047100fe1e783a924360e8c62f8159095e329201cc023056a02c401f8023056a005400d8265010a0f8c359835905da088412e81b704b606b47a0838d007100fe01182b5002a021417880b10d6500ce2eb858900460ad400a8085016230bc21586b306ba03ca011c03307fe019401f80610066004c042800907860f2c1e681210cce188c0878c651fca106c0a28561029205040848fd50332008c01380550a1e0cca01fc06500c200cc04283b901820384090866703ce188c3b4810f07860f343a38fd50d9604242fe86bf02fa2d8404782a3007e159c3ae88890b0e49b466983a4807f019403080330ed20f340f38667021e1d1c0428e211faa2c2401f8e2d020e357a090c08500ca018445440e180ca01840a380c180660f1c1ff4065806605441ff403380ca0fe4707803303ce0674008868d001e2c140428f0d1c6e02141518d5a806700cc042806507f21a340078b050cce030436088f8806701941fc868d001e2c1433380850066106c090403380ca0fe4346800f160a199c04286f500660e5409a846c80cb01941fc8c4d050e11a400f8fbd024201845e88011077101961fc80e102b616842fb828700ca44ec7ff415b810a22a2070c2b109820384954415182a20ad40af8ce102b5057e1e5819c82b702141348f0c82a3021413381e91e19051e0428d2119ce0cd4668413d84ce006c0098085074a05142d38deb0a4213c42208a0b030503ae2ec80ea826301040fb4121850e1b042db900a8203110c1b580f38d8627648c640f18c0e40ca03ec26900f9038e00a80850022174c0f086b306b22c64046401d810a0072056ccc1022e35aa050c70f0137006c05080ad0136037e01e8650813702b400d80850136069406f83f51dca0aac69b40ad810a026c06440a1810a026c06480a10036051c04281a48143021409e80a1010a119c07180ad024a04b405581010be61ac400d8261032502b607987a5010a006c04d80ad028605e438a80f0815b2ca40b680ad026103ce00d80a102421964078808508ce02ac30386cd085e1ac40794121810a119c05082ef0f4a006c04d8b2901e218840a880ad0242050a056c16d02b602b41538c3e82b70aa40b9415181e20214233801b01420bbc3d2809b16521884090814302da04c64d08c38824317dc0bc40f181c6021423384010142099400d8261045a03c41778431086a10b43d289491256254c4a383ef030a) (ReplayFast.packedGroup 6 0x2601580a7016e002c00a821d0052158c04282370496002481584b31e890026399875100160514004816d08b6050c0e880d7034e3f0a014c00f010a3afc786806302023d6439a845b0ef60c6200ac01d00a2021465b80151e0d0076011828c802b002c0078085022601640208ce1011e3aec7db8563020215b47cd87310e5a08743b08727206a005473c823704963d547d6816d094a01d200ac04d05920072005c051001e02140538015006e01fc0058cb71d763c1c73c8101059208a402687310e5a1d8481a801d957e0802005c07f006e0074053805900c600540078085010218f426f92b3006200a4361800b022602345f98e431cde00fc0528b011ced0236053801500b200dc03f801d010218f4018806309be00a495986c30016003c0428067012e2fe401f400b801e075c0428e8d1b56153477b8e531d9602948118471009a04bc005408180c600540078085043a09540408031005602bc746854d1ca6023481140af801e021408980971c8639dc73780a51601025e00a800f010a019c75682231d6d019e01582c900cd00c600a8051001e02146398c4f190231a439f82c900621e4a040c25503d6018c3158051001e02140408c73189e32046348cb50cbe0b24018860f0f26039426e80be8103018c12a821d001e021401580811d1a394c0528e17011b02140078e8d002a1cc43968761206a03ac079827306363764765408184aa003c04280811cee042475b408182260874031800f010a183c0408e4317de2fc4052865f0202023439687370e6a40d41ea877b240a19ec18c8da309c213ac37790e71bb2203c72b83b50f85020601581eb00a208c424f8097207501fe01b80a700b2005400e8051001e02146208d051aae345c67a865f045201fc12a8d530c1e18cc11180e501ce1fd46a3407f814e01640428d1700a2310401b8cf517ae0074031863d007e351c1118d52806f0074053805900c600540078085048e0e8c14992b306860d3c1aa82c70d7a00dc6828d5719a23504690865f076604bc18f877f04dd00de00e8059048e0e8c053806305260b1c1aa835b09be00a431e8051006e01fc17c81b9047100de00a8051001e02146398037196d01fe00e80a700b2018c1238293058e137c014863d002a003c042807f17f23aec7468ead007e044c071407f814a019c7838fb5210a0402033c0a5240a1e4c3b7854d0e6a0402031c01500a2003c0428ebf1976356c7868fb7014a04043969035079222d44f28d851cfa1a9c7dc40378e7e1e4a012c00f010a3adc0528d52803b008c1ff8059002a00dc007808500c6019c04080b1020e02ec0898025003a0cbc74a80a502021cb481a88b513ca395c67d8f30803b02ec00a800f010a367c6d9810b011a092c31d83b305ea0072012c23f002a02c4007808500fe0cbc6cf80251ab901fe00780851d2a35bc012c65f00fe009432e4067806e018c09b801500a2003c0428dd31d7e32ec7868d5b1f6e05ac0528101047e1cc43968727206a231c45a89e51b0a39f467d8fb880c700540118051001e02140318dd3185a3afc65d8c2b1e1a356c7d98fb7065e029408082451e661cb40338781206a39f46c2920511960b2c7ca406390de003c0428081015e041c12080bb0226018c00e844f06321dd43978101018d018e05d80af002a02c40838241001e0214087832f1b3e2f643c080631ab9043e05d80af002a02c40838241001e021474a8c090f02018c6b740bb80a2021405d8c4e80c702bc0838241002a02c4307811300c5041e0428dab065e3b2a058c08507d5018e007808501620cbc6cf80631b5502c600780851d2a3b2c031c65f00c6041a057c085015e3732031c0a5005602dc3969035240a0b1c3988727002a021426e84e909ce02c403186b28163005402880850216098431e80b080c70214149879d03d60d9c1b4806302d602c403a849f215d018e6e18dcb095a42ba01bc02300a2003c0428f5919223a6c6088c13014e00547aa865f1a5602940878ed900c60404046872d0e6e1cd481a83d50ef622d41e489e5240a397c6bb8f57058e0b2c3498cfb1e8208747a880370c1e3c5418c867b076a0edc87385cb09c216ea087c085026e2d82085cdab1ba2364c084c65f020240f47054107a5be0406052821281e7345c7838eef014a0b7490240eb809a07f410182c91e05025e09e84dd0686025c00140e388fe3ada070ccf50166354a060cca71cde351c7cd802b116a029455b40a787fe008e1338059014e338401140a7814e099c00780851b3e316c6d540bb80a20214648832f190902c60428f45065e3c82057c0851ea20cbc79540a7827649ea04bc9cf04050236052802b156e09ca03fc0a70215018e6958c9102263b6202ac051001e0214639829f196d014602a8051001e02145e98bd51a0a34ac031803d1672345c0478d53002a355c0338cf50492137c6ad40678c1e197c12082c90c660304073920504de133c0c385cb2049018e0288055010a34ac0078ce706760cb46ad8cd11a4204cc7de918f0532099a02ac05100fe02146ad806300ce015202cc00f010a0162031c00f010a018a03fc00f010a05c403383a900c7006c031829680cf003c042825300b30a5c142405580260ea40bb9129103a06741dc86bf02710146028800f050a01440078085052d014601e805109be023c00a80851f6e)) (q (ReplayFast.packedGroup 6 0x2aec0a1402b80120074001802f19323b8c08e802a805f002464c8ee3023a005479c816d15de050a016c00900063264771811d002a00b479c816d036a050a016c00900063264771811d003e007400a802d129606d40a181bf035624aa016c00900063264771811d003a00ae0088255048e3dd473282d50b7202cc13d8f670ee60114316859b0625007e004801e80070024001801f81363e02001c00905360024008801f005a39940018009005500b600480111a6a00f4771801d002a305c124805706624ad425e85ad093e12dc7ba8f670c2247f43e4877d17d635e41a481530059000e004801f1a6a3b8c018875f0e5e00bc6bc81050146000a017c009003e34d4018827b0ee63b8c16a8f39003a00bc80b8f5c805f00247718015005d00c60048ee305aa18d479c801d002a0d148fd8f5d1af200be1778309022e25b200fc0091efe037c00840038012004405b8003006a13748e78f66803b00247718011003a32640178f390482007a017c0090022007464c802b914a3dfa00ec009003a35e47718d35020a0a6c16d821d0022012c11f8243045200ac79c8f751cca188431d81a3105a07c40048dbd1eba087444e801d1af234d40518011002a006c017827500620d3c345403180123d7400a80dd1e32076c09787130e7603340d38208805f00240c881f90372082200ec009043a00bc64c8ee3003a0a6a017c0110012005410e803d13fa014c04c85ad182e3b8c14d834902a600b4732822b003d00b61758ad08053005410880091dc60c2422981a31eb9009e02782e7019d007e59c8f74802b007c0168127005a007c01480150d26009c35a402d801200b47b3801f1932005407f85590aae00c47c08f750d5212943088ee31efa090c57591fd0fca1ca404d86d300e900b6004802e804f002414d8acd024d007e0048015019200f41e980090052005402b80c9007a007c3ca8216803f002401481df006600542ab805701924cb401e801f005a0a6c13b802702a6122c2d38489114a15aa019c00900661ad459c80c8806700240148057002a481c176829a805300240148f67005f005431e80c8805b00248e780c880530024732802d00123dd40148c991dc600bc6bc81231a6a0a6c02382191ee100be004861101fe013c1698b3d12c21d9439e8d3501ae0602016c00901920024732802916723262002c2d5238e0c4c00282d70eed00a6004802904523b8a014c009002a007c0168029093e00bc7b3903b019100be00480ff0166128c7ba80311ee100b6004802f005a00ca014c009009a005407f80730e561f240148f750166240c019cf670c7a3852014c00901fe3e0400486a51efa0254771401580120054064402588a63d7200ac00901fe00540128c99006e3dd401482470066399201bc009004a326400a829b1a6a3b8c10e801f01fe195c125903b1cca3d9c0188f71024e128c30383151efa2534391403180121ac47c040298012009464c801505363b8c00f864504c200c46bc81270aae3e0481d80f1005100c630385f90d221ad444985470e9d0096004801505363b8c07f824904ae094c7328f75004a243c6bc860702461ad2012c00906110056004829b1a6a3b8c00d80151932092412b82531cca3dd42ff8d790cda0c240124015801207b40368d351dc6087400f80ff006e0c643bb87e30e4e00fc79c80311eea00547c04031806201d41c9864e807f002410e8255048e3dd47328031062900de004806d1dc6007c07f80371e7209541238f751cca02cc7b39179207500de00481ed043a0e2c1c68f81002a3dd40188156806700247ba80b309823d9a018c009093e12942478f6680533d9c05c8f7c804b002477180ff043a0c643bb87e300da007c8bc83071ece009435886a902463dd47be8c99094a2f02012c0091a6a3dc409684e504ae2e442508f74803f002400f80c880470024831401f8012077403483e70f060114316871f033e3f7400f807b09e5007e00484dd01fe01a469a80d31dc6000c39887270a7e0f9c022862d0e3e087414d85511ee23e0464c9103002a1d3c7ba8e65094e0c5200ec0090452090c7328acd1ee90056004821d0d4a09541258f7d1e7239943ee82d5009a0de4436401180120322007c0090c6d002e0d2800980b2002400d80610016002400d800f010a007c75f400b801602146ad400b80b20024030801a8013003c042800b003a00246ad82c1001602140048d5b001e34140288c410046158c0a28d47005e009402c80150ada001410e8d17002234ac0b6845b00e22834394826b061d009602880850012310408e8d16802b002400580851ab6158c6a38145003a355c0078d050cbe2f5c0288c41033601642b6821d1a2e00446958c6502da116c0a18a51239604940968d59058e14547f3869c8023021400580091ab601446208131046e0382004c059002a00740058051001e02140048c73197601540528563194e320408b8010801304440538009001602142b6863d00663c32004c21d014e0054005800f010a00a42b180091d1a3bdc05280108013029c0058015043a00a42b1802b003a003c0428009009a019c75684e90d2e12940018eb70e6204c439391f71d350026053800b002a08740148563001e021400480a51c863ab41258697094a0092004c0a70016005410e80290ac60074028800f010a002472180110181) (ReplayFast.packedGroup 6 0x12a019c01d0d5e000401884a5023a0324033402b800200c4307849f0aae0074064802b0c6619343ef87e104f61f5c3d080330fb60c140518ff700cd00ce0208069009623ac02c402b8092013c0898074801b04b404d801c800f001c00180a1001a0204009804301a63b646958117003a02c404683ed02b5003600680c1021900360058145021a0032010c01b0026257c010400d801a006c00580e3011a1b34042400d801a006c015805d02d6295c021402b8036038c055800d0026002c2448042801b0034009807c801b1be400e801b001a3fcc01580db011a025c03280268057006c02e836b005600740b586f88057006c02e836b011a01fc00c800d000e004c005832b02ae00ac03c856102d63cfa015c36b01c2321c7678e59045205b40ac4021867a037a00dc1250035001e0b78007036a004c005803b08f6014c01081b52156156404e40218252178c2d4809c800f05bc0c681ab000e1f1c00e87a525aa03d200dc7a50039001e009816f0066062c006802100c2063c2e181ab031a06d48cf801d0052175406787a505de1c940778011015a09442d485df0aea00ac06b809b000e113400d40ad8b0a1abc2f1407381fe055403f836b018a055c05640618016003c2b6871f0c5a4982019c18f031a002c053800f02ea07d4105802c801300cc004405780b20184252805680c7012403184a500e5007e2ab80d6803b007c0b28023003a037a00fc01f028606d401180b8803f050c0da801f004627ec0b18023029e071c4a040838106035a00fc163003e05cc0b180770046078c4a04173803a01dc49e8893131226cc38288210f964bfc4eb8142826f16a406b401f82e6007c0b981b5028606fc09b4173826e26c40ec89b482e303fc00dc01b0ce905b600d845882d7006c0dd41698036086a0b1c01b0421010e00d8042816f006c05b402b803600aa0b0c01b0f61057e00d875482bb006c3d1415b803641ca062c01b0189056600d81fa82af006c20541558036110a0a9c01b11a9054600d86e68297006c472414980362e6a0a3c01b151104fe00d8b9e827b006c5ce41378036265a09ac01b174904ce00d8a1e8263006c545412f8036291a095c01b1439048e00d8a208243006c4ff411f8036289208dc01b16f5046600d8b74822b006c506410f80362de2086c01b0751042e00d8fc28213006c5a74107803627d2080c01b151d03ee00d8a8c81e7006c53840f1803629e2076c01b14cd03ae00d8a9081cf006c4e040e580362ea2057c0af01ca15d427f40e5804e16fc2e180c9098200a40c786d08193130400840b980360322004c0b90d5e002206bc0e501ae039c07880ea81cf039406b88cd01ca23dc06b80ed1532002c24c80e681e306d451681bf03562a62072c0d700de03ac07288f3039a078c05a8a2a81db071c06bc01b01da03ac5cb80f1150e071406b898e81e3006c07680eb11b24bfc0588a1b0396263a076c01b036a286c0768b9103562a1c3738b9681db006c0d58a87036a286c971881881cb03ac0e380e481d723bc075899f01da02c454b40ed81d6267c06b8bb281d7006c0758b9525fe070c54b40eb80362e540e48a2881cb03ac0728a971532220c0e681e3016a270a075c0e525fe03ac5da80ed0802103c5798b6a81db1e9c51440eba5fe0c2c073c1cd145903960d5806f153100ce35586ad006501b603484e9009500de13b8028806701b401984a3006d038e04b800f0051008619e802081c3006c66b405185560acc008800b0bf6014206fc01b0665002600486168117002404540dd80124322069c0091e79033e0048224819b002407640c980120852063c00902a9030600485e68177002419f40b980121de205bc009032902d6004822e816300241fb40af80122312053c0090f19029600487888147002405a409b8012047a04cc009051d025e004813e812b002466c408f80124442046c00923210216004865a8103002476d407f8012114203ec009096101d60048cee80e700247314071801234ba036c0091ed901a60048c9280cf002476e406380123982030c0091ed101660048c9a80af00247bb405580123b82028c0091dc9013e0048e468097002461c40498012318a023c0091a1501060048c76807f00241ec403780123dca019c009193d006e04d80090092006a018c0091a660aac237402f80123062015c74b10ba08ca014c00901f5009e00481a0804b0024636401d90d606d40a181ab042201bc1f94015801201f2001c009255500060008003004a01bc00a801c804b00240018001002a08443868f80803f06ac49f401d836a06ac1f98142800700247c0809b00121c3c7c0400180123b8c00e800900063b8c0008f7d005a0bcc17b8c98803b04346bc4003801234d408c8f708003002400f800100063dc400e80110d0e005435a86b70c16092c64c85dd1a6a466408a8f66803f002400e8e651dc6007c0148c9903a6009400480270002305c015802d80120a6a015c0ab05de118a013c0091cca007c0018f71003a35e401380a31a6900a6001800100221a1c30586b4803f00247718003032d000600480031ee234d408c80090002007c7324001801234d400e8ee305aa0c4c3bb87750ec21cbc068800111fd007e004801b00061a1c14d80290d69000e004801f00063264771801d002a0474016802b1296253c0e381cd1256))) (q (q (ReplayFast.packedGroup 5 0x1abc1dd402b8042189427d80dd017d008600880198c5a011401780bf0c7a013401e802f03ba01143168019017e000c31e802b00fa020c019802100c500ae015803d005e310c3168045017e012431e81dd00fa023401380830b7e0624018801a806700cc041804a807b00bc3168045017e00ac0248c6f0d5e1792015c63d005600b401e81dd008a18b40178019017e01541a48033009a007c0254055807a006a00cc01902820a02015c03d005e18b402280bf0092000c31e802b003200cc0268055008e0086029802700360624010403d805e18b402280bf0c7a0774041807c8063017400b8155014200f4018403980ca0072017c00b008a00ac00c8003005e15d401680a909a24b6c0138023219e01b4010c02100e100be2af85750c7a00b426892db0056011431681dd011a009c00d8023002e016412b8065049200e4044807301424a6c178802e80bf023400b405b826606f4098402f805e016c1d6805e806300c404a405f9afe350202dcd6f1d960414690403180620ec41d783ad1d2900f600c805f00b60c8c01e91b88097012402a40438096007201fc1370bc500c601f8017802e00c403d8031002e05940d592db00de010a018c11b0062176c0d592db01e2024c08c40318062005e00b807f036a01e203fc0170bb602040e792ff02d1005e08a807f00f206ac00b407f839e020403f4031804600c2040c0130009018e031801a80ff008c3fb407b839a01e60118a8104f2043a03ac0ff01ed01c607f80f8803b04b400e401f803e0072025c04b003901b62a8801c80d3156400e4067810e0072032c07b0039018e06d801c80c3035400e40598b7e04e202bc41d0195015626380d680a7150406b4051896a035a027c4b701ad013632b80d68097024406b40498b4a035a019c49701ad005e2768114800b02d400e400181f60fc40ee801702ca037c00291790016035c052807d0c52483c03d8a8100120004016401780062722000c0fb075607741f8807d03d62c1407d821d002e01ec402812d003600cc02e86b10001011e2a980d68087176c0a987c5150a05445c74041824e007201ec353256100d62ed815d00de1f1200ac02502ce0052019c08103ee1aca018c0f10382043a015c1dd001e0332002c551000900360458098800b04b40ee803d004e142c3b581dd004e142c3904001801a1abc00086a9002200ac002801d0062047408880468063007402081170095001607f85510aae40ec06b806300ae00c4020804b00d201b401a80048063013401880550166019a018c2d520aa0342015c00d0d5e004400086a9006200ac06b8043094a00cc2a88051207601c2021c0410556) (ReplayFast.packedGroup 4 0x17c00780110ce600840408023000a009437783ed0046363c40788170f1e027c00d80e702420614806401b801a008c19c81c10a4a051c47a802a800b008400a800b000a004c003800f006e006c03284f2803700740638810801f00140058013001e006c031806109e5003e003800f002600b2010c0690026001c005816f003a00e40bd40058026008c01380ed000e002c0028107005201a496a816f0072008423d402983820422013c00d0052009c09e800d0046051c00981c1000a04aa016c065019900a6014801f0057010c0034029804e008c0148081004a171c47a85330f9a416401580eb1096017a015c1c11ff6047a012c02501f500a60138023029600140854027801a008c2ed806925aa06d401f803502be017c0068027028e04fc0a4814d0d9e015a013c56f0262024c09a4015801a02dc0508014804b003409e809301c90036014800d015e036200bc303002d003600680190aea023a006c00d002200b401385c1031a063c05e861e801b1abc00680248053009c0c6808d0176029a010c0fd0076010200cc0210056014c015804f006600bc357805100320eec01480ab00ea0174018402f805601440278019008a00bc1758030805f00640158033009e00bc0084045803200a201ec9c90386048a019c02b003d00c612f8006805f)) (q (ReplayFast.packedGroup 3 0x6d40d589cd000207240054005800a002e00681b5035600040b881b503564b54000805b03560004023800b0dc2414407680eb20061a1c29181010d9e06ac0da80e70b3e168c080800100d6030c08185cb09de11f42b3813b02c203a418e910901e6005c097400b801a06d40d585db001e002c0ae400f801e06ac075400f8f721f2c02381b50356003c073859f02020584879400f801a06d40d58035001706f40004009839e0002003c1c9000100160e180018042000401180810215000600a8013000e0004033802c800300141c6801d0032007c292800b0276001c011807707e2002400881e500020d0413691c4800b) (ReplayFast.packedGroup 1 0x2000c0e58007000a008c0124007800e000e01180030002001401e80010012071407340058b46178c002800b00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27665 : (runProg 6 (evenMask 217) (s27665,get4 s27665 0) p27665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6711 := (m.poolC false [57, 63] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h58 h62 h64 h70 h78 h88 h90 h106 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s27665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,Z4993,Z959,Z959⟩,⟨Z1572,(R Z6476 u88 88),Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z4216,Z176,Z176⟩,⟨Z1089,Z5263,Z1089,Z1089⟩,⟨(R Z1755 u42 42),(R (R Z6828 u64 64) u88 88),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u120 Z2773 120),(R Z7568 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z354,Z4656,Z354,Z354⟩,⟨(R Z1198 u88 88),Z5426,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6967 u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R Z7680 u58 58) u88 88),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4848 u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1419,Z5725,Z1419,Z1419⟩,⟨(R u107 Z2227 107),(R Z7169 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3559,(R Z7793 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,Z5016,Z991,Z991⟩,⟨Z1588,(R Z6624 u58 58),Z1588,Z1588⟩,⟨(R u113 Z2552 113),(R Z7473 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z4324,Z194,Z194⟩,⟨Z1106,(R Z5291 u127 127),Z1106,Z1106⟩,⟨Z1849,Z6857,Z1849,Z1849⟩,⟨(R u120 Z2868 120),Z7607,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 Z373 16),Z4742,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1293,(R Z5472 u127 127),Z1293,Z1293⟩,⟨Z2047,(R (R Z6991 u64 64) u70 70),Z2047,Z2047⟩,⟨Z3339,(R Z7717 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z4873 u124 124),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R Z1460 u90 90),(R Z5767 u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2252 43),(R Z7227 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3633,Z7834,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4016,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,Z5193,Z1007,Z1007⟩,⟨(R Z1621 u127 127),(R (R Z6730 u64 64) u70 70),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2616 113),(R Z7499 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4412 u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5326 u127 127),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1885,(R Z6893 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2924 113),(R Z7633 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4783 u127 127),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R (R u26 Z1333 26) u58 58),Z5534,(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u120 Z2081 120),(R (R Z7015 u64 64) u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z3433,(R Z7747 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u16 Z784 16),Z4927,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1493,(R Z5844 u124 124),Z1493,Z1493⟩,⟨(R u109 Z2326 109),(R Z7271 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4082,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1040 u88 88),(R Z5221 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1655,Z6796,Z1655,Z1655⟩,⟨(R u49 Z2694 49),Z7532,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z335,Z4570,Z335,Z335⟩,⟨Z1161,(R Z5372 u127 127),Z1161,Z1161⟩,⟨Z1953,(R Z6942 u70 70),Z1953,Z1953⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7655 u88 88),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4806,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,(R Z5662 u127 127),Z1398,Z1398⟩,⟨(R u106 Z2197 106),Z7085,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z3501,(R Z7775 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,Z6332,Z1518,Z1518⟩,⟨(R Z2482 u110 110),Z7412,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z4999 u124 124),Z970,Z970⟩,⟨Z1576,(R Z6532 u64 64),Z1576,Z1576⟩,⟨(R u113 Z2519 113),Z7444,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z4228,Z180,Z180⟩,⟨Z1094,Z5269,Z1094,Z1094⟩,⟨(R u106 Z1772 106),Z6842,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2807,(R Z7574 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z358 16),(R Z4698 u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1209,Z5444,Z1209,Z1209⟩,⟨Z2017,(R (R Z6972 u70 70) u88 88),Z2017,Z2017⟩,⟨(R Z3236 u64 64),(R (R Z7685 u58 58) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4854,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1424 26),(R Z5737 u127 127),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2236 107),(R Z7190 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3572,(R Z7801 u58 58),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3974,Z35,Z35⟩,⟨Z995,Z5024,Z995,Z995⟩,⟨Z1592,(R Z6708 u64 64),Z1592,Z1592⟩,⟨(R u113 Z2556 113),(R Z7478 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4337,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1110,(R Z5304 u124 124),Z1110,Z1110⟩,⟨Z1859,Z6869,Z1859,Z1859⟩,⟨(R u120 Z2874 120),Z7613,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4750 u127 127),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1305 u90 90),Z5481,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2051,(R (R Z6999 u58 58) u70 70),Z2051,Z2051⟩,⟨Z3357,(R Z7725 u58 58),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z727 16),(R Z4882 u127 127),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5780 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R (R Z7236 u58 58) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3652,(R Z7841 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z88,Z4031,Z88,Z88⟩,⟨Z1018,Z5199,Z1018,Z1018⟩,⟨Z1625,(R Z6747 u64 64),Z1625,Z1625⟩,⟨(R Z2649 u56 56),(R Z7505 u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z310,(R Z4504 u124 124),Z310,Z310⟩,⟨Z1149,Z5332,Z1149,Z1149⟩,⟨Z1889,(R (R Z6905 u70 70) u88 88),Z1889,Z1889⟩,⟨(R Z2942 u105 105),(R (R Z7641 u58 58) u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4788,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1383,Z5542,Z1383,Z1383⟩,⟨(R u120 Z2087 120),(R Z7022 u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3460,(R Z7757 u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z794 16),Z4932,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1498,(R Z5984 u88 88),Z1498,Z1498⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7281 u58 58),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3739⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,⟨Z1045,Z5230,Z1045,Z1045⟩,⟨(R Z1673 u88 88),(R Z6805 u64 64),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2718 113),(R Z7538 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z342,(R Z4586 u127 127),Z342,Z342⟩,⟨Z1185,(R Z5381 u127 127),Z1185,Z1185⟩,⟨Z1962,(R Z6946 u70 70),Z1962,Z1962⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7662 u88 88),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),Z4814,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1404,(R Z5671 u127 127),Z1404,Z1404⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u110 110),(R Z7109 u88 88),(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R u106 (R Z2204 u105 105) 106) u110 110)⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩,⟨⟨Z906,Z4959,Z906,Z906⟩,⟨(R u62 Z1523 62),(R Z6356 u88 88),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2490 49),Z7418,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5004,Z982,Z982⟩,⟨Z1580,(R Z6565 u64 64),Z1580,Z1580⟩,⟨(R u49 Z2525 49),(R Z7451 u58 58),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,(R Z4252 u127 127),Z186,Z186⟩,⟨Z1098,(R Z5276 u127 127),Z1098,Z1098⟩,⟨(R u43 Z1789 43),(R Z6847 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2812 u56 56),Z7583,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4728 u124 124) u127 127),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1223 u56 56),Z5459,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2022,(R (R Z6977 u70 70) u88 88),Z2022,Z2022⟩,⟨Z3318,Z7691,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z657 109),Z4860,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1428 26),Z5753,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2240 107),(R Z7201 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3591,(R Z7815 u58 58),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,(R Z5033 u124 124),Z999,Z999⟩,⟨Z1603,(R Z6713 u70 70),Z1603,Z1603⟩,⟨(R u49 Z2576 49),(R Z7485 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4374,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,Z5315,Z1114,Z1114⟩,⟨Z1869,(R Z6873 u64 64),Z1869,Z1869⟩,⟨(R u120 Z2883 120),(R Z7622 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4772,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1312 26),(R Z5502 u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2058,(R Z7003 u70 70),Z2058,Z2058⟩,⟨Z3375,(R Z7731 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z767,(R Z4895 u124 124),Z767,Z767⟩,⟨Z1471,Z5797,Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z7244,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3672,(R Z7847 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4040 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,Z5208,Z1025,Z1025⟩,⟨(R u16 Z1631 16),Z6779,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2654 u56 56),(R (R Z7510 u58 58) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z324,Z4534,Z324,Z324⟩,⟨Z1153,Z5352,Z1153,Z1153⟩,⟨(R u109 Z1918 109),(R (R Z6916 u64 64) u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u43 Z3009 43),(R Z7645 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4796 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1389,(R Z5548 u124 124),Z1389,Z1389⟩,⟨(R u120 Z2091 120),(R (R Z7029 u58 58) u70 70),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3472,(R Z7762 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),Z4938,(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1506,(R Z6044 u70 70),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7289 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3760⟩⟩,⟨⟨⟨Z162,Z4104,Z162,Z162⟩,⟨Z1065,Z5248,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6814,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2726 113),Z7552,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z346,Z4604,Z346,Z346⟩,⟨Z1189,(R Z5394 u124 124),Z1189,Z1189⟩,⟨Z1967,(R Z6954 u70 70),Z1967,Z1967⟩,⟨(R u45 Z3121 45),(R Z7667 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z605,(R Z4823 u124 124),Z605,Z605⟩,⟨Z1410,(R Z5699 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2212 43),Z7130,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3525,Z7783,Z3525,Z3525⟩⟩,⟨⟨(R Z930 u90 90),Z4967,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6399 u64 64),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2506 113),(R Z7423 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z5011 u127 127),Z986,Z986⟩,⟨Z1584,(R Z6597 u64 64),Z1584,Z1584⟩,⟨(R u49 Z2532 49),(R Z7460 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z4270,Z190,Z190⟩,⟨Z1102,(R Z5284 u127 127),Z1102,Z1102⟩,⟨(R u107 Z1828 107),Z6852,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2820 120),Z7593,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z368 16),Z4737,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1227 u56 56),Z5465,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2041,(R Z6986 u70 70),Z2041,Z2041⟩,⟨Z3322,Z7701,Z3322,Z3322⟩⟩,⟨⟨(R u109 Z664 109),(R Z4867 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1444,(R Z5760 u127 127),Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z7219,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3614,(R Z7826 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R Z5041 u127 127),Z1003,Z1003⟩,⟨Z1610,(R Z6722 u70 70),Z1610,Z1610⟩,⟨(R u113 Z2603 113),(R Z7489 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4384,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1130,Z5319,Z1130,Z1130⟩,⟨Z1879,(R Z6882 u64 64),Z1879,Z1879⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7628 u58 58),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z455 u105 105),Z4776,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u26 Z1319 26),Z5524,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2067,(R (R Z7008 u64 64) u70 70),Z2067,Z2067⟩,⟨Z3382,Z7737,Z3382,Z3382⟩⟩,⟨⟨(R Z775 u80 80),Z4922,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1487,(R Z5822 u127 127),Z1487,Z1487⟩,⟨(R u45 Z2311 45),(R Z7256 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3683,(R (R Z7852 u58 58) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,Z5213,Z1035,Z1035⟩,⟨(R u16 Z1639 16),Z6788,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2678 u124 124),Z7523,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z331,Z4554,Z331,Z331⟩,⟨Z1157,(R Z5362 u127 127),Z1157,Z1157⟩,⟨(R u109 Z1936 109),(R Z6936 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u107 Z3045 107),(R (R Z7651 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4802,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1393,(R Z5580 u127 127),Z1393,Z1393⟩,⟨(R u120 Z2095 120),(R (R Z7035 u64 64) u70 70),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3495,(R (R Z7768 u58 58) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4947,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1513,(R Z6232 u64 64),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7405,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3769⟩⟩,⟨⟨⟨Z172,(R Z4120 u127 127),Z172,Z172⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6821 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 Z2754 62),(R Z7563 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z350,(R Z4620 u127 127),Z350,Z350⟩,⟨Z1193,(R (R Z5416 u124 124) u127 127),Z1193,Z1193⟩,⟨Z1975,(R Z6960 u70 70),Z1975,Z1975⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z7673 u88 88),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4841,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1414 26),Z5712,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2217 43),Z7141,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3548,(R Z7789 u58 58),Z3548,Z3548⟩⟩,⟨⟨(R Z934 u90 90),(R Z4976 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u78 Z1548 78),(R Z6448 u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2510 113),(R Z7428 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,Z4994,Z960,Z960⟩,⟨Z1573,(R (R Z6492 u64 64) u88 88),Z1573,Z1573⟩,⟨(R u113 Z2516 113),Z7438,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z177,Z4218,Z177,Z177⟩,⟨Z1090,(R Z5265 u124 124),Z1090,Z1090⟩,⟨(R Z1756 u42 42),Z6833,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u120 Z2776 120),(R Z7569 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4664 u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1199 u88 88),(R Z5428 u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z6969 u58 58) u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R Z3232 u64 64),(R (R Z7681 u64 64) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨Z1420,Z5727,Z1420,Z1420⟩,⟨(R u107 Z2228 107),(R Z7170 u58 58),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3564,(R Z7795 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R Z5018 u124 124),Z992,Z992⟩,⟨Z1589,(R Z6628 u64 64),Z1589,Z1589⟩,⟨(R u113 Z2553 113),Z7474,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨Z1850,(R Z6862 u64 64),Z1850,Z1850⟩,⟨(R u120 Z2869 120),Z7608,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z386,Z4743,Z386,Z386⟩,⟨(R Z1301 u90 90),Z5473,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2048,(R Z6992 u70 70),Z2048,Z2048⟩,⟨Z3351,Z7718,Z3351,Z3351⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4875 u127 127),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5769,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R Z7228 u88 88),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3635,(R Z7835 u58 58),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4019,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,Z5196,Z1008,Z1008⟩,⟨(R Z1622 u127 127),(R Z6736 u88 88),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u113 Z2617 113),(R Z7500 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4472,Z300,Z300⟩,⟨(R (R Z1145 u70 70) u88 88),Z5328,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1886,(R (R Z6900 u64 64) u70 70),Z1886,Z1886⟩,⟨(R u113 Z2928 113),(R Z7637 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4784,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨(R u120 Z2083 120),(R Z7017 u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3434,Z7749,Z3434,Z3434⟩⟩,⟨⟨(R u16 Z785 16),Z4928,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1494,(R Z5846 u127 127),Z1494,Z1494⟩,⟨(R u109 Z2327 109),(R Z7277 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5223,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1658,Z6797,Z1658,Z1658⟩,⟨(R u113 Z2708 113),Z7534,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z336,Z4572,Z336,Z336⟩,⟨Z1163,Z5373,Z1163,Z1163⟩,⟨Z1955,(R Z6943 u70 70),Z1955,Z1955⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7656 u88 88),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4808,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,Z5664,Z1400,Z1400⟩,⟨(R u106 Z2201 106),Z7097,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z3503,Z7776,Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4955,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1519,Z6336,Z1519,Z1519⟩,⟨(R (R Z2483 u80 80) u110 110),Z7413,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R Z5001 u127 127),Z972,Z972⟩,⟨Z1577,Z6552,Z1577,Z1577⟩,⟨(R u113 Z2521 113),Z7447,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,Z4236,Z181,Z181⟩,⟨Z1095,Z5270,Z1095,Z1095⟩,⟨(R u106 Z1774 106),Z6843,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R Z2809 u56 56),(R (R Z7576 u58 58) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z359,(R Z4700 u124 124),Z359,Z359⟩,⟨Z1215,Z5449,Z1215,Z1215⟩,⟨Z2018,(R (R Z6973 u70 70) u88 88),Z2018,Z2018⟩,⟨Z3237,(R (R Z7686 u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4856 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1425 26),(R Z5744 u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2237 107),Z7191,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3574,(R Z7807 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z996,(R Z5026 u124 124),Z996,Z996⟩,⟨Z1599,(R (R Z6709 u58 58) u64 64),Z1599,Z1599⟩,⟨(R u113 Z2557 113),Z7480,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4338,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R Z5306 u127 127),Z1111,Z1111⟩,⟨Z1862,Z6870,Z1862,Z1862⟩,⟨(R u120 Z2877 120),Z7614,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4768,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1308 26),Z5483,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2053,(R (R Z7000 u64 64) u70 70),Z2053,Z2053⟩,⟨Z3359,(R Z7726 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z732 16),Z4884,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1466,(R Z5782 u127 127),Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R (R Z7237 u64 64) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3653,(R (R Z7842 u58 58) u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4032,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5203,Z1019,Z1019⟩,⟨Z1627,Z6751,Z1627,Z1627⟩,⟨(R Z2650 u56 56),(R Z7506 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z320,Z4516,Z320,Z320⟩,⟨Z1150,Z5335,Z1150,Z1150⟩,⟨Z1890,(R Z6911 u70 70),Z1890,Z1890⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7642 u64 64) u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4789,Z512,Z512⟩,⟨Z1385,Z5543,Z1385,Z1385⟩,⟨Z2088,(R (R Z7025 u58 58) u70 70),Z2088,Z2088⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z795 16),(R Z4934 u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1500,Z5992,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7282 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4101,Z159,Z159⟩,⟨Z1056,(R Z5232 u124 124),Z1056,Z1056⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6806 u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),(R Z7545 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,(R Z4588 u127 127),Z343,Z343⟩,⟨Z1186,Z5385,Z1186,Z1186⟩,⟨Z1963,(R (R Z6947 u70 70) u88 88),Z1963,Z1963⟩,⟨Z3105,(R Z7663 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z579,Z4815,Z579,Z579⟩,⟨Z1407,Z5675,Z1407,Z1407⟩,⟨(R u106 (R Z2205 u105 105) 106),(R Z7110 u88 88),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z3519,(R Z7780 u58 58),Z3519,Z3519⟩⟩,⟨⟨Z921,Z4961,Z921,Z921⟩,⟨(R u26 Z1524 26),Z6364,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2491 49),Z7419,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z5005,Z983,Z983⟩,⟨Z1581,(R Z6567 u64 64),Z1581,Z1581⟩,⟨(R u49 Z2526 49),(R Z7452 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z4254,Z187,Z187⟩,⟨Z1099,Z5277,Z1099,Z1099⟩,⟨(R u43 Z1793 43),Z6849,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u120 Z2816 120),Z7584,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z365,Z4734,Z365,Z365⟩,⟨(R Z1224 u56 56),(R Z5461 u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2026,(R (R Z6978 u70 70) u88 88),Z2026,Z2026⟩,⟨Z3319,Z7693,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z659 109),Z4861,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1429 26),Z5754,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7214 u64 64),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3593,(R Z7816 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3995,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1000,(R Z5035 u127 127),Z1000,Z1000⟩,⟨Z1604,(R Z6716 u70 70),Z1604,Z1604⟩,⟨(R u49 Z2579 49),(R Z7486 u58 58),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4376,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1115,Z5316,Z1115,Z1115⟩,⟨Z1870,(R Z6876 u58 58),Z1870,Z1870⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7623,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1313 26),(R (R Z5507 u124 124) u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2060,(R Z7004 u70 70),Z2060,Z2060⟩,⟨Z3376,(R (R Z7732 u58 58) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z772 u80 80),(R Z4897 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,(R Z5808 u124 124),Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R Z7247 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3677,(R (R Z7848 u58 58) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4047 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z5210,Z1029,Z1029⟩,⟨(R u16 Z1633 16),(R Z6781 u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u120 Z2661 120),(R (R Z7511 u64 64) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z328,Z4536,Z328,Z328⟩,⟨Z1154,Z5353,Z1154,Z1154⟩,⟨(R u109 Z1925 109),(R Z6933 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u43 Z3011 43),(R Z7647 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4798 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1390,(R Z5550 u127 127),Z1390,Z1390⟩,⟨(R u120 Z2092 120),(R (R Z7030 u64 64) u70 70),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3488,(R Z7764 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),Z4940,(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1507,(R (R Z6097 u64 64) u70 70),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7292 u58 58) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3762⟩⟩,⟨⟨⟨Z164,(R Z4110 u124 124),Z164,Z164⟩,⟨Z1067,Z5253,Z1067,Z1067⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2734,(R Z7556 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z347,(R Z4610 u124 124),Z347,Z347⟩,⟨Z1190,(R Z5400 u124 124),Z1190,Z1190⟩,⟨Z1969,(R (R Z6957 u58 58) u70 70),Z1969,Z1969⟩,⟨(R u109 Z3150 109),(R Z7668 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z606,(R Z4825 u127 127),Z606,Z606⟩,⟨Z1411,(R Z5701 u127 127),Z1411,Z1411⟩,⟨(R u43 Z2213 43),Z7132,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3545,(R Z7786 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z931 u90 90),Z4968,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 Z1534 62),(R Z6400 u64 64),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2507 113),(R Z7424 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z5012,Z988,Z988⟩,⟨Z1585,(R Z6599 u64 64),Z1585,Z1585⟩,⟨(R u113 Z2549 113),Z7464,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,(R Z4302 u124 124),Z191,Z191⟩,⟨Z1103,Z5285,Z1103,Z1103⟩,⟨(R u107 Z1830 107),Z6853,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2823 120),(R Z7596 u64 64),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z369,Z4739,Z369,Z369⟩,⟨(R u26 Z1255 26),Z5466,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2043,(R Z6987 u70 70),Z2043,Z2043⟩,⟨Z3324,(R Z7704 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z703 78),Z4868,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1445,Z5761,Z1445,Z1445⟩,⟨(R u43 Z2249 43),Z7221,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3619,(R Z7829 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R Z5048 u124 124),Z1004,Z1004⟩,⟨Z1612,(R Z6723 u70 70),Z1612,Z1612⟩,⟨(R u113 Z2605 113),Z7490,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z4388,Z270,Z270⟩,⟨Z1139,Z5320,Z1139,Z1139⟩,⟨Z1880,(R (R Z6883 u58 58) u64 64),Z1880,Z1880⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7629 u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z459,Z4777,Z459,Z459⟩,⟨(R u26 Z1321 26),Z5525,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2072 u56 56),(R Z7011 u70 70),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3384,(R Z7739 u58 58),Z3384,Z3384⟩⟩,⟨⟨Z776,Z4923,Z776,Z776⟩,⟨Z1488,(R Z5829 u124 124),Z1488,Z1488⟩,⟨(R u45 Z2312 45),Z7259,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),Z5214,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u16 Z1642 16),Z6789,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2681,Z7526,Z2681,Z2681⟩⟩,⟨⟨Z332,Z4556,Z332,Z332⟩,⟨Z1158,Z5363,Z1158,Z1158⟩,⟨Z1939,(R Z6937 u70 70),Z1939,Z1939⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7652 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4803,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,(R (R Z5585 u124 124) u127 127),Z1394,Z1394⟩,⟨Z2097,(R (R (R Z7036 u58 58) u64 64) u70 70),Z2097,Z2097⟩,⟨Z3496,Z7769,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4949 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1514,Z6296,Z1514,Z1514⟩,⟨Z2435,Z7406,Z2435,Z2435⟩,Z3773⟩⟩,⟨⟨⟨Z173,Z4194,Z173,Z173⟩,⟨Z1077,Z5259,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6823 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2757 u56 56),(R Z7564 u58 58),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z351,Z4630,Z351,Z351⟩,⟨Z1194,Z5419,Z1194,Z1194⟩,⟨Z1981,(R Z6961 u70 70),Z1981,Z1981⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R Z7676 u58 58) u88 88),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4842,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1415 26),(R Z5714 u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2222 43),(R Z7144 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3550,(R Z7790 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z941,(R Z4978 u127 127),Z941,Z941⟩,⟨(R u78 Z1553 78),(R Z6452 u88 88),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2511 113),(R Z7429 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,Z4995,Z967,Z967⟩,⟨Z1574,Z6520,Z1574,Z1574⟩,⟨(R u113 Z2517 113),Z7440,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z4220,Z178,Z178⟩,⟨Z1091,(R Z5267 u127 127),Z1091,Z1091⟩,⟨(R u106 Z1768 106),(R Z6838 u64 64),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R Z2785 u126 126),(R Z7571 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z356,(R Z4670 u127 127),Z356,Z356⟩,⟨Z1204,(R Z5430 u127 127),Z1204,Z1204⟩,⟨Z1996,(R (R Z6970 u64 64) u70 70),Z1996,Z1996⟩,⟨(R Z3234 u64 64),(R (R Z7683 u58 58) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4851,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1422,(R Z5731 u127 127),Z1422,Z1422⟩,⟨(R u107 Z2229 107),(R (R Z7172 u58 58) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3566,(R (R Z7796 u58 58) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R Z5020 u127 127),Z993,Z993⟩,⟨Z1590,(R Z6672 u64 64),Z1590,Z1590⟩,⟨(R u113 Z2554 113),Z7476,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4330,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R Z5295 u124 124),Z1108,Z1108⟩,⟨Z1853,Z6863,Z1853,Z1853⟩,⟨(R u120 Z2871 120),(R Z7610 u58 58),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4746,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R Z1302 u90 90),Z5474,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2049,(R Z6996 u70 70),Z2049,Z2049⟩,⟨Z3352,(R Z7722 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4878,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5771 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z7232 u88 88),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3639,(R Z7836 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z5197,Z1009,Z1009⟩,⟨(R Z1623 u127 127),Z6739,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2628,(R Z7502 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z308,Z4494,Z308,Z308⟩,⟨(R (R Z1147 u70 70) u88 88),Z5329,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1887,(R Z6902 u70 70),Z1887,Z1887⟩,⟨(R u113 Z2934 113),(R Z7638 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4785,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1365,Z5537,Z1365,Z1365⟩,⟨Z2084,(R (R Z7020 u58 58) u70 70),Z2084,Z2084⟩,⟨Z3437,(R Z7753 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u16 Z786 16),Z4929,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1496,(R (R Z5867 u124 124) u127 127),Z1496,Z1496⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),Z7278,(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,⟨Z1042,Z5224,Z1042,Z1042⟩,⟨Z1664,Z6800,Z1664,Z1664⟩,⟨(R u113 Z2713 113),Z7535,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,(R Z4578 u124 124),Z340,Z340⟩,⟨Z1164,Z5377,Z1164,Z1164⟩,⟨Z1956,(R (R Z6944 u58 58) u70 70),Z1956,Z1956⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R Z7658 u58 58) u88 88),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z565,(R Z4810 u124 124),Z565,Z565⟩,⟨Z1401,Z5667,Z1401,Z1401⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u110 110),Z7102,(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R u106 (R Z2202 u105 105) 106) u110 110)⟩,⟨Z3505,Z7777,Z3505,Z3505⟩⟩,⟨⟨Z883,Z4956,Z883,Z883⟩,⟨(R u26 Z1520 26),(R Z6344 u58 58),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7414,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5002,Z979,Z979⟩,⟨Z1578,Z6556,Z1578,Z1578⟩,⟨Z2522,Z7448,Z2522,Z2522⟩⟩,⟨⟨Z184,(R Z4244 u124 124),Z184,Z184⟩,⟨Z1096,Z5272,Z1096,Z1096⟩,⟨(R u106 Z1775 106),Z6844,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R Z2810 u56 56),(R (R Z7577 u64 64) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z361 16),(R Z4706 u127 127),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1218,(R Z5451 u124 124),Z1218,Z1218⟩,⟨Z2020,(R (R Z6974 u70 70) u88 88),Z2020,Z2020⟩,⟨(R u120 Z3310 120),(R (R (R Z7687 u58 58) u64 64) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4858 u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1426 26),(R Z5746 u127 127),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2238 107),Z7196,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3575,(R Z7811 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,(R Z5028 u127 127),Z997,Z997⟩,⟨Z1600,(R (R Z6711 u58 58) u64 64),Z1600,Z1600⟩,⟨(R u113 Z2558 113),(R Z7482 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1112,(R (R Z5311 u124 124) u127 127),Z1112,Z1112⟩,⟨Z1864,Z6871,Z1864,Z1864⟩,⟨(R u120 Z2878 120),(R Z7617 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4769,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1309 26),Z5489,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2054,(R Z7001 u70 70),Z2054,Z2054⟩,⟨Z3372,(R Z7728 u58 58),Z3372,Z3372⟩⟩,⟨⟨Z750,(R Z4886 u124 124),Z750,Z750⟩,⟨Z1467,(R (R Z5787 u124 124) u127 127),Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z7239,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3654,(R Z7845 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4038 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R Z5205 u124 124),Z1023,Z1023⟩,⟨(R u16 Z1628 16),Z6758,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2651 u56 56),(R Z7507 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z321,Z4520,Z321,Z321⟩,⟨Z1151,(R Z5337 u124 124),Z1151,Z1151⟩,⟨(R u45 Z1892 45),(R Z6913 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2999,(R Z7643 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),Z4791,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1387,Z5544,Z1387,Z1387⟩,⟨(R u120 Z2089 120),(R (R Z7026 u64 64) u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3464,Z7760,Z3464,Z3464⟩⟩,⟨⟨(R u16 Z796 16),(R Z4936 u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1501,Z6008,Z1501,Z1501⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7286 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4102,Z160,Z160⟩,⟨Z1063,(R Z5234 u127 127),Z1063,Z1063⟩,⟨(R (R Z1676 u80 80) u88 88),Z6808,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2720 113),Z7547,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z344,Z4592,Z344,Z344⟩,⟨Z1187,(R Z5387 u124 124),Z1187,Z1187⟩,⟨Z1964,(R Z6949 u70 70),Z1964,Z1964⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7665 u58 58) u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u16 Z582 16),Z4816,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1408,Z5682,Z1408,Z1408⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R Z7117 u64 64) u88 88),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨Z3521,(R Z7781 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z922,(R Z4963 u124 124),Z922,Z922⟩,⟨(R u62 (R u26 Z1526 26) 62),Z6384,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u49 Z2495 49),(R Z7421 u58 58),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z5007,Z984,Z984⟩,⟨Z1582,(R Z6568 u64 64),Z1582,Z1582⟩,⟨(R u49 Z2528 49),Z7457,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z188,Z4256,Z188,Z188⟩,⟨Z1100,Z5278,Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z6850,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2817 120),(R Z7587 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z366,Z4735,Z366,Z366⟩,⟨(R Z1225 u56 56),(R Z5463 u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2032,(R (R (R Z6980 u58 58) u70 70) u88 88),Z2032,Z2032⟩,⟨Z3320,(R Z7696 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u109 Z660 109),Z4863,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1432,Z5756,Z1432,Z1432⟩,⟨Z2242,(R Z7215 u88 88),Z2242,Z2242⟩,⟨Z3596,(R (R Z7817 u58 58) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4003,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1001,Z5037,Z1001,Z1001⟩,⟨Z1606,(R (R Z6719 u70 70) u88 88),Z1606,Z1606⟩,⟨(R u49 Z2588 49),(R Z7487 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z4378,Z263,Z263⟩,⟨Z1126,Z5317,Z1126,Z1126⟩,⟨Z1875,(R Z6877 u64 64),Z1875,Z1875⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7625 u58 58),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1315 26),Z5521,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2062,(R Z7005 u70 70),Z2062,Z2062⟩,⟨Z3378,Z7733,Z3378,Z3378⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4902 u124 124) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1483,(R Z5810 u127 127),Z1483,Z1483⟩,⟨(R u45 Z2309 45),Z7251,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3680,(R Z7850 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,Z5211,Z1030,Z1030⟩,⟨Z1636,Z6783,Z1636,Z1636⟩,⟨(R u120 Z2667 120),Z7517,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z329,(R Z4544 u124 124),Z329,Z329⟩,⟨Z1155,Z5358,Z1155,Z1155⟩,⟨(R u109 Z1930 109),(R (R Z6934 u70 70) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u43 Z3018 43),(R Z7648 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4799,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,Z5561,Z1391,Z1391⟩,⟨Z2093,(R (R Z7032 u58 58) u70 70),Z2093,Z2093⟩,⟨Z3489,(R Z7765 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4941,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,(R (R Z6099 u64 64) u70 70),Z1509,Z1509⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7399 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3763⟩⟩,⟨⟨⟨Z166,(R Z4112 u124 124),Z166,Z166⟩,⟨Z1070,(R Z5255 u124 124),Z1070,Z1070⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6819 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u62 Z2742 62),(R Z7559 u58 58),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z348,(R Z4612 u124 124),Z348,Z348⟩,⟨Z1191,(R Z5409 u124 124),Z1191,Z1191⟩,⟨Z1970,(R (R Z6958 u64 64) u70 70),Z1970,Z1970⟩,⟨(R u109 Z3151 109),(R Z7669 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z607,Z4838,Z607,Z607⟩,⟨Z1412,Z5709,Z1412,Z1412⟩,⟨(R u43 Z2214 43),Z7133,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3546,Z7787,Z3546,Z3546⟩⟩,⟨⟨Z932,Z4969,Z932,Z932⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6445 u64 64),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2508 113),(R Z7425 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨Z1586,(R Z6600 u64 64),Z1586,Z1586⟩,⟨(R u113 Z2550 113),(R Z7467 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z192,(R Z4304 u124 124),Z192,Z192⟩,⟨Z1104,Z5287,Z1104,Z1104⟩,⟨Z1833,(R Z6854 u58 58),Z1833,Z1833⟩,⟨(R Z2839 u127 127),Z7601,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z370 16),Z4740,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1258 26),Z5468,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2044,(R Z6988 u70 70),Z2044,Z2044⟩,⟨Z3325,(R Z7711 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),Z4869,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1447,Z5763,Z1447,Z1447⟩,⟨(R u43 Z2250 43),Z7223,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3620,(R Z7831 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,(R Z5050 u127 127),Z1005,Z1005⟩,⟨Z1615,(R Z6725 u70 70),Z1615,Z1615⟩,⟨(R u113 Z2613 113),Z7491,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4396,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5322,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1882,(R (R Z6889 u70 70) u88 88),Z1882,Z1882⟩,⟨Z2893,(R Z7630 u58 58),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z486 78),Z4779,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1324 26),Z5527,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u120 Z2078 120),(R Z7012 u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z3388,(R Z7740 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z782 16),Z4925,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1489,(R Z5831 u127 127),Z1489,Z1489⟩,⟨(R u109 Z2320 109),Z7261,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),Z5217,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1647 u64 64),(R Z6792 u64 64),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2682 49),(R Z7529 u58 58),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z333,Z4560,Z333,Z333⟩,⟨Z1159,Z5368,Z1159,Z1159⟩,⟨Z1943,(R Z6938 u70 70),Z1943,Z1943⟩,⟨Z3061,(R Z7653 u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u107 Z554 107),Z4804,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1395,Z5653,Z1395,Z1395⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7052 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3498,Z7772,Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4951 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1515,(R Z6304 u88 88),Z1515,Z1515⟩,⟨(R Z2456 u64 64),(R Z7410 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3774⟩⟩,⟨⟨⟨Z174,Z4196,Z174,Z174⟩,⟨Z1082,Z5260,Z1082,Z1082⟩,⟨Z1731,(R Z6824 u88 88),Z1731,Z1731⟩,⟨(R u120 Z2763 120),(R (R Z7566 u58 58) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z352,Z4632,Z352,Z352⟩,⟨(R Z1196 u88 88),Z5420,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6962 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R Z7677 u64 64) u88 88),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4844,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1416 26),(R Z5716 u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2224 43),Z7147,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3551,Z7791,Z3551,Z3551⟩⟩,⟨⟨Z957,Z4991,Z957,Z957⟩,⟨(R u78 Z1559 78),(R Z6456 u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2512 113),(R Z7430 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,Z4997,Z969,Z969⟩,⟨Z1575,(R Z6528 u58 58),Z1575,Z1575⟩,⟨(R u113 Z2518 113),(R Z7443 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z4224,Z179,Z179⟩,⟨Z1093,Z5268,Z1093,Z1093⟩,⟨(R u106 Z1771 106),Z6840,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2787,(R Z7573 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z357,(R Z4672 u127 127),Z357,Z357⟩,⟨Z1206,Z5443,Z1206,Z1206⟩,⟨Z2006,(R (R Z6971 u70 70) u88 88),Z2006,Z2006⟩,⟨(R Z3235 u64 64),(R (R Z7684 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 Z638 45),Z4852,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1423,Z5733,Z1423,Z1423⟩,⟨(R u107 Z2230 107),Z7189,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3569,Z7798,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z994,Z5021,Z994,Z994⟩,⟨Z1591,(R Z6684 u58 58),Z1591,Z1591⟩,⟨(R u113 Z2555 113),(R Z7477 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4332,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1109,(R Z5297 u127 127),Z1109,Z1109⟩,⟨Z1856,(R Z6868 u64 64),Z1856,Z1856⟩,⟨(R u120 Z2872 120),(R Z7611 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4748 u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1304 u90 90),Z5476,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2050,(R Z6997 u70 70),Z2050,Z2050⟩,⟨Z3353,Z7724,Z3353,Z3353⟩⟩,⟨⟨Z724,(R Z4880 u124 124),Z724,Z724⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5773 u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z7234 u88 88),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3641,(R Z7839 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4023,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1017,Z5198,Z1017,Z1017⟩,⟨(R Z1624 u127 127),Z6742,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2648,(R Z7503 u88 88),Z2648,Z2648⟩⟩,⟨⟨Z309,Z4496,Z309,Z309⟩,⟨Z1148,Z5330,Z1148,Z1148⟩,⟨Z1888,(R Z6904 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2937 113),(R Z7639 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4787,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1371,(R Z5541 u127 127),Z1371,Z1371⟩,⟨(R u120 Z2085 120),(R (R Z7021 u64 64) u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3439,Z7754,Z3439,Z3439⟩⟩,⟨⟨(R u16 Z787 16),Z4930,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1497,Z5972,Z1497,Z1497⟩,⟨(R u45 Z2331 45),Z7280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨Z1044,Z5225,Z1044,Z1044⟩,⟨(R (R Z1672 u80 80) u88 88),Z6801,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2714 113),(R Z7537 u58 58),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,(R Z4580 u124 124),Z341,Z341⟩,⟨Z1167,(R Z5379 u124 124),Z1167,Z1167⟩,⟨Z1959,(R (R Z6945 u64 64) u70 70),Z1959,Z1959⟩,⟨(R Z3077 u64 64),(R (R Z7659 u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4812 u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1403,(R Z5669 u124 124),Z1403,Z1403⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u110 110),(R Z7108 u88 88),(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (R u106 (R Z2203 u105 105) 106) u110 110)⟩,⟨Z3506,Z7778,Z3506,Z3506⟩⟩,⟨⟨(R u26 Z894 26),Z4957,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1521,(R Z6348 u64 64),Z1521,Z1521⟩,⟨(R (R Z2485 u80 80) u110 110),Z7416,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5003,Z980,Z980⟩,⟨Z1579,(R Z6564 u58 58),Z1579,Z1579⟩,⟨(R u49 Z2523 49),Z7449,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,(R Z4250 u127 127),Z185,Z185⟩,⟨Z1097,(R Z5274 u124 124),Z1097,Z1097⟩,⟨Z1780,(R Z6846 u58 58),Z1780,Z1780⟩,⟨(R Z2811 u56 56),Z7582,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z363,(R Z4708 u127 127),Z363,Z363⟩,⟨Z1222,(R Z5453 u127 127),Z1222,Z1222⟩,⟨Z2021,(R (R Z6975 u70 70) u88 88),Z2021,Z2021⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7689,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4859,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1427 26),(R (R Z5751 u124 124) u127 127),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2239 107),Z7198,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3589,(R Z7813 u58 58),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,Z5031,Z998,Z998⟩,⟨Z1601,(R (R Z6712 u58 58) u64 64),Z1601,Z1601⟩,⟨Z2575,(R Z7484 u58 58),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1113,Z5313,Z1113,Z1113⟩,⟨Z1866,(R Z6872 u58 58),Z1866,Z1866⟩,⟨(R u120 Z2880 120),Z7618,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4770,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1310 26),(R Z5500 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2056,(R Z7002 u70 70),Z2056,Z2056⟩,⟨Z3373,(R Z7729 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z764,(R Z4888 u127 127),Z764,Z764⟩,⟨Z1468,Z5791,Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z7242,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3656,(R Z7846 u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4039 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1024,(R Z5207 u127 127),Z1024,Z1024⟩,⟨Z1630,(R Z6763 u64 64),Z1630,Z1630⟩,⟨(R Z2653 u56 56),(R Z7508 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z323,Z4528,Z323,Z323⟩,⟨Z1152,(R Z5339 u127 127),Z1152,Z1152⟩,⟨(R u45 Z1899 45),(R (R Z6915 u58 58) u70 70),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u43 Z3005 43),(R Z7644 u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4794,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1388,Z5546,Z1388,Z1388⟩,⟨Z2090,(R Z7028 u70 70),Z2090,Z2090⟩,⟨Z3465,(R Z7761 u58 58),Z3465,Z3465⟩⟩,⟨⟨(R u16 Z797 16),Z4937,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1503,Z6012,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7288 u58 58),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3759⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,⟨Z1064,Z5247,Z1064,Z1064⟩,⟨(R (R Z1677 u80 80) u88 88),Z6812,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2725 113),(R Z7551 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z345,Z4602,Z345,Z345⟩,⟨Z1188,Z5392,Z1188,Z1188⟩,⟨Z1965,(R Z6950 u70 70),Z1965,Z1965⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7666 u64 64) u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z589,Z4821,Z589,Z589⟩,⟨Z1409,Z5688,Z1409,Z1409⟩,⟨(R u43 Z2210 43),(R Z7127 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3524,Z7782,Z3524,Z3524⟩⟩,⟨⟨Z925,(R Z4965 u127 127),Z925,Z925⟩,⟨(R u62 Z1528 62),(R Z6397 u64 64),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2505 49),(R Z7422 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z5009 u124 124),Z985,Z985⟩,⟨Z1583,Z6588,Z1583,Z1583⟩,⟨(R u49 Z2529 49),(R Z7459 u58 58),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,Z4266,Z189,Z189⟩,⟨Z1101,Z5280,Z1101,Z1101⟩,⟨(R u107 Z1819 107),Z6851,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2819 120),Z7592,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4736,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1226 u56 56),Z5464,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2038,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2038,Z2038⟩,⟨Z3321,Z7697,Z3321,Z3321⟩⟩,⟨⟨(R u109 Z663 109),(R Z4865 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1433,(R Z5758 u124 124),Z1433,Z1433⟩,⟨(R u43 Z2247 43),Z7217,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3613,(R Z7822 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,(R Z5039 u124 124),Z1002,Z1002⟩,⟨Z1609,(R Z6721 u70 70),Z1609,Z1609⟩,⟨(R u113 Z2602 113),(R (R Z7488 u58 58) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4380,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1128,Z5318,Z1128,Z1128⟩,⟨Z1876,(R Z6880 u64 64),Z1876,Z1876⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7626 u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4775,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1318 26),Z5522,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2064,(R (R Z7007 u58 58) u70 70),Z2064,Z2064⟩,⟨Z3380,Z7734,Z3380,Z3380⟩⟩,⟨⟨(R Z774 u80 80),Z4921,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1484,Z5818,Z1484,Z1484⟩,⟨(R u45 Z2310 45),Z7253,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3682,(R (R Z7851 u58 58) u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z5212,Z1031,Z1031⟩,⟨(R u16 Z1637 16),Z6787,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u120 Z2673 120),(R Z7521 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z330,(R Z4552 u127 127),Z330,Z330⟩,⟨Z1156,(R Z5360 u124 124),Z1156,Z1156⟩,⟨(R u109 Z1931 109),(R Z6935 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u107 Z3041 107),(R (R Z7650 u58 58) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4801,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1392,(R Z5578 u124 124),Z1392,Z1392⟩,⟨(R u120 Z2094 120),(R (R Z7033 u64 64) u70 70),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3491,(R Z7767 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4942,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1510,(R (R Z6100 u64 64) u70 70),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7401,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3765⟩⟩,⟨⟨⟨Z167,(R Z4118 u127 127),Z167,Z167⟩,⟨Z1071,(R Z5257 u127 127),Z1071,Z1071⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6820 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u62 Z2751 62),(R Z7560 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z349,(R Z4618 u127 127),Z349,Z349⟩,⟨Z1192,(R Z5411 u127 127),Z1192,Z1192⟩,⟨Z1972,(R (R Z6959 u70 70) u88 88),Z1972,Z1972⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7672 u64 64) u88 88),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z611,Z4839,Z611,Z611⟩,⟨Z1413,Z5710,Z1413,Z1413⟩,⟨(R u43 Z2216 43),(R Z7136 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3547,Z7788,Z3547,Z3547⟩⟩,⟨⟨(R Z933 u90 90),Z4974,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1547,(R Z6447 u64 64),Z1547,Z1547⟩,⟨(R u113 Z2509 113),(R Z7426 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,Z5014,Z990,Z990⟩,⟨Z1587,Z6612,Z1587,Z1587⟩,⟨(R u113 Z2551 113),Z7471,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z193,Z4322,Z193,Z193⟩,⟨Z1105,(R Z5289 u124 124),Z1105,Z1105⟩,⟨Z1837,(R Z6855 u64 64),Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R Z7604 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,Z4741,Z372,Z372⟩,⟨Z1280,(R Z5470 u124 124),Z1280,Z1280⟩,⟨Z2046,(R (R Z6990 u58 58) u70 70),Z2046,Z2046⟩,⟨Z3328,Z7713,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4871,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1456,(R Z5765 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2251 43),(R Z7226 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3632,(R (R Z7832 u58 58) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,(R (R Z5055 u124 124) u127 127),Z1006,Z1006⟩,⟨(R Z1620 u127 127),(R Z6727 u70 70),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u113 Z2614 113),Z7497,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4404,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1143 u88 88),(R Z5324 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1884,(R Z6891 u70 70),Z1884,Z1884⟩,⟨(R u113 Z2921 113),(R (R Z7632 u58 58) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4781 u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R u26 Z1330 26) u58 58),Z5532,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2079,(R (R Z7014 u58 58) u70 70),Z2079,Z2079⟩,⟨Z3432,(R Z7746 u58 58),Z3432,Z3432⟩⟩,⟨⟨(R u16 Z783 16),Z4926,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1490,(R (R Z5836 u124 124) u127 127),Z1490,Z1490⟩,⟨(R u109 Z2321 109),(R Z7264 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R Z5219 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1652,(R Z6794 u88 88),Z1652,Z1652⟩,⟨(R u49 Z2688 49),(R Z7530 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z334,Z4564,Z334,Z334⟩,⟨Z1160,(R Z5370 u124 124),Z1160,Z1160⟩,⟨Z1950,(R Z6941 u70 70),Z1950,Z1950⟩,⟨Z3072,(R Z7654 u88 88),Z3072,Z3072⟩⟩,⟨⟨(R u107 Z556 107),Z4805,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,Z5658,Z1397,Z1397⟩,⟨(R u106 Z2196 106),(R Z7081 u64 64),(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨Z3500,(R Z7774 u58 58),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4952,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1516,Z6312,Z1516,Z1516⟩,⟨Z2478,(R Z7411 u88 88),Z2478,Z2478⟩,Z3793⟩⟩,⟨⟨⟨Z175,Z4212,Z175,Z175⟩,⟨Z1083,Z5261,Z1083,Z1083⟩,⟨Z1754,(R Z6825 u88 88),Z1754,Z1754⟩,⟨(R u120 Z2764 120),(R Z7567 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z353,(R Z4640 u124 124),Z353,Z353⟩,⟨(R Z1197 u88 88),Z5423,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6966 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7678 u88 88),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4846 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1417 26),Z5720,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),(R Z7151 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3557,(R Z7792 u58 58),Z3557,Z3557⟩⟩,⟨⟨Z958,Z4992,Z958,Z958⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6464 u88 88),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u113 Z2513 113),(R (R Z7432 u58 58) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27665 ok27665)
