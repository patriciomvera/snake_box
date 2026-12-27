import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 14966489108) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644899552838074382) (lf 9002776810074652622884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735783)) (node (node (lf 900812294115631238) (lf 113260301500446) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62125695639569) (lf 9002641686692668473352) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827015) (lf 130853293113386) (lf 1827015) (lf 1827015)) (lf 8121147495)) (node (node (lf 9731940489) (lf 116561655005256) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 8707601870102859120652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1843423) (lf 14093884496544902398014)) (node (node (lf 8191075032088930599054) (lf 105565330604086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575585) (lf 97866467393556) (lf 12953575585) (lf 12953575585)) (lf 62129453998121) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578930204810) (lf 950363985986175012) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16175079625) (lf 1098981674178215972) (lf 16175079625) (lf 16175079625)) (lf 13577312605488510992432)) (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (node (lf 864788446778294416) (lf 90169080578056) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 729161) (lf 9003056039848619868208) (lf 729161) (lf 729161)) (lf 1693419988264583272)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 7231916387398939181068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1594336947366314084) (lf 3326211)) (node (node (lf 10773348923201055662084) (lf 9371810780636921724982) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1026937276696404100) (lf 792723705108496420) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 136905372803241) (lf 3408193))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 122608164405296) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400632900) (lf 7010564480006927826982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846332147)) (node (node (lf 43432789811215) (lf 1835104) (lf 43432789811215) (lf 43432789811215)) (node (lf 169328146415636) (lf 104462731952136) (lf 169328146415636) (lf 169328146415636)) (node (lf 1007691) (lf 129754318340146) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 12282159251) (lf 136350046027806) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 81373390077966) (lf 69823350956063) (lf 69823350956063)) (lf 6778560549) (lf 3457297)) (node (node (lf 127005875298439) (lf 1004379691844468744) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532535098123534404) (lf 1098971778305130538) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906726059) (lf 3539273))) (node (node (node (lf 2751602697) (lf 138548129792016) (lf 2751602697) (lf 2751602697)) (node (lf 130304812884109) (lf 1827004) (lf 130304812884109) (lf 130304812884109)) (node (lf 974937) (lf 8707655929791062081578) (lf 974937) (lf 974937)) (lf 112434676557187077582389332)) (node (node (lf 26939175854089) (lf 113262180548666) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282290327) (lf 9002677717688710758412) (lf 12282290327) (lf 12282290327)) (node (lf 2056347) (lf 129755526299716) (lf 2056347) (lf 2056347)) (lf 1711436586065690716)) (node (node (lf 12550660251) (lf 109962437656616) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327646) (lf 1098966279941685268) (lf 864796144299327646) (lf 864796144299327646)) (lf 7449927751) (lf 3195173)) (node (node (lf 57727649128457) (lf 116011094343692) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 13154648132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057823917) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 15637749897) (lf 122607358967856) (lf 15637749897) (lf 15637749897)) (node (lf 13893165199) (lf 7010555471708161441828) (lf 13893165199) (lf 13893165199)) (lf 140203773452495)) (node (node (lf 2885787659) (lf 136350046027806) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161333661712) (lf 6051198663690790535176) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1630359) (lf 8707664940288851722288) (lf 1630359) (lf 1630359)) (lf 8523800631)) (node (node (lf 97317584773257) (lf 139651399532616) (lf 97317584773257) (lf 97317584773257)) (node (lf 105016045559963) (lf 7231871351402665394188) (lf 105016045559963) (lf 105016045559963)) (lf 1843297) (lf 140204578889967)) (node (node (lf 8191210140077751713934) (lf 105565599039546) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557105825) (lf 8560145015501272629268) (lf 106115557105825) (lf 106115557105825)) (lf 108807456308923179341512744) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1071972720797663268) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429406408) (lf 8781695104366632828964) (lf 131956429406408) (lf 131956429406408)) (lf 16175194349)) (node (node (lf 3020005381) (lf 109962706092076) (lf 3020005381) (lf 3020005381)) (node (lf 1466419) (lf 93467615510536) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 130853695766576) (lf 16711885013) (lf 16711885013)) (lf 1693419988130267224)) (node (node (lf 696341) (lf 136355548954736) (lf 696341) (lf 696341)) (node (lf 139101174472877) (lf 7010564465713276665868) (lf 139101174472877) (lf 139101174472877)) (lf 1925351) (lf 3178761)) (node (node (lf 125355869667493) (lf 9371954895824997842998) (lf 125355869667493) (lf 125355869667493)) (node (lf 12027736546106405347334) (lf 1062939682751217700) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8855486620552901755048) (lf 3522881))) (node (node (node (lf 4764852231) (lf 86871082516496) (lf 4764852231) (lf 4764852231)) (node (lf 103915460059277) (lf 14161412144) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704738771141) (lf 12617826342) (lf 134704738771141) (lf 134704738771141)) (lf 9224480056519836713138)) (node (node (lf 87420906365063) (lf 2080894) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638307680295) (lf 9003074032256896827400) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827037) (lf 12752224318) (lf 1827037) (lf 1827037)) (lf 16980599027)) (node (node (lf 819742003734659206) (lf 8264961087021922041886) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216672799) (lf 96766553096206) (lf 69823216672799) (lf 69823216672799)) (lf 15638241445) (lf 3408153)) (node (node (lf 1035927981128999046) (lf 1044951121154342920) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147973) (lf 882802294725836848) (lf 128106595147973) (lf 128106595147973)) (lf 16846250155) (lf 3490125))) (node (node (node (lf 79791760605864921497911300) (lf 105562780467216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486540) (lf 1099005866588143720) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 974919) (lf 8707664936990316838954) (lf 974919) (lf 974919)) (lf 139104933028069)) (node (node (lf 1225005488064790536) (lf 136351925076026) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16711688375) (lf 765699906978791436) (lf 16711688375) (lf 16711688375)) (node (lf 794717) (lf 130857453863016) (lf 794717) (lf 794717)) (lf 139105067180221)) (node (node (lf 1302559) (lf 7379517376979811090472) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 846766899831537684) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15638257863) (lf 3162407)) (node (node (lf 128104447402149) (lf 1044951121422778380) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 16375873652) (lf 15772278987) (lf 15772278987)) (lf 1080994218402152620) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 1342130966965354539) (lf 122608298491966) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 131405532684431) (lf 96768029491236) (lf 131405532684431) (lf 131405532684431)) (lf 1144046262788341966)) (node (node (lf 11476770955) (lf 100066832859176) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 738678308946083848) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288981) (lf 1044938479454978096) (lf 6510288981) (lf 6510288981)) (lf 16712130743)) (node (node (lf 6493974569610265067656) (lf 136353267253326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138001394393259) (lf 7010528436916257636364) (lf 138001394393259) (lf 138001394393259)) (lf 193520556818520) (lf 1148555359906676926)) (node (node (lf 123708011454609) (lf 113262583201856) (lf 123708011454609) (lf 123708011454609)) (node (lf 5704851525) (lf 107762072190996) (lf 5704851525) (lf 5704851525)) (lf 136905372803303) (lf 3408183))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 116011094556710) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429357200) (lf 130852890460196) (lf 131956429357200) (lf 131956429357200)) (lf 16175177961)) (node (node (lf 774698310208405636) (lf 136350985551916) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102266796662930) (lf 8707655911099364409352) (lf 102266796662930) (lf 102266796662930)) (node (lf 778333) (lf 12617924658) (lf 778333) (lf 778333)) (lf 16712114409)) (node (node (lf 116558232961156) (lf 139654620758136) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551150198956) (lf 1062952875548573708) (lf 138551150198956) (lf 138551150198956)) (lf 1876069) (lf 3326217)) (node (node (lf 1368103) (lf 9298276008120105762874) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 792724804620124198) (lf 15503843527) (lf 15503843527)) (lf 1925227) (lf 3227973))) (node (node (node (lf 13355786375) (lf 100065222246416) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 1044957721042681906) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704470204565) (lf 127554489745446) (lf 134704470204565) (lf 134704470204565)) (lf 8389566579)) (node (node (lf 711647915559436422) (lf 113261912113206) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11437512784544503480342) (lf 720654015100207116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 15973449838) (lf 1810587) (lf 1810587)) (lf 17114816747)) (node (node (lf 153937533648904) (lf 9371783745845017919518) (lf 153937533648904) (lf 153937533648904)) (node (lf 140200686117051) (lf 738678309751390228) (lf 140200686117051) (lf 140200686117051)) (lf 16443547845) (lf 3522841)) (node (node (lf 22542605918217) (lf 14966390792) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 103366039699506) (lf 15638012101) (lf 15638012101)) (lf 8389533805) (lf 3457359))) (node (node (node (lf 92918464454789) (lf 9298059812248247402512) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416605737) (lf 15839420524) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 12617859114) (lf 1777875) (lf 1777875)) (lf 9298276040563618513108)) (node (node (lf 9731956877) (lf 113262583201856) (lf 9731956877) (lf 9731956877)) (node (lf 136352328237224) (lf 1044923083876270092) (lf 136352328237224) (lf 136352328237224)) (node (lf 1024093) (lf 134156391448686) (lf 1024093) (lf 1024093)) (lf 139104127525053)) (node (node (lf 10551960982613777367054) (lf 8265042157312772997160) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 91269397528596) (lf 175926223028272) (lf 175926223028272)) (lf 16577781927) (lf 3326247)) (node (node (lf 11342766217) (lf 14966423564) (lf 11342766217) (lf 11342766217)) (node (lf 1495254456089526340) (lf 8560036937906308562980) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 1957999) (lf 3473761)))) (node (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 1826976) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181585) (lf 97867541135396) (lf 13893181585) (lf 13893181585)) (lf 62129856946225)) (node (node (lf 13624270987) (lf 116559507521576) (lf 13624270987) (lf 13624270987)) (node (lf 106114751733905) (lf 6125057697579801018376) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288969) (lf 104465416306736) (lf 6510288969) (lf 6510288969)) (lf 17114783927)) (node (node (lf 10403094675) (lf 131955623329876) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 93467883945996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 843877) (lf 3195139)) (node (node (lf 1008911880453079184) (lf 7084387493895012302902) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 130851816718356) (lf 117111478853765) (lf 117111478853765)) (lf 136905372803301) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 122608164356138) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 846773498109362214) (lf 1990867) (lf 1990867)) (lf 1085498367919587504)) (node (node (lf 94567463469188) (lf 1572928) (lf 94567463469188) (lf 94567463469188)) (node (lf 3422855189) (lf 8707664918298619166728) (lf 3422855189) (lf 3422855189)) (node (lf 778315) (lf 104465550524466) (lf 778315) (lf 778315)) (lf 2056315)) (node (node (lf 253975) (lf 100066161770526) (lf 253975) (lf 253975)) (node (lf 35738356244511) (lf 127552744914956) (lf 35738356244511) (lf 35738356244511)) (lf 7852630117) (lf 3293453)) (node (node (lf 10847144912192706764806) (lf 9150666041026793046100) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729259987013) (lf 103365502828586) (lf 57729259987013) (lf 57729259987013)) (lf 7181262891) (lf 3342663))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 116011631607876) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 6567833617236861780010) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306045013)) (node (node (lf 927828394254614662) (lf 138550679928886) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16577388723) (lf 6272559594774731063308) (lf 16577388723) (lf 16577388723)) (node (lf 1728715) (lf 129755123646526) (lf 1728715) (lf 1728715)) (lf 9372081034555501134010)) (node (node (lf 2080595979) (lf 9298275992726942973982) (lf 2080595979) (lf 2080595979)) (node (lf 105015911309471) (lf 103364831641620) (lf 105015911309471) (lf 105015911309471)) (lf 1892455) (lf 3473695)) (node (node (lf 57727112241161) (lf 950350790235832332) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143177) (lf 129754989854828) (lf 15638143177) (lf 15638143177)) (lf 139104396091627) (lf 3391829))) (node (node (node (lf 756683911430455428) (lf 100066161770526) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446957) (lf 16376389748) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777815) (lf 107763548586026) (lf 1777815) (lf 1777815)) (lf 1135041812513980628)) (node (node (lf 10805715087) (lf 136352327729216) (lf 10805715087) (lf 10805715087)) (node (lf 1531963) (lf 6493992581253686394892) (lf 1531963) (lf 1531963)) (lf 794719) (lf 1139548160517701820)) (node (node (lf 88521357582479) (lf 102266124582956) (lf 88521357582479) (lf 88521357582479)) (node (lf 21475369008) (lf 7010555462912068419604) (lf 21475369008) (lf 21475369008)) (lf 66528037642343) (lf 3309867)) (node (node (lf 97318121808009) (lf 122606285127700) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322920488879339946054) (lf 846770199440212004) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 13503584177088541573222) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 11879653513) (lf 116009483894820) (lf 11879653513) (lf 11879653513)) (node (lf 16040714443) (lf 93469494558756) (lf 16040714443) (lf 16040714443)) (lf 132507192058063)) (node (node (lf 900812294115631236) (lf 116558836432926) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62126769446929) (lf 76974940848136) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023647) (lf 134151828045866) (lf 2023647) (lf 2023647)) (lf 8121147447)) (node (node (lf 97317584773261) (lf 131954818023496) (lf 97317584773261) (lf 97317584773261)) (node (lf 11585104751532957843482) (lf 8781388846397831544844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1827023) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 855787293226024980) (lf 106115691323553) (lf 106115691323553)) (lf 66527500509225) (lf 3326257))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 128655344099466) (lf 1004407181514620964) (lf 128655344099466) (lf 128655344099466)) (node (lf 15101141137) (lf 12617809956) (lf 15101141137) (lf 15101141137)) (lf 1657386792662171696)) (node (node (lf 1140957195) (lf 139649252048936) (lf 1140957195) (lf 1140957195)) (node (lf 1080969475564863632) (lf 6494001586253917896712) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 991321) (lf 127555160834096) (lf 991321) (lf 991321)) (lf 1693419988264583256)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (node (lf 106115557187757) (lf 8707655913298387664908) (lf 106115557187757) (lf 106115557187757)) (lf 1892581) (lf 3350935)) (node (node (lf 95119098552453) (lf 8265069186607118663734) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554259588) (lf 103365100175396) (lf 125358554259588) (lf 125358554259588)) (lf 136904835670185) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059301) (lf 950363986791481392) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762089264516544363790356) (lf 8707664934791293583398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 9961376916589078724614) (lf 1966192) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 169332575715348) (lf 107761266884616) (lf 169332575715348) (lf 169332575715348)) (node (lf 614427) (lf 130853829984306) (lf 614427) (lf 614427)) (lf 8523833459)) (node (node (lf 10671546503) (lf 139648580960286) (lf 10671546503) (lf 10671546503)) (node (lf 34638576148511) (lf 738678309348737038) (lf 34638576148511) (lf 34638576148511)) (lf 15906709733) (lf 3490065)) (node (node (lf 100066833784966) (lf 950349690455752712) (lf 100066833784966) (lf 100066833784966)) (node (lf 12101460469257547055112) (lf 11409817642) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16846282987) (lf 3375437))) (node (node (node (lf 4899086345) (lf 139647641436176) (lf 4899086345) (lf 4899086345)) (node (lf 6936768500368374268044) (lf 1044957721847988286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 729111) (lf 9002803834970951778346) (lf 729111) (lf 729111)) (lf 139104933028083)) (node (node (lf 26939175837705) (lf 116560715481146) (lf 26939175837705) (lf 26939175837705)) (node (lf 16577388711) (lf 81373255860236) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956932425629850) (lf 130855037943876) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711436585663037532)) (node (node (lf 12550627475) (lf 123156577386536) (lf 12550627475) (lf 12550627475)) (node (lf 1144019871287689398) (lf 10738630676) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7449927719) (lf 3227941)) (node (node (lf 97318121824421) (lf 122608164110348) (lf 97318121824421) (lf 97318121824421)) (node (lf 647243) (lf 15570567272) (lf 647243) (lf 647243)) (lf 139104396091565) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 116010423418930) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040714383) (lf 8560081973902582349860) (lf 16040714383) (lf 16040714383)) (lf 1144046262788374758)) (node (node (lf 2885804043) (lf 138549069316126) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333628944) (lf 8707529810309797806088) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023575) (lf 97868346441776) (lf 2023575) (lf 2023575)) (lf 16712130803)) (node (node (lf 10805715081) (lf 116562057658446) (lf 10805715081) (lf 10805715081)) (node (lf 103916399648939) (lf 91268860657676) (lf 103916399648939) (lf 103916399648939)) (lf 1585320401457348696) (lf 140204578824383)) (node (node (lf 106113677910161) (lf 131953878499386) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460897) (lf 9002866873271107174420) (lf 12953460897) (lf 12953460897)) (lf 108807751456828358694338600) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 14161313828) (lf 59926672416811) (lf 59926672416811)) (node (lf 123159128375440) (lf 127554355527716) (lf 123159128375440) (lf 123159128375440)) (lf 132507192107185)) (node (node (lf 9887652990688889487364) (lf 116559775957036) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 6567833598545164107784) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 134152230699056) (lf 15101272265) (lf 15101272265)) (lf 136905775554793)) (node (node (lf 10000416900) (lf 138554572243056) (lf 10000416900) (lf 10000416900)) (node (lf 105565801365676) (lf 8707664920497642422284) (lf 105565801365676) (lf 105565801365676)) (lf 1990887) (lf 3211529)) (node (node (lf 1026915284316102788) (lf 9371810782835944980538) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13893181639) (lf 1098968479770247204) (lf 13893181639) (lf 13893181639)) (lf 9150634525732254580904) (lf 3547567))) (node (node (node (lf 9597689991) (lf 92368640737296) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 14966718512) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771093) (lf 9002866883166711824422) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 113809185431687) (lf 102266795671606) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437260579116744491030) (lf 129751499767816) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 13154877508) (lf 1810643) (lf 1810643)) (lf 16980599019)) (node (node (lf 153933104447496) (lf 9150404802561591132190) (lf 153933104447496) (lf 153933104447496)) (node (lf 11732696719070832541726) (lf 12617629710) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 16443613413) (lf 3424537)) (node (node (lf 126456052375686) (lf 1044957718224109576) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638012103) (lf 1044931881311469616) (lf 15638012103) (lf 15638012103)) (lf 15772246187) (lf 3539277))) (node (node (node (lf 92918464454791) (lf 109960827043856) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709974640019669132) (lf 1099005867393450088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 581655) (lf 97867943788586) (lf 581655) (lf 581655)) (lf 139104933028053)) (node (node (lf 79724190736521) (lf 138550948364346) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711606441) (lf 792721504743063564) (lf 16711606441) (lf 16711606441)) (node (lf 8389402717) (lf 134155988795496) (lf 8389402717) (lf 8389402717)) (lf 139104664527069)) (node (node (lf 10551960965571011592206) (lf 8264979106917989695528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019321196298398) (lf 8707601874500905631764) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15638257831) (lf 3211559)) (node (node (lf 11879653543) (lf 1044957718492545036) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 6494001601647080685604) (lf 13893197963) (lf 13893197963)) (lf 1135039063399415980) (lf 3375457)))) (node (node (node (node (lf 80273610948740) (lf 3457393) (lf 80273610948740) (lf 80273610948740)) (node (lf 1342130966025822218) (lf 116011631378500) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 8781650092016033906830) (lf 846774597486788644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144045712696983758)) (node (node (lf 13624254603) (lf 102265856147496) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766673) (lf 765699906710355976) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973385289) (lf 1062952877964492848) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 7231889365801174908940) (lf 105015911211163) (lf 105015911211163)) (lf 15101304993) (lf 1148553160883421374)) (node (node (lf 105563922088080) (lf 139650862661696) (lf 105563922088080) (lf 105563922088080)) (node (lf 6778593349) (lf 8707908119275567382548) (lf 6778593349) (lf 6778593349)) (lf 132506789404841) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1044957720237375526) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 134151425392676) (lf 696403) (lf 696403)) (lf 132507057856689)) (node (node (lf 79174300680324) (lf 139649520484396) (lf 79174300680324) (lf 79174300680324)) (node (lf 133053390700723) (lf 9002803816279254106120) (lf 133053390700723) (lf 133053390700723)) (node (lf 761931) (lf 8560145031993947045938) (lf 761931) (lf 761931)) (lf 16712114393)) (node (node (lf 116558232961156) (lf 139654889193596) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 12617613324) (lf 138551351550124) (lf 138551351550124)) (lf 7315726437) (lf 3178765)) (node (node (lf 1324087979945549830) (lf 9150539929242110165056) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13893165191) (lf 11141382182) (lf 13893165191) (lf 13893165191)) (lf 7449976939) (lf 3293509))) (node (node (node (lf 10134610055) (lf 102264245534736) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 1062965522482430002) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406084) (lf 9003074048749571244070) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852679253)) (node (node (lf 927820697673220230) (lf 116560447045686) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819292339) (lf 78074720927756) (lf 12819292339) (lf 12819292339)) (node (lf 1827019) (lf 16376103028) (lf 1827019) (lf 1827019)) (lf 17114816699)) (node (node (lf 153937533632520) (lf 9150539910550412492830) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115691372703) (lf 765699907515662356) (lf 106115691372703) (lf 106115691372703)) (lf 16443547813) (lf 3359007)) (node (node (lf 57727112241189) (lf 950340894631034892) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 855781796473192498) (lf 13490495625) (lf 13490495625)) (lf 7584194605) (lf 3490127))) (node (node (node (lf 110510650499205) (lf 9298113855443775946768) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055115281) (lf 15839518828) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827033) (lf 8707718980185845383210) (lf 1827033) (lf 1827033)) (lf 1135043461982863588)) (node (node (lf 88520417992841) (lf 116561118134336) (lf 88520417992841) (lf 88520417992841)) (node (lf 16644571318) (lf 1062937482385784844) (lf 16644571318) (lf 16644571318)) (lf 15101305045) (lf 1139548161054703836)) (node (node (lf 86441664369572064459407374) (lf 9371846801737359360040) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 21475369022) (lf 6494019607249497178132) (lf 21475369022) (lf 21475369022)) (lf 15503777959) (lf 3162411)) (node (node (lf 15637749927) (lf 116011094360078) (lf 15637749927) (lf 15637749927)) (node (lf 1495254456089526284) (lf 91270471270436) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 69826572574827) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3228021) (lf 2483101701) (lf 2483101701)) (node (lf 102266125508746) (lf 1004393987374891044) (lf 102266125508746) (lf 102266125508746)) (node (lf 16175079631) (lf 855787294299766820) (lf 16175079631) (lf 16175079631)) (lf 62129856913457)) (node (node (lf 11476885643) (lf 123156577386536) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607913) (lf 6493992579054663139336) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120967257) (lf 8707746005082144538672) (lf 8120967257) (lf 8120967257)) (lf 16577781943)) (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 6567833600744187363340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 876645) (lf 3227907)) (node (node (lf 123158188531856) (lf 7600896327959819272246) (lf 123158188531856) (lf 123158188531856)) (node (lf 125358554284229) (lf 134150351650836) (lf 125358554284229) (lf 125358554284229)) (lf 136904835899593) (lf 3244351))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 14161362986) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 8560081975002093977638) (lf 1728659) (lf 1728659)) (lf 1990771)) (node (node (lf 94567664820356) (lf 1638472) (lf 94567664820356) (lf 94567664820356)) (node (lf 7852154917) (lf 97865662087176) (lf 7852154917) (lf 7852154917)) (node (lf 680011) (lf 8707746006181656166450) (lf 680011) (lf 680011)) (lf 8523849851)) (node (node (lf 450583) (lf 102265185058846) (lf 450583) (lf 450583)) (node (lf 69823350956091) (lf 9003074034455920082956) (lf 69823350956091) (lf 69823350956091)) (lf 7315693637) (lf 3162383)) (node (node (lf 100616656707719) (lf 9298239993616737894484) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 882798996190953514) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235) (lf 3408201))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 127557510332520) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 846773498377797674) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131093)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 6493920523659648335884) (lf 12819292327) (lf 12819292327)) (node (lf 2056403) (lf 134153170223166) (lf 2056403) (lf 2056403)) (lf 2072701)) (node (node (lf 3959676955) (lf 94569274638376) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866551) (lf 855771900063236116) (lf 140200551866551) (lf 140200551866551)) (lf 7449944167) (lf 3490079)) (node (node (lf 26940786647049) (lf 1004393985764278284) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270217) (lf 1540256) (lf 14564270217) (lf 14564270217)) (lf 132507057873069) (lf 3473749))) (node (node (node (lf 900799099506311300) (lf 102265185058846) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695672337) (lf 5460866824533992112136) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728711) (lf 127554758180906) (lf 1728711) (lf 1728711)) (lf 1135043461982748884)) (node (node (lf 11879456911) (lf 138551351017536) (lf 11879456911) (lf 11879456911)) (node (lf 34638576115755) (lf 846766899294666764) (lf 34638576115755) (lf 34638576115755)) (lf 778319) (lf 9335178535360133824700)) (node (node (lf 105014166282391) (lf 105564659515436) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575613) (lf 8707655917696434176020) (lf 12953575613) (lf 12953575613)) (lf 62129454243881) (lf 3326251)) (node (node (lf 128104984289445) (lf 116011094409236) (lf 128104984289445) (lf 128104984289445)) (node (lf 12322848423038629232654) (lf 7010528450110397169700) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13503521126143666995278) (lf 3228003))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3228009) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15637815465) (lf 122606553661476) (lf 15637815465) (lf 15637815465)) (node (lf 13893197967) (lf 6567833613938326896676) (lf 13893197967) (lf 13893197967)) (lf 140203907735759)) (node (node (lf 1138699) (lf 123155906297886) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333661736) (lf 720654014831771656) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1826967) (lf 7010564485504485965872) (lf 1826967) (lf 1826967)) (lf 8523800691)) (node (node (lf 10805715085) (lf 136352864600136) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559987) (lf 90169349013516) (lf 105016045559987) (lf 105016045559987)) (lf 2089183) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104910) (lf 131953610063926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559217) (lf 1098981673104474132) (lf 12953559217) (lf 12953559217)) (lf 108807751488355205487820872) (lf 3375413))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1044951123033391140) (lf 1417261) (lf 1417261)) (node (lf 16174882961) (lf 8707718976887310499876) (lf 16174882961) (lf 16174882961)) (lf 1657386792662138928)) (node (node (lf 1140957189) (lf 1409068) (lf 1140957189) (lf 1140957189)) (node (lf 1080969475564830864) (lf 8560036922513145774088) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272277) (lf 9003074054247129382960) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466164312)) (node (node (lf 172051) (lf 138553498501216) (lf 172051) (lf 172051)) (node (lf 139101174472891) (lf 9002803818478277361676) (lf 139101174472891) (lf 139101174472891)) (lf 1925349) (lf 3514795)) (node (node (lf 125905692598437) (lf 9150512902146787754038) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 855774099891798052) (lf 1630279) (lf 1630279)) (lf 9150666052579048063176) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 1004407182319927344) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 97867675353126) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 9961593089371192508422) (lf 2031736) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 169332575600660) (lf 9003056017858387312648) (lf 169332575600660) (lf 169332575600660)) (node (lf 1007643) (lf 134152364916786) (lf 1007643) (lf 1007643)) (lf 8523833403)) (node (node (lf 12282224791) (lf 6863008537417445982238) (lf 12282224791) (lf 12282224791)) (node (lf 69823216705591) (lf 792721504877281294) (lf 69823216705591) (lf 69823216705591)) (lf 16443580645) (lf 3522833)) (node (node (lf 126456052383911) (lf 1004392885984198664) (lf 126456052383911) (lf 126456052383911)) (node (lf 12101532535098123534344) (lf 103365905481776) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16040943819) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 92368640737296) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 1062965523690389572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 680007) (lf 96768432144426) (lf 680007) (lf 680007)) (lf 136905641320661)) (node (node (lf 1225005488064806924) (lf 123157785346106) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9076653868811560468630) (lf 738678309214519308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 9003074085033454960744) (lf 1810525) (lf 1810525)) (lf 139105067245805)) (node (node (lf 12550627467) (lf 138549740404776) (lf 12550627467) (lf 12550627467)) (node (lf 9371810785588751548574) (lf 6272631656766815633428) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16040927463) (lf 3309861)) (node (node (lf 11342766245) (lf 950367282910494732) (lf 11342766245) (lf 11342766245)) (node (lf 876619) (lf 15839002732) (lf 876619) (lf 876619)) (lf 139104127590573) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 122607493185586) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 8707655926492527198244) (lf 113813078204559) (lf 113813078204559)) (lf 1080995317913796814)) (node (node (lf 9597722763) (lf 139648580960286) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766697) (lf 9002677715489687502856) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002143725928598) (lf 855787295105073200) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114800375)) (node (node (lf 11879456905) (lf 123159127523406) (lf 11879456905) (lf 11879456905)) (node (lf 103916399648923) (lf 6494019602851450667020) (lf 103916399648923) (lf 103916399648923)) (lf 1585320401457348696) (lf 1148555360443678942)) (node (node (lf 123705863954577) (lf 136351925076026) (lf 123705863954577) (lf 123705863954577)) (node (lf 869299194305052832) (lf 104463537258516) (lf 869299194305052832) (lf 869299194305052832)) (lf 108807751488355205487591464) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 14966620196) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955221397648) (lf 9003074047650059616292) (lf 131955221397648) (lf 131955221397648)) (lf 16175194345)) (node (node (lf 95117487743115) (lf 123156845821996) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 846773496096096264) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950553) (lf 855787295239290930) (lf 16711950553) (lf 16711950553)) (lf 16712130805)) (node (node (lf 116558232961156) (lf 139654083887216) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550138) (lf 97865930522636) (lf 138551351550138) (lf 138551351550138)) (lf 1990891) (lf 3227913)) (node (node (lf 125355601207428) (lf 9150539925943575281722) (lf 125355601207428) (lf 125355601207428)) (node (lf 15503794375) (lf 11007164452) (lf 15503794375) (lf 15503794375)) (lf 9150666052579047833768) (lf 3178821))) (node (node (node (lf 10134560903) (lf 94567664025616) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 116011094655026) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 104464745218086) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123)) (node (node (lf 113810124972175) (lf 105565330604086) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544503578662) (lf 130851011411976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810635) (lf 15570796648) (lf 1810635) (lf 1810635)) (lf 16980598971)) (node (node (lf 153937533648916) (lf 9371765731446508404766) (lf 153937533648916) (lf 153937533648916)) (node (lf 106115691405495) (lf 129751902421006) (lf 106115691405495) (lf 106115691405495)) (lf 15906676933) (lf 3473689)) (node (node (lf 1384489) (lf 1062965519663857672) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 1062946279820984368) (lf 13490512009) (lf 13490512009)) (lf 1941613) (lf 3359055))) (node (node (node (lf 110510650499207) (lf 116557896908816) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488437388) (lf 15571083368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974871) (lf 1044938479052324906) (lf 974871) (lf 974871)) (lf 136905641205973)) (node (node (lf 88520417992845) (lf 139650460008506) (lf 88520417992845) (lf 88520417992845)) (node (lf 16711688361) (lf 103364831576076) (lf 16711688361) (lf 16711688361)) (node (lf 761941) (lf 130857722298476) (lf 761941) (lf 761941)) (lf 139104664527037)) (node (node (lf 10551960982613777399830) (lf 7600959370658021179432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 90169885884436) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3227943)) (node (node (lf 97318121824393) (lf 1098994316951322636) (lf 97318121824393) (lf 97318121824393)) (node (lf 128656686538890) (lf 846768000416923684) (lf 128656686538890) (lf 128656686538890)) (lf 1135037413930598572) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383498) (lf 129756533358700) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15101190345) (lf 7010564478907416199204) (lf 15101190345) (lf 15101190345)) (lf 1974385)) (node (node (lf 10403045515) (lf 105564391079976) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607917) (lf 792721504474628104) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901717) (lf 12617908272) (lf 8120901717) (lf 8120901717)) (lf 16577880247)) (node (node (lf 3422724115) (lf 139651802185806) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610987) (lf 8707628891700623392780) (lf 138001528610987) (lf 138001528610987)) (lf 15101272225) (lf 9408965512754617893054)) (node (node (lf 123156108132496) (lf 139652204838996) (lf 123156108132496) (lf 123156108132496)) (node (lf 11953940565910847266820) (lf 127553281785876) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 136904835915977) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 1062965521677123622) (lf 59926672416805) (lf 59926672416805)) (node (lf 942163) (lf 846770199574429734) (lf 942163) (lf 942163)) (lf 16175177905)) (node (node (lf 774698310208405636) (lf 1490998) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133053122240658) (lf 96766150443016) (lf 133053122240658) (lf 133053122240658)) (node (lf 1007709) (lf 8707718984583891894322) (lf 1007709) (lf 1007709)) (lf 16712016089)) (node (node (lf 14228299908) (lf 92369580261406) (lf 14228299908) (lf 14228299908)) (node (lf 1564735) (lf 104463000387596) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3195149)) (node (node (lf 1324114369164148775) (lf 9298113881832055013440) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1035941177416278150) (lf 792727003643379754) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7315742763) (lf 3342661))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 14161428530) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117540287063797563540) (lf 129753513033766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 927828394321764490) (lf 123157516910646) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282388647) (lf 720657313635139596) (lf 12282388647) (lf 12282388647)) (node (lf 2056415) (lf 9003056047545201262654) (lf 2056415) (lf 2056415)) (lf 16846315707)) (node (node (lf 1269787) (lf 9298113863140357341214) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 792721505279934484) (lf 140200686117047) (lf 140200686117047)) (lf 15369543845) (lf 3408159)) (node (node (lf 26940786663433) (lf 116009215295500) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 11946688562) (lf 128107668906181) (lf 128107668906181)) (lf 8389500973) (lf 3539279))) (node (node (node (lf 110512261111941) (lf 92369580261406) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695672361) (lf 15973736558) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777863) (lf 104465013653546) (lf 1777863) (lf 1777863)) (lf 1135043461982863572)) (node (node (lf 9731956873) (lf 123158187999296) (lf 9731956873) (lf 9731956873)) (node (lf 16644489384) (lf 10738565132) (lf 16644489384) (lf 16644489384)) (lf 16980386013) (lf 1139548161054703804)) (node (node (lf 88521357615247) (lf 9150593959243499175976) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028272) (lf 8707628896098669903892) (lf 175926223028272) (lf 175926223028272)) (lf 9076870068535266164902) (lf 3195179)) (node (node (lf 128104447402121) (lf 1098994317085540366) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 6494019616045590200356) (lf 1695823) (lf 1695823)) (lf 62129856929871) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 128655344107691) (lf 1004399484933111844) (lf 128655344107691) (lf 128655344107691)) (node (lf 15101190289) (lf 1044938478649671716) (lf 15101190289) (lf 15101190289)) (lf 62129722695729)) (node (node (lf 13624500363) (lf 131952670539816) (lf 13624500363) (lf 13624500363)) (node (lf 132503030800529) (lf 8560027915313891016712) (lf 132503030800529) (lf 132503030800529)) (node (lf 794713) (lf 107763951239216) (lf 794713) (lf 794713)) (lf 2039929)) (node (node (lf 12013723795) (lf 138552693194836) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 846773496364531724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 876647) (lf 3252619)) (node (node (lf 1351717) (lf 8264979114614571089974) (lf 1351717) (lf 1351717)) (node (lf 116561655931012) (lf 747687708834709540) (lf 116561655931012) (lf 116561655931012)) (lf 136904835899561) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511147) (lf 14966669354) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 8707655927592038826022) (lf 1744981) (lf 1744981)) (lf 111830139851395719213236274)) (node (node (lf 1171471) (lf 1687630) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 855787292420718600) (lf 7852154901) (lf 7852154901)) (node (lf 1007699) (lf 8707908135768241799218) (lf 1007699) (lf 1007699)) (lf 8389615731)) (node (node (lf 3691241495) (lf 105563719991326) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 129751768203276) (lf 35738356211743) (lf 35738356211743)) (lf 7315693605) (lf 3293455)) (node (node (lf 127005875314855) (lf 9298276037806919712880) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 1044928582776586282) (lf 57729259986953) (lf 57729259986953)) (lf 16846266603) (lf 3424585))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 134154580099188) (lf 130304812884133) (lf 130304812884133)) (node (lf 778329) (lf 7010555475006696325162) (lf 778329) (lf 778329)) (lf 8389566565)) (node (node (lf 9346855575561) (lf 105565599039546) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292311) (lf 7231790286609372577804) (lf 12819292311) (lf 12819292311)) (node (lf 1728667) (lf 127556503011396) (lf 1728667) (lf 1728667)) (lf 1711436586065756268)) (node (node (lf 10671579283) (lf 100066832859176) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 882793497827508244) (lf 140200551866527) (lf 140200551866527)) (lf 7047274567) (lf 3522847)) (node (node (lf 57727649128485) (lf 950356287794053132) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 1098982773421408318) (lf 15638012041) (lf 15638012041)) (lf 139104127639725) (lf 3490133))) (node (node (node (lf 7379454313395251101828) (lf 105563719991326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416572945) (lf 720652915320127496) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023635) (lf 9003074050948594499626) (lf 2023635) (lf 2023635)) (lf 2023543)) (node (node (lf 88520417976457) (lf 139650862661696) (lf 88520417976457) (lf 88520417976457)) (node (lf 11584834533905444192282) (lf 7010501415318493364236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1040479) (lf 1139544861982818492)) (node (node (lf 105014166282383) (lf 138550008840236) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421873) (lf 96766955749396) (lf 106115691421873) (lf 106115691421873)) (lf 66528037642313) (lf 3178801)) (node (node (lf 11342749833) (lf 1062965520469164052) (lf 11342749833) (lf 11342749833)) (node (lf 12322920488879339945998) (lf 8560054952304818077732) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13503584176538450182222) (lf 3309923))))) (node (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 128104984289417) (lf 122606956314666) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714439) (lf 846773497975144484) (lf 16040714439) (lf 16040714439)) (lf 140203773485263)) (node (node (lf 1006739467) (lf 131951999451166) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 78074452492296) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023623) (lf 8560090987698906873904) (lf 2023623) (lf 2023623)) (lf 8523800679)) (node (node (lf 11879456909) (lf 138551887888456) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559979) (lf 846767998806310924) (lf 105016045559979) (lf 105016045559979)) (lf 1826975) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 136351656640566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953559201) (lf 12617678868) (lf 12953559201) (lf 12953559201)) (lf 108807751488355205487820840) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3473785) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1044957720103157796) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079569) (lf 104464611000356) (lf 16175079569) (lf 16175079569)) (lf 132507192107241)) (node (node (lf 3020038157) (lf 100067101294636) (lf 3020038157) (lf 3020038157)) (node (lf 8855301943827363070096) (lf 91268592222216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14564368585) (lf 129754184122416) (lf 14564368585) (lf 14564368585)) (lf 1693419988264484952)) (node (node (lf 172037) (lf 139653010145376) (lf 172037) (lf 172037)) (node (lf 139100906021037) (lf 96766418878476) (lf 139100906021037) (lf 139100906021037)) (lf 1990885) (lf 3547567)) (node (node (lf 94569275629700) (lf 9371873831031705026614) (lf 94569275629700) (lf 94569275629700)) (node (lf 5302198343) (lf 882795697656070180) (lf 5302198343) (lf 5302198343)) (lf 9150666052579048063144) (lf 3506497))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 1044957720908464176) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974708232082422267924) (lf 855787294433984550) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 2064508) (lf 87420906365067) (lf 87420906365067)) (node (lf 1499191) (lf 127552476479496) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1044939579771912254) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114833147)) (node (node (lf 12282159239) (lf 7600878300367170224158) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705567) (lf 10738581518) (lf 69823216705567) (lf 69823216705567)) (lf 15638241477) (lf 3375385)) (node (node (lf 126455112851590) (lf 1004399483054063624) (lf 126455112851590) (lf 126455112851590)) (node (lf 13490512069) (lf 855780696961564720) (lf 13490512069) (lf 13490512069)) (lf 16040943787) (lf 3457357))) (node (node (node (lf 4899282953) (lf 7822176171160722800656) (lf 4899282953) (lf 4899282953)) (node (lf 8707655931444491223180) (lf 1062977069569114216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 778263) (lf 7010564482205951082538) (lf 778263) (lf 778263)) (lf 139104664576213)) (node (node (lf 1225005488064806920) (lf 131953878499386) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12953510057) (lf 747685508469276684) (lf 12953510057) (lf 12953510057)) (node (lf 6510321749) (lf 129757942218856) (lf 6510321749) (lf 6510321749)) (lf 139105067245757)) (node (node (lf 837756402512576650) (lf 139649252048936) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019871287689374) (lf 6493992585651732906004) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 16577798375) (lf 3326245)) (node (node (lf 92919941079177) (lf 1004410478438940684) (lf 92919941079177) (lf 92919941079177)) (node (lf 614411) (lf 15973220462) (lf 614411) (lf 614411)) (lf 1135039063399416036) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 1342104577746755594) (lf 14161510560) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 131405532717199) (lf 9002803831672416895012) (lf 131405532717199) (lf 131405532717199)) (lf 1144046262788374734)) (node (node (lf 10403029131) (lf 1376296) (lf 10403029131) (lf 10403029131)) (node (lf 97318390276241) (lf 81372987424776) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777753) (lf 882808892869345328) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 11879587985) (lf 131955220676686) (lf 11879587985) (lf 11879587985)) (node (lf 103916399583387) (lf 846770197829599244) (lf 103916399583387) (lf 103916399583387)) (lf 1585320401457348696) (lf 1148555360443547838)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 8707745989688981749780) (lf 1613893) (lf 1613893)) (lf 108807751488355205353373736) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 1004399485067329574) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429406352) (lf 129753378816036) (lf 131956429406352) (lf 131956429406352)) (lf 16175194289)) (node (node (lf 95117487743109) (lf 131952938975276) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213631667) (lf 8560081958509419560968) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711885001) (lf 1098981675117740082) (lf 16711885001) (lf 16711885001)) (lf 16712130793)) (node (node (lf 14228299922) (lf 138555109113976) (lf 14228299922) (lf 14228299922)) (node (lf 1135012671898730668) (lf 1044938477039058956) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 133056612319460) (lf 3293449)) (node (node (lf 125355869642884) (lf 9371954898024021098554) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512007) (lf 765703206855852070) (lf 13490512007) (lf 13490512007)) (lf 9150666052578913616040) (lf 3195205))) (node (node (node (lf 11208302727) (lf 1179664) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 1044951123972915250) (lf 103915728511141) (lf 103915728511141)) (node (lf 134705007206549) (lf 107763280150566) (lf 134705007206549) (lf 134705007206549)) (lf 66528306159701)) (node (node (lf 113810124955787) (lf 109963377180726) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437512784544503578646) (lf 134149546344456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 15839232108) (lf 2056413) (lf 2056413)) (lf 17114816755)) (node (node (lf 1261056275651919880) (lf 8264979101420431556638) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691405471) (lf 134149948997646) (lf 106115691405471) (lf 106115691405471)) (lf 15906676901) (lf 3490073)) (node (node (lf 26940786663461) (lf 14161084424) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 11812470832) (lf 128106595147913) (lf 128106595147913)) (lf 7584194661) (lf 3440975))) (node (node (node (lf 110512261111943) (lf 7822320286348798918672) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 1099008065611399276) (lf 1450033) (lf 1450033)) (node (lf 103367511432038938879508502) (lf 1062952877561839658) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664461525)) (node (node (lf 97316511015053) (lf 109964048269376) (lf 97316511015053) (lf 97316511015053)) (node (lf 12886393000) (lf 882793497290637324) (lf 12886393000) (lf 12886393000)) (node (lf 8389369941) (lf 134156257230956) (lf 8389369941) (lf 8389369941)) (lf 139104664395965)) (node (node (lf 10551960982613777399822) (lf 7822320299542938452008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 8707610881700160389140) (lf 175926223028272) (lf 175926223028272)) (lf 16040911015) (lf 3309863)) (node (node (lf 128104984289447) (lf 14161117196) (lf 128104984289447) (lf 128104984289447)) (node (lf 7315431437) (lf 7010510435711887654948) (lf 7315431437) (lf 7315431437)) (lf 1135039063399366828) (lf 3440993)))) (node (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 134155385176180) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174932169) (lf 8707664933691781955620) (lf 16174932169) (lf 16174932169)) (lf 62129856946281)) (node (node (lf 11476787339) (lf 109962437656616) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833297) (lf 10738532360) (lf 132503030833297) (lf 132503030833297)) (node (lf 729173) (lf 8707718983484380266544) (lf 729173) (lf 729173)) (lf 17114783975)) (node (node (lf 10134659219) (lf 123159530176596) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 9002776796880513089548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1013431976714764448) (lf 3162371)) (node (node (lf 123158188531870) (lf 139654083887216) (lf 123158188531870) (lf 123158188531870)) (node (lf 125908377215173) (lf 129752305074196) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915945) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 14966636582) (lf 59926672416781) (lf 59926672416781)) (node (lf 1745107) (lf 93469628776486) (lf 1745107) (lf 1745107)) (lf 16175145137)) (node (node (lf 94567664820362) (lf 1523770) (lf 94567664820362) (lf 94567664820362)) (node (lf 133053390676114) (lf 8560090965708674318344) (lf 133053390676114) (lf 133053390676114)) (node (lf 761883) (lf 9002866889763781591090) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 1237015) (lf 8264898036627138740254) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 107761535320076) (lf 35738356244535) (lf 35738356244535)) (lf 7047258149) (lf 3244301)) (node (node (lf 1324114368224616454) (lf 9298276011418640646208) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1646665) (lf 801734202898137130) (lf 1646665) (lf 1646665)) (lf 7449960491) (lf 3293511))) (node (node (node (lf 13355835527) (lf 109960827043856) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 14966734898) (lf 130304812916909) (lf 130304812916909)) (node (lf 9003002018649834406036) (lf 134151559610406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8389599349)) (node (node (lf 927828394321764486) (lf 136351656640566) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12282388631) (lf 6051198665889813790732) (lf 12282388631) (lf 12282388631)) (node (lf 1826971) (lf 127556100358206) (lf 1826971) (lf 1826971)) (lf 16846250171)) (node (node (lf 2080595987) (lf 9371954882630858309662) (lf 2080595987) (lf 2080595987)) (node (lf 140200686117023) (lf 801728704534691860) (lf 140200686117023) (lf 140200686117023)) (lf 9003074085041038983332) (lf 3440927)) (node (node (lf 57727649128487) (lf 950349690724188172) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 107764757299268) (lf 128106595131529) (lf 128106595131529)) (lf 110016824881924623630630956) (lf 3375445))) (node (node (node (lf 110512261177481) (lf 1294366) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416605713) (lf 16376291444) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023641) (lf 8707746001783609655338) (lf 2023641) (lf 2023641)) (lf 1117027414004498644)) (node (node (lf 97317584773263) (lf 131954281152576) (lf 97317584773263) (lf 97317584773263)) (node (lf 16644571304) (lf 6272631652368769122316) (lf 16644571304) (lf 16644571304)) (lf 16980353237) (lf 1139548161054572732)) (node (node (lf 105014166282395) (lf 9371954888128416448552) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028272) (lf 93468420816916) (lf 175926223028272) (lf 175926223028272)) (lf 1908841) (lf 3244331)) (node (node (lf 11879653541) (lf 116009215361044) (lf 11879653541) (lf 11879653541)) (node (lf 61028197523471) (lf 6567806592340562624548) (lf 61028197523471) (lf 61028197523471)) (lf 69826572574799) (lf 3539297)))) (node (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 128654404575370) (lf 122608164306980) (lf 128654404575370) (lf 128654404575370)) (node (lf 16174932113) (lf 1062952877159186468) (lf 16174932113) (lf 16174932113)) (lf 1657386792662171752)) (node (node (lf 7453250302387237781643) (lf 136350717116456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607889) (lf 9002749773083725561864) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901705) (lf 8707908134668730171440) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164312)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (node (lf 9224218816401005428890) (lf 7010555458514021908492) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 942187) (lf 3293443)) (node (node (lf 3020234789) (lf 9371783759039157452854) (lf 3020234789) (lf 3020234789)) (node (lf 125357748953220) (lf 765702107344224292) (lf 125357748953220) (lf 125357748953220)) (lf 136905372803273) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 116011094638640) (lf 97318390292621) (lf 97318390292621)) (node (lf 64327135043605) (lf 96768163708966) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 43431850270731) (lf 1736788) (lf 43431850270731) (lf 43431850270731)) (node (lf 7852040213) (lf 12617580552) (lf 7852040213) (lf 7852040213)) (node (lf 679963) (lf 127555295051826) (lf 679963) (lf 679963)) (lf 8389615723)) (node (node (lf 10671546515) (lf 123155906297886) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 134149814779916) (lf 69823350956087) (lf 69823350956087)) (lf 7852564517) (lf 3375377)) (node (node (lf 127004935774343) (lf 950336496316022792) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 1062942981286101034) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 3457353))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1728700) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 7231916403891613597738) (lf 729159) (lf 729159)) (lf 8389566549)) (node (node (lf 26939175854093) (lf 109963645616186) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454263) (lf 8707529812508821061644) (lf 16577454263) (lf 16577454263)) (node (lf 2056395) (lf 9003074065242245660740) (lf 2056395) (lf 2056395)) (lf 1711436586065756252)) (node (node (lf 10671579275) (lf 102265856147496) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 1062937482922655764) (lf 140200551833759) (lf 140200551833759)) (lf 7047274535) (lf 3178789)) (node (node (lf 57727112224777) (lf 950357387305697292) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 12751994942) (lf 128107668906121) (lf 128107668906121)) (lf 139104396091621) (lf 3539285))) (node (node (node (lf 900812293645844612) (lf 109961766567966) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446953) (lf 6567671468958578475016) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728663) (lf 129753781469226) (lf 1728663) (lf 1728663)) (lf 8523817079)) (node (node (lf 97316510998665) (lf 113263120072776) (lf 97316510998665) (lf 97316510998665)) (node (lf 11585104751532957909034) (lf 8560027917512914272268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 778271) (lf 14093884496544902529118)) (node (node (lf 105014032031887) (lf 102266795671606) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575601) (lf 846774596413046804) (lf 12953575601) (lf 12953575601)) (lf 66528037642281) (lf 3211569)) (node (node (lf 15637749925) (lf 14161182740) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339913230) (lf 8707628904894762926116) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 140203907735787) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p25765 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a708c6831a0d143e3808e110a1d395e19b83729cab141c1ae8d0a9ca7127c2be86a69ca315ac2d44e4f88d20f12726c5991c9614ba71bc3251c6d392e2ec86cb0de539262a481a89c43141c1a78d0a88af13dc22b47538f3e1e9c41e87f50ea61fcc710816c9b3f10dc6cf4e478a1604e43fb816d0ebb1eac3ae4e4589c21bda721c7ef1c8320943a54e3f8cbe37c271ec68f0d1614ba6e8cdd102d938ee41a88330dc138e635d8e009c6f1b3437b4e358f3e1e9c41e87f50ea61fcc0b684b70a1d380619f8e011c1937366e6883a86e31e7c1b8481b903a206a719c50506ae060c270870e9c37386c3a94e31893a13e40ad808302d938be205860c9c5b1b44367852e9c5700cc09580110171384e21c86cf0c91143627c850c9a9310dc6a4475b8eb6384c1ba4e29886e115a713c43708a538963fa87f29a2f046c15840839a2e0532040c081000e020a711c4f50ded37862cc8de09af315942a18d789c43118c28746018d1a141433186690d8e180270fc6c10dbd38761558cac8c031c342ffc5ff0c0214ba6f6c4fd1bd9386e41e87ea9c33141c1a98e17828a060a6f6c50f0fd620f43a9883b1bd938162808e0482bf057c06381809be3125c2198df08f2b1eac3ca4e158fe6384e3fa87a68fb310cc24b8139025205343a38749107a20d43a987d902da12dc2224e0b89ce382a708c7eb1c1f20f441d4e0d89fa1a2419f87009c1704a46f94e0989fa1a241a487009c0f0d640a28d0a9c0b12a427985169c071c04700c83b107a37fe3cf83729bfb056c36084ff027a0aac1a183010f3220d43aa816c9bcf14046f34dfb9a421b7a6fcc835106537de27f833902b605b26fac7dd0fea20e436f47bb8fb220d43dd4df388661244222858f1a0137c6222814d1bdf1f6441a87489bdb05b423687009bd71b4c3468de98a0a0d443874de7895a375a6f2c5650e19378e36f850f1a4334844194de18d1a14142c8852f0da217fc3864ddf8182039a6eec4370cda170c2974ddb8cc619a42974dd98fea1d6a6ebc4f50a2d37563518dd38fe61fd44144dd186e6373e3a98dcd907a1e7a6e5c6bb0dbd37260af81829b8f00a40d04dc5894605423b4c0910bdd1ca60348769105a1ca22b8c5730ae212326e1c6d31b831a643874d778ae635da6bacd7505c6367624685731b3935d60e282f10d1e35d26dfc52d023e0ada6dec033017136ee414874f8fea1d3a6dcc091016136de2a185e89b6b03bc058475184c21d426d9c5c1012209341104db18dda152c2f64daf8136138a05dc54b0ded02de05b8009017536b62e0821c9b5718cc2a1856b03de169a6d4c5510ce5369e2db8da09b4b15ac0f7880c9b470344029848c9b43022c1094d9f89e6115a6cec05b038d366e04b821e8ea300cc05c8751066536663b9875e9b2f190c15a47b38fd21eca6cacd630ebd364e1c282571b231bb41994d8f82363636019812a9b1708fc6c4c0910435361e2b3852e9b03185c6c04d85875e004a6c1c43f072936062d985d69aff021c06f80aa9afb129c2464d7b879216a26bcc6270b5135de02d81c89aeb15cc24645c580761712402c81d100935ce0b2816300251cd641787349ae320f440f4d6f8eee1c7469c460b8a5a182a38bc717000935b60b1831a8e331c640024d6b8ab6186c2c34d698b92138a3a8c6f10dd2024a145cd5b05151c9e0a886fd8e4e1d4237ac6f5099e1bf26b3c05b0919359601a825b034d203602a81c68e471c8c4064d63905a1da23b6c03d0aaa06b238ec71d0ed91ffe29087230ffd104602b84111ac315b41da4d5f8bce35762de85bf09c5356e3b4882d0ef935662a98643035e002c15a4d578c8619ca6aac0890452083a6a9c76b0eeb20bc3ba4d4583c6354c0d585230a4a35126a9c0070012071c6a8c529043d353e2e0821e9a9b00f42aa839e9a9700f42aa83a09a9312a422c4773905a1dca6a3c5c10bd135160e3800d043d1ce63f487388f6320743d84d438c860ada6a0c03d0aaa06aa405c80b0ec720743b14d3f8b9602741104d3d8236190c18582b69a77154c32182b7001606ba3fdc71d0ff614822f7c5c7043d17ae2f585250bdd34e602381b69a6f1cfc69ac83d0ea534ce2a385a481af153437940d581aa003406b4d318c8619da697c0431a5b157c0db4d2b904620943d147bf904e16be40a87be8b5b16bc29185ac953f140421b84a509192a760eb81cf15392a3628084ad0a2d2a265448a8d05722a7a544c2bd05762a221eac091047e02c21e4c3d507921232694c6d70daa14ba693cd11031234960af80128b8b11442a883a28b8717142e184e28b1f1fb42c6c8350fb114662c785190b19348e0af809e9a4320d43f64bc9974e07dc5e447d395ca07dc57547258e4a1f4a233c46d08ce1c0268fc6d30e21347636686fa9a371b4c32382b68c23171c111460f8c2214a43074d1982a2345e3a9883d0e8d2116380875b0fea211268ac5cb09c50c66187809b04410c5e18c84e1062d344e2ad85b70bf5344609f815d0311343e2a285a49a1b17742f2852e9a1705840c14d09866e341e15582ce9a0b04ec094814e9a070aac16144b189461a8a22ec43308ba12c42224d0189f21244273850e99ff060c0ae812a99fb04f40b64cfb89f21274288450b893a142a049c08f0126138a67cc52519ef00e40d74cf582360ad2679c0330165) (q (ReplayFast.packedGroup 6 0x54278dc3a707f53c66018839c9c9f15f47274f17811a02e2416c1471059163e2c784408fb71ba427147c78722110c1f887c70fb53c56221858d0fda14323f9c4ed07221fcc2214e81874e3a02789c13f00253c460c0816106c53c3e2e886229e1b1f942c34e6b8aa20e7a33dce6b088119d633d85270ce939962228df10b1a11b47324f0b8d8a0d0c4224f0987c60fea783c4c307f53c1629b81a09e0704fc0904f018f760f0a77fc56f03951c7e38f87b89dbf1a643874eb3877a1f8273ec547073d377630b83f89b031f146c08ddd071e192c22d4dc79b8e0542726c03d1c6b15540d74dc79c82371a6f9cdd30a2137762be86a89b8f1fbc2884d818f7a1f142be83c108d21a9a697c6c70e19349e76f870c9a0b0f8c1fc4cff80760e7a54ecdef088520f62fb83f8906b00b40188454905f051c028c051091920b60a08012904b164472648238cca37721cbc437072d207627c8e348ea713e43a948198a0e349a40ac50719fd20460ad8e7c901f056c759480989ce37ca3ecc4ff0fb11ff624b8d048ff315046e347f58a6636023f4c1d515391eae0ec8d2e82df13fc0b7451189f21442223c433088d0fee27d83fa888b10cc222444188661102380c4fd0e0105ce27f817282d713fc0b5417189fe05c2381c4fd0e051bfe27e86fe8e0f13f4383440189f610021ffc4fb07fd0fe627d83f887fb13ec1fe478d8f561e323dbc7f50f6d1d0e3fa87428e37207438d472d903a1cb238cc82f0e311ebe41787ae8ec320bc3b047c7902a1f1a3a0c8150e8111be412846e8f8b20944114789904a1e22263c835098d1e7641a87c48f0f20d43c3463d907a18f23cbc83d0f2d1c863ce87208fcf1e7440847e58f3a20223dac79d0f690ea63f483a88e7b1fa439e472f8fd21cba290c82d0a411c5e41687168fc720b4407473b905a1cea31ec8190c7914863fc85208f731ff429044c78fce131a237c7e308dd1ede3f2846e87531edc1d447218f720ea2002c72100091c6e38d80049dfb19fc744c6c502b63a2277dc13d02db13fc0b64ef9893a143216bc643023a0b5c15a470589fa1c12258c68309613a3e27b8e8e9bcb14146f24dc98a0e372277bc5531a61347e2828d1e8c9310e432441218876048228bc5010a2d116e21b845a88ab10dc22a4459886e1162209c50308251c5628287148e1b141438647118a0a1c420c3c507030d060628381809a17141c68541838a0e060a0c2c50703091c3e282870e8e2714143894e8586b23a1277ac6c71d193bce1aa8e749a8b08ec6a24d118a0e34420c4c50703113bc61d6848c9ddf003c0984eed82761274285c4f902a2390c2854eeb893a3404774c7270fed38c609c8e309dcf12bc2cfc59f0d6d3b9673186a29dc700ac03c4ee182160202747c4370cde3a3a6f2c6971bc93b7e33786670bfd3b7636384529db717647304ed98a060eac246415f8a0e057a76bc13b1be11f263fa87c89d531f3441c47f38f760f023a5c4f90a161fcc3f787f5104a20a43a58ea89dab031c06480129d53128c03385831d513b4e34186a29da31b046f14ecf90661b7a73ec1391cf93b3625180670b063b2e0a88dbb0d4d3b2632b8df70dbd188635b86f30aee17343104eaf89fe3aba763c3cd01013b1672081509d87048c7144ec18d961b2429747bd904a1ef275fc52f1bb61a2c35b4ebb8bbe3aea75ec74b104a1e8c1b94ea99d52054275dc5d90a5d3ae62308e029cdf13f43628e6e9d6f1a9c40f883b907a13f441d87009baf14046eb4eb58d8a13f41a286890e0137b66f6846308c22112759c49b0d8a0d1c6f64dc18d061a9a229c50706be3702221c43308850e5e22983970bd13ac674e83789d5f04e40b64ead8a02145c755c42703251d6e27f875a9d5311b43534ea78b76398222bc4a908ad3a9613f83768e3f00143f4871e9c8f13fc7234ea382720532709c06102a133f627f834919f90d6e282835a8fbb16bc3a646258d4e17dc31288268f9b1fd43ee47458f561d12073c06101ce1d0440a87a506f1054e41e87cc8297054c231814a9bc31adc7098de09d430d647428e071d3f03e40cd4e9d829a3a6e72087a288af10dc22b4e998b06127c0328e97874e0f1274ac7a906f13a4e19f83728c4b1894409c8151025312e2718e4b07d9310634785910d6d2fbe6208c4b05762fba748c48d0d6e167c1da4e8f872e114a746c5050d1a1c3a22bc66b08ad39f6360867f1d11374627f8dd09bef1a8c419ce7d1065373e19c813906e6373c6fb4e8b9bf21e82744c347108b13f44224e7f894639fa743ce6b0d45380e27e8e029d071aec7414e858a0e05140b081889d07195c6f14e818afa0f126eac49b1a02196c6ea450f89f213ac35d850e9cff05346dd86a29b870d342808dc29cfb20d44104e7b827237c273cc6c11cef195c36f4e4f9c9e1a7a422c84502d939d634c8e5d8a0a3972739c4cf09a20c6a738c57d0c49381e2838e0686b70d6c6e14e6f8cfe0cec701475b8eb605b2736c40b01a937366e683749c2f13442648e169cd716344104e698cb61a8a733c15b1ccd378e27c849b09d6378a733c2cf0f230c043c88799906a1e623c7c83d0f1d399641086a29ae335c43c74e639c1e207a3f0c83d0fc211ba730c6930d2e14ba704c4c51c111ea63d587a89cbf210c3e8c8150fa13976363870e9cb7018c0a84e598cae) (ReplayFast.packedGroup 6 0x1be42a586770c860c6c0aa8cfd1efa1d5a65bcfff20023da25c5ce370dee1b241598b8b123e238c1a482ab196d2e2e0948fad17160d0c4764df592663eb448e4b8385ce0bb409783b9070e0e043f9818f170637d448e8fa7a01e3e9632d8f13825213b46f84df58cae3cbc6fa8f1311053cbe4698f13a01e3bbe0948ffa9beb04f43418f2f117d3776366831a970713d43fe494b82c60ad23f9c18f0f8e1fcc27a87fd11ae24c4444834917051ff672e86c70d261bdc7d286f88fe71f1c48d894b125d1f1e094891a8f6f191c15a44fb82863c4a1dcc2e705da0ee448d88d70866125c09d84fb0c96197c49784f51bae38dc73c847711d2241477782ab126213f43448345059e1e4c3a787b70ffa0e9c0318911083a217a27dc91b0252125c27d885f084624142768feb0fae054c6ee8427083a1fcc49487c7122137762118905074e107448844fb8276246c09484971bba13ec4824ddd923604a4806483d87c60e9c41e47c787c637743e3479185560d0c3c88ffe8d4b13d471b43b985ce128c1dc901111a6246409d86a50c96195c48e84f51bae38dc73c847711c624042be8df5123e3bbe36390089beb1a0c7e68d710d4d1a96173901111a604ec34183b912320bb425190130a2e39e423b89010afa1a9440f878f1bea3e9c48f8eef17d13e9e72e8fa7066a38444714eef923224042be8fcd11c60c947778ccca02713d46fa5011825e04a45b1500f827604e443c500d9cf213946f84f558d0619fc46d4f019dae145c719c47708f238ca76bc4d1099e0d5c7aa858d86ae1c3a1dcc8bf08420b9c32d812907723b5c46743b98252196c25182e7084e106c78083b909f7018c0a787490b1a3faa1dcc4a310a2216434184fb07713c06235813b10a20e447f580631e01402e2f186f4a0131bdc1bd8e5ca00f174436086e09d0f3a1c2204fff827a3ffa7ebc1291fad401629685e8a0070fb427150019bb21e4a768c6571da13ffe1a18e109ffb13ac6fb4ffb89de37c26fac67517d111166fa84449ff31b4438a4ff78ec61cda7e7cfcf1a0537de32b8df69feb178c1364fef9fde3fdc7fa8c5a9fef089c1198b0e9feb08b458e4fef980e3fbc5fc4ff3844e08d46374ff1845e324a7f7c22915f53e3e08b81489ddf3efc2d2852b0ced39ee0038eee931b00e44c3c553035d25fe4c38939068e25fa4c3c345069224ea4a0c987131a0d0c4a0445d80120044098444789ce39ea1dcc43307721f5c3ef858d0fc21bf4410814f077a1a921ddc5e304c9020e09c80831d5d0ee6219845d088e0eec0a787470dfa1f8441583b887770eec1df8f8e9fdb12d42864feb89da11121e5c3d9079612322b4c5690ace12327dfc5451f7d3fa611387f89fcf334c65882bb184520ee41d850c9fcb153c12f81ae9daf13b476b4fe38a0e14141b54fe1827605327e2cfc502993d7e32d84ed1ebd3f7e1c884429d533aa46e54fdd9066372a772c6570d763b943804fdb9f0a1a8a7ecc4a30f8a3904353846d029938fe004821e929713bc32f8e3f1be204e44a54fd789de38fa7eac24d1a9d3f4e25b84b510893f4610c852e8f2b1e544234fcf8f9a1e2a7e6c3451c213f2e3c9874f029939e625585169bef37dc73c47758eea1dfa568cad1150a038c5a24fc9867a04f440e83729f6b17c431c483b90761faa70dce1b1f6904d6030814a825f04d4005812e9f8f052c7e2ce410fde14327e1c6550d4538fe09d8e3e9f4f1b1c19283511f4e38da7e0c28119293efe2a186f49f7b156c2904d318a9634c27ddc12902993ee6048821e9f6f3cc43f54ee3809e3b8a7dac4e70a193ece2b28e2c9f63122c0c44efb8686056c3f58d351df53ebe2e5809d043d3eb609c8129029a37c43a384b71a6a33f2704c8411c1137b60ad83470d8a37b27d5c035035d1c8633f86a2800b1c840024fa9896222c27d3c6f90a96397475387109f4b152c33b4fa39ba612c27d0c6d10c193e7e2bf86a89f3b03040b54f5d82b63d727cdc5f71a093e660308eec8f6b1ed43b34609993a10fc5be46078c12181c2974f978a9a0e7a7cac6830d493e46386870f0be20cd47c883fe9f270ed42464f0b827a3c2a7c8c7d50eba05ba7c7c69f0f6e20a27c6c65719a53e2e29586729f1315441cd4f878eba20aa7c2c8291f0738942864f818c8219ca7bfca1909193df63e286a29ef71ae43794edb8bbe3b6a7bcc68b0c913dde01b839c9eeb0e9c6824f1589ce12441c88f149ee71b1c7b8c68d0e193dbe2e686f29edb0abc324459d8b3a14ba7b5c55507453da61a1815b1df53d9e2dd85e89ecb0e3c3258e269ec70d7c0c14f618fa2210c3824f5f9d0e11127aec3471d5d3d6e01b839e9eb30fe472f86fe9eaf023405a4f558916060a7a9c7bd07893d4627781290cbe11127a7c03100f53d362d1859d073d3c2e0ad8f0a9e97012c03d4f4986ba3d0a7a3c07b1e8b003c0954f438da61c3a7a0c841027611ba79fc70f0e1a0cd42f8817107fa3cf63e887589e7704a46f84f39829a3cde23686a29bdf37bc0a54f3589821bfa799c4c50e013cc669a8e0f1c13382467e4f2f8cb604a473f4f2d8cfe1bfa1dcc3b90d3d3cae008812a8f771eec2204f29812e17ba793cf1d107336ec25847258e4a20e2792c02b016a003403d4f238d8a3c8633f87009d87192c761440f8b86103c1f64f1f98823b0437b4f1d8276))) (q (q (ReplayFast.packedGroup 6 0x416e3978764948f14a42f4473b8e760312513c22920b5272e06e884e854f18cc15349c5938a272c0ed8a26938b07744e24a1d87ba01f24e3ca1d138e077c5234999868e2662846c75f0ee6369a845c56b009e0722842c5b5042541fe842907e9d9704e476549c583c22712844c56f0389421e2fb88bc932301540e1486993220304434498186820d244c050858a0a141c842898f068224ea842c5050a0e0ce419d89429467013c0e34a2f809e070a50dca2f210a286c0ee8a32a10b075c0e78a26945f287452381d3145d420e26a84c907713c2e3448f0a928b0d0419f833b12893fde7fb80aaa1031ce4055507f8a0a141c4c48993927a0d1c4c9506d808641b24d5c343135541f60f6907b809e15bc0e35079808606e283bc75f1ac606d283ac5b7042541ce30d90718ab61622023c04720d941be4af8967068e24d2836c563036d41ae0238d2ca0d31624833c7e50ee141962b7880c859b366410942cb859a11b41655063895e01fa830c22720bf006c0d0505d8b8209046cd4f2f8ab63cba82dc0890ee93cbe29b8f2f20b138be2dd856f0c5238ba82cc0210341415e1e98d4c8eeb16dc143877504254156023855f050e356c0db50538112084a828c52b0cca343a811c02b01d6408a827c5bb0bcd413607a84309a4712a427b866b1c4d033e0678d22a097150c2a586b68e2b015438a4f61828a0d4c0c581869d4f17dc41e86891ec1398e58e8c070472324a1ebc21d04460244136439f8062151c1eb839e992317042a782470bd131b6122803501712a8e33f8e62953715342a886f495332a6c0ee81d703c22a6254dca9b03be074c5514beb98da325254dcbeb153531b6611823316650c6618c8ea6983b31b460e822719212cbe60e8b2f0466324218cc4f706314126016807ea07740ec6115047821e2f6a616d047185a2c3c1178afa985b08c461650479662307c1168c6ea08b126c7ed504383a6075c603504182ea0254068503f85f631c270dc4911c3540f631585e8a0772ccc1168c70a06f15f466650358aa606a2818cfbf0b4d3a9e77a8ef30ff930b611c8bf8981f00d40d347fd82aa0bd218cc3191cba11dc36387111dea1ff437c80d71d4d0c661c3831881af13dc33780d71c4d1e363ef878d058930066008c2d0456303a817c2bb173533666088b05046e30ba18cc319206931d65f28231178525e617d8bc286330e1481b8979205e3974192832908fa1b1c3888ef30a0a055427b8c750632336446543199a7e171c18c84e299b32cd417d8c6518060aec11a8c830dda31fa63ac4f708ee40640d7852520612cd663a8c99044e08ac1148c2719b20f9459a50398b8e087281bd02f05560c9445b503189ee1b1c730866f20621bca81acef51de60bd24bcc325065240d44bc4beb83b22faa81ac3291de640bc15588a6a06723a415588d6982f07e40d34c059916306411a8cc097ef2fdc6028c89044e305a602c22b045e30125fbcc6918b208d45fb503188ee389c2a68e60a05f0c94779900117a940b6066860ca057153c0d4502989361432813c7110e261a5c7165025806e408e04680b2a04302440594e43893a018c2888e431e39407e20586389be737cc353501d8072116a80dc37b17b5406601c803d08a91c560e586970ade1c527e9c13d0d06126c1a48fb79fa63edc2864d278df2349c37b4ec38f8a3904761501789d6143228bc4a509e6145a761c4a31d8612c21fcc4c107f140563e28e529d873b0c0a64ffb894a13cc7f2864319ea3fea809c643201b152c3394fcd9c4e3f347145009870e145a800c2b30c8e19143874fff82c206527fdc6730aa211527f2ce291c4e046c7e6c03b02553f2e26784d10639398e3518e630dfd3f167608f809f5b15c40e54fa78b7e0fb27bec033006e1152692cd311a493b6e27d81809a4f1b1c76d8d269dab150c1054d259daa1ee66988187030a050c69244bb9cc21c4a038c07100d6004a1f2c0351fc90ea604680d2808b12ec1f183e50fc21ee402283a89bd31b4c6f44f2f8b123c0e3f287669ccb062c1a7838c9be305840c247c7846a2fea0aac7c702aa128c45f865b09ce04a47324bd18a5a19da5accbd116b20ae45d14dd99d6a1e547e648398d0637da3e3c2ed0f8e246a287c6890a1d1f1e0aa82ed0f8e20e2698c15d027e060a41cc2ed05ce235c273849102763f120aac15505da20e4491479382ba3c0a3c8c15b0d821e420b9c343027a3ffc0ad87931bb205ca5b0c34f03092d5e35188330dc520e60aa812f05da0b9c41c8b57122e196c0948b610d9a0c9446a888502760d3c0b08df1063613946988e3696c324945b08eee96af245c09484a316ae2d840a687470f1e23544938fcd11c92d8609d88d496af196c5b0812916ae0cd41ab8949129e04ec7e58e1096c304a433a8b61070e2e125abc1291cba2354472869302760aac1598df116ae13941c387fc907305541738839122d34c669886f89073235409481390cb6128c41c814c9e2716240348df58e5e201a5c5c40b085d2e0e01580b28fe70ad418d46a589463ce21dcc5e30df1055617382ed025e0ee41c383810fe6063c5c186a502aa1b6c32b86751e5e04f45c58eef123d2e2e1a48cda8d4b3e9c441415582aa3e9c4694155996e0554325865b123a1a944714155894604f46fa84f517163c4c27a84a3196e1a0c48f88e30d9a) (ReplayFast.packedGroup 6 0x20d47be9019007d459e3f59167108945be24d9016a2db160c350515fa2be45b48af9151119126567778994a2db433c499516b83fa35928b4cd2b06e5459e25b850ca2bf457c8b2c36d22b1458e3f38766a2c313ac822515f86da457634e90d786b60bca74ace9510553cde32b83730f461f1479b90d7096e374279bc4631e6d367e6cf8dd0a2b7101c2464da988aa36a47145159865a2f6a8abc4f10dc213041f85155979e2a5c0ed8bac9b3f1e8c2318d9e878315f424f87c5078211a4729515384fe0de28a8c67f06821aec701514f8ba224824ccc3491331453634d8ef0a29709146dc51498a9a0e6a8a3c68316ad451665c8b8d0572309a8a1c15b0672450c2318dd0a2870ce40ad83731ba2367c3d151418e3a1cda89fc27919a944f63f4895a8e8b029c3a290d0a277172c1f6513985060de26cfc7c51e6d1f2e2528d9e877b0ef4237474581ca1d143e55137894a3df488b4f65814e2cf2354c7350e550f063e287bd0d523d941e043778f460dda868c0a70ba60fca232c4ff08c91d562ff870c898f1a64386446587c60304868816b08ca131c3aa5135871e192c5f8444582521112861c227184516962a185a48e531eac021872889630dcc6e887a1098a38ea035c06b00250ece69a8e0f21850b3e34184a30f3e1e8c3c787c51c820b3c25882bd0299032e36383b880d720b40dd806b01960ecc02e5133806a43ca7c5c5231f1526ee32b865b137544c62b881c8a21f148c887512f8ad21692068c08d00960342896ca2d14020ae452b4f6b807a3daa895c67f1ebd44a6314870ca24f2a6c1cd51258cfe1b141a38eb6a24700e40d64ecb80c23b2a890c3dd0b59447e01c90f6a23b046c15b511b8d361a5468651198386071402c8570a22f12946cf8e6b05fd40162e9827b014e2c8a6bec09d04450ebe1d78d7c935f149c80249a98b8208824cec99d068e0d0c4d4499d935e0d244ce4f8789623e1c7b45115a22a153427186d70bcd39f61e88e7ca22b15342df85e6a227153c0d651118b82179a887c5290bcd3b3633f81391d991b6632086d880df0ebc03783e0a21b10741f6510b8a4a14b4339510981820fea883d0fb2019441602580789dbf0d5476f4671a1f619c27cec1391f39440e5f38bcf0c362f8a880c6990e2543fe23984e2a1fb152c2a6845aa1f7149c29685e6a1f342243f450f78a9e06ba87ac217063943ce2a981ac9dcb19fc77246718a9619c2704c7571c1143c61c08bdaa1df19fc4a850ed8a060eac6be50eb870e2fa2874c3511a3d387e6908e1ea1cf067c61150e5844e2eb2871c5db0a5d43861a38f229e73126c28687ef0f8a390479c458f8722163c28650df8aa619ca86ec413075610c27fcc54b209e3fe42f350db809e072a86cc19f17592f462928bd09ae335c47084397894e0e5a4cfc8130f49254609c8e88929b0cf419c899e928b25144a68950a1af0dcc6e887a1098a37e473b50d59ebe11b47d250d3800e002406850d187c603040b58f3d07f5433e1a08dff218b34d470790c4a19b0d046e884c51c05432e15b82e4a193195c863c5d10db943161a090c39e4213147574ecb89463b2a3e4c7c9102d42de1f183a7216d26d632b865b136943061108525035d33562e98622996702b40578012971332cc5c482bd19a942fe0ff83d1007d3fae59f82bb165930066008feb046a089c63e4feb994a08bc631478d8f1a3faa63bcb25087e2b6a62fcc5f046e08a463b4c5f993608c462f50bd8a4a14a42d550bba05606a42a986f2a17319fc7434ad795be2b5c11a8ada929b0ce44a64e69809600ac03e47bb892a39a2312c67f0c49173e3dd83c08727173c1c983f08d431a8423086a88cf713b424a857d072219ec3544e87893e13b41c8865b1d0d42de33f86c50bee3d627afc4a302523d7a85ac33b066e236a7efc4ed1fbd253619b833b129941560eb90549ddf197c777500789e2401a859c4a31c253c9e2518f269f3f128c7cf50b189463e52520c5c1148142be0168078a0c3076c8304ff1844e3fc2706c4a31b8118f62518f1c886b10d431e4a6d8d7638321f5c1ed14d9033e1f580ce98db02446364c17805e305a856c09704353d8e0a28f629ea3125c7a842ff894a0bfa780c18f1e013a3e2538e8ea1571b1419d8f2088232a7c20484110ada108430650a98bee0fe438150a78d2e1a4c71685ff0e2135f621b8d7c881f138c04c840ea14b0f8c78d44458cbe11125f8c4a509e6389a557c1f903552a9627086f8953313a482247e995322abc3f48bf103b62a92851c3470e031c040b6c46d02d90c4e18984e2a1430f5c1324c3b8d9a1be2557ca99155e302c0e88c3aa12f07ec84b4e1b895211526eace1b02d9290612085e88dc719fc6ea459da09e179c2de870c85ff13cc22a42fd85fe131417e45978b2e167236ec6dd096a1b8a51cc4b5098a391a50fca41143e28e284fd0931389427601b909b8a9a0e8a7eac00700120362504c21b043a00245044ee381223f52536c0ff1dc5271e0278078938b27144e34a379e06161a4e8c95b146e292c0e781d503ae28b44e8908b14d9287e1138a1ea13313a46f64a098a4a06aa503ca051412089c50350978a9200d40d5509585b60da2849c56b0389278e4f18a1f04662902848c23914e528f652589f1045228f2847c15b1d5d422e2a48201005e06aa0fac1f52115)) (q (ReplayFast.packedGroup 6 0x39041bb4d19827234623a1c7430f4d2fd62a386b6937b154c89149b18ac616dc8f3451d9ac61dcc69c851d1b4106de0db90670b0d26b62f191f08bcf150c2f342219a7e17046d7822092b326b44d847bf8f7e3a624aac09901a5254e4aa89590cbe254a4aac6570cb625524ddcaeb01ba2a524dac9b5174126de1188bf4936b2ed41168aea936726d44db865f136526e64dd89bd0cbe26e260fc5c308060fb23ddc67f0f75301e2bf8eca8acf15dc35b43a18ace15a41e483a1095216b25fccbf91fe63fc462d4bf9980e307c1158bf8a40703347b04d1980c2125c68c908e8d3f19fc34f90e0a40307ec72451ffa0ba1bd287ac351063141e66b990f49b2b006c83c8d95034130860fb8c20a3fb093c60b4caf995e44628fdc53d047241625b0c18f16c147e672091e29e6713d479946ff82a6383c68284690dfd47de01681329b8b128c6e24d219a4214428fac33b06e544a682585e89e671b1c34691290ea7180437944678f3e119c3a98e0f08c23cca8f9c67f1c05385624e8e1506e547c636683270df1445e2798835222d37be0948dee9adf35bc6d051ef8d1a1c4a87ed0fd08b638a42538f5a90df15ac406486790ce019c030886e9e2316d46d045a78b5a151416b86430b4e15a425386769aef08942f441c988f20b840e44d75820e02da657c2e11ae9308612781a8982702245c2c5b5042907266bb81c900b212325bfcf1106d10a9e12b82a696d32dfc5b48c21057a304a5bfccaf16fe0aec5c24caf857e0ae465751ed801a002403c51eb96e2073c5be43d98d6a0f642d6505b803a416c03451e98ee21dec8f3c1b70006084a8f2c4e10311478e2508e5aa3c30d5c18c43a980960ea28efc15d030137be6f78d7ca3bb04a46f78f5092f32f7c4bc8bd4a3b70dec17951d985a60ac28ebc1d103b630fa8eacb6305722f528e9cc23170e0ae465851d1957e0efc66551cf8a8a1aac33943e987d2104a8e6c00f0022034a676c61b0c3a33b28e4c0092391472e08c81669cc717dc73151c9812e46828e3c3290de94716341859aa0b7416c3fc51618cae1a0c8b0509fa13e44628e1c20f1aa606d266bd11304d2069a164c2c917a9313664c8c4d03ae07540e78cd71582309c8e0c02f237f15240d651bd887610dc09947db8de21f6a8ddc643056546e6616826b12b546de020801701ba01a28dac09704452e9e025807b0012034a57dcba715f53ec62078fb0878b118c23583c48733129c1cc51b38b9208828d8c49b0a21398e0a98e0f07f9386e33c8e1b0ce52eae0ee9058974f2e9c731823316612e9e11c823516392bee60f8afb1cc52d465d58b51087e2e9a7c9c5711f25388e3638e22a35f1a241684f358b92087272fc4f70d8e1bca200c11902550ffe21b84390cf10ff61ff83fd08d23cd20b7c17102de11ac23684c3098a100472f8706a35b1b4c38651ab8d6215147c585aa9ffb0b6c7fe47198ed61dbc38c872f014601a28d4c00b00120c2c12182210a5a0ada8d3c24721ed3ff60f281c29fbf13dc3358e369edb0cfc6e68a6c929b17046cd459b89363ff22cac59b0b2a38b23fec7fd05e525164a689449cd31a547b64d7d89263f7a2e5c0eb1cd112e62e58d7c808b12e40224e9198823a4270fc4eb1c3e405a8d2c6430cf1428e0ad8e0f1a6a1b1485149ad8cbe26b28d1c3410bee05b20b5c0c102d60ff27f6c1ef054920763448cfd097e1f82382c7471e3905b669a8e0f0e061c14262816c88cf0d043cf87a7103a383c7128fed08cd4686134911304c52bee11b8afa90cf219c031896ea33f152c33c46e18d761b828cec43b08720ad2854c70508d242a27e4c49d1f913ede24e813906921a247db4eed80ce3bb2783c1531a6a03040b8816f08d63c1a8c2c13902e1459e24e90169c2b38542884a39893646121d9ca390272126c33f83b322cd466e01a914a8f071e0c143519984ee0392853cc03185e08c45824fd98d8213ac80b8d210dc1371e0318dc69b03126c2be85110fde3f646c04fa584f63352727c0631c9d0d5634c83550e253d6637c86f70bbe19da223c129088d20fe09c8fa486070c0c41f4f398cb619ea704c3b1091937062bf8dc0907b17dc47844bd9d863822237c83d0bee0f8c1d387cf1eb212f423749ab9c52116c2538d4c9343429c387479989ce04a432d8f3886071e641814999933226ac4d05197975a073c5d95195807204ca8c9c1391ba1343e50c84e28b4b37942d28d0f0de5464611c8bcca31f196c3ec5185903e46144144d5b850e356c0d950c58fce1dc27c2c34106e53e0e22a8e6b1c513ade7c187a69d5f19fc6e286a7096a3e126e2c67f1d6d211619c834111d913fe01c81a6877b04e424f84ff0cfe43141a08845103e1d1c75784bd0d4e37141de8756a31b2a5c5d681d11765462e19e834111b5462609e833d02e1461e70a8d00a30b383c7128f20929b0d044a651838cce3db28c0c1d520d945fe094891ea2fb04a445f43c3874e0f0a769c54d0a96389a3eac6571da505ae3ea875d02d545ee2f88f749c8f0d0c723469f90821f1434f444589de1112723c4eb1c8d21ce025801290e321cc1c888709e433fb47904d9f9b3e0dca7ecc1231fb13f0e6e788e6892b12547e1517985060dd2258c33d027a13c42e884b0a2ef09e41bc51759b9e22da8b9c33d116938ee71d87a0a2e33df405943998732) (ReplayFast.packedGroup 6 0x48ee6388c950456333a8f2c35f08a605148f244918922163a7cec689068a341a5fdc15b1f392c463f5851095fb2c446048bfb04522bf291cc0e3144d48d627086f288cb04e4232523386be3bd2918c4970889470610091c097af062c5eb522d89b6135424652278992132c2b4480b8b6614f42eb880b20bd2c465888233045a3172588cb1f044e2c42552c4d11549487e3668e730df148761279034a41b13dc71351ff864a0c8c2f550e38bc2438a898c7e70ef5430625686b6a15f090c18590c0a15307f487945fd8b6e17f253ec0df14f941a687986b6a03722ec1c888be9e5b029c4274eb580c2258603189609c430e0480d4d278952349a287c49d0a1d2f5e0b086cd1c420d3c192818506360c745eb8e648f2b0d1434487951d693ace76584791c410dc6141833f20ce0dc2417c2a3164d169636385a4904f20bc41a807887f30e9c2fb83f91e591d3e031857d1ca6209c41485af0e9e0f123cac7951a0d18f609d86831c1a3acc31e4d078276341a25ec1390979419e70781530bee42a281ec0bd1d0937362e886bb0dc217dc37f883082df17dc1fe80c102dd1c0e6e68702826700cc0994fcf82523a8a7d9c35f22013e4e80c89869eaf359c7c945cf89260e441d385ce9e8f0f742184d159a2a0c825d8c13d17613c7e0168f469d5702346794e678cbe04a47e78f5086ef04ec1bb91e29c6b1a348f78fb30e1d387635b90350fd1384e35a87e89bdf3b642d44db59aba0e5a5dac68902762ed26c1c49d1a7304ec7094d279a4619ac27b8a9b1e3d2f5e16b91fe979742bc0168f44830f061c0c2848b09c216323dcc9910386001c3dc4bc987020c625e0d02b206a1bd25ded0351bc2069a5ddc3371c39020e24b8082976f018c6f74bb58d8a2ec61558e66975f19b42ff4b539d56145a5a2c4f70d8e349a578c1290fad2bbe0aa83810a2d2b9e18282b28fa716ec81e45398a8e3d6a013c539004e08c4115921f044a1f4c5d18bd7241a2f123e9cbad15ce2bbc3e98d4095cf3eac6b2855517912a4e24682e322612a462af858920ce34e229cc027046208ac90f822517b614e45d68a9115d648dc5e54a9183ee48046b28af08e2f022c0208716950b1f8c2fd453997b6009c118822b243e089429c83bf15222a146b281a7005e29f2542c1f715092a465d08ae515220e1408392268a732f6c01382310456487c29c8a93174235945754a938a722f6c0138a93046208946b281a723fa06a40038a7d0a46071c3d68ae6968703fc05b47ad83b21eb2542c1fd152914e6013822b243e14e42af8b4303ee487c29c855f03d62e7229cc0270456487c29c8a85168607dc549d21f175914e60e68539004e08ac90f8d3915262d0e5d081e517612a4e0fb8bac8a7314ec29c4a85839a1eb401382310456487c1128a85152607e45728b43005603fc7ab4a93844a2e845758b45005e48b2542c22515222a5453e8a85006a36d23d6c55f077e14ec3d585398ba641a2013ce35177614ec29c921f173e1734112921d004e07f40fb81ff15263c845da8bbd24663b0c5db9234804f2f0429d83b7034e06a40058039005e149c2a48b5315262ef401387ad1ac62eba5dbc80316a600d45db4027804e360a71ad21f173e2ba601e82251c6914e690f8b9f0a7207dc5744bb78f5e48f2574d21f173e08946a08bbb181e0fbc5744baf857a2edc15a82c705aa2ebc0dcc0430abe07640dc4539a43e2e7c2e682251e423b0c01a81a7044a487c5cf85cd1e423b0c01a8bb5130e2f0429c9231152648ec67b85490aaa2ef45dd9239247b00741df8395087a04ce09980111b7948ee90f8b9f24622a4c5a992331a9a2eea919c225243e2e7c2e68f211d8600d45da8987178214e491992398f66201c91a52378a923eaa91ac1cd03ca07fc5d78bbd0abe0efc30e8588a4670064112921f173e17347908ec3006a261c5e085391b060efc0ff8bbca463487c5cf922f83fa48aa916c0eb1ead48ae1129229805e069a913c20305414896026807883df07bc7285223840a488635882f69b6b02346da521f845e2f0a90ec225206a154c7d5921d03ee3c8290ec1f71d85486e21f8be09b6f18cc6db41b78abe06da90cc20305ed2abe0178aaea42f00c47cb4bd997b22f0c1168bac9b7f0c346df4c758d160ad2153c385040a0a9a5eccc7517b248141129212a42b154c610521383ee40aa908c6ed221617b2907c0a710bd48360fb8d4098eb481463a854f1841482e112803903ee069a5eccbd904622ee2904c65710c1481e9038ae9044e2b92903c23304522e7a902d01d23eb2bd45e782291785479e29685ec8cf333dc4c386791c36112480c501d844a02da790cf21046e08c45da4f21977e08a45e64ec395d62bcc1158ae8878b0f148f142cf82760b3a22ccd4108b11f460c68e068eb304ec76140838672056c041416d868205b21fec75d108e1d643e880c10bee0ff23dac541072a1ed43fc4d7d80aa034a3ebc7d71af9378601e901c87730ca41dc484389f6123241dc68d1bc112ce24d84b31e36054c3e887eb10863c82259c49b0cfe1304259883a9f473e8c814518789ee115c3358d230de600ec7cb47d78fae054c7ba512383222a327f9c0f90311165e35b859705dd3a6e74d814a9fe300ac03d800d01653b2e0c78dd69d331a347a44daf89ee138a6d0d18723e9020e094808286ef)))) (q (q (q (ReplayFast.packedGroup 6 0x23ca4a9c15b1c8d1c260918e7e8dbf306c46286570d72378a2a8c5ff0cda20ea2a2c7590fdd10462a385451c4d0b761c38cb08283133c36387090d9e19cc7168fcd0ada045c9164121832e2f6a023c6c70da60db4196814119920b7436386d306da0cb460d8141188e104409082ef0aa21a3426d85050e161b7c0c9819b02fa12b44a981cd0d3a0dcc6688b4b16d231243d0864b0d62158c0238df90dba33343b885330c2e3c324a9c5711acd1b7e36386d306da0cb460d8141188e104409082ef0aa21a3435c8cb106e61e846fc8953031a2eec36f864b057a2da45c38c2d895204ba5ddc4eb11812da635b81ff1fcd254e369836085bb1b4c1b68c4702420b740bd836085bb1b1c369836d065a050466441218aa21b1c369836d065a0504623841102420b74664412185d61a3436386d3065a1b3c36884e109b6133c282895306be0b6c0cb8193095a108c9168ead0216043c082841d02422eec616812b16d21adc8b287e8985b001c00483b5044615a488782691c392eee5dd800700120ed41118569221e09a435b903523712eee0958f8316d22fd435b91651c36412c9284121801e00440058121076a088c097926f0ad2443c8d08c2d2279254e26d850505ca38d464645518d8e1b4c1b6832d02821b3c15982d3199110464628c1b02821ae41b987a11bf213c473b414186da050436386d322b105065dd855105d605041b686c70da60cb419a8bbb19ae06340a284e10312154488089530822346c20591cc99af05142708e9f031125662528da88823440434c86d10d8e0b940f28411240d254e880814509c2062434c86d1082204ba0a0cbbb0aa20db40cb82eb18361b1c369832d0282129433a895282830db40c98197099e0cd45dd91010aa20bac34c8c1b0d8e1b4c19684db0a0a3ab420e89591f1615b424681411f9a254a4acc3351f4244024a9ccd30cae254c19c89588aa31b1c369836d065a154421e812f104704a45c3455197760cd436386d306da0cb436786d11046346c88e8011001604742a88d11207e066c11180f701da335c8d090c19fde229281fc8231a360cd45dd86d30d9e447408e85511a220db486045518d320cd41b686cf0da21b4c0cb903f0f960bfc54f85510a5e15b4880482397760cd436386d306da0cb471a8197104640fc17f876d23a540fe4718339110538d62708145207e0622411c36d0326065c5dd8699066a1b1c369832d0da213842678505025e12949438e3522023ab4211866d137a208c0878105021646ac2b7859d0fd249468509250a50f0db417b50c1831a1a6481f8d1b239a0bdc256922d080e440281fc699207d2eee36386d306da0cb436782b324fa0cd45dd88b49c6b389c86085471c694a16942800f03954a160958007039549f636988b6a2cb1db42a98e1a96d31ac42b4927d16d132366468196a07f0b9483291009dab153c76a4cc7a07e32c2646ccaf095a0bda623c6d30d8e459260dc6c7118d2af66238c8d039e075c0ea8c1b198e470455e5283849636b2940c967069224d293fc3d31e311e0e3918782944b27f4537843f14c9272651281dd03b62722512c9c303c22892835c1d720d549f62a4852ea10b42143af41b5858e06d293dc1e7146549e62b181b48bf316dc83a861b0ab61dec3f385f8a4ef1d7c3b9820ea10b1dcc842527581e64412939c1ff237d465621b843b2329271e0f889c6a4e300c484d526d8a6e074c2af8588a3ef04340808266a37b18b45c550ff887210dc2a286b10ced431631585bb0c19324e02080e100d100ce01991bc98b71bb49364bff886e10ec8fb4873805610ec0468872963b11c487f4b158ac6011c86285fa9603324c58e823118b52bde57b8233046e08a45ff4af795ee2c041138b1495ef08ac11a8af6a4df35344de8e26a4db152c1ff526b8e8e052a903c67516d11036281847b081a138a1c1c17d070603dc0c94d958ac63652836c4f5209d0c562db83149b0f16dc0448315a0da354c1094313862a0c4a34ac6951b0d04b608d812c98ef31dc59049b5a40e26d25fac39b1f122fd2934c6071ee5499e3d49138a4cb0efc1ca4d7d811a03c42058d7ca4c718bc5c544678682119a0e4c48b0391472604691c89d5f126c7574dc78942371a7ccc4a31fc1173e27685ce8f6b13a47cc418786ae061a014c0290f69445e2529116975708cc5d5449189d212428e7c22b1e2142be8d490ae9d67063c75950c18d1a4302573c2d315cd034607580d0a30718fc8e746d58daa460a8afc6db22bd42a601790a8a12f094484b513b813a44ea727c49f1c9d11be27e846e8e8b09ec3a250bf841242fa72cc4a31cb1460e34a9182a26f13cc89b4d679fc6072c02c8d669cd31b5473440b18056024408080b088b340d422c52619c420d8a08fc30d023e350a6dfcdbf0b85497e11a823715c92ca66428c1504662ca2619c2b9057a30ca304c609195549762e08db0a05f40bc5b6525b88da47e292cc53d20bd495e1f78cca935b13d44d652558846064a929c48b1e910fe63e7884107f1494657d895aa49f064c6f34dcd89e23732588c4991eea054c58851ad8d1a46b274bc36d033516062c08e96a49b03e47424b6182c22d82925c2b5064149260c88516a48f15fc66652459c420e32921c37b063149067f7913c8e071b1419d85f70e0548fe6178b3d045a31fa91ec063157d) (ReplayFast.packedGroup 6 0x24fe174809503222ea404a818b032224fa5d4c923107e245a598c095020a0a7c04a8b310bc60e1c37a826905ce43cc004800b084a2ea462e8c6f0c2218e2637c3870bc6317413482e9217a088a62ec34d243d2ea66a191f105d213dc77b4b31812a0e1c5d44b0f84522cca580cb01161e31741148b3098bb31bc587c23704562c3a510c3e518ba43da04ac09506f628826d7c01116cf002c05c4b6596ca2d9a63ec6ed15e528866d7809514420a7c1738c7d0bc61bd485490f3015e0442510ca2105ce0254169834d044a31f414f82250e26385c7f74daf812a36bc1128c7d069a42b41bd82d3053e3fbc1128e179c562d626dfd02b1c9206a431c901f0a4614943094daf812a0d4c14f8a211b5e178c19486f505ce47248798007083e03626d7ca21012a31f61bd8ba985ce2f02510c095069a0a7c5d482e714412ea614f85e30652420c55286f504ca0ba48508bd109721b2c521c4371b5d28864ad82db2029281e8aa895a812b0a7c173838d0652025450386391c923e32503c29f071a0ca419282e70e263bcc37886ed0dd240ac5d48f61114a2884837819f140e280c63e89b494430a7c57e8a21142231f2510ca3b1442089c5214c7d853e0e341928329012602e40058167083e312a5d4c29f071a0ca4173902b064a1c4c0788485936a22920a3c2bb057a2db204ac41f1de60a7c17390cb175236fc7c99065071a0c9419486130a4606a463e86f10dd20254842800f0022036204ac47f090a051c207809501b136fe14f838d065214942ec81a918f92ea6865829f05ce3e4c832838d06520c9417487131de6141c6988e191c2e051490184dd210a184c6df8e4b17a2349417284771751432e14f82e71f2641941c68329207d4216295869b219540fe4ad8bcf176640540eb8e4917c540568cb8bce9f270a7c1c6832905ce318c3148f8d914a31f614f838d064a0ca43898af298c735940d38c5d805e04425e6cc65046a31fa5dfcc03181a30425d0c6ed0dd22e82389cd89043642b4088800d00121c4a5d4c4f706523df45b98fcd0dda26da5d0c6491d752dae1be838717bd1f1e3e38b6a95e7009c5d08af317992e860138bbe95e7089c5d44aeb95d6497c5d4823315e52bae5d0919115d52bde1c389b4936f2bdc4db4b7389ee39347c9920c88b713dc22d4ad996e608dc56c4b1798c62c5c11b8c7c95b72b6c114823116f52b6e56d822b15bd30be7c98e26981b089c1158c2e9813089c1198b18961b3e3460849b7981a2c3411c89b6961b2be41178b0c96d731746044b6596ca08ac5b55003811242148fd4fb1846a2e5a7c6cc65045a2c9a64bcca7190b08e45934c5d992e08bc62e4b299652321265ac0911b7931ce5828c110452300a633c02d025530962c88dda982b0aac65c4b29982a2ca411a8227196a36cc63347c78f8e30941138c728f8f08ac3e34f6f8aa63eaa5b2cb7516e608d45b24f4584de336411a823316793cae27984a5086e140441a807b082a0f4c17f8f218b5210048014f0d97ca0e246534ecf86a20e32761c2d5062d374e6e991b081a7012c8f680d292cf1054307460b8a56182a3dbc3170f6e0c724afc0471dbd25764ae895f068a259a73fc68d008e1c3a727d28112b9254e1c28bda926b24d44ae889312a6226a723c6d3134138d620c860c9c530f0441b4e1f871e3dbc1f84c61831a379a2cfc6010b3d0fe633f901507f1303657b8c0d18c208b4591449589de1aec33f86551d9e125270ec21f1f5e08740b284e29bc743d410e4d679e423b0a690c47d1f61346e20781888b3f12bc346859e99ef190c5734cd797e233fc3e54cc7870e2f3a658c09701a5323629b81df0341291e2918a46988f07643944c1b811207441168314975f198c3244729802e1ca21ffc3ff0d6d2da6254848c92b3153c12e8cf690573f34097474987162f6a367c4a51f9917fe6638cc889771b3c36885ff09751c4e212807e8dbf001c7a245af9a42401a2d4c0091e5516562b882e4888b441c7c643558952104433686b685f737f4444414191ae3b4446a4047808e050417d927d18362304780844482830ba40a042fb8da622dc0a082e90282306c17d86cf088a0d547338357117e12a4461813b23de127427584cf1df21fbc720814d02462ebc714435582820d5c8f786d30d9e0acc60d83550aa3197c705444590ee37f445a435591a62614254855085f71ae460d849d088a18540a08e1f0c9622fc34684db099e14142548e291c4e1adc7e682ed00761654208811705870e842d441418dbe011c0a08f01118105060a086df1181050636381410cea011c60d82c30cae43ac66942c39836050435c9231123505064628047099e1b1c36789590246492460d86d30cae0b0c43d88490282221c210841b10fe220403183a702961d1c3a481530f0e341468185f106aa21e20a0c6d310f61b3c26786c712b2447428b84a505ba0aac43c8355028210441738387248e21d2161c4a31836195c02384cf0d8e1b3c4ac812324921b4c75187470e9a1bf469a85af10560b0c8c2908f10a60bec0608e4f11c2105446f42fb90a6239c060841b11c10b0e36988b7008e0cd426786c70d9e25640918c1b0cae128c75187490f0e0b1416182fb099e1b1c36789590246145c25281391cfe19f438981411da6067436886d307160e1c1eb8c70808f011c45c48f38252)) (q (ReplayFast.packedGroup 6 0xfbc5f043d789ee176487b8db11bc1025e0248e4d1aca3dbc71583d68093012404b803521ee261c37a40978092025c0828ba28517078414587aa812f025c002804907ee111c2488227020a2ee2248c097053e0014047804907ee111c60e853717f2177c2e680a10c2a036c2488101155a006c2138425083e18a40828f5b071a0cd464783bf097e25c44b6896907c613a409d83f30f861e3c16891af0cfa34bc4b944bf8086157c7894491853e074c0ef8b67145e2ab2223c29f12b6111c2488ca303be040455a449183ba076c0808ac6888f0a7c6158c1103c2040455043f7811e055404a80491c56474c6d782b480e301c41054049800a0a7c8608005053e01241fb85531782025c2ec815503ca18a404a8b730a5e11d423b857487ef393437a911f17820f5e22d8154843b0efc62340b1992a2c3c63840a998e2430c64a4097800a0a7c3188097020a040491b80a917f2281a054c6311f7e05542c984f71d821be204bc29f0c620014024cb0111490016002804903222302024c427012e0014223808f053e0124192899b0dea132426584f702aa1ff44b18bc10d621acc49f911901622cc2024c447053e02a40244097888e17642ef8005011e0a7c10e8ee3043e0c94366800d0012004404d809703220e0418d8d970dee13dc0aa88a5038606ac4b183d70c622cba1ebd043160e30e41198bec815313dc22380a907ad0fc60488db323661be20b8c99d1292253c1a289568153111c69f84f701521b9c2128b10815313dc22389d08093055438940458d9a3cd2002c08f088e203c25f818b092214a445a864b0bb2378c2ef85cd201e207445280451192173424e83490d123f4c0248005123501267e984e90bb2177c24e80491c7a3b9c2c78eed05da2262024c68906921734002c43309d213e42868dd50fd61fb426184c502ae056469a8e0f0fc21e741f981710e0e0fc405480490ac20fdc1c88004808b13a43258de3111a220c02288891c7a3b9c43f8eed05da21d2022c4330d1213a424e84f90cb240a43278eeb0fd61fb43f787e10f3a1f147208e0d0c7a3e642ae8045087e0fc240ec447092214a432584f71c6e287c4d44529888e12442ec8de3101e023c29484e9103a235c6938e0b11a5207624e8f551fb514a629485cf89d23e8a294c49d101e12fc2488425083e14a489d84470bb2378c047818b201e13e428887eb1a6a382c2c783a70b9e349c4d388891ed223a22e7cd351106207448f458f920a349c4804529922223fc69384e90b1e242a248c4bf101e1274223808f053e1bd43258425083e04142488afb0a5218e42bb88a711521b2c37c84e509ee14343f787c50b9e42c4705890112363bb42d088988b9f233c46885cf11a522a637a85530a5e164c71f81aa914f14b471f89868a531bd46ac90390702487a25fc80f088e023c04b86f5053e10944538091043e149429486cb0b8e1be431c84f7097d229e21286f50c960a7c2488afb178207fc85486391e520442248c49d114e22a428884910fde22ac3e28d271f51025e14f838d088e176410f809d084a025c0aa84f7143e1b944d2480f888e0c941c3829f101e28e2598caeb207d203e4078447064a109469f808f0dce1bbc35887fd1623269410d480f864a111c14f8b110dda203a588c29f088e0c941c38a398e26111c192815509ee2746725821c812f087c7718381001a002404b807f0221269e366844709ee087c4d2c009013616a458e8f8293370c9461d480fa07218e225fc1550d6216aa223c29f0bc60ca44078e65135a43d48f8821909ca13dc460808f116a178c19486f50c9612fc48f8447111912fe04783290bc6403c37a864b097e3cec44144bf8dea023c80783490c963e8c344849d09f20a7c20f850d0fd634d47078cfd230a12fc26287e10e0e17c41fb8639184a244249fd0f90c71203e4a3808f06520a7c49f880f12ff062c4a0d261071924fe19482ed127d203e4a3880f011e25fc4a088db116e260e65b8942928f0ca42f186f5011e18045a287fc901f0ca4047829f101e055417a893f8bc61bd435886390b8e1844850800921e5203e19485e30dea192c047829f249219ac04a82b3127e15dc31c8425083e17c41b58947119e260c2748b11101e266a4a3c94711ca248c4d1ccb71109251e4a38c1510f63f4c476493f934a269c24e813b128e24fc4d14947928e23a24d3c9230276128c49f88e4934b235446d8eaf11ad268e8588a3911d9251e4988f0b1111203e4a389a3134e203c4d2493f9ae23e521ebcdad1e6a1be204ac4f70d92199c37b408f966202541c3829f07020b9c1eb85e3011e24fc18b82d513a12d9e61a822718712746082810b0c62490249fc93f09ee023c04a838707021b341eb85d90bc60b9c21b8b31053e087c0b280910636387416a89e313a1023e1eb85e31b5a023a50fc5a90022002427b8fcd08b6129c7cb408f87ae24fc27b8b31012a0e1c04786f70d923f9c88e8fe5056e116c253800b1f2d0fb671590fc811f0f5c2ec85e3012a24fc27b84371662062c1c3829f0dca22940478fef143e024c271841f07d90f5e04a893f09ee2cc41c3829f0df21b3436583d716ce04147f74b6784ca229249fc2e9012a24fc0c58b67117e196c4624b679de6088422388be8443222444686e31105023e11284d109ba135c2708aa504423fbc0478b6702cd) (ReplayFast.packedGroup 6 0x16760538b3289c326c4624444597b611145d18811110a221c44585d1199e443c2ce85150a262224270904f1c5a0e0438844e18a963b4c6698655110511165d188111182231c46185d1199e1674270844511d113862e88ccf0b3a31bc1128a5f14c2401c4188d351ed2231469f84cf09c21b446af85e70a9e152c2a68ccd1846334c665857f0afa19540144d3f9dbe22d2637c5eb0baa333a5d1c87722ea22e22cec68d095a1672408c811174631bc422888d067621ea5d1c87d11f623dc46e8ba311f934be27886e0929f06445ed4811902234bc47388871256253c4964d2f918e21dc45b8ba31191204669788e7110e24ac4968f0b1022261417489289a5f174446345d59a5e22bc2ea892a9a5f174c452494f89e2428c4a74d2b897235a2693d14f124906de30e8533036d2e8e80390a3106108ce1198ba29a4307545f94d1d89e612948044d1b8316381a68bc52723cd33f632d8cd2998f1d2464a4cb5a1e23322647c76d1fcd2e96348866b17493236335812e8f7f063c28b479b8f7e45b235fc18f07191af62838d1a8d43186c618465186da1942340cc8b057230421a5c6bf0d7a0d2c34086a10dba1e6c29987fa98fb169481b4c6f86ce332262ecd0d23e131366e08d2b1d49312e74a86a2988f32dc4c242cf867e0b3c7494bef864e2fba620cedd05e530ee25284f31c4e335c6a68547041530e678f9116986b12942798f7d016616a489b4ad186862b422b1c5630bf529f626c8a7c984b0e146634c1f845e400a23fc53524c9116627f845881f703ec93141c988fe07224cec6d3133930761248cb4982b006c6464c01849649725fcc25324252fde02a8ffc975714dc5d54bb1806e39f25d0c0fb1cd91c6600b87188743148c1d04ad18d822ec22d3c6b10b4d29f62668c1e8ea30734626403380661d4233cc5530cf126ee2a59210932f2b444dd80e114f91a6e27984a504da099404891708b2b2e8434d85949317262c737899697df45dc45240e980c603a25f6c5030d3638225eecf7d2032099a5e3c04708a52ee63378d1c975f381c17947558d1a16643328754975344d486347558d1a011c3aa4ba58f962fc401d84ad1cfa1ada5d0cd291a2a14ba5c4cf3d1ee90f265ee8ba505762f4a161c3c905852d9e22b866b09ee12a43468ef51ee61b1c72f83550d6e1bdc2dd8de516ce2ebc2974b67860a345a2ccc4a90cda166435b493992720cfc4a1494586ca2514664494b862e252c18e4827886e209a5b2d1cd1a211aae20d84210d5616441da8a9e967738e44c24b31867e3a9a597c691095210dc5974b299c060dcc23684611d390e5e21b8ed31abd059e22b866b09ee10dc28381610d9a2ca437b86f3064e35740b38396965f0b941758cae96531b348c34b1189a23912587c68f0d16438a583c22f16792bee19382a095ef310435b85990c623b04379498186da0cfc4c08938955b1e8489c4a899d3644e251cc19b17b5281e39e80c293a31aec91849a7864e402a4d2cf6b1995268668882b4933b0d740b0832092e70994899826886c30d8425d49719bf6405a3a6d04b09ea19a4379460d8a5614b430646218e9a192c409862092db3af47f04969819201724aed2551cf1255e3d1846d1d891f267d287c921a125560c6858e929f20c4370494982d2064c8af47c3831a1f0a393c4a300c63a02264c4c900ce1c9c3e0494788d23d4a49fd02104c923fe7128cfa91570c8c5ed48a98d1a1676825859c914f4374217481d8826203e26684df0ded1f8606083a71f211c1625080631e621c1225dc4bb13411f1e77d85108f873d8c27084528f730ca45ed4713852a0ca41c6465d808e3dc232cc22f194d19460cc8bda8c7b3b8c05445d9867e12741b98e01096a3ada2c7d2531ca9160636981610a0e0d747a48d211a3d158609c83410d763e14328865d0f3e1e843d18e031ba234d40b68df91c821184343815702b2461437081511d4616cc02080190e3d157613682631da64442294d13b062511be24f846e89f30b8c1708f56899312840338580892344ec2714473a03249bc87989aa881b015c23d84e3081a2552223c035237d0eee4ad828b957e308c0ef8ccc828f376c37a408f83a63122024c49d1f8d00160478049053e001419485e304d202bc37a83bb23e213dc0aa90f2811f0a7c0248329000a178c1348105053e012419480050bc609a405780ad154a023c1c6894701e23b6c1b540498092229204bcbe9057e2d8a024c049012e001414f8af7028e012414584470de20fb40aa4447811e0124192828b088e025c002829f18022fdc15d82bd1c562d92145c049012e0e1c002829f18f9051e0248097064a0014047829f028e1bb44db837b05ea0c643e386b10c7204048448490828f025c002808f053e051c09784f71c9638ac09789b705ea059e2ef8d231c7a00ec7738f96828f025c0a38005053e2bdc0244147853e13240248097070e0c94002808f06da185406d84471b5e0dec17a8319028e177c2ec86f10dd238f435b841f08e211cc04980b9189600ac0b387b90fd225745f78b8916522a241458bc68993012404b8325000a023c14f84c9088e0bd42c886af1742051e600814717ed132631889b689231fa44ae44479b5e0ac204bc049070e0a7c04b8c6306f60c646df43d796760af45954097812e0124726838702aa0f5c1fbcbe515ea))) (q (q (ReplayFast.packedGroup 6 0x8ec599831f08422afc11d8b33063e0d965ed85130b490c7e4278065192a03845ed8b4b0a2a144c046902522e209ae80d8cca8477019464a8abf025b038c42740758142333c102826c80cb019403a86d1084204b40328075016e2ccc31a8ccf010207e46118239114904b6032812d0c6a333a096cabf00ea02dc59986d100ca048420d812c842b308c11c83ba825b0d940b0884f025a31c411888a4825b3ebc52f8a6101ba2f6c5a585131b361b5c271407580ea2302052c3ef025901d6032842100ea0194148808080eb019421080650c6a019403a8b3304a2023c31b828a811f0a44447407580ca0a441c1823b0c6e0a2c447406582420be452f80651242216c368842f044a10c41db8075113609ac1e983dd07b6332c66685350af615fc491808f048209641298c711666308c05180a503a6312483e8cd10b6e08543bb87b10ff60e54329843d19a61ab476c82d7025e474a047c9211136333c69383ef0c2e1bd45998cd1226641f40478c2284d7226c55f826b04b2094c5998c23051603740e88b4b1b4a3122135c89b0242297c5308ccf1a4e1b3437a8aa523e213dc270831f04d62ccc12885a7051509ae66780a107de269413544e1847608fc1458b3303df0f4492b407580ca1b441468a3880cb04840328c6f016e13d436686f71666229437c854b148231c41168bf9184501960f78065048201d409084e10b4a07be032825300ea020455f81ef0ce125866688c1b189107be55f8c23051607442a181ef189119c64b0884a89c33f2c152834f082a0d921c1cccf014209ac102cd4d24ad019603a82a500ca10541b28f0109c104b61e98cca80cb01d409082a5199e020455f80650a26254a032c99b1746174443088a100ca241a03ac22502420be40e68205048209641298c711666308c04483830b4a133c26884f509e63f2c18f910f00ea2afc096909b0a9a001c8368cd1082a306c1b28c4906b2072a096cccb082a1fe4862875f19a21dcc2db821480eb0edc0e6820703da01d4938812d199a31246658b870a6e157c3fc8029087e1d9c66987e50ce21a742c5438398e2073409082f914be29842168b85157e2e9c6658f972292001c28b89cb09e62d2c1c19041063a1b3488a4ba7804202243fc875f0eca1dcc39c8215162a16dc5a5840b19a12e166388089039a081c666853724ee41622d2c121082a0d942c084e18e0a230a102c205044a13841db8121082a0d942c087050b4913862898bda840b333c5c2842d02420be410284e111852e161288d4d24ae2cca270cba7157e31c4667828d039a0894611826b24b213843af8cd10ee62e14045840b16952e9e6678c710b6a0734112820703f207b4666826b1892408c2af8d6f16950816112823b047e308c59981cd23f61d9439c8021085a080c55f8b15169608145d1c85d00c6240a102c2050816333430b8cd0962b021c06e80aa933f02345a5499996961474624486b989216cc58a48659c9a332a422c7731aa920468358c488ac315846e58e8b1f0912ae1b9816d0f3d07ae82e8b4a824304840f588c10956204420d8421174e213c91e88ba9023211464a8b4b0842213c07080df102121165ed818f108a05f46648945129e18bc7d9484584de2f6c0c788b7109e22e4210886511764794031894511922afc36291f301020bac462483d805644120f5c121118207ac255c18d17b50ff641e88fc86eb0dd485a88ed067e232a1bac8dd11fa0d1446641eb91862f6c0c7884517b6063c52f8a6105460a94435842d0e0a12ac0f5814508a63ecc8a68fa083d7063c4a78cc903d605f45a541eb929e332413788b906ea1e846fc81cd044a22dc42788bd200e02fc46384f50d8e1be410181eb07fa090455f8c49062a31c24a7c8b9116e0cdc45a486b97b6063c152841510d5251645c88ad916e0cec464486b909e22ec0318203157d219645c88b7109e22ec45a8377866e0dda422cc95106322e4141884e90232afc394cff116651c163078cd1210e23222e4c5c92369138611282a504a209640e68c23199e496430b875f199a358c3b98fed09c116960e68205040607dc0f58ccd157e308c624853720be3c0c936412182422e8a222c86b00ce21921b2c36510ed048609088c110ee106c4a7836581aa2d2c0b7c84f018222f2090c44502de048427a895d06ca16944a283bd174a449c66588310b7721fc1c88882877b16ec4088dcf11da23a446f91f3098a0ef22ddc87b111a2224382833b0d8a37122d2c36509ea25743638e230df216946f38f730cd6064c087810b020a16ec89380db192a2afc5998ddb1bca15bc6668c4923a2078439445a589ea169466687051f86373c474857d11bd1c1644388890afa21fa1b2c4f512ba21f446e870511fa0d9487788f9174a2112382c4f51c461c143358845825e23cc5c3470591de23dc63e88f886cb0d944cc8cc887fb0cd48bc899f0b9a0a0c311416f888a211446088ad1a860ba427a912302de105465a83fd10a6232c38288de87fb04e427a91231e16428c4a88851119e1d1c2308e5a82df13d48918cb502de3c2c7ae898510a20ff44684cb591da236c1a18cb49a8721ec446879505d221e2456c84510ee22b44644d3f925217dc48848ad827222dc77e88c482df214c47388cb11c20d240b74845888a43c418c483186ce3324408c84511711b46456885b016e) (ReplayFast.packedGroup 6 0x32546678abf006e31b401a8c71247604840328509016602140468b4b01c201048e787790ee61cf43be80c501860fd40b4842f0c2a1944144403782422afc6678c95184608d40ed92590ece1f943b2872f0036019428480b704ca02440598037016a33441d58ccd0c3a47449368c93189235f45a543ab8c5a46f42188b4b076e324a05acabf046a076c92c87610efe1d9c3f2875f1ac614f430c9181075631245a580b5199a474439640b583e621ba014cc23192a00ac2e680a10a1204043018ccd03ba0fcc6dc80b518e202a4042870519a218a47b384310bd62a6c1db802887e714240808603199a07742e680a1044a0934638870519a218a45c5843116960edc1e9808b0053332c7f480290ebe139c68087730fda084c3ce85b907e51c163018ccd0a6e077438283b707a641cc66588030ec23fa2382c603199a186c0ee842b242e0fd46658d1322c63fa2301c6311e8d172e3148f668ac7308c29b8abf008232540ed801b19964744649905b0e6202a43f2907307d71da466843e7984632542a18631176217a47b38ccb0b8233442a08c710152423483043d98a6e076c00d87650ece1cbc3f28c9320e62d2c1668cd087ab308c29b8abf192a076c00d84310c52334403d8ccb23a241cc40188070ec21cbc3fc8c93044a02a44a68b4a86cb308c64a85430c620f54112836487ab2ec466585410a1218c421883b703b6006c2e680a120be00a43af876509ce34043b9872f0fda324c3ce8b4b07e60b341f38cd120ea3b8c63841ed877633340e983eb189103fe171848c80fb00ac07f83d518e208bc29e85b50776333403e83b707a6332c2d587f919a21d9c3f2872c80fb0eec666802b01fe0f5463882150c5e33442ad81ed0b9601f45a5804f1ade31220f6c02b01fe0f5463881ed0522312405a8d6f133d0eee31b83dd042909160e6802b14be2984080914b18e2091466681d71892013c912807d079a0f6c54942458b6a04041ee83d9086210ac2e5804f0c2a18b41fa8b4b189233448e791310ac508062848c950056333c0809057199614ec8a58c71247608041db83dd048a33345a5861d239e2a443bb8c49100a16242ac927a840300ac080914b18e23254667843108560fd41dd8b4b0402473c66686390eee180c38e927b1021080630a820107b218b4027886b19a10f660158101143909166678ccd0a66325430e8035011a03c405a824518e216d41ec8c491afa334431c90730ab610bc40083f515090f662af85890fca47a21d5c0e1050d07266118abf14be29840e6828b03a218dc624842f086215ac1ec81c907561c14246472d8c2e41c2394c6150c6e18bc6668cd1077e41c2382c2e322311aa600b8b150d52324a327cc2316662afc00b854d076e17e41e583d10a6e33322fccc23157e089411687d318e233442e0905d148236dc5a58615199a0a2c29b855b236e37d42c44585957e005c1db8c230472161464a80e303b649643b2873900071cbc055800300d116166118239157e005c1db80650a120f44666828b182a1d9439c8b15169603ec66886171e5d079e638808909d2079c5a580f5059a334430d85b70ab641d42fc8777100a1ec43fd8585072a1a14327904483cf02240118d7f0e6e1ccc38e877320d641d462481e719a11be62a78253155d1b465d581dd0eca1d9c39c87e51afe41cc5a58cd101ea0b363148b8a8097297c530804b059a07340e98c49101a070c1708570859b16dc16687f88b5703ec83e8b4b1892074c28e875f0ff116960f088050e5a41cc0348c9319a2010c5a58e2f189115ee5998c9501c6008c6118beb03b61fe482d8765000642021e5c08700ca14241e58ccd182a1d7c3b287730e722c545a580fb20ba334483a8c70879718d404380650a12297c5308543148231c42bd80ab0e6e1d8c82f81cd03a231246d5856b03921abc1e5457b81b603742178b4b081636944b041f598461fe45d581cd039e3334624854303ea15ac2d582d50d623f9a294c3830861145683a8cd08a272ccc0118c9500ca14246118beb0a261d9439c8d7f209a2d2a289c7f9175607340e78ccd1892150c72844e187de333a1ddc02f0096407c100807c8707042c5ed41e783ce41ea14ec1e101c6289c63885c1077e14d48398803100e1d843978bab236e308c5a582471b350856086843083d7185403285090c6e18bc66881eb07ea10ac14b829d07de332c6a6821483d716cc666855b157e0fbc6658d4d18460a2c11c9259150a1d7a043c089010e07ac638431f8a1210c203dc54d1eb501964608065084e0194211807a84d703f45ed407b80f6019408585171e3209aa03dc065084601ec18f8b3286cb17a42e080a8863f0194090c10517b501ee03d812101420c7c63784f50d9a1bdc37c88a50a96351c058431f957e005c03d8c9500ca036c09082f9044a0c7c638808901562114399431f80ca028403d831f01f2145c03a914904d50c7e032841d00f6048452f8a61022206340c885130a523324461887711721c1419e823b86b622d203dd04700cb23040328c95047601ec05b8b33063e21340588beb046e00bc8d38cce863f01ec05b8b33014e229203dc84f047601ec210872900ca325403d841b084208ec05080df1696012c6588263005e3d2a03dc36504761ca40328c950476037c5a5804b17b6144c28a807b1e9e20d4135423b957e)) (q (ReplayFast.packedGroup 6 0x17ac025885d109a08b4638905d1482152c747886d1a021fc44098cd50be22072025c0290056308c00180371666029c01e800300ca1424014802b0c6a08541e98ccb07b60f341dd8ccd021a10bc01b8b33010e09bc2e688af009617c431188ff102d012e2f58cd10096104c1f484cd09be02ec2f4404ba0ba012c638403d800601942848029005618d410a83d319960eec6668537021a10bc1fa83db076e00dc5998021010e08941208c710b5633442ad85b700962d2c6d387770ef61ec43fd87e7072a17f43298d010d861a1440487eb057210d201bc259168500a60018029005e00ac2a78085007a0edc001802920ae332c01580751666008c01b8ccd0a6a32540328509044a091c0f3403d800600a4017802b0a9e00f4042c1fd035500f600180650a1214a40158003005201d4599824718e2022411290571996008c01b8ccd00ca142430a862919a241d43bc877b0e721f9c01e8d1301b60fd4215407584be040405b4037805600a4001908b04be2ccc1cf8ccb00460194284860307ba036c01b402998463254001802b00ca14240148b3317d6008403a83b707ba333429b86d080eb308c0328003005600a4599802117d632542849217199607d428987650ec2185431887390efe33346bf81dd169603d45ed8e970509000e001904700ea213c01580030062167203ac00300ea00ac03ec253114901d655f8c230036000c015863500622ccc03a83b70c9e332c2a083cb044a08b42fc89af18e2152c2a1905d19a633341458b4b236e1cac39887af0fca0afc23f865b1fce2e1c2c58cf505aa157c6244075800600ac31a808d00c9015600d8ff7182900c60838259016d000e55f8c9500622ccc0718017000600ac03e83b7010a33340f08055084a3244058807480ab2afc64a800300622ccc00b80e300fa021466681e1076e00ac2a7808f0b96334402a8864811f038c00b802b00ca14241128247007a1aa46388733169602243b982cd0a2902161db8b330056173403285770c620f446488ccb18e202c404480ab0e6e1ccc3d8877320a641d42d8851b19a20e542b28d010fe2204c30f8e3510b901f655f8c9500622ccc07180170056000c2a78d4d199600dc66691d10a6a169439b803d0b96334402ac61b053900f61128247015602246384037966600ac03285090c6232442148c710162022405587330ee641d46688d79081607340f489988063000c1f2802a80072afc0188037076e036c64a8c2303b6006c015803d16662fac2bd8ccb07a2333429b8bab0b4a1d9439b8002807b325461181db003603c45a58c930e561cc43b087e5007a333429b8c1520e608941f580a8807b325461181db17620f9c66582250ff100de0188abf192a308c00d802b00ca142401b8b3317d600f4666807d175500f60328509005600c401b8beb16662afc64a8c2303b6006c52f8a610a8618c403e90590ff214fc6658cd322923e5c67f90510892002c8e9803d056a256c52382eb1a6500f62a182630b82179c33582d7225d00de06d8abf192a308c0ed807b01e2332c5a58041006e33348e88563044a416a01bc04100f6332c64a8c2303b618c41f38429044a09341fa87f918e21d7c045873a80632afc64a8c2300560194284803116662fac071884d007a0edc2bd8ccb076e0f4401b403d80ca13a401585cd0a12215c24c850d08621fb431885e30f3a37e46668861077e455a018cabf0056019405b822500620edc6118c950a120d9401bcccd07b23052018c02b00ca2afc284836507aa3332015c02b1666333c01e80311846415c92b403180ca00dc01e802b1666333c05285090776333408682150c2a18bc6688031039a0202018c55b0b6608e429991fb07de1d7c3b38ccb0e461f940188e6b0fea161c669864d0a4100f601b9047010a00ac5998abf006e333c06183b7007a2d2c1f78ccb07a2333402a81cd0ed9015629980dd002e46dc425872b03c61cd46248b150ba612fa01ec085157e00dc05a8ccd007a07340ec8c4917ee351402a81c305aa17fc18b88b6807b00dc667808500562ccc1f78ccb0aaa00f4047822503ee06aa047c0c3076e333c05a8ccd0a6600dc032850901f6334439688010fc6156c30b85b3011e10bc1fa85fa811f22940478036818700dc0158b33199e019428481eb086102d601b802b1666333c032863703de0c7a042c02b166600dc6678065010a07ac046d047063d02160158b33199e161492b4037806e02141c18abe810b00dc0158b33199e325411b8085011a0edc1f78ccb07a233340f0807580ea1aa45a5408d80562ccc1028cce810b2ccc00b8ccf192a08dc61181db23f601f63b28739162a2d2c03ac0f917b500de01b8abf00562ccc03a826d20ae13846654075806e2afc0158b33199e325411b80650a12213406f83ef014a2d2c665843108560e7c80f403780562ccc6678c95046e005c071884d07de01d41348ccb076e0f44666861d0a66078425f885d0d52312420b8b4b00aa32c2015c02b020e00ac66780650a1202dc1288c23006e07b403e4037816e0944611823f18e208942848abf039249643af8773006e3c445a54037816e08941288c2324b21d9c3f2875f0ee6358c29e823f18e2409407d8ccb19a21ca44d8843118920edc6d2872d199900ae01b826b006e00ac64a8ccf00ca142405b80b3012209941228200806f) (ReplayFast.packedGroup 6 0x2d8c90d8be887570eac46243c381b624bc19484f5070e02dc45888bf025e39e49078129120a018c1c88a7b24fe2b721d5c0bb01b60e3c19483871bae04bc05b88a5117e123c053839f8cb604a43c68ae1070a06743768ad6871f22fc17f867512661954097917f17350bfe89588be859f108420a83fc81d3175407442638722018c06d897b014e098c7928f771585098e031839115063c6459b417591ee138447840bb917202ec462414b97e21f2c1c7812302960f0a05dc0bb04c60cac06d82cf0a2e064c17f83d300c630d461c84a5086e140428e8a8313160bcc17b85e308360a4456584f9156a0fbc61d80df15861b9c5438d4d02ea099c89d8a4285ff0b3c252843709ea128c28084211d1e10544c5828322721e8c3e28e410eb20f540a2914d1d820e4c3258c4b0d4a19f40918a9f078e0bfa1c9c43709ea140436787cb0de6002c2ee8f20859f036c1e8898b08420f4c5db891f1cde238a131c0bb065903961f38aac817702ec47c80bb01ca0d9447e40e58176036c28088fb09ea1b3419390d512f602dc45f80a713de145c25280d716e6064c58282f302c23a140a283590daa290c131859516323f9411789bb167902ee46280bb086a02ec14180db06f21e943a088c7064e02dc45280db01c903a62f58f64817702ec074892908362442074c0bb01d2128c1cf839281d302ec167832701d10e4e48a841b12590b3e489841b125503a606d80b7114a09dc1bc87a50e8203960538af505e6064c74280bd01c902ee46280db01d20c9c05b88a509ea02ec141861507ea14041bc87a30f4a204c16785130756174c053895d086e2cf40b086ed1b690b3e2fb913e81d302ec07489311b9a24ba074c28306f21e7c21a893301d2148418940e98a6624ca05dc56501760c9c452827706f21e943a08277014e03a205dc565118a0edc24f82cf082e02ec1c988da893f036c4638949093e223474280bd214a1f3c3e2925b1cb1127e24f839e859f24cc16788d88acb22ec21088c2873f13c41cf4563a286237a277c34122d21eea1c1c8bf09de19541c181391e750e0e1c1888c8aab056c3f0451d80c6128428e454380c613322a0ce990659052e3ee814a8a7b0cec36284cc8a670dc446c443391ee2cec49643a7892e10cc47b890f120624b41d389848a53011c76f87fc8a4340f4731451da2721d3c2be89470f450ff61fe88f68a2b055c4c54513921224c44318915125a1c9c93387c0896312c448d44fd8afe4492270c3e30bee1f2226fcbfb1a6e377a266ceb906e6255c70143f9918e18541fc44c3864e229200cc019126511fe45880b708fe483c59144b1896224ba25fc88721de239a258c9d11261126649888e9068e2222181c6c5060512461a3893c86930d1c1a488ca88ff22c413d885e87d3174427888790cae0fa222fc4a316ad0cf619e8f36888b222425888d6886b44e43d08df9219110c649490d5123105660ac8876885f056444344178d76380445a44138bee2342205c27f0506212a1fcc36d016a3db445a43f3883a373445e43e78ba237e45d483e687d713c42e8841302720fe41f989950ba213c41fc91390f3e054c1f982830272102c20a891507d60f8c22f91088827223442483151d1644e2205c5d109e204e41fc828307e60fac250890887f3158443143eb9d620de409187a107d60bfa1f9c6bb05060d0409c875b22f212dc71d43eb871e0f9a1f4c4a3228d0f9e3ce8df922ad0f6e18884908727195c79341598682056218ac5d11a5d05662b084b72325055e33f83db215621043e28e53117500661a08139219a37441b984610d0a1a1c25b84c3098a055c0ac879f0f421e8c5948d35234605b43ce8e41230a244c2f981510082006420a871f0726241a05fc13b066e0aac68482cb05fa11842348f1d1a723c2468280bf06290f6e47688df07f223821ecc8ed1f3623821eac8db1cde232a1e9c9091cde237a1e8c4a307960a0c1bc87a30f8a0f441d5ce410f8a0eac48f43d19cde1c8432d88e28797218c7378852877b0db41de43c5925a433c44343ab8cb60eaa1ddc57d00c60f121d5c1290d490d9633f8364874f0e9c27e86891e8229b21d4c3410252464c2628b28873f1aec33f8ec8872b125445f4383892a220a1b2c6571cb213c47ee431fa2a22122189c933219e222a170c34110ed0b3625284f30eb10a76033890480ab022402a40ff85c203fa00ec01d08fd0a2e07583a88513047415842859d821924686426b8952199435b4265827e477a131c405227509060178240809700b4025425f805e06b212cc3dd1dc1094e31f90de848b15ac8184181820a0602120d06320d1087e112821e847f09446ba421589c60c4c04d8610840b14743af4201809a01420fac02f21e507be08d8c6683db06a40d385251c7d07ae1bf82e90fe507a62578080805700ac8748d8a83cf02946d141e380c221c20e4ceb5088906ae2af85370b0e3c0c82c4121838607140068d50820f14dc0ef8a371829031621b8b688187129423940bb80c6242205ac831118502962838842811f13ec0c4408d82de21da043c9351141021635b869105dd01d668f8711204e06948d9406588fa136c386404b9cf601e201ec773136100de1c589528057171c014c23f1f71000e015800300521be4611802b000600a401b8b3304de01942848635021a085421783cd007a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec0ac8de7082a006442c88611b9a217200cc0bb0032056454684e50a2e22fc20a8de70842055c4e8888b1256244c09c83e3018217dc0b5815b0e8a23ac191897c82b30e1c00c41579192006405d84ad1d96063c28b88bf13a2231a061d1d51759018e74289a0803302ec2568063003213d46308de708463ab420e810f0216030c47e888d121224b448a81390942052c07284c9029a247c45187470cd62e9466b8c3b0f1e236c8c58355036219f416840c380c602ec00c841d095a318427a8ead0846030c43e88ef07fa23c42508f750f9e39040ba8ea2818702ec00c8063083a12b463084f51d5a108c0ab89811bfe26040618f3102da104c4c24157895a13d47568691174a2fd409781570752246448585f706c9055e44185bb02522e42061c88710fe220475388788033232445c80c302ae056400c4157884e018a061c06308460634213851701861f4419640c3883a030c489890712562cc446c40c3883a0fcc1d38918814709ec30a80a7200a27746ae912880c7018c47e80bb0146030c4968de70326055c46d813b10c60a0c1bc814b0f3e3ac43c78461092e342448f816711d9055e431814b151201840af414b8246115c8bf40638186052c47b88550176028c6f3819302ae23743628795119a05d40f188ef00c60bac44a828101020a9455a41e3882a0b3c17588f1112a1bfc030926a82eb048c22b88f282af0c9c0f18167114a105445f84ed02e9052e427814b0176028c06184f5095a0bfc1958157062a348c33584570076048c73e86b70d1e1a4434583751a1a3dec59443159216238c20a833b0d8a150c4804157862a10545db812911be0cec0ab431591c20c4e19d86c502522ca217fc327016e22940538277105d052e06180bb01460fd46f38193095a14040a584370cd6115c0b3812306560bfc1c986b91651052e05d80a30186379c0c9812f0296246414183710e060de446988e30a421e7a0a5c0bb0146030c1fa8de7032612b4280814b064e04a44ff82ff06e62ca43cf86c520ce239a17fc33b06ea239c3488145227212343cf83a502a60f620a5c0b7114a029c0948ae2818702ec051841b01862454210890910c6018c2508bb7123e19ac0a5427d81823c1c39f8263814e4662061c0bb0146379c0c9842101862154477806303c623743ca827d1199078e477832702ce098c45f40c3909e02ec0518de70326106c21080c303c6018c17f853d11c10bfe05d80a31bce10840c980c303c6018c19585e304fa0dd41b982ef0f3e1684148815322f618e213ec42109ea12b434882eb15ee02043358f89071d078e46f833b0d8a1e5426688cf05d60c4a061c41b09ea1404366832702c202dc45280a704ee27bc59383db018607dc85d415f85d6228a073c4f105fd0396250838281bf2b0c54183ef1595030e0538277161a2c1458c8635160d028e46488b90176028c0c9851701be1084061839102bd037e06f80199256006444540df87d610ba061c6910a2e12b421082eb01022fd40618a9717c2078c4e88866814702ec05180df07f210cc49540df865a3a1405e82eb01be218442e884b062a3a2c8a940df81be227445080e50185037e13e80e6818722844e8889881470cb405d84ad0a02028c430815f13a21a440a28e8505d621b42cc8a9f0842212c040843709e6030c66b805710ae019c20d8aa10d562b1c27c81d3154d028e199832d0176028c21082ef05220e4461c8c350836037c09d833f1c020dcc35d87a323f2241a06fc8d911a2233c27883e30942018c55a8a830296037c3258f1b0e4a372a1c8c3911c021aec48e8395976e241a1c8c8d913a2234a051c161044a0be42568501058e1a440a28e8505d610840408313139e123402b839109e630d4061835508360f6c5418aa119ae3d5c1da8aa901461aac5538559158e074c8e143918d2212b45fa838fa0362b0a189c0610ce1057e4308e3910a1055e3628b28817702ec0ab885f12620c4c0af438389da04a41c88a9d1f9d0c4e27a84230626145c213841d031a34fc4448365249223e21b2c34109550c4e482891b025e04a41c88b911f123dac1cd839d22922e6c5b6852700161bcc15d86cd056e2e020afc92f09e224c40af84232492241448d82ff8722124c32f8ea90881057e49784f1126223e425885610a2e0634444415782ae02ec0af83870a2e22fc32d84f51cf20bfc213912b121219ec49642ffa256218a0afc15701760e3c924886324122184278867f1b9620cc72c41578176055c0af831309ea108c17f8517094a2d4c087841d06ca23f4484892d07820ef43d18bee86cb2d4c33f836510fa23bc47b88f1027211ba1b2c4a5078a1454366832701ae229466b85d304f21bb4653431f917e20fc43e42ff85fe435448f43138176055c0af831307061294279842708460d9449689091c5243220afc84910c621541a0867f063e218427a84ef0796380c1b9886d0d9a131425a84c10f42367c3ce864b1c3e2fc20abc0bb109e108c0c6851702ae0cb43e88f5502be247c743890882bf108c0c6851702ae0f440c685170729055e0c685170846109c0af8157123e242479c892c82af10741d5867f083a055c7af891882bf06346eb847902be13d428b81610d9a2c748868bd10b7e1bca1e8c907126642e448e4313862623ea1d5c8dd11de23c485b88f6817702ec68e83aa878f) (q (ReplayFast.packedGroup 6 0xa0e27b8d0d177214ba13ec2170f6d01c61ab8e7f031634c48f08047053e3b5c76f858d030e38cc17a87fd0d26031c38a8fcd21be460c038427b81e6066a13cc547058509de1ab8e7e8357074c0d5426b89a629f2131c68b04d508ee075883c83c70ba459741d18dae34520d8c4810819064e0e88d94831b129c3ac414d868205320b9c225136a26a4575416f99b23d146428f0c82db3d1464b8cd882d72c346048c7282bf08941974159867612420abcb190472300a0a6c79f08ce34d470784b7096a1c0209ed203117903a60cb8bde81cf2dec64d843f19490396275897081af10dc2548d9c818312a435b40bf8032230205dc5c90311028e0138be4810708a463f40198146020c00c80e9249214a2041c0a30032011c05d842301823dc42f8841d010605d447788f10fae22fc5d28b668107028c05d84230182318400c80471ee217c420e80d716ce039473f8335017e020c48588e312022e2484740bf814602ec27a84230182318400c80471ee217c420e80bf01ae2d9c0728e7f066a1a34256874d064e3d9c379864b0fb222fa072c87f11022bc444140d786b62e9443b88bf0107020c07288de818322e40608019017e028c05d82f3008e1f0c73a833510ee230c46284f508460dcc3d180e7094a035c66b864b0782158a073cdcf231e238a060d0d7003102fe21380a28177028c00c804706660cb421380c1017612b473f8f7111520c2418380bf027a231c0738eef117d039e28084370a2e13cc211841d021e170c5ee8f211f0502fe19680190146255443b40bb884e0d6c4aa80bb118e231419e88f721920c7c16688368177222c44483e9110d029e4458fd71105028e00c80a3014e02ec05f80e7008e3b7c78080e9125e22244748dfd11ad03a61bd8e7e817f0c8c6f588b08177006405380bb0146130c05f924f118902fe76e80bf10be2154429815f10a22d9c19b813b10da02d409484971d3a0dba05fcedd114a13d402380e902b202fc47c88f7095a1a347b88b6702ea04ec2f888bf016a13b424b8f3b0c42053205fcedd008e140405f84ad0d1a39fc7b88b671bce1d3419a85f102f602d41b7879f0f461e3c0a98e4102ae101c246843924d1055e0ab846d08c211a46828fbb121502fe49488e905060cdc1b783770f3e1e8c482878f0f2e054c7208415017e24420accedd116903a602388c509ea178c3a940bb8032029c19680bb06b6011c07481591cfe3dc419a85f1016a22e41b787a51026231c78788c282b323e44978445125103a605380c10032011c20d815902de04f446288bd0d1a03a20acc019065a02ec43b40e987c63cfa060c01904760cb205dc35b1d32160449788d709e604ec777891a814f028c00c8047014e3c0476f80e701760304430885310921e4442840e786522292060c019008e029c76f8f010176030445a868301ce03a456888c681d3222c27884a31bed039e34188e711d61744278865708bd030600c80a70176106c06080e701d205bc0b940e99e0221da073c0bb116d03060238f0108363b7c46c887911962344278815b0d82119205dc0a701460c8c45240a7909e22e400c80a7065a039c05180bb02b205ac14183790f3e1e8c69a87bd1c8203040748415077621fc46f8f69119d030614183790f461f143cf81530f2e1e3c69a816d1e0e03048c48339119505b61f1887b10f20cdc1558e110d060b2c17e846308d61a9c62683fb1a0a15e42fa8d6e82d7221c62388e682b3011c73a84c7016a0cd42f8836f0f3e1e944098159117a10544618e7111750566783887682af341c45b40bb814e0cb405d801881cf02ec210841b01ce21dc45b8cb7116903a644088e1196e2342073c0470d3222f443b88b70aaa22ea05dc69d1881029e8ae80188147089407480a3014e0cc436d84f5070e145c54683c310bd029e00c80a301d202ec11290f523fe37ac2ea892908fe0e245f240a3909e08941998019065613d407480bb016e011c28080a701ce02d4151815711ee23e4256868d1cfe0c240514157814e277400c822506560d6c19984f5008e14048b9816b163e0c2418284e31636055c80286ed148e26bc6ae8b250a5e153c15d8af882af24a448784031ee1039e27a8581044a02dc43e8889110e039c256868d1ee2174c3a682a31ece2c8a074c225016e055c07483311e5a0e1c28b812f09460e7c45f40e98032055c05d8225016e37a487a867d0baa03a4430920909e2117a074c019044a43d40744157844a00648ae832a8177089400c80bb02ae0cac19886db09ea0e1c0af8517151a0f0a0abc0bb0032055c6f588c482af00641ad80bb044a0ccc27a858102ae05640af816b1e6623e20b5d17304f9057e799885e82b3106c799891082af3ccc44440bb844a0064023869d01760cac1988edf23b60c6205dc84f003202ec20d8f0101aa43a487a83510d3a089405b83870a2e19d4316862f0c52265c723927f02aa48a42ab40bb9172006420d822506da0ccc19584f506b61604427887704ee45cc0b780ba81cf09e413b885c81770dbc3a18262803323240ac8517117e006407380190176057c0ab81590a2e22fc6f388611256107448985f715e1006605d801902b2145c45f8de713a2241a0abc0bb02be055c21388490272056428b8de7117e3bbc430415f82b2145c45f89d10176056428b88bf1bce0e5400cc4210846) (ReplayFast.packedGroup 6 0xe04930865d06ae181406a808d168d058e0a7800d039a39fc1b28507116a051c3a88a2f07262b0425781c8829f073417a4147916e0d14464405780ae02cc6124073910a249446a88e50f22248a02bc0b3198d00fe04491c2801b058c0d882e900ae0c8c0a78293069a00fc00690f5113e051c325889b114619fc54c403f83220e32006c32302c6053c02b8293000a051c0d88d1b069a0ba43258247071a230427b800d21e626f41cc887706ee0932006c4f723e2446c3338d0d086e1b340068073048a21dc126805f138a1fa416a8573038203fc18d844b089200fc6b9424d89d20c52122c0fd049a3b0c3f44073848a01cc2d64247917e382c46041b180ae053c12981b10322379a0d8cfdf117e2f5c0d8423b96da2df40ee8b948363230480781b11a01086609783c680e701cc0f341b1892e1fbc7208fba828f0c8c0a78e3709ee04bc41188be81a736ec85940b381a6230a02bc057071622aa02bc163111e015c1a68323029e1b3400681630362140427a89ad23e2446c0a38437094a02544138c5d0166123407f882d2032079e1c7838323ae34820a3c14f0646015c1a681b109ea47c42f2814705d204bc33b82af062e091c8e941b180ae0d34191838d029e051c17486cd02c606547ff85071d0a051418e831b0432190c16c82d503ce10dc27b828307721af40d885a70ae9079e3218ef70cee3efc2f287e9047609b20a3c05705d20d340a786cd21ea058c19189a7162238dc37a831d063613d427b824705aa22fc0a38179913e228c371889a828f1bd4097814701a610c20a3c38324e21822069c281109d015e01b814f0d9a058c19180570bc60ee44d381790016365c739834f0646058c0a780570bc6269c0bc800b000e25cc10c86cd0772132c84189ad01a6051c35886b30d5a05241658639091a101c21540d38646058c0a780570bc6269c0bc90d301a505e687982fc81a7053c366805707720c8c2f189a709ee034c739838102c625cc10b8179135a43d446281e7132e212442d88511fa6218a0f3c2cd19e62d620bccb8303ea3fd2069cd971dee002c17e405780ae058c44740b3875a0ec42164057829e1b340b18323051a264413e850702c20d3c17a831d06363f7c8ce838d025e05e4069805700160ad46cb85270a56191437a8247049a1fa46bd803e80af058c146827d069e0bd40a786cd0646058418d838d02f2034c8ce831d23922644059805703ce179412387e90d621ad43578e37244e37ba0f3c6f521e609b202bd19d0a0e26445b28cb1056a015c2938645035a384c0f340d3a33a020493a80d3095e3b640058c74851b053c36690f5064609f40b0834f16c2344418d82b51b2e182c40788a684fb094c0a7827d07023f7c18f427d829e43d436681630646094c1c681950a0213d42568e3723e219a435886630d5a177475f894b048e0a343f4827d12ce0202146c1c306ea446213ec7e91d8e15d20a7c14f051a063c191834f12a60e320a7c163111e0a3413e9249117e0dbc1748423118e403c24b81291ea21f7c37e814f06ef019c45d436f86460a3413e829303223b3c92488bf118e232424a88c484fb058c447827d05d20a346e18327909e21dc463813911920dbc462431fa02222fa13ec163111e058c14685011156094c2568393071609f42108081064e22fc807831e864f058c1918390863f3bbc463427d82c60a344558253095a0c8c1c0838b04fa0ddc45f427d84fa13cc193876d063e389a1bbc377109d0e46279847307221a6a1c9c1c521264464291868f07fd0e4631887e8871f0e0c55081cf154d0e0e55a91d718210de61bb88a11fae22421bbc8c700c2477213ec16504f90dd626e831a84fb004413e43718a4e0ad21b7d0b31b760db20e1c1c5038614ac00782b4865f0ab43f48a1b00a348940288078851b2304146832f118e00dc0b1888f069e0ba419188b5093a405c3f78e411b06213c0c5838c851b0a341aac355118d0db633f8e58851b0a34464432f91820a3419782e906cb21dc4648fb711690cbe0b1888f051a231c197835509d624c477c86570e961fbc48487c51f3e109449643559d0623121a8c8a310ea3edc448432f865e248c497885f06a22222197c8c1065e2234741888a865f231c24d84eb22de1fbc3e2832f0cae1c82197c32f10c50ab6517909e80e701cc036882d00260ab4172400d801a002483c428d86b60a321a8c4eb065f018418a42a397c60e2c651428d9bd6094e17a816386460554173828d086e0a8c28084a509e6492457782530d9a3acc0b1425385462bbc0aa82e705da0c8c7fd83170432094c3df88c509e6129446488b5097a21da151c2e705da0cbc87a82a30c9623044628f5515310cf67128510867321e48b0888a865f0cbc17688c4865f0b9c46088b522c2231a129c4a509e60c8c14686d3065e3d0c12983391cc1058e197809523e231744a585dd048e0cf418d91d302c61b7c6338f8f1f5a15a4105433d894a140421b8d9705ae003c2b885691e56082a19cc4f324923b4c34d42a385460552197cfe51ada3f32193d1710ab90c7e3b689bd21e611540058d971ce50c5624e81390a15039624e80e485ff48cc5b342fd927e09b2168c0131b0a25a2167cc25198d0b361f291330de90b2e3478ef0858711dc3498da8854713dc71b429f8b9212e48da8a4317a102a605483f117d5))) (q (q (ReplayFast.packedGroup 6 0x2cc176815505ce2bbc252808711ae232c06583191d96236c7aa8879201e3a22065c2e705da235c251800d02aa2bbc46c80cb11b6015c7724087806e02cc0aa84a515de0bb4006808706323b2c06980d5111212645da893081ab1e544c140d389e6129447488ed097a21ea043c0370166055457782e705da00640068ffb010e032c15581471959032e27984370a023c04023870f0e220b0c2d491cb04d6138a043c8eb11d2195c25186830276021c046c8ed028e3b92043c8e909e6011c3878709058500de0438037011a226c17388d4811b021c0468295001a127406582ed02aa0b9c46b88cb1da2236419485e309ee2d1437a83b911b6192c337814a81971274043808d006e0034448889305d2257c44f88a31da2228419485e30dea192c6e98720810f23040468295001a127404382ed02aa035419485e309ee1bd406583b90cde034c32587950b9e24c2069c6b90c9623a406988ec81ab021c176800d01a9021e0468037001a212c44980870652178c37a864b0276371c44b814f23c21e54451414f858e21d41a88f870b3e227a043c00d11260b1c4508087029e228c1a2850e829f0d5c73f82f482971ae4069cfc51546164c7da408d81660b9c45a80b305da023400680d311ca248c4d191e102831e5449340d381660bb4030808d02aa13dc173800d0282034c0a587950f8e24c48f08888829732dc27b87951c86053c8f0814b1211053e721887f029733ec253854481a7217c0698cb710c64784424414191d2239c2888d810fde063446f40b3806e223a046c00d006e023417682e70166052c0a088d88297003401b808d05da0b9c0598061029624bc49185af1251052e00680370276023417682e7016601840aa86831bb204d40a58925124e195c3ea8df7008e163441084e50f0e0b0c0918d02829704ec6ec82ab238a24cc1ab900105ba2f5209ac073196e0ce2059c16311c9023644988a11136227424e85ae80c312742518922806f00dc194800d029e018417480b3026a22fc097808d1bce0e041c5818f032a052c13e812902a22de20a5c8db049a22340a5834316f10656476885311ce21ec140812906922de2046c08d016700dc0308329039a003414a85e30dea1ac435986ad12e618e42e3861121420024834408d806e018409c82e9029e0034046837f071602ca09cc329117e04d621b84a909ee19ac6918457012a1bdc37a8fcd0076343426a8f97022e0b2a059c057087a04bc0948b5a811b00dc0a7806105d20914006808d0652073405981950a0e04e421e812f0252034c09a87470f1e091c7ce8984848f0a045be4245924e218c3da88da82a30a0c785826c816700dc1948061071a00340a782e906d63f8c059806105d200dc19481cd027322fc21b84a909ee19ac6918457012a1bdc37a8fcd15361db401d8d0d0d9604fc71e83a1065d02ce21e812f0165034e3ca8850811b239442987b511950186030826f006e0ca46634061829e073400682f5011a09140698931093223a442f88890d8a04e47ae80610eae1d74720884702a2478c23089050e0e108420a8d3e81a7073417a8037011a09140a78329001a091c2f184210dea192c129825901a619fc25186a3103e383c20d90e111021e6c43f40d3911a242409c80d322d90966431884910ae128c2c1869e84a723b443d8ecd11bd091e0e682f5048a094c123825900c2128c877826d110e2ad42bf80810c4a10544404259839a0934446806109be2ad448a84150101091e42e88631092128c27e408d839a0bd401b8329001a02341a9824710be051428381cd1f8209644944247806e0ca40e682f5011a0d4c0a28507001a091c12cc5e30dea2a944b9829f0311091e01b814f011a073417a81450652091c42d8921124e0184251857f0502328c5248ab50c4a40c42d683df17da2432123c03706520d4c1c6814f109e096433f824684b30734496824d00c215fc55a82591945091e461849b017715fc6f9408d918a053c0ca81cd05ea00dc19480bb071a0b6c04685e30dea07d60e68bcf176640540ea81f5152d02360ca81cd011a19fc0e4895104da221c0308a950afe02041ee82a2839343bc424408d839a218c496824d011902ee0e682f5029e00dc194800d11da23a4472885300c21b8c45f84f7048e0d4c0a281c90bc60ee437a8aa5017625ca0e4c8e9039a0724473424791ca23a4476819510f6094c1d983350e25053e01b8ef306322f241bf814f16ce04bc45f828d016702cc123428d8bc618048e3424782522d52122c0190489053e4af814e806f00dc006824705d20b341c58e05117e231c0e6837905190c564468dfd11b50bf6446879510f10b361668037048e12b417480190a020734006839305fa0e0402b8abc85fb00644a0428d851a214a166c037048e0ba40068f011cfe0cd41c08e05117e22dc463828d1a32399c43c428d9cce2142123c037048e0e2c4628517117e006433a8cfc85072144140898484fb0d1c1a28878848f091c01b426d90920a04443425391d2214c47688e710f619fc603424d90c60a0449642478032053c4af8327048b0d4c35f4057828e22d201bc03700ad0726140857f156a448415141c19eaa166a0d8c9330f2a23620b1c8e911d645844654057801a015c46082e901ab22dc4638ed1118902362bf80610546448454a40579182003402b814f02c6) (ReplayFast.packedGroup 6 0xa3e11285ee851b089460b4283844a40aa140c225131909f61128e2a84ef08946de4275844a34ea139c5dd114909b61128cf884bb097445241a3834622920d7c225035d095e12b88a4849f093c452426184c2229212dc25b1149092612488a484a30944452425584aa2292125c24b1149090e12188a4847b08f445241a9844a06a20d3c225034d09a611282a08437089410d42678bb6229212cc2971149094e14888a4849b08942f54247844a17b205cc2250171091613388a48473179445241a5834a2292117c5e11149085e11283308393089419941c1844a0caa0d8c28f114902b605688a4815f02bc4524195842e22920adc8e505562352006c00d01ce2f02077cdad1e6a1bca073c0e7016f00340138005016d039e1c28325001a22940ad8d41205606a40d384ff206a282422d8527001622fc15b80ef01ce021c03083d7057a08a458b415b864a0e1c0ad800d114a4a0c575415b870e063a01ecd63007904f60ad813c83231b7c8244157a47e429c1178156831f00342424171825604bc01d920c812b14b4293800d012a17b20a8c54b234904e62828ff906120e5a099c08924ed015e51d8a49045227ba015c389001a05e4452402780ae0e1c006802b114a009c63680ca81df03bc58b818f087e2b62077c22b046231da065c00d114a0e1409c8bce81772a0c11b8ab4810f3224595822918d1018656d8b7480af015c1c38be48057015c00688a5070e028c0068087114a015c015816d1c560e1c18581328057015c0438b6b00c20e241be8019001a22940a880bb01de37c486c800d114a032c01580a28197393c065896282a3015c00680b7017501860068299016e0182043c057010e00344528385070e2bca043c08700c104ce6028bad05723ec45be4061870a0182043c00d1b1101860a88057801a47fc6d6800d0bd6490c0c8806100ae003445291ff003205c41748133033e25dc043897482670e140068191205617ac1c388a50dda1bc44da83ed026642745a888be82e300340c8806100ae17ac1c386ed23fe26bc159801902e20034815837b079106460308057001a17ac37686f123fe0064452838506f60554173831903220fb40b88afc80c3015c00685eb23fe26bc8f0838700322394493879511aa0d4c69882b712f1015e00685eb036222fc02b89591c9a0e1c37683c680af47fc0068dad032a06c48ff800d135e018415985eb02660dec18c8057228906c600685eb0de21bb40c891ff143e0fb44d48195801a22941c2816a832325644d5418f98be2c4a0c6c68d0d220d8a0c5c5e31149061e4ce832c82f32f0c5d6822d15e905ce5d68bd505762fa20b7cc33205d058e0648d2500260b4c3c940bb801a22940a8838901750546006816f1149053e58082691149053649d898f0682262207fc3371cae0aac3cf87a70f2e389407f850c8297127480b87f70f520dcc3f787c50fda37e42758e590cae39dc8b0834a827704ec7dd4147829a3e120a0c4e9009104f61a383031e4503fe25b84b50601039602d80fe815309247dc4067945a42444f8406180ce231c0598061028a0d4c06582e705d23bcc0728005059e142405488bf027a09cc0bc40a984de003427b8bbd01522eb46e48227046a05cc5e18db317c90396173888f059e09d4461406181960b9c1748ef300c20504072888e80c3001403082cf04e6223a0a0c92d097e24a2054c00d070e0e2c05440cb81960b9c4478325001a2f0487388a4827b217c37188628197231c033c0670aa222fa033c00d05d2257c06582e712be0ba403380d5870e000a033c0d5093a405c3f787c5001a04f422c9229094e2a5c033829d06da242209ed0d901a904e611b8af4826b08c463240e584ea0b3a06ac8a31d06227a069ce4d185d032e4588e83116502ee5d68be504722bd2059c00d1149023635d80e4810f25ac877893680e7199473440719a56088a030c85310c6072442f403782520122006c00d006e021c176815505ce032c002924900c201cc038808d036202ec06a81c10165023647488cb011a23aa065c037010e0554924800d0196062c06982e705da01ca065c7b90195035646b87951261034e194800281970034043803702aa492417382ed0526018403980cb116e06c405d80b3248a015c1bd8d31056232e40e090328197003404382ed05ce00dc0aa924900e6011c1ab8d310e2238cc2c68ed7030e1a5c7e6910b205901ce03981630196235c17d892e819701cc09a8ed111b102ee9248bba8167235441c8922810f00dc043819100320a4c9224087911e230401b8087000a02cc06582e90176232446188c51ec202f424d867f0afe1a9c40f8e63027902ee0068037010e001405980cb05d2034c19480d50176221c87789288177003401b800501a6018405d90991111035649689310f3222fc27b8d811212129c06a88291f3e192c7f28c8f2419035624d833c81a723b447388e900c202ee33f80ba819722d40598037010e0ca4149800d12fe051c45b88c9176a21da059c8c1010e0c6419a8ef323c2003445b82f5027221dc0948e30810f021c01b8293001a02cc06582e904ee06c43608507246222fc21b84a911921e544488057223238843a840cb81660ba404380cb0362034c0a088d481a70bf42758ded0629032e0598e211cfd02ce04388c511823b444634087801a22da01bc037001a)) (q (ReplayFast.packedGroup 6 0x10e412e80b300920de40f98caf0d6a0bda024c0b30d6207cc17b403d802a02d40c5824b04c204cc313803d009202d40c580b3045e092c3588f8105e6050619682c902c20d641904049824600641c5805f041225944b184eb009100f601e825d0166073c0a0834c807b097412b80b3007a08940a0c1cd244100f605a8627002a092c12e825718ca30fc6548225007a17143af87f9193904ce0998257194504ce00a8c510246097412b8019039e223c460820b00be050200ac0b5041e00540c580b30a82079a00ac14d016a062c00a919f0c8214ac107869d03ce099c30a824b04ba098412b80b3065a058419083590d620844099826b01b6052c1778c03160a07345138c31083e184a099cb6d16ee2b8c5ca8089004206ac5d58b710eca436c39c8a8f01c602aa00ac0b504ae083c0a6866506121644059825d0316079c2548c5b04260bbc11c862904d6109406d816105f2141c30a824b04c2030c085820b0ae205ec19084cf1f060054099426b8032066c0614239816602d40c5832c8427141c0a281e306b20cb2107c1e7029a02d4117818b049602cc7c0836f065a0c841ac82f283cf09740bbc0c302b300640598196829b09740b74125845e0c24694864881af05344c98159028e250a05ac12501ae097412b80b31186084405a825d01ae05bc2a580db04ae0844093824b04c208e4358904f02ee052c5ca861b173105de3508c2a8297009415c8c6b165a32fc0448ff71755049e376816e824b052c28380b306ea04941698ae7060a05dc8ce91db0c8e0cb48ec83630fb600441358f70824b006405983750336052c09282d7023e3fca092c0190166066c06d814b01ae092c12e826104ae04641bb81e7118622e413f812516da2b8c5cd853f004202247fb81a0824b006405988c1093a066c06d82610252049c092820f167e0224055873701f2042c38d8b4f00822b3a107c0190166230412e82610b9a0afc582808901561cdc399881b0ee6083c10982f91fb2146c28f894f070219820f3cc0303ce2dda1bac14b01ae09740e1809683cf0afc64141c385ae190c08f8ae70305052e06b825d04ae0064059819701862d8c5d682bf17d21bb42a58d570d620dd209cc2d5038504666088b7d057e32aa06bc0b3059204640a58691028a0bac097850701ae097412b80b3071a02d409c832d03ce381a09cc4a9086e1bb43788fe50271079e17581e71d090e365e382eb00320e347038e850336079e07981e7111d052e08c80b302960b221c6c32d128a1bb464c82d30449052e0b480190166230445c88c507020be426188c71d06052a1c0c8b9065a22dc3748e6f08a62322164c8b9050b051c43b427390ea051c44a42398dda441a112cc1119560aec645413984e608e471e82850d6d0466059812f05e60bbc25481190dda08e41398d231c7a00ec7a686b6823304bc05982f30952089419686df0272134408c8d73105600b41644225a1f633d209cc0b305de04bc21b86df003204e41c681970a0e08940e6824b04ba098412b910f03963b54827838107170e2c1c782bb18d62cb455d8c1b18890e3e6418b3f18ae306c567438d84ba0b240b9438b99860aec67842c981660bbc17986df04ba095c358820b221e072a09cc12f016610dc12e80190272066c50c8173044b152c2278d5e8273042c12e817301660bbc2d486df005a004c08b81f1065a073409782f30952152c356844f059204e42838224827302cc17986ad065a12a409c83688593092c130801901660c8468580e91a5248b42b68bb305922f0c57a8bb317ce022493c8d5320e901565e18a9715ea2eb45e78be301c60152142c56905090e0e0cb80c28703300c5828c3117e6361c550437d8a06456a1bcca57145a0aec53c423b8032065a108c68116f9026604c8fa6826704cc1bc823b050e1e043be87630ee6084415c81a10a6e2e52108c211180508ee11d82b9185607845504379965a31ac55d8cc3197e07845134133994630445938c65156a04cc60a42119aaa08442db8b0286db1a64172416f82de30641b68cc486ef336c61382bf1719025e04b8bac86eb152c827910311850dbe0b0832c86db0afc5c0436b940627dc15c8a0a86cb28144fc82b914190d4e0a38938869731ac15d8c82828f373c05f814706960d6c45b434b869622d21a8c4c31249051e0a388c8869b315c5f982bb18890d2e7e480be834b0694122414b8032231c460814b11890c6627d8969002507460e88318869304a448b408798b2021c1188b1a830303c40c040c59c7a03121a3c8c90bb222d21a2c925124e38e446a43439266176446c434191ea23e447788f1096623f219ecb2d15c60af459f433996fa322c15e8caa844b12a41cb40a58876473420480a481df08940774045844a011219bc2251a2d0cce7e888a481a7089406941ed844a07b2142c28511490486112812086630894607432f97ba2292195cb0f11490ca61128d4e864f089478b4323844a36ba18fc22514410c761128c62863708947b74319844a387218bc2251b110c568fb88a48613438c4524303844a13fa180c2251c910bf6112867885f708946c842f5844a26ea173c2251b610b761129200859b089481a42c3844a3eaa155c22523650a8e1128fae854308944c3429f844a43da14ec225223d0a5e1128dac852b32cc4524293844a42ea148c2251e51) (ReplayFast.packedGroup 6 0xc82029c2530d62000431c86ad0d660bac0ac8d9700a6082c2b7928505d6365c0bb405398ce0d941b58201029212341e6837d1ac10056000812f0b521b7c69e811b089e0cbc00940078032051c4428e0b1105000600c80b3002a065c000805300b6365c08e80b50316404c34e8643061205442548c5b000e185412e826115ea2f8c5d68a19035615c45d9405b802a02d40c5800100a6404c12b801901660bac4478197027207d202ad07f1421014e0598019002a065c0038001049609741308257012e046c095802d00a9005602d8015000e000405a822f0316097412b85cd003202cc19684bb1172014c03982af1d0a0c240de827b041501ce02f834309d6459c3f68df90dc2232202fc0190689014e05980b503160004196822f002a12ec00c88b9061a016c003825d04ae381c68581851a6204dc02982b50a56072c105805f068a0d0c24e8ee922cd016e05982ef0166000411c814b000e097412b8e071d0a0164079888f05aa1fa202cc0190335013e05988b8809304bc04b403f828a0a2200ac001060a08e2003c0b5000e0c24000818b0166005401ec2ef0b420bca00ac2af0659001e05980b50b26164417b4001800e0004125825d0166005401f85070a0a135426b9095064241fc5114015807a001c0008015016a1854125825d04c210e451d8bff1386275c18480e30ade15ac51489c9144d00fe00380b3007e0bdc0f881cd04c2097405a8001007a18a430a824b009100fe01e80070002005405a818b0c2a092c12e8261016600fc0c386b1003a32bc0e682eb009e15bc024c0491805013e18481cb04c639ea024cb05154230c404480e30ee900fe0038015016600fc6168cae807f02d41958007002a07cc060812e807b000412e82571821001e01e80b5031602cc1968007002a08bc1258019025e066c0cb80db06de012401f848902f60c8469486290c6215d2024c001016a08bc133825d01660cac615869505e500fe1258507000e000405a825d04c2095c059805905e608bc13380b3018a00fc1848665024900fe30a85910ada302c57f8bfd0092289c6144007816a062c00c80b3000e013c195803f032e0cb40a2805986b20b9201fc007009e02d42bb80150316097412b80b305d600fc50d87e917fe00b4196812f0b5206442548073105a0b2c184403f800e000405a818b0496097413080b3007e0cb2027c0070aee0004125825d04c2095c00c80b305ee07341058239007e08ec0cd80f31d0900fe17c82c7173e2e74572855f007d00f612e80011759001e05982f3002a00f4616800680930734177403d80020054091864b058a1e2441b80b50316173436e88c6800f02d419585668003013c0038001007a005405a818b0c2a098405980e500b2012417982e3037a04941964049839a14dc34e82eb03961564083858710061d8482c804880b308bc13380b300b6016473d81bf03760c241798f7909aa0312072c0150dbe02d405982f70d3a001c000803d0c2a095c0e38559020e039455982bb155503960ee888e800f001c00a802d138e013e07282bb188a0004027826102823faa072c04f000209840728b3f028300f42af81dd016a18540598bab03561d7c34e8d63036a0bca072c00104ba0d32003c007009f000412e82570449001e003800104c23faa024ca81057629fa00ec1f1195d001e01e81dd01b6000429b824b004241643b28739015602241a54001809202d400a85c5007a14dc0c5824b04c2095c000804f0ebe1d9c3f2814d201a18ec0038c65195216dc7de40078c5202d2000c0b50002012400a85c5007a14dc1258261000e18a4671400798f22cdc04490591b3241d2000c001009202d401e85370316092c3fc87670fca001c2ad8d6b20e61a741df8f8b201a18ec3ff85b7155207c4519400780921fe43b287b3000202d400a8c5b007a099c0c581a10d3a3e2c33a80e5087a001c00e8140834301243fc87670fca000405a801518b600f429b82670c2a161c28c8559077e039400381418c5207c456640e58a0a140c3098a74800f071c0e2800701c9000605a8001031608bc7c080b305e6092c0a04001802a00f413085c50092000429b814c800314dc40088031ac61d843fc905903422c240008d2c829b1a7405a86150b0e15641848665025d04ce059832c809f1fe482c8b20809302d400a8c5b007a092c12e825703ba074c61f81dd039a062c0598187195e0ab426a84d705b60c8483f8a44807b005405a818b0496095c059803d009205340e6804f18b604cc0c38cae809f07340e782bb14a2293c6438caf03b6013c55b41cf839a29a46508a6b03b632bc562804f805a013c83182f6829b00f4024814d039e0aec67541cf807a012465f4007801e001c2258130829b316c01e8049002a02d40c5824b0166223c099814d00b601640df83090c7e12340c3c6b3089619d20a6c0b3049600f4024813318b6053423b848b05c63eb20a6c03d016a08bc0c5824b016605340c381cf03960d847c5856f2359073e16d84ba829b02cc125803d009204cc62d80b50316073c0a6909505b6072c7c585730d6612340bd8be2839f223c0f880b5045e099c0c586150496098412b86d91a5215bc6748ca3158e2ce491c8c7a829b02cc12580b50316052c1b783210659052e05982c88267141c28284d509ae4254190907f14c5012605a856b0612)))) (q (q (q (ReplayFast.packedGroup 6 0x32ec65e8c4300d22ae2077cca516f60af464440e983fe0c02070c38703910366271800d057e27fa04fc09f010d029e5398a4b046a28b203bcbcf17ca2f8c5d98077152d011618b8045060e0c2c05340d5842e04ca058cb39160a074c585403789ce00da04fc33d046233bc04accc1057a2e5a043cc6b16ee0af4641406387ae2b7a01fc18900c600fa041d01b088501b611f806c80df07dc198406d83ee10dc0368d4b00fa01bc127921d23fa0c0c18080950106137426d84d9087210ec26589e501b2021c4f482b505aa045204ac43700da352c21c843b14ca03544e68a2514ce0ad416a83bf146a07644b7408380de07dc12781a7001230842928231043e28ea037c1f700de01f6141807c80df10dc0368d4b00dd01de021813880db01b421b8f6a8083473c0708041140e1de2037ca7113c20fbc52c406d81d248bc03b80e9005e01bc121806d00020064041406d89ba136421d806d01ea027c00940838166066c041406f81d242a4074802f00de07f4889406f816201dc0a79195016611c407491c1005e10ec23e86b705ee01bc0098195012903a607480ef00ee000c000808281d311c423d83e10a92465403b80e881df03bc52f4095887610e415b809481df11c423d83e1232a01dc07780b3000207fc87f801909b6132c0cb819b05de03e474286f3065903be2a480e9835e42fc18040d993a627b415e89de81ab27f453782bd14a502c623d847101620f8431b82dd03f602cc1278a0f021e0a92058c28d03f247f4059810d141e066c21082a48107275450a83ef142501de23d847100ee425c128828d07c101de23d8471010602cc19882c30a920f8403b901c810711ec23880b107c215241618082816307f48e08101006a407412d8873076e06b42918a3f14660f9412d913314b600d40d6853109b6132c37d80d901aa185405889f281ab00d421b847d08e241a406a40d994de187405889f481ab26cc20589b8816328c452d81d7152102564fd8a5d057a2932041c25b14bd00c6071821c80170354005400d945628b4271400b80161704059800d048e152c2a78031042e01ee18581728063002c2e080b3001a091c2a780310e92020a006c0b3001617040068d770a96153403d84f7043222fa03dc00b001a02cc2e08d770a9638dc077400d80161704074800d143e003400585c101d2002445f909b08ba0f1a006c00b0b8203a404e809b00f602c400485df001a004401880b30dca02545f586eb0dca02cc1bf82971bba190c06c8f58812b00c4059809514863aec241848113c618ac319837f052e15d46ee82d5024102c600485df001a00c4059829b02aa278c50f86e5148501ee60080e7143e0552005c00b000500360d780b2801700340058031005500360058031031d002e00680b305060a7c14d800b240a0c7c20f8fd4801702cc0068283053601ec059829f0016153c19b8247042e16f41a781611c0e492a03dc005240900360598027006202c40598027049a00c481d800d05322f6457a4031806202cc1f2863d020e300403d4107870e000413e83e5012d01ee1bd8027016e000419b8217203a0c8c13e81072216152c2de82e9084a365c03d832109a2386a02ec47508f201720a1c1a70352002c1b84141865200248d3413b9246245c22b89248273075c0db40bb817622e209bc497027504ae0a18968824b03b4755411b936e0912083c2e7000103a610f80b2807b1b1c746860110763dc434686b70c4e1bd42d080e705a600f206cc38503d503164858f75120102ee17088c881072f141198aec80c303a403081c880d31eac3b887e50ede1cbc2af80430a6a0efc2c4900500d1018606c831b0542002401782cd018a07940ff86e70dde01840418ca7063603641508009005e0b3406281e503fe1b9c377806101062c9c1188c6506360a84004802f059a031406c81e503fe1b9c37780610106292c52482a309c5020e04190af020e02ec565410795d2020c1838107167a038c62a8ce7043a3382083c1070236074208ec7ad1615046e11b89e913ca04563d689d8820f08dc4ed89e70f5a27aa043c9bf1382138a030c2a1001209d410d80d90636020c5938087026a0364574831b164e317c16681ff03ca0734150802f050201845588c3d193e04541df80430e321eaa041c0f3046e020a079cb1904562cf2074c38706360364072caf517ca08dc5e740d9859a0bd417682fa818b134406286ed066e0bf2062c0d905420024062831b070e359a06cc31b01ae00640e08197061e359a06bc16103810316187821a814f0c3c0e8408d86220aaa029c285016621f402988f7003223d435881590c9600045f18be51c16187430b88bf179e2f9c332866b0cda06c45d080730c0e21a45a34073803223d447e808d11f5016e00c8147110a2234046888a80a70bac00c80b302b2014c26186630cd6180406b8367056604bc5ad8bd302ea051c43d815b11063684446405380a6068c2a9825b01660564000805b0eaa04bc05388f300e5029e0a380a710f101ce5af8ad507de0e8c5ae405b81660da400c80e906a622e2029c2530d62056400082eb0d661ab431c8053001e004402d8253000218e477f820b00e6184405ac30b018501ce12283151705016e21d800b0022003c059811b025e100408b86650eaa19ac336837d065a03645bf805b0ada3dfa02dcd290666) (ReplayFast.packedGroup 6 0x35409e838702aa13dc05b807b0de60aac2d489ab15d501ee00f80d5016e01e61c3806115d5007e00f806102da007c192910b015101de104807e803f0e1c03d8031016603a41c280770522007a03bc639004d007e0188387070a02cc00f831d00f1007e03b8031070e0e14059922f15d20c2c63680cb003d01de0188077016501e6059919b01c901ce018807301660bb40f6407380620c2c059838502de30740b64031860e017c0398243006201de1368106806301cc121814100ee0c2c018807d067101de039830b18da0cf2039c30b00320bcc75080638032065c0b9405f9cfe001a008c0b3000e39fc02383071ee203542e38b67044604bc00882b102dd01365968b0505722b8a025c02d016601e4040804b009a0ebc346800680b703bc143877f0e6a02ac00b80de807733b465386170c3a32a201cca5514560ae44ff40078072141c00384a900b6070406a800108ae19ac27b86f302621b2401d869105d6030441280e6807700e400384a900b6035422b866b02e200ec688833509ee070400086f30d921b2c35c86db117204e42cb867d0276127470180ff11b500ee003805b01aa115c2d48063095219ac0b8803900be34c4691803b031a0292031c0070952016c06a84570cd605c401c805f1a6213dc09886df086e141c0668363031a0bac74880e680bf035427b866b0382000437986c90d9612a47f284570262141c00c819b01ee05f409281e3236a0bbc0d2806280b7006402d8e9f0072001c0b388b91c0e017a02dc039000e059c45c8e8500bd014e7428037828e02fa003c01922fa014c00382eb006e247c48b85d911a500de00c8497006e249c46a833f12d900de24b8d010fde39047f088b4800f014c097917d117e0bbc0038b7d003200dc493889b06262744138835111c900de177800716fa00645b1819b0072223c01b8d010fee1ea44ff850722a607540f088c316e22e54212841f0d6a13e2029d17d025e006445f88f51a02382c3f7864b1c8204dc4668053112a001c5be803702b607845ca4053803223d468087ef1c8204dc17588cc807300640cb8039025e020c5b14039807200640cb81650392014c5d6811516c60afc02d807280a700043b68d6507ed00e600c81970d3a04a401c845703920004029824f034635247a68076825300640cb817708ae04a404b41778032065c254817b17c2348c0e4800100a62f940b983ef1b1e2bd201cc019032e256434e81f7007201de0f281fd00ed045600c819702ca072400080d5143209cc2548437022a0bbc657800703e9045600c819702e60bbc157800702290596254866b09ee348c7f2876d02e5056e45f812f170e056c5b680e903fe1db4223800117222b8c1f78b9682b7006447a819d02de056c2d18f1511dd056e44a82ef05aa001c8f54039807249ca03ec1f703d9018e71e8596809307dc1344021991a0352003c04902b6001c7038021070a09cc0cf8bad1aca1db403e83f680430be406d800104aa08f41278bad17ca2f0c57a80210112304c8408778800f056c1c281c101aa0004127816500c6115c04b8b630c96001c4794165870a0704127804904b203540ad86910a0e05145e380e7128a030c1698bde82b70e14024801901ee065c5e38e8501aa1b6c45c88ad1c2a04ea073c12f086e12a4691866b0d6e00ec13c4049809204f40e0800101aa0594073814502b60b4c0e1814d0305056e024813d02ca03540e08001049e030c031c691025e16a421b84a91a4619ac27b803b0d6e3f9403186f3082220b42b48ec081cf012409e81c1049e03540b2815b025e12a433584f702ed01260b280e71c0e0e140e4800104aa093c0248be515ea056c09783ef17c205ee228844d02ef3f940b9415b870a05940ad80c3175a09cc91182d517c6074c5d9404989521acc024416580320e240cd40e781ce2bea077cb0b02b203ba0b0c25901e2046a0adc0190332025a0accb3d0c3a2ce20a9cc7f0c3a31ea0a8cce10c3a33720a7cbe107de2f920a6c4d1246905263788d5c8253072402940638252281200fc01f00c5017e02f8147868e22e2047c0ed015a02bc047413b8032239449386c5067639bc1898b29024604ea09fc14710f6223473788888273006409c88e4825705141728487063204ac063881882430064090814704422212090c12111f1020e04188f28253285c15d8a0c818b080c1344083828e04a4441403d83a6307a009c35d027e031c06481a3002610ec1af817f0e1603340ce85f10a0e035420782ff09ca04bc3c982a905661834212803d091e45f416087850f16054c3e68083018904fe1ab81c1000504f607380d48273232c2ec88ec813b040c051409382ca024c271809d02ad04ce47e88f911ba04f443e411d86be0472090c019117e048447e4131827e20aa090c6e311e9045608a911c823b05141b641158616363c08d41078b52087a07ac03924e6030409840f384de3d1401880f3167a2ccc0308ae9020e03d459b81af0a922ce491781e5023a2a0a018c26f046e08a46678c7f00c233bc018803923520252018c23715d233840d781a70a92339c91781e5159600c462a40f5807203d2083c1a7060603d68d4833c81df2b4c82a8b3880d31bbc77a86e7098612e410a401f81de07340ff81e5020e007c07a8ac919ca314c0348cde820f2e4c5c78a8b00622dba07ac01f057a)) (q (ReplayFast.packedGroup 6 0x7e0108105000a07241f286ed012d003600684e301b229da00ac09d0049002e008801e800b00840058005004d002e0058015070a0f94015401580220384051400b8022002c00a8030804300841c38059004100be1aa88c880430084007801115ea2f0c54b802f05f2213c06e80e3168e2f3c01c8179175a00045f28c130eee1d8c8fd8c15231a36945f1403980422bd40078a97109e038c5e7824f004200e4008804923e900e600880b3070a47d2017c0111786008457a802f016608a4167402f81aa008457a800f152e070401789cb168d00be36d800f152e008457a802f049e04b45e7402f80022f940078a9700222f0c0108af5003a2eb40178be7003203ea017cc1b176636945f181df0c2e202a010c02f00420e1c01740218166004405183e5070a0082017c0110032066c017803904b60f940514039801e2a5c0088bad012e030c3218ae700be0bcc17b82c705aa07345d9804303661dac3b0803905ea028a01cc00f152e000492c8be4805f16a4679402d8022320c677822b195500561c480a2801f00548b5800f01660e14015c387004100960088bbf00722f32010c011178600bc5d6400f802a0404010801522d6003c00880590056190c5738bc316c62eb4012805f05ee0bcc0e6820303e208241638bcf17662f8c113802c805f089c5e7402b802a01648b5800f018500860108059001e00548b58096804300548b5800f01fa025a00ac00f0056008400a802f007642a4293833d15ce017c17b402f8056003c5718011160a0afc59f801d005e364c0ab402f8056003c0268ae3160a0afc59f8025002a008400e8b0505de488c16382d516722c2c058802d8abe41dc782401d802200ba00ac0110039003e008800f002a008417b801d81660e14917816a802b003c6c7801505ee0bcc0fe803d005a0074031402d9b1a045c097802d04ca2054075828b05be43b478f403d81fa016200ec5c5001e005417b81f103fa073490c801101a208ec5e18bcf175a2ecc5a38be1044e08147f44015802202cc1c3922f17864394167400f8022003c059838505da48ac00e400f802a2ffc016803d001e363436f812f000e045c254868d0d6e12341e78076801f00ac00a802105de1a440f78feb160a4704120800f01e90086008820303fa00ba00ad0a9002a0bb4010402f82d60192010c12f000e017c010835d025100568548011002a02cc1c2801d84fa05aa00ac6b30d5a42a45ff802d00220bbc01e801d005e0144084823b01fa05ac00a811d000d00be5ff86b300561ab4854802d005e2bd40758d8d025e099408a403d8a0a001a017ca1900a100ae00880a1005e011401580b300020914101803d00b2486450c804a807b01a400880a1005600040178245040601840598067008a00640cc8bc317c62f945d680c30c862b9c02f82f105aa00f45d94069802202840158001005e091410180451796018400c802b016601140cd81c3005e030a030c011014200ac000802f048a02cc03380450406018417b402b805e0284008816b00560284017801102d601140624067808a00bc050801100ce05ac153815680cf00440508001005e091410380b3008a18dc1524045808a00bc050801100ce05ac11681091759019e017801100020c52032c00104890116022802f0142004463f800102d604240bc4045805e028400885cd021a046a017c0a123fa00bc02a800103fa1db4022810b029d01160fe802f21e602848fe805501664704022806183d2021202ac29f006101160fe82f6807707f412f403980222efc6068658806300440798ca7026a2c9a00fc087067a08a419c4011803e00c4059803b008a1b1c5e380111ee20bca008c01f0062130c25c803b008a2f1c00886c70a0e090c308809b0b52290c01c816f00d21ff2022c01f016600c42618019128a0114027ce151181011600f804e8077007c01884c3016600640cb80450b5204bc8e5843709ee00ec1b3805500e100ee01884f7003e130c01d4045803e02cc022801100c20b4c02f4061808a004400f80b30062130c10682d305b2397409f81328023007c01884c3048602cc8dd801105e5011600f80b30032065c0224031803e090c059801901aa0c2c018838301aa007c059830700be0bcc00c8ea08063007c05980d500620c1c02f8675003211440308065033649341794065803e02cc06a8031060e017c33a8451175e018600f80b30002092400c819707ed011612180c280771414038861100c900a601d8ce919ce1864651400d94f2003415f8a00803f007c02281c105f600c200fc01f00c200a41c28030805301140308311061e0c1c00f82a300524874150855300120a3c10f80750a5a001c33986770dde2c740694029854601140308311061e0c1c00f80730dde017c58e8067012200a45e88f7d0171019e0308307008a01cc02f86ef05460c44187830b00ce290c5e8821f08ba44b401c809280e701140e44061838201161c2801f80e6007c17d807300c201140b64073803e01ca022c01f008a01ce01881c0808b011400f81c1060e017c5e880a8808b01cc00f804502be0c2c07080610185011621b80610dda1bbc053804480e710dc0308091011a007c0e48d3d089e1bb40e08307061e029c0e8401f801601f403c801f00e601ea03ec01f00f601cc0308091070e09dc00f80b500f70bb409e401f803e) (ReplayFast.packedGroup 5 0x4400a805f000e1a3474c8047178e1c3406a82ff025e2e5c5bb8a8f05de06c45be800d1682004c078801c802b006c13780090016051400280b30042003c17b8027003a02bc056801500520b6c0dd8d2501da2062014c1450052006408280f108520994035402985a205740c0401580420014137801d015e0734004800f084a00a410585390c2a0b1c0028001001e004400a8c7f1552300c63c8c370a76064c3168c80802b0b1c00280010042036c007802d002a2b2c0158c54805b2b0c627802b8086356a014c1450002004416d81bb02c2206200ac53b0b6a00245e380050042036c3c185d70db60052013c00501660bdc0e6801b04de00240058bc70002008400c825b03ca068c939801f1a9a008c30a841f004a02f407c8e07128a0d0400280b3128a00640274025800a000401080db001e0044077802518fe0fbc63c402581de022402d402380122f1c010800f000a000413780b305ee096c0d192730022007c6a680db1186054c014815902a2183c0448023019a033c03580ab02261ccc1f78acb0e2e2d3200fc425118600a420c860e8037002c1638005000202cc010800f00220bdc0e681b116fa319455a8ca70dbe005c12d82951822044c00d92590ebe1c5c0788b48802f003c010800503622ad40088c650002036c08d8b2703ca07fc0448017187e328c05591410371005600c802f1181003604580408017001405982f28013052c002c009002a00440058005003200240068197002a004414e8178801b002400a80050392070436680210a0e035c00685a9025e059c52182f31d0a03dc0668fa70061003600281c10b1e381c01b400b82ae482c01840098012007c00480050382002c18680150392008400880250c6a00342df8d770a9e05e2006c009000a070400580210392005418680250dda1bc4366800d00da343a012c00f0022015c51e81110fb6101404c4009800a0704005830d002a07240108011004a009c02b8a3d02d605243ed80550a9e00246bb841f1f4d009e0878020804b00140e0800b060a017c00a81c9004200440ab803115d203dc90a845b004a050c1ad8e8502410096008815703ee00c2005c015000a07240e086cd0022002c0ab8031242a004404f400b8de21bb4093829303ee002a00fc0110145005600f827d002a0c6c012802700de0ce4016822b0129009e00281c9002a0c6c01a83270586149c00f814d064607040108011060a0ad401f835b0146040c05d8b34804b09f400281c9002a0c6c574845b006a0c9c1618527003e053419181c10022021c18282b500be00fc1ad8120802b007c01080110029007e0028019003e00cc28381971431))) (q (q (ReplayFast.packedGroup 3 0x5bc05980d50dde005416d83630c020bca00ac00d0246004c0108009000a002c12c801d0f260a5406480ad015e13ec00782d100ba3e0c8be4013804200140058259003a02bc00480131a4a0c1416982b101e20992009c021000a002c12c81050039002e00480050166004c0038bc700be002c006812300420bbc0d8821119ee0462009c00b001a048c00480050166008417982f7058e06c400b821102320b4c08f808f0385002e0098021000a09bc00e80ad015e003409180090166003c00582f700520b540dd87930529002e0058013801a002400280b3000e3a6406a82ff22f900360048169000a00040598021001e) (ReplayFast.packedGroup 2 0x185401280c702fa058a007c0050016093c12d8009000202cc010805f05e60bdc1638bc7039a07940d181ff1a4a005c00f80231a9a185407c8024801700340918009000a02cc010800f0016096400e80af00261e4c14a80c90022005402f82f305ee06ec0954011802226740294015801a048c00980050016)) (q (ReplayFast.packedGroup 1 0x35417f817506e61e9c7128cfb0691000600780050016093c12d800d0246002400080b300420b1c5e382db000e0bdc00b81cd034607fc00f80231a9a) (ReplayFast.packedGroup 0 0xc002800d001202cc00c800f066a0004179800706ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25765 : (runProg 6 (evenMask 217) (s25765,get4 s25765 0) p25765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h30 h64 h76 h78 h87 h90 h92 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u38 := (R (R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87) u102 102)
  have good : Claims4 f s25765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R (R Z6232 u64 64) u128 128),Z1031,Z1031⟩,⟨Z2022,Z7421,Z2022,Z2022⟩,Z2818⟩,⟨⟨(R Z192 u76 76),(R (R Z5066 u14 14) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1220,Z6729,Z1220,Z1220⟩,⟨(R u107 Z2235 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u104 Z392 104),(R (R Z5159 u14 14) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1489 u30 30),Z6942,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 (R u107 Z2409 107) 109),(R Z3234 u64 64)⟩,⟨⟨Z772,(R (R Z5522 u23 23) u87 87),Z772,Z772⟩,⟨(R u92 Z1657 92),(R (R Z7247 u64 64) u128 128),(R u92 Z1657 92),(R u92 Z1657 92)⟩,Z2647,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1093 u81 81),Z6318,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u104 Z2092 104),(R Z7459 u30 30),(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R Z2863 u40 40)⟩,⟨⟨Z247,(R (R Z5086 u14 14) u78 78),Z247,Z247⟩,⟨(R Z1248 u87 87),(R (R Z6792 u64 64) u128 128),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7680,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z455,(R (R Z5183 u14 14) u78 78),Z455,Z455⟩,⟨Z1518,Z6975,Z1518,Z1518⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3327⟩,⟨⟨(R Z906 u17 17),Z5671,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1781 u97 97),(R Z7295 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2672,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,(R Z6460 u30 30),Z1125,Z1125⟩,⟨Z2176,Z7514,Z2176,Z2176⟩,(R u113 Z2924 113)⟩,⟨⟨Z309,(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),Z309,Z309⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R Z6862 u64 64) u128 128),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z7729 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z554 107),(R (R Z5232 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R (R Z7052 u64 64) u128 128),Z1582,Z1582⟩,(R u49 Z2532 49),Z3395⟩,⟨⟨Z982,Z5956,Z982,Z982⟩,⟨(R Z1858 u40 40),(R Z7330 u16 16),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u113 Z2714 113),Z3660⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4766 u14 14) u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1141,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1141,Z1141⟩,⟨(R u43 Z2213 43),Z7574,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2967⟩,⟨⟨Z359,(R (R Z5141 u14 14) u78 78),Z359,Z359⟩,⟨(R u92 Z1394 92),Z6915,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2327 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z660 109),(R (R Z5331 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1619 u87 87),(R Z7186 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2587 49),Z3489⟩,⟨⟨Z1008,(R Z6066 u30 30),Z1008,Z1008⟩,⟨Z1887,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1887,Z1887⟩,Z2773,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1035 92),(R Z6248 u16 16),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u104 Z2029 104),Z7426,(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2830⟩,⟨⟨(R u1 Z200 1),(R (R Z5070 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1225 u23 23),Z6749,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2239 107),Z7639,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z396,(R (R Z5164 u14 14) u78 78),Z396,Z396⟩,⟨Z1495,Z6952,Z1495,Z1495⟩,Z2435,Z3248⟩,⟨⟨Z776,(R (R Z5532 u23 23) u87 87),Z776,Z776⟩,⟨Z1665,Z7267,Z1665,Z1665⟩,Z2651,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,Z6338,Z1098,Z1098⟩,⟨(R u104 (R Z2096 u102 102) 104),Z7480,(R u104 (R Z2096 u102 102) 104),(R u104 (R Z2096 u102 102) 104)⟩,(R u104 Z2869 104)⟩,⟨⟨(R u38 Z266 38),(R (R Z5093 u14 14) u78 78),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1254,(R (R Z6817 u64 64) u128 128),Z1254,Z1254⟩,⟨(R u107 Z2271 107),(R (R Z7686 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5187 u14 14) u78 78),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1560,Z6984,Z1560,Z1560⟩,(R u113 Z2511 113),Z3351⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5701,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1807 u33 33),(R Z7303 u16 16),(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2677,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4751 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,(R (R Z6490 u64 64) u128 128),Z1129,Z1129⟩,⟨Z2195,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2195,Z2195⟩,Z2942⟩,⟨⟨Z331,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),Z331,Z331⟩,⟨Z1371,Z6879,Z1371,Z1371⟩,⟨(R u109 Z2313 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z559 u76 76),Z5253,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1591,(R (R Z7117 u64 64) u128 128),Z1591,Z1591⟩,(R u113 Z2552 113),Z3433⟩,⟨⟨(R Z986 u81 81),Z6010,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1866,(R Z7336 u16 16),Z1866,Z1866⟩,(R u113 Z2725 113),Z3677⟩⟩,⟨⟨⟨Z164,(R (R Z4816 u23 23) u87 87),Z164,Z164⟩,⟨Z1145,Z6682,Z1145,Z1145⟩,⟨(R u43 Z2222 43),Z7584,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2983⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5145 u14 14) u78 78),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u92 Z1446 92),(R Z6919 u16 16),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7847 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3193⟩,⟨⟨Z724,Z5354,Z724,Z724⟩,⟨(R Z1623 u87 87),(R Z7193 u30 30),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2604 113),Z3498⟩,⟨⟨Z1019,Z6082,Z1019,Z1019⟩,⟨(R u109 Z1930 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2783 u102 102),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1064 u17 17) u23 23),(R Z6264 u16 16),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z2041,(R (R Z7433 u64 64) u128 128),Z2041,Z2041⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z5076 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1240,(R Z6764 u16 16),Z1240,Z1240⟩,⟨(R u43 Z2243 43),(R Z7655 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z400,(R (R Z5175 u14 14) u78 78),Z400,Z400⟩,⟨Z1501,Z6963,Z1501,Z1501⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z3261 u128 128)⟩,⟨⟨Z823,(R (R Z5544 u23 23) u87 87),Z823,Z823⟩,⟨(R u38 Z1742 38),(R (R Z7277 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2659,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z6366 u30 30),Z1105,Z1105⟩,⟨(R u104 (R Z2101 u102 102) 104),(R (R Z7487 u64 64) u128 128),(R u104 (R Z2101 u102 102) 104),(R u104 (R Z2101 u102 102) 104)⟩,(R u104 Z2878 104)⟩,⟨⟨(R Z294 u78 78),(R (R Z5099 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1301 u81 81) u90 90),Z6825,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u45 Z2297 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u92 Z3093 92)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5191 u14 14) u78 78),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1570 u78 78) u90 90),(R Z7005 u30 30),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,Z2522,Z3359⟩,⟨⟨Z936,Z5750,Z936,Z936⟩,⟨(R u107 Z1827 107),(R Z7308 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2681,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4756 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z6516,Z1133,Z1133⟩,⟨Z2201,(R (R Z7560 u64 64) u128 128),Z2201,Z2201⟩,(R u26 Z2953 26)⟩,⟨⟨(R Z347 u87 87),(R (R Z5131 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1385 u28 28),(R Z6885 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5267,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1602,(R Z7173 u16 16),Z1602,Z1602⟩,(R u113 Z2556 113),Z3439⟩,⟨⟨Z992,(R (R Z6028 u64 64) u128 128),Z992,Z992⟩,⟨(R u104 Z1875 104),(R (R Z7344 u16 16) u30 30),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u38 Z2748 38),Z3684⟩⟩,⟨⟨⟨Z179,Z4874,Z179,Z179⟩,⟨Z1212,(R (R Z6698 u64 64) u128 128),Z1212,Z1212⟩,⟨(R u107 Z2226 107),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2993⟩,⟨⟨(R u104 Z383 104),(R (R Z5150 u14 14) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 (R Z1461 u90 90) 92),(R Z6927 u16 16),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7852 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3204⟩,⟨⟨(R Z749 u16 16),Z5385,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z7214 u64 64) u128 128),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2616 113),Z3506⟩,⟨⟨(R u92 Z1023 92),(R (R Z6100 u64 64) u128 128),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R (R u38 Z1964 38) u40 40),Z7406,(R (R u38 Z1964 38) u40 40),(R (R u38 Z1964 38) u40 40)⟩,Z2787,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1077,Z1077⟩,⟨(R u104 Z2082 104),(R (R Z7443 u64 64) u128 128),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2844⟩,⟨⟨(R u65 Z233 65),(R (R Z5082 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1244,Z6779,Z1244,Z1244⟩,⟨(R u43 Z2247 43),(R (R Z7666 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u65 Z437 65),(R (R Z5179 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,(R (R Z6970 u64 64) u128 128),Z1514,Z1514⟩,(R u49 Z2490 49),Z3319⟩,⟨⟨(R Z827 u78 78),Z5653,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1772,(R (R Z7291 u64 64) u128 128),Z1772,Z1772⟩,Z2665,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z6416 u30 30),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7503 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1315 26),Z6835,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2303 45),(R (R Z7711 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3105⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5223 u23 23) u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1575,(R (R Z7030 u64 64) u128 128),Z1575,Z1575⟩,(R u49 Z2527 49),Z3378⟩,⟨⟨(R Z960 u17 17),Z5857,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1840,(R (R Z7323 u16 16) u30 30),Z1840,Z1840⟩,(R u49 Z2700 49),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4761 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R Z6574 u30 30),Z1137,Z1137⟩,⟨Z2205,Z7567,Z2205,Z2205⟩,Z2960⟩,⟨⟨(R Z352 u87 87),(R (R Z5136 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1390 92),Z6904,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2322 109),(R (R Z7814 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3153⟩,⟨⟨(R u45 Z633 45),Z5310,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1610,(R (R Z7179 u16 16) u30 30),Z1610,Z1610⟩,Z2575,Z3464⟩,⟨⟨Z999,Z6046,Z999,Z999⟩,⟨(R u104 Z1880 104),(R (R Z7366 u16 16) u30 30),(R u104 Z1880 104),(R u104 Z1880 104)⟩,Z2762,Z3708⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5061 u14 14) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1216,(R (R Z6712 u64 64) u128 128),Z1216,Z1216⟩,⟨(R u107 Z2230 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u104 Z388 104),(R (R Z5154 u14 14) u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1466,Z6934,Z1466,Z1466⟩,(R u45 (R u43 Z2383 43) 45),(R Z3208 u128 128)⟩,⟨⟨Z755,(R (R Z5420 u23 23) u87 87),Z755,Z755⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z7230,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,Z2633,Z3524⟩,⟨⟨Z1027,(R Z6172 u16 16),Z1027,Z1027⟩,⟨(R Z2017 u40 40),(R Z7414 u30 30),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R Z2809 u23 23),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1032 92),(R Z6234 u16 16),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u104 Z2025 104),(R (R Z7422 u64 64) u128 128),(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z2819⟩,⟨⟨(R Z193 u76 76),(R (R Z5067 u14 14) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1221,(R (R Z6730 u64 64) u128 128),Z1221,Z1221⟩,⟨(R u107 Z2236 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3009 43)⟩,⟨⟨Z393,(R (R Z5161 u14 14) u78 78),Z393,Z393⟩,⟨(R Z1490 u30 30),Z6943,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 (R u107 Z2419 107) 109),(R Z3235 u64 64)⟩,⟨⟨Z773,(R (R Z5527 u23 23) u87 87),Z773,Z773⟩,⟨Z1659,(R Z7257 u30 30),Z1659,Z1659⟩,Z2648,Z3551⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1094 u81 81) u87 87),Z6320,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u104 Z2093 104),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u38 Z251 38),(R (R Z5087 u14 14) u78 78),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1251 u87 87),Z6794,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7681 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z459,(R (R Z5184 u14 14) u78 78),Z459,Z459⟩,⟨Z1547,Z6978,Z1547,Z1547⟩,(R u113 Z2506 113),Z3328⟩,⟨⟨Z921,Z5688,Z921,Z921⟩,⟨(R (R Z1782 u97 97) u102 102),(R (R Z7298 u16 16) u30 30),(R (R Z1782 u97 97) u102 102),(R (R Z1782 u97 97) u102 102)⟩,Z2674,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1126,Z6462,Z1126,Z1126⟩,⟨Z2177,Z7518,Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z321 u23 23),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z6868 u64 64) u128 128),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z7731 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z556 107),(R (R Z5234 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1584,(R Z7053 u16 16),Z1584,Z1584⟩,(R u113 Z2549 113),Z3397⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5970,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1859 u40 40),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u113 Z2718 113),Z3671⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4767 u14 14) u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1142,Z6612,Z1142,Z1142⟩,⟨(R u43 Z2214 43),Z7576,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2973⟩,⟨⟨Z365,(R (R Z5142 u14 14) u78 78),Z365,Z365⟩,⟨(R u92 Z1395 92),(R (R Z6916 u64 64) u128 128),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2328 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z5335 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1620 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2588 49),Z3491⟩,⟨⟨Z1016,(R Z6068 u30 30),Z1016,Z1016⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2775,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R Z6250 u16 16),Z1038,Z1038⟩,⟨(R u104 Z2032 104),Z7429,(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u1 Z206 1),(R (R Z5071 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1226 u23 23),Z6760,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2240 107),(R (R Z7642 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u104 Z397 104),(R (R Z5172 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1497,(R (R Z6958 u64 64) u128 128),Z1497,Z1497⟩,(R (R Z2456 u40 40) u64 64),Z3252⟩,⟨⟨Z811,(R (R Z5538 u23 23) u87 87),Z811,Z811⟩,⟨(R u92 Z1668 92),Z7270,(R u92 Z1668 92),(R u92 Z1668 92)⟩,Z2652,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1099,(R (R Z6346 u64 64) u128 128),Z1099,Z1099⟩,⟨(R u104 (R Z2097 u102 102) 104),(R (R Z7482 u64 64) u128 128),(R u104 (R Z2097 u102 102) 104),(R u104 (R Z2097 u102 102) 104)⟩,Z2870⟩,⟨⟨(R Z268 u14 14),(R (R Z5096 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1255 26),Z6818,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2273 107),(R (R Z7687 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3080⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5188 u14 14) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1566 u78 78) u90 90),Z6988,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,(R u113 Z2512 113),Z3352⟩,⟨⟨(R Z932 u81 81),Z5716,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u107 Z1815 107),(R Z7305 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2678,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4752 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R Z6492 u64 64) u128 128),Z1130,Z1130⟩,⟨Z2197,Z7544,Z2197,Z2197⟩,Z2946⟩,⟨⟨Z333,(R (R Z5127 u14 14) u78 78),Z333,Z333⟩,⟨(R Z1381 u28 28),(R (R Z6880 u64 64) u128 128),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5255,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1598 u23 23),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u113 Z2553 113),Z3434⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z6012,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u104 Z1869 104),(R Z7338 u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u113 Z2726 113),Z3679⟩⟩,⟨⟨⟨Z173,(R (R Z4817 u23 23) u87 87),Z173,Z173⟩,⟨Z1146,Z6684,Z1146,Z1146⟩,⟨(R u43 Z2223 43),(R (R Z7587 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2984⟩,⟨⟨Z380,(R (R Z5146 u14 14) u78 78),Z380,Z380⟩,⟨(R u92 Z1448 92),(R Z6920 u16 16),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2332 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3201⟩,⟨⟨(R Z746 u16 16),Z5368,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1624 u87 87),Z7198,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2605 113),Z3500⟩,⟨⟨(R u92 Z1020 92),Z6084,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 Z1931 109),Z7399,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2784 u102 102),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3829,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1065 u17 17) u23 23),(R Z6266 u16 16),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2048,(R Z7435 u30 30),Z2048,Z2048⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z5077 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1241,(R Z6766 u16 16),Z1241,Z1241⟩,⟨(R u43 Z2244 43),(R Z7656 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z406,(R (R Z5176 u14 14) u78 78),Z406,Z406⟩,⟨Z1506,Z6964,Z1506,Z1506⟩,(R u104 Z2476 104),(R Z3262 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5550 u23 23) u87 87),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u38 Z1743 38),Z7283,(R u38 Z1743 38),(R u38 Z1743 38)⟩,Z2661,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,Z6384,Z1107,Z1107⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2879⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5101 u14 14) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1302 u81 81) u90 90),Z6827,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u45 Z2299 45),Z7707,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u92 Z3094 92)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5192 u14 14) u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u49 Z2523 49),Z3372⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z5776,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R u107 Z1828 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4757 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z6518,Z1134,Z1134⟩,⟨Z2202,Z7562,Z2202,Z2202⟩,(R u26 Z2956 26)⟩,⟨⟨(R Z349 u87 87),(R (R Z5132 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1387 92),(R (R Z6900 u64 64) u128 128),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2319 109),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5300,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1604,(R Z7175 u16 16),Z1604,Z1604⟩,(R u113 Z2557 113),Z3460⟩,⟨⟨Z993,Z6034,Z993,Z993⟩,⟨(R u104 Z1876 104),(R Z7345 u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u38 Z2750 38),Z3686⟩⟩,⟨⟨⟨Z180,Z4892,Z180,Z180⟩,⟨Z1213,(R (R Z6700 u64 64) u128 128),Z1213,Z1213⟩,⟨(R u107 Z2227 107),Z7608,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z384,(R (R Z5151 u14 14) u78 78),Z384,Z384⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R Z6928 u16 16),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,(R u109 Z2356 109),(R Z3205 u128 128)⟩,⟨⟨Z750,Z5389,Z750,Z750⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z7215,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2617 113),Z3517⟩,⟨⟨(R u92 Z1024 92),(R Z6134 u30 30),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R (R u38 Z1967 38) u40 40),(R (R Z7410 u64 64) u128 128),(R (R u38 Z1967 38) u40 40),(R (R u38 Z1967 38) u40 40)⟩,Z2789,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z6296,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R u104 Z2083 104),(R Z7453 u30 30),(R u104 Z2083 104),(R u104 Z2083 104)⟩,Z2847⟩,⟨⟨(R u65 Z237 65),(R (R Z5083 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1245,Z6781,Z1245,Z1245⟩,⟨(R u43 Z2248 43),Z7669,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z5180 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,Z6971,Z1515,Z1515⟩,(R u49 Z2491 49),Z3321⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5656,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R Z1778 u97 97) u102 102),(R (R Z7292 u64 64) u128 128),(R (R Z1778 u97 97) u102 102),(R (R Z1778 u97 97) u102 102)⟩,Z2668,Z3609⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1122,(R (R Z6446 u64 64) u128 128),Z1122,Z1122⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7507,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2893⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u26 Z1316 26),(R (R Z6838 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2306 45),Z7714,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z5224 u23 23) u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1576,Z7032,Z1576,Z1576⟩,(R u49 Z2528 49),Z3382⟩,⟨⟨Z970,Z5858,Z970,Z970⟩,⟨Z1841,(R Z7325 u16 16),Z1841,Z1841⟩,(R u113 Z2708 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4763 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R Z6582 u30 30),Z1138,Z1138⟩,⟨Z2206,(R Z7569 u30 30),Z2206,Z2206⟩,(R u26 Z2962 26)⟩,⟨⟨Z353,(R (R Z5137 u14 14) u78 78),Z353,Z353⟩,⟨(R u92 Z1391 92),Z6905,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2323 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩,⟨⟨(R u45 Z634 45),(R (R Z5313 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1611,(R Z7180 u16 16),Z1611,Z1611⟩,(R u49 Z2576 49),Z3465⟩,⟨⟨Z1001,Z6048,Z1001,Z1001⟩,⟨(R u104 Z1881 104),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u104 Z1881 104),(R u104 Z1881 104)⟩,Z2764,Z3712⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5062 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1217,Z6714,Z1217,Z1217⟩,⟨(R u107 Z2232 107),(R (R Z7626 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u104 Z389 104),(R (R Z5155 u14 14) u78 78),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1477,(R Z6937 u30 30),Z1477,Z1477⟩,(R u45 (R u43 Z2393 43) 45),Z3209⟩,⟨⟨Z756,(R (R Z5421 u23 23) u87 87),Z756,Z756⟩,⟨(R u92 Z1652 92),Z7234,(R u92 Z1652 92),(R u92 Z1652 92)⟩,Z2635,Z3525⟩,⟨⟨Z1028,(R Z6198 u30 30),Z1028,Z1028⟩,⟨(R Z2018 u40 40),Z7415,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R Z2810 u23 23),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3795,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u92 Z1033 92),(R Z6236 u16 16),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u104 Z2026 104),Z7423,(R u104 Z2026 104),(R u104 Z2026 104)⟩,Z2821⟩,⟨⟨Z194,(R (R Z5068 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1223 u23 23),(R Z6732 u16 16),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2237 107),Z7635,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u104 Z394 104),(R (R Z5162 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1493,(R (R Z6945 u64 64) u128 128),Z1493,Z1493⟩,(R u109 (R u107 Z2420 107) 109),(R Z3236 u64 64)⟩,⟨⟨Z774,(R (R Z5528 u23 23) u87 87),Z774,Z774⟩,⟨(R u92 Z1662 92),(R Z7263 u30 30),(R u92 Z1662 92),(R u92 Z1662 92)⟩,Z2649,Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z6330,Z1095,Z1095⟩,⟨(R u104 Z2094 104),Z7464,(R u104 Z2094 104),(R u104 Z2094 104)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u38 Z260 38),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1252 u87 87),Z6801,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2269 107),Z7683,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R (R Z5185 u14 14) u78 78),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨Z1549,Z6980,Z1549,Z1549⟩,(R u113 Z2507 113),Z3337⟩,⟨⟨Z922,Z5690,Z922,Z922⟩,⟨Z1784,(R Z7299 u16 16),Z1784,Z1784⟩,Z2675,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,Z6464,Z1127,Z1127⟩,⟨Z2178,(R (R Z7521 u64 64) u128 128),Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z323 u23 23),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z6876,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7732 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z557 107),Z5247,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1585,(R Z7056 u16 16),Z1585,Z1585⟩,(R u113 Z2550 113),Z3399⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5972,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1862 u40 40),(R (R Z7334 u16 16) u30 30),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u113 Z2719 113),Z3672⟩⟩,⟨⟨⟨Z160,(R (R Z4785 u23 23) u87 87),Z160,Z160⟩,⟨Z1143,Z6638,Z1143,Z1143⟩,⟨(R u43 Z2216 43),(R (R Z7577 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2975⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5143 u14 14) u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1412,(R Z6917 u16 16),Z1412,Z1412⟩,⟨Z2329,Z7844,Z2329,Z2329⟩,Z3189⟩,⟨⟨(R u109 Z664 109),(R (R Z5338 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1621,Z7189,Z1621,Z1621⟩,(R u113 Z2602 113),Z3495⟩,⟨⟨(R u92 Z1017 92),Z6074,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,Z2778,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R Z6252 u16 16),Z1042,Z1042⟩,⟨Z2035,Z7430,Z2035,Z2035⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z221 65),(R (R Z5072 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,Z6762,Z1238,Z1238⟩,⟨(R u107 Z2241 107),(R Z7652 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u104 Z398 104),(R (R Z5173 u14 14) u78 78),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1498,Z6959,Z1498,Z1498⟩,(R (R Z2457 u16 16) u40 40),(R Z3258 u128 128)⟩,⟨⟨Z812,(R (R Z5539 u23 23) u87 87),Z812,Z812⟩,⟨(R Z1675 u128 128),(R (R Z7271 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,Z2653,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z6348 u64 64) u128 128),Z1101,Z1101⟩,⟨(R u104 (R Z2098 u102 102) 104),Z7484,(R u104 (R Z2098 u102 102) 104),(R u104 (R Z2098 u102 102) 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z276,(R (R Z5097 u14 14) u78 78),Z276,Z276⟩,⟨Z1292,(R Z6820 u30 30),Z1292,Z1292⟩,⟨(R u107 Z2274 107),(R Z7697 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u92 Z3082 92)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5189 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R Z6991 u64 64) u128 128),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,(R u113 Z2515 113),Z3353⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5740,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u107 Z1818 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2679,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4753 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R Z6498 u30 30),Z1131,Z1131⟩,⟨Z2199,(R (R Z7545 u64 64) u128 128),Z2199,Z2199⟩,Z2947⟩,⟨⟨Z335,(R (R Z5128 u14 14) u78 78),Z335,Z335⟩,⟨(R Z1382 u28 28),(R (R Z6882 u64 64) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2315 109),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5257,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1599,(R (R Z7169 u64 64) u128 128),Z1599,Z1599⟩,(R u113 Z2554 113),Z3436⟩,⟨⟨Z989,Z6014,Z989,Z989⟩,⟨(R u104 Z1870 104),(R Z7339 u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2734,Z3680⟩⟩,⟨⟨⟨Z174,(R (R Z4820 u23 23) u87 87),Z174,Z174⟩,⟨Z1147,(R (R Z6688 u64 64) u128 128),Z1147,Z1147⟩,⟨(R u43 Z2224 43),(R Z7600 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2986⟩,⟨⟨Z381,(R (R Z5147 u14 14) u78 78),Z381,Z381⟩,⟨(R u92 Z1457 92),(R (R Z6923 u16 16) u30 30),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7850 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3202⟩,⟨⟨(R Z747 u16 16),Z5383,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R (R Z7201 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2613 113),Z3501⟩,⟨⟨Z1021,Z6094,Z1021,Z1021⟩,⟨(R (R Z1939 u97 97) u102 102),(R Z7402 u30 30),(R (R Z1939 u97 97) u102 102),(R (R Z1939 u97 97) u102 102)⟩,(R Z2785 u102 102),Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R Z1067 u17 17),(R Z6278 u16 16),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u104 Z2080 104),Z7436,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2840⟩,⟨⟨(R u65 Z231 65),(R (R Z5078 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1242,(R Z6767 u16 16),Z1242,Z1242⟩,⟨(R u43 Z2245 43),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z414 1),(R (R Z5177 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,Z6967,Z1507,Z1507⟩,(R u104 Z2479 104),Z3263⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5576 u23 23) u87 87),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1755 u33 33),(R (R Z7286 u64 64) u128 128),(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2662,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z6386,Z1108,Z1108⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7492 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u104 Z2882 104)⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z6828 u64 64) u128 128),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 Z2300 45),Z7708,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u92 Z3098 92)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5194 u23 23) u87 87),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1572,(R (R Z7015 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2525 49),Z3373⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z5777,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R Z1833 u97 97),(R Z7320 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2688 49),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4758 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R (R Z6530 u64 64) u128 128),Z1135,Z1135⟩,⟨Z2203,(R (R Z7563 u64 64) u128 128),Z2203,Z2203⟩,Z2958⟩,⟨⟨(R Z350 u87 87),(R (R Z5133 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1388 92),(R Z6901 u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2320 109),Z7810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z618,Z5301,Z618,Z618⟩,⟨Z1605,(R Z7176 u16 16),Z1605,Z1605⟩,(R u113 Z2558 113),Z3462⟩,⟨⟨Z995,(R Z6038 u16 16),Z995,Z995⟩,⟨Z1877,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1877,Z1877⟩,(R u38 Z2754 38),Z3688⟩⟩,⟨⟨⟨Z183,(R (R Z5057 u14 14) u78 78),Z183,Z183⟩,⟨Z1214,(R (R Z6708 u64 64) u128 128),Z1214,Z1214⟩,⟨(R u107 Z2228 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u104 Z386 104),(R (R Z5152 u14 14) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,(R u109 Z2358 109),(R Z3206 u128 128)⟩,⟨⟨Z752,Z5409,Z752,Z752⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7223,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2626,Z3519⟩,⟨⟨Z1025,Z6162,Z1025,Z1025⟩,⟨Z1996,Z7411,Z1996,Z1996⟩,Z2790,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1090 u81 81) u87 87),Z6304,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u104 Z2084 104),(R Z7456 u30 30),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2853⟩,⟨⟨(R u65 Z239 65),(R (R Z5084 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1246,Z6788,Z1246,Z1246⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7672 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3052⟩,⟨⟨(R u65 Z446 65),(R (R Z5181 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1516,(R Z6973 u30 30),Z1516,Z1516⟩,(R u49 Z2495 49),Z3322⟩,⟨⟨Z883,Z5658,Z883,Z883⟩,⟨(R (R Z1779 u97 97) u102 102),(R Z7293 u16 16),(R (R Z1779 u97 97) u102 102),(R (R Z1779 u97 97) u102 102)⟩,Z2669,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R (R Z6448 u64 64) u128 128),Z1123,Z1123⟩,⟨Z2155,Z7508,Z2155,Z2155⟩,Z2916⟩,⟨⟨Z300,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),Z300,Z300⟩,⟨(R u26 Z1317 26),(R Z6848 u30 30),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2307 45),Z7723,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u43 Z531 43),(R (R Z5225 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,(R (R Z7033 u64 64) u128 128),Z1578,Z1578⟩,(R u49 Z2529 49),Z3388⟩,⟨⟨Z971,Z5869,Z971,Z971⟩,⟨Z1847,(R Z7327 u16 16),Z1847,Z1847⟩,(R u113 Z2712 113),Z3654⟩⟩,⟨⟨⟨Z139,(R (R Z4764 u14 14) u78 78),Z139,Z139⟩,⟨Z1139,(R Z6594 u30 30),Z1139,Z1139⟩,⟨(R u43 Z2211 43),Z7570,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u26 Z2964 26)⟩,⟨⟨Z354,(R (R Z5138 u14 14) u78 78),Z354,Z354⟩,⟨(R u92 Z1392 92),Z6910,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2324 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z5328 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R Z7181 u16 16),Z1614,Z1614⟩,(R u49 Z2578 49),Z3467⟩,⟨⟨Z1002,Z6054,Z1002,Z1002⟩,⟨(R u104 Z1882 104),(R Z7375 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2769,Z3713⟩⟩,⟨⟨⟨Z190,(R (R Z5063 u14 14) u78 78),Z190,Z190⟩,⟨Z1218,(R Z6715 u16 16),Z1218,Z1218⟩,⟨(R u107 Z2233 107),Z7628,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2999⟩,⟨⟨Z390,(R (R Z5156 u14 14) u78 78),Z390,Z390⟩,⟨(R Z1487 u30 30),Z6938,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 (R u43 Z2394 43) 45),(R Z3210 u128 128)⟩,⟨⟨Z758,(R (R Z5429 u23 23) u87 87),Z758,Z758⟩,⟨Z1653,(R (R Z7237 u64 64) u128 128),Z1653,Z1653⟩,Z2645,Z3545⟩,⟨⟨(R u92 Z1029 92),Z6218,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z2020 u40 40),Z7418,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z2813 u23 23),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1034,(R Z6244 u16 16),Z1034,Z1034⟩,⟨(R u104 Z2028 104),(R Z7425 u30 30),(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z2827⟩,⟨⟨(R u1 Z195 1),(R (R Z5069 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1224 u23 23),(R (R Z6747 u64 64) u128 128),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2238 107),Z7638,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u104 Z395 104),(R (R Z5163 u14 14) u78 78),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1494,(R Z6950 u30 30),Z1494,Z1494⟩,(R u109 (R u107 Z2421 107) 109),Z3237⟩,⟨⟨Z775,(R (R Z5529 u23 23) u87 87),Z775,Z775⟩,⟨(R u92 Z1663 92),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u92 Z1663 92),(R u92 Z1663 92)⟩,Z2650,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,Z6332,Z1096,Z1096⟩,⟨(R u104 Z2095 104),(R (R Z7467 u64 64) u128 128),(R u104 Z2095 104),(R u104 Z2095 104)⟩,Z2867⟩,⟨⟨(R u38 Z263 38),(R (R Z5090 u14 14) u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1253,(R (R Z6805 u64 64) u128 128),Z1253,Z1253⟩,⟨(R u107 Z2270 107),(R (R Z7684 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R Z5186 u14 14) u78 78),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1554,(R (R Z6981 u64 64) u128 128),Z1554,Z1554⟩,(R u113 Z2508 113),Z3339⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z5692,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u43 Z1789 43),(R Z7300 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2676,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,Z6476,Z1128,Z1128⟩,⟨Z2179,(R Z7531 u30 30),Z2179,Z2179⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87),Z328,Z328⟩,⟨Z1360,(R (R Z6877 u64 64) u128 128),Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z7771 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z558 107),Z5251,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1588,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1588,Z1588⟩,(R u113 Z2551 113),Z3432⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5984,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u104 Z1864 104),(R Z7335 u16 16),(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R u113 Z2720 113),Z3675⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4793,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1144,Z6674,Z1144,Z1144⟩,⟨(R u43 Z2221 43),Z7580,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2978⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5144 u14 14) u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u92 Z1444 92),(R Z6918 u16 16),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2330 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3191⟩,⟨⟨(R Z665 u78 78),(R (R Z5339 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1622 u87 87),Z7190,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u113 Z2603 113),Z3496⟩,⟨⟨Z1018,Z6076,Z1018,Z1018⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,(R Z2781 u102 102),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z6258 u16 16) u30 30),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z2038,Z7432,Z2038,Z2038⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1239,(R (R Z6763 u64 64) u128 128),Z1239,Z1239⟩,⟨Z2242,(R Z7653 u30 30),Z2242,Z2242⟩,(R u107 Z3033 107)⟩,⟨⟨(R u104 Z399 104),(R (R Z5174 u14 14) u78 78),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1500,(R Z6962 u30 30),Z1500,Z1500⟩,(R (R Z2458 u16 16) u64 64),(R Z3260 u128 128)⟩,⟨⟨Z813,(R (R Z5541 u23 23) u87 87),Z813,Z813⟩,⟨Z1731,Z7274,Z1731,Z1731⟩,Z2654,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z6356,Z1102,Z1102⟩,⟨(R u104 (R Z2099 u102 102) 104),(R (R Z7485 u64 64) u128 128),(R u104 (R Z2099 u102 102) 104),(R u104 (R Z2099 u102 102) 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z285,(R (R Z5098 u14 14) u78 78),Z285,Z285⟩,⟨Z1293,Z6824,Z1293,Z1293⟩,⟨(R u107 Z2276 107),(R Z7703 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u92 Z3087 92)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5190 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R Z1569 u78 78),(R Z7004 u30 30),(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3357⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5746,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u107 Z1819 107),(R Z7307 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2680,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z6514,Z1132,Z1132⟩,⟨Z2200,(R (R Z7551 u64 64) u128 128),Z2200,Z2200⟩,Z2949⟩,⟨⟨Z341,(R (R Z5129 u14 14) u78 78),Z341,Z341⟩,⟨(R Z1383 u28 28),(R (R Z6883 u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z5263,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1601,(R (R Z7172 u64 64) u128 128),Z1601,Z1601⟩,(R u113 Z2555 113),Z3437⟩,⟨⟨Z990,(R (R Z6026 u64 64) u128 128),Z990,Z990⟩,⟨Z1873,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1873,Z1873⟩,(R u38 Z2746 38),Z3683⟩⟩,⟨⟨⟨Z177,Z4870,Z177,Z177⟩,⟨Z1201,Z6694,Z1201,Z1201⟩,⟨(R u43 Z2225 43),(R Z7601 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2989⟩,⟨⟨Z382,(R (R Z5148 u14 14) u78 78),Z382,Z382⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),(R Z6925 u16 16),(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u45 Z2335 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3203⟩,⟨⟨(R Z748 u16 16),Z5384,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z7211,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2614 113),Z3505⟩,⟨⟨Z1022,(R (R Z6098 u64 64) u128 128),Z1022,Z1022⟩,⟨(R u38 Z1962 38),Z7403,(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R Z2786 u102 102),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z6288 u16 16),Z1076,Z1076⟩,⟨(R u104 Z2081 104),Z7440,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2841⟩,⟨⟨(R u65 Z232 65),(R (R Z5079 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1243,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1243,Z1243⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7663,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z5178 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,Z6969,Z1513,Z1513⟩,(R Z2484 u128 128),Z3317⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5583 u23 23) u87 87),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1771,(R (R Z7289 u64 64) u128 128),Z1771,Z1771⟩,Z2663,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,(R (R Z6400 u64 64) u128 128),Z1111,Z1111⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7500 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u104 Z2885 104)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6834,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u45 Z2301 45),Z7710,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z512,Z5203,Z512,Z512⟩,⟨Z1573,(R (R Z7021 u64 64) u128 128),Z1573,Z1573⟩,(R u49 Z2526 49),Z3375⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5786,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1837,(R Z7321 u16 16),Z1837,Z1837⟩,(R u49 Z2694 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4759 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,(R (R Z6532 u64 64) u128 128),Z1136,Z1136⟩,⟨Z2204,(R (R Z7566 u64 64) u128 128),Z2204,Z2204⟩,(R u26 Z2959 26)⟩,⟨⟨(R Z351 u87 87),(R (R Z5135 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1389 92),Z6902,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2321 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z631 45),Z5306,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1608,(R Z7177 u16 16),Z1608,Z1608⟩,Z2574,Z3463⟩,⟨⟨Z996,Z6042,Z996,Z996⟩,⟨Z1879,(R (R Z7363 u16 16) u30 30),Z1879,Z1879⟩,Z2756,Z3707⟩⟩,⟨⟨⟨Z186,(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),Z186,Z186⟩,⟨Z1215,(R (R Z6710 u64 64) u128 128),Z1215,Z1215⟩,⟨(R u107 Z2229 107),Z7614,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2996 u90 90)⟩,⟨⟨Z387,(R (R Z5153 u14 14) u78 78),Z387,Z387⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),Z6933,(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,(R u109 Z2361 109),(R Z3207 u128 128)⟩,⟨⟨Z753,Z5411,Z753,Z753⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z7226 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2628,Z3521⟩,⟨⟨(R u92 Z1026 92),(R Z6170 u16 16),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2015,Z7412,Z2015,Z2015⟩,Z2795,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z6316 u30 30),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u104 Z2085 104),(R Z7457 u30 30),(R u104 Z2085 104),(R u104 Z2085 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨Z244,(R (R Z5085 u14 14) u78 78),Z244,Z244⟩,⟨Z1247,Z6791,Z1247,Z1247⟩,⟨(R u43 Z2250 43),Z7678,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z5182 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1517,Z6974,Z1517,Z1517⟩,(R u49 Z2499 49),Z3325⟩,⟨⟨(R u26 Z894 26),Z5662,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1780 u97 97) u102 102),(R Z7294 u16 16),(R (R Z1780 u97 97) u102 102),(R (R Z1780 u97 97) u102 102)⟩,Z2671,Z3614⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨Z1124,(R Z6458 u30 30),Z1124,Z1124⟩,⟨Z2175,(R (R Z7511 u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z304,(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),Z304,Z304⟩,⟨(R u26 Z1327 26),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2308 45),(R (R Z7726 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z551 107),(R (R Z5230 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R (R Z7036 u64 64) u128 128),Z1579,Z1579⟩,(R u49 Z2531 49),Z3392⟩,⟨⟨Z972,Z5954,Z972,Z972⟩,⟨Z1853,(R Z7328 u16 16),Z1853,Z1853⟩,(R u113 Z2713 113),Z3656⟩⟩,⟨⟨⟨Z141,(R (R Z4765 u14 14) u78 78),Z141,Z141⟩,⟨Z1140,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1140,Z1140⟩,⟨(R u43 Z2212 43),Z7571,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u26 Z2965 26)⟩,⟨⟨Z356,(R (R Z5139 u14 14) u78 78),Z356,Z356⟩,⟨(R u92 Z1393 92),Z6913,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2325 109),Z7828,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5329 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,(R Z7184 u16 16),Z1617,Z1617⟩,(R u49 Z2579 49),Z3488⟩,⟨⟨Z1005,Z6058,Z1005,Z1005⟩,⟨Z1883,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1883,Z1883⟩,Z2771,Z3715⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5064 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1219,Z6720,Z1219,Z1219⟩,⟨(R u107 Z2234 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z391,(R (R Z5158 u14 14) u78 78),Z391,Z391⟩,⟨(R Z1488 u30 30),Z6941,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u45 (R u43 Z2395 43) 45),(R Z3232 u64 64)⟩,⟨⟨Z764,(R (R Z5521 u23 23) u87 87),Z764,Z764⟩,⟨(R u92 Z1656 92),(R Z7239 u30 30),(R u92 Z1656 92),(R u92 Z1656 92)⟩,Z2646,Z3546⟩,⟨⟨(R u92 Z1030 92),(R (R Z6230 u64 64) u128 128),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z2021 u40 40),Z7419,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2815,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25765 ok25765)
