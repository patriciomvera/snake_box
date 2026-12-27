import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s36282 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 8781397866791225835556) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1144013272338382900) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953526433) (lf 8855446056262632734764) (lf 12953526433) (lf 12953526433)) (node (lf 7315693605) (lf 8560081958509419560968) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 3350935) (lf 8707655929791062081578) (lf 110512261177481)) (node (lf 97318390292621) (lf 6641539514444890226704) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 9150593972437638709312) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 8560090967907697573900) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79724190736521) (lf 3375473) (lf 104465953177656) (lf 79724190736521)) (node (lf 1080969475564863656) (lf 7822176178857304195102) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 942163) (lf 1004396184787566604) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 1062937482922655764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579283) (lf 954852741804097566) (lf 10671579283) (lf 10671579283)) (node (lf 4362543145) (lf 9371720700947792756776) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 1062972119552196658) (lf 1007691) (lf 1007691)) (node (lf 9298276040562678857908) (lf 936839992696242214) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1089541) (lf 3178761) (lf 96768029491236) (lf 1089541)) (node (lf 31338833158153) (lf 1116999922857476160) (lf 31338833158153) (lf 31338833158153)) (node (lf 954873085387358340) (lf 9298023803242437673012) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274567) (lf 6789068428839538032652) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3408201) (lf 8560226092389193351210) (lf 13624500363)) (node (lf 8707655931444491223180) (lf 7600833256674315042832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 9150539933640156676168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 9003074034455920082956) (lf 8389501035) (lf 8389501035))) (node (node (lf 97317584773257) (lf 3506553) (lf 9003074061943710777406) (lf 97317584773257)) (node (lf 29140480991253) (lf 7600869293167915466782) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 122606553661476) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856689) (lf 6789167512429386874900) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399822) (lf 864783498371137576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564827) (lf 8265042157312772997160) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 15570108499) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 11409817642) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 101716705222821) (lf 954876383787122766) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453701) (lf 9150539922645040398388) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 1062937482385784844) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 94567664820362) (lf 3391829) (lf 8560118009296671146032) (lf 94567664820362)) (node (lf 7449436175) (lf 7600923328666862616592) (lf 7449436175) (lf 7449436175)) (node (lf 5436465169) (lf 8855446078252865290324) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368016167084) (lf 1071944681774759950) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 3506559) (lf 130857453863016) (lf 12013723795)) (node (lf 12416622741) (lf 8855337962174994251806) (lf 12416622741) (lf 12416622741)) (node (lf 2023641) (lf 1310803) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 7674674278363839266836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188531870) (lf 954857689941966892) (lf 123158188531870) (lf 123158188531870)) (node (lf 16980123821) (lf 7600869300864496861228) (lf 16980123821) (lf 16980123821)) (node (lf 193520556818520) (lf 76974940848136) (lf 193520556818520) (lf 193520556818520)) (node (lf 1121531562716496056) (lf 855785095008075832) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 7181000715) (lf 1117015863829921888) (lf 7181000715) (lf 7181000715)) (node (lf 128106595147913) (lf 8855337980866691924032) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 6567806579146423091212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927820697673220230) (lf 3440993) (lf 9002839868166017318962) (lf 927820697673220230)) (node (lf 62125695672337) (lf 8855391997673941401616) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 9372081032898448162936) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735787) (lf 107761669537806) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313360516) (lf 1080971122617221136) (lf 116560313360516) (lf 116560313360516)) (node (lf 1515577) (lf 9371954882630858309662) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 1062972119015325738) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320661) (lf 747687708834709540) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 99517413531813) (lf 878307492533633076) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117023) (lf 7822320301741961707564) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 1071971071261786192) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 1148555360443547838) (lf 6567806592340562624548) (lf 1335429)) (node (lf 31338833174565) (lf 900827140743299136) (lf 31338833174565) (lf 31338833174565)) (node (lf 581699) (lf 9150666019036560490540) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 104462731952136) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 3473729) (lf 8560090984400371990570) (lf 900812293645844612)) (node (lf 11611234445) (lf 7822131135164449013776) (lf 11611234445) (lf 11611234445)) (node (lf 7315529797) (lf 9298239982621621616704) (lf 7315529797) (lf 7315529797)) (node (lf 7449976939) (lf 8560117989505461846028) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 3506545) (lf 8707800052675719594040) (lf 88520417992841)) (node (lf 8855301943827363070096) (lf 6641602572536254922782) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1990867) (lf 1004407179904008204) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 6272631656766815633428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269899) (lf 1008893184392585246) (lf 1269899) (lf 1269899)) (node (lf 106115288703145) (lf 9150395800859894513704) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 1044957721445335096) (lf 1810643) (lf 1810643)) (node (lf 974963) (lf 1098969579281874982) (lf 974963) (lf 974963)))) (node (node (node (lf 4630585349) (lf 3391755) (lf 97867541135396) (lf 4630585349)) (node (lf 57728186064937) (lf 927851487487967304) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9002677717688710758412) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020005387) (lf 3375437) (lf 127554758180906) (lf 3020005387)) (node (lf 7449485355) (lf 9150359758868735950864) (lf 7449485355) (lf 7449485355)) (node (lf 114912858267791) (lf 9150666034429723279432) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 7010429358823966933006) (lf 7584194605) (lf 7584194605))) (node (node (lf 6493974569610265067656) (lf 3375485) (lf 8560226106682844512324) (lf 6493974569610265067656)) (node (lf 64325255864357) (lf 9150395795362336374814) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 122607493185586) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 6567833605142233874452) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014031999119) (lf 1008913530189774888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1400987) (lf 8855392010868080934952) (lf 1400987) (lf 1400987)) (node (lf 138553499295956) (lf 15839420524) (lf 138553499295956) (lf 138553499295956)) (node (lf 13872496542763149099064) (lf 882802294725836848) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1105927) (lf 3440925) (lf 93469628776486) (lf 1105927)) (node (lf 128105521160357) (lf 1144027568137027662) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 9150593965840568942644) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 6272631652368769122316) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2080514063) (lf 3539285) (lf 7674701315354766327856) (lf 2080514063)) (node (lf 4362477613) (lf 9150449830861283524624) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192783) (lf 9150666041026793046100) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399366828) (lf 91268994875406) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 172037) (lf 878288798419763216) (lf 134156391448686) (lf 172037)) (node (lf 16443154597) (lf 7822347315643144585246) (lf 16443154597) (lf 16443154597)) (node (lf 1728663) (lf 1004396186398179364) (lf 1728663) (lf 1728663)) (node (lf 68727329415221) (lf 8707718968091217477652) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 303139) (lf 1008900880973979692) (lf 303139) (lf 303139)) (node (lf 532543) (lf 9150395803058917769260) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 738678308946083848) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8389615723) (lf 1098979474886524984) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1140924421) (lf 3457325) (lf 8560172046994641551398) (lf 1140924421)) (node (lf 26941055131685) (lf 1135030264486920288) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 7822347334334842257472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 8707628891700623392780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187857) (lf 3539297) (lf 8560172053591711318066) (lf 1187857)) (node (lf 62126769446929) (lf 9150593946049359642640) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 1004392885984198664) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 129751902421006) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3825377289) (lf 1144021517400522768) (lf 3825377289) (lf 3825377289)) (node (lf 8120639541) (lf 9298275992726942973982) (lf 8120639541) (lf 8120639541)) (node (lf 991321) (lf 950360688256548912) (lf 991321) (lf 991321)) (node (lf 139104933028053) (lf 828752502127525924) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8412526040113757855906) (lf 954862082686738484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047669808) (lf 9298059827641410191404) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315)) (node (lf 208915598884972) (lf 1071984265401319528) (lf 208915598884972) (lf 208915598884972))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 9002776810074652622884) (lf 1335431)) (node (lf 26940786663433) (lf 954868679756505152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 9372062976718496792620) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 130851011411976) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3178821) (lf 7010591503803715354666) (lf 2885787659)) (node (lf 97318390243469) (lf 9371657637358869921808) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254455284219972) (lf 9372081002112122585152) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16846266603) (lf 104463000387596) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817679) (lf 3277173) (lf 127555697705016) (lf 114909770817679)) (node (lf 11289920812058490978322) (lf 7822194193255813709854) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 12544308436063486623812) (lf 14161117196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312604388730732592) (lf 7674584206371291693076) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 19059130380) (lf 1080971123556745246) (lf 19059130380) (lf 19059130380)) (node (lf 105565532881064) (lf 7600923341861002149928) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056415) (lf 14161477688) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 828755800662409258) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 8781478931584518651940) (lf 4630814725)) (node (lf 101716168335525) (lf 1008916280780783688) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 7822347327737772490804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 765699906978791436) (lf 15638257831) (lf 15638257831))) (node (node (lf 3020038157) (lf 3490125) (lf 134151828045866) (lf 3020038157)) (node (lf 4228259855) (lf 7379508356586416799760) (lf 4228259855) (lf 4228259855)) (node (lf 8191291231262545068174) (lf 8855392031758801862734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 747685508603494414) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252850312) (lf 3473789) (lf 129755526299716) (lf 7674638256168252850312)) (node (lf 12416622771) (lf 7600923336363444011038) (lf 12416622771) (lf 12416622771)) (node (lf 729159) (lf 104464342835262) (lf 729159) (lf 729159)) (node (lf 1990771) (lf 9002803822876323872788) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843072142) (lf 1144006675268616232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372394033306) (lf 9150593959243499175976) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 778271) (lf 5239505895649074839560) (lf 778271) (lf 778271)) (node (lf 136905641238745) (lf 1071953479075741744) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 9002803832771928522790) (lf 4764852231)) (node (lf 128104984289417) (lf 1080980466318344259) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 9298239976024551850036) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 7010501415318493364236) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080497671) (lf 3490135) (lf 8560226095687728234544) (lf 2080497671)) (node (lf 4362477585) (lf 9150485859658302554128) (lf 4362477585) (lf 4362477585)) (node (lf 7583965257) (lf 9372062998708729348180) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574823) (lf 7010555459613533536270) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5704687637) (lf 810727101253836816) (lf 5704687637) (lf 5704687637)) (node (lf 4228325427) (lf 8265096195010743402526) (lf 4228325427) (lf 4228325427)) (node (lf 2023575) (lf 1044957720103157796) (lf 2023575) (lf 2023575)) (node (lf 66528305913909) (lf 107762072190996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 7600923344060025405484) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 801728703729385480) (lf 843877) (lf 843877)) (node (lf 16980599027) (lf 1071961175657136190) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 40134926016521) (lf 3277107) (lf 9003056034351061729318) (lf 40134926016521)) (node (lf 59926403964965) (lf 1144037463741677664) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 9298086860234290741312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 6789194529629104635916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175837705) (lf 3309923) (lf 114361155321906) (lf 26939175837705)) (node (lf 132503030833321) (lf 9372026932528314974224) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085524113) (lf 855758701561626632) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913796814) (lf 747685509006147604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1261056277933621256) (lf 810734797835231262) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 466985) (lf 7084324435803647606824) (lf 466985) (lf 466985)) (node (lf 15101272265) (lf 936845485086998576) (lf 15101272265) (lf 15101272265)) (node (lf 136905641074869) (lf 1062939682751217700) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1368103) (lf 1008905279020490804) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 9150512896649229615148) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 7010510420318724866056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980599021) (lf 15839002732) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 1597579) (lf 3326211) (lf 7010555471708161441828) (lf 1597579)) (node (lf 57727112241161) (lf 1008911876090257472) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7822284277342989189172) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3342661) (lf 101166478721066) (lf 11476770955)) (node (lf 11611185293) (lf 9297915697060171284496) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 9298086864632337252424) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 8781587004781436207116) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3408249) (lf 134152767569976) (lf 114908697043081)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 950367283447365652) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 6789149498030877360148) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1288081172555055118) (lf 1144021518340046878) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 136352328261800) (lf 9150449844055423057960) (lf 136352328261800) (lf 136352328261800)) (node (lf 1728667) (lf 1098994320709419076) (lf 1728667) (lf 1728667)) (node (lf 1144050661371822310) (lf 1044928582776586282) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 13221568645) (lf 3375385) (lf 107763145932836) (lf 13221568645)) (node (lf 128104984289447) (lf 1135017070347386952) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503843527) (lf 9298086853637220974644) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 855771899526365196) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3457359) (lf 8707664940288851722288) (lf 95117487743109)) (node (lf 2886000655) (lf 9150395787665754980368) (lf 2886000655) (lf 2886000655)) (node (lf 1712209) (lf 8855446074954330406990) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 882793497424855054) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10109185075051814354963) (lf 3383707) (lf 129756331606096) (lf 10109185075051814354963)) (node (lf 99517816152213) (lf 9150449838557864919070) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856315781190) (lf 114359947386960) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 16577896691) (lf 8707664924895688933396) (lf 16577896691) (lf 16577896691))) (node (node (lf 123708011454623) (lf 864785697394393132) (lf 123708011454623) (lf 123708011454623)) (node (lf 1482925) (lf 9372026945722454507560) (lf 1482925) (lf 1482925)) (node (lf 1826975) (lf 6567671468958578475016) (lf 1826975) (lf 1826975)) (node (lf 1121531563521933528) (lf 936846589766008882) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 8707664934791293583398) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 1135023662652096579) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527523827993837576) (lf 9372080995515052818484) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807456308923179341512744) (lf 7231871351402665394188) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431687) (lf 3440987) (lf 129754184122416) (lf 113809185431687)) (node (lf 26941055115281) (lf 9150512881256066826256) (lf 26941055115281) (lf 26941055115281)) (node (lf 7583965201) (lf 9372063005305799114848) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 101164599672846) (lf 7584211023) (lf 7584211023))) (node (node (lf 116558232961156) (lf 954852740864573456) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228276263) (lf 9371900839435329765406) (lf 4228276263) (lf 4228276263)) (node (lf 5973385289) (lf 1004399485067329574) (lf 5973385289) (lf 5973385289)) (node (lf 112434528969722038816768052) (lf 9003074038853966594068) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 9150449846254446313516) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 936836692550746120) (lf 1925349) (lf 1925349)) (node (lf 17114816747) (lf 1071964474192019524) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 110510650499207) (lf 3359031) (lf 134151559610406) (lf 110510650499207)) (node (lf 59926672416781) (lf 1135043458626453624) (lf 59926672416781) (lf 59926672416781)) (node (lf 876619) (lf 9150539929242110165056) (lf 876619) (lf 876619)) (node (lf 136904835670185) (lf 8560081960708442816524) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035244958226898321416) (lf 3309929) (lf 129754318340146) (lf 10035244958226898321416)) (node (lf 132504104607913) (lf 6346436652957855711262) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008921229322158224) (lf 116009215295500) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1974385) (lf 828750302298963988) (lf 1974385) (lf 1974385))) (node (node (lf 253979) (lf 878307491057238046) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 8264916056523206393896) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 14966718512) (lf 778267) (lf 778267)) (node (lf 9298276040563618513076) (lf 792724804620124198) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 127004935774343) (lf 1135006070465789987) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575585) (lf 8855392013067104190508) (lf 12953575585) (lf 12953575585)) (node (lf 7047258181) (lf 7010528434717234380808) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 6272640672762163413028) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 1106053) (lf 14093884494345342271550) (lf 9002758795676143108132) (lf 1106053)) (node (lf 126455045701766) (lf 1144013269854871604) (lf 126455045701766) (lf 126455045701766)) (node (lf 12953460897) (lf 9150593961442522431532) (lf 12953460897) (lf 12953460897)) (node (lf 7852564549) (lf 96766150443016) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3375425) (lf 9002803834970951778346) (lf 756683911430455428)) (node (lf 11611234469) (lf 7084261372214724771856) (lf 11611234469) (lf 11611234469)) (node (lf 1053955576127045770) (lf 9298167925027583557696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579047833768) (lf 8707664920497642422284) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 88520417992845) (lf 3441009) (lf 8560172056890246201400) (lf 88520417992845)) (node (lf 1080961228892078224) (lf 8855193846986918133790) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 679955) (lf 950357387305697292) (lf 679955) (lf 679955)) (node (lf 62129856716849) (lf 1071944682177413140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579275) (lf 954870333990141982) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023593) (lf 7084360464600666636328) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 14161428530) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 1044926383753330726) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3211529) (lf 6789203550022498926628) (lf 872488965)) (node (lf 57728185999397) (lf 1135014321366990912) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 9371810779537410097204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 7231790286609372577804) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3424585) (lf 114360618450986) (lf 7453250302387237781643)) (node (lf 3288686631) (lf 7822194185559232315408) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644899552838074382) (lf 9298113886230101524552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930661) (lf 129751768203276) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114909770817673) (lf 3539321) (lf 129755123646526) (lf 114909770817673)) (node (lf 64324987412517) (lf 7822230222052832739358) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 96767761342512) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 8707628896098669903892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 1466539) (lf 9371846801737359360040) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 15570108511) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466033208) (lf 801737501433020464) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221666949) (lf 3522841) (lf 129753378816036) (lf 13221666949)) (node (lf 97318121808009) (lf 1008919579315667022) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 9298113875234985246772) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 1071944681640542220) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 94567463469188) (lf 3424597) (lf 8707691961886615994416) (lf 94567463469188)) (node (lf 7449403407) (lf 7822284257551779889168) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412361) (lf 9150593983432754987092) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994218402152620) (lf 10738581518) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 3539327) (lf 134155988795496) (lf 1220629)) (node (lf 16443187381) (lf 9150485867354883948574) (lf 16443187381) (lf 16443187381)) (node (lf 1777815) (lf 1728672) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 8707691946493453205524) (lf 2007157) (lf 2007157))) (node (node (lf 1008911880453079184) (lf 954870334929666092) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 16980025517) (lf 7822230229749414133804) (lf 16980025517) (lf 16980025517)) (node (lf 123709890896033) (lf 720654014831771656) (lf 123709890896033) (lf 123709890896033)) (node (lf 1121530463204868280) (lf 936849888300892216) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1122313) (lf 3309861) (lf 101166210285606) (lf 1122313)) (node (lf 10994736873683535806474) (lf 1117015865977405536) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035269) (lf 9150485886046581620800) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 6789167508031340363788) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927828394321764490) (lf 3473761) (lf 101167015591986) (lf 927828394321764490)) (node (lf 35737416572945) (lf 9150539902853831098384) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 630578720192692232) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 8707800029585975410702) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 1116999919636250640) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 9150666011339979096094) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 14161362986) (lf 794713) (lf 794713)) (node (lf 136905641320629) (lf 765702107344224292) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517145063557) (lf 900818892459933748) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 8265042159511796252716) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887)) (node (lf 68727732084845) (lf 1098992669026058320) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 1597573) (lf 1148555359906676926) (lf 6789167521225479897124) (lf 1597573)) (node (lf 22542605918217) (lf 927848738507571264) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 9298239971626505338924) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 114358336749576) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294115631238) (lf 3506497) (lf 8707664936990316838954) (lf 900812294115631238)) (node (lf 15906218155) (lf 8855148803294062952464) (lf 15906218155) (lf 15906218155)) (node (lf 5436383245) (lf 9372026958916594040896) (lf 5436383245) (lf 5436383245)) (node (lf 7315742763) (lf 8707691942095406694412) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 3506547) (lf 9002947957855609290808) (lf 97316511015049)) (node (lf 1466419) (lf 7084324430306089467934) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 936825693877698572) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 6493992585651732906004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111373) (lf 1008913529518686238) (lf 1812111373) (lf 1812111373)) (node (lf 136902151184565) (lf 9297969753449839362088) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810635) (lf 1062965522885083192) (lf 1810635) (lf 1810635)) (node (lf 1040503) (lf 11141382182) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 7010591500505180471332) (lf 2483134469)) (node (lf 57727649128457) (lf 954873083104755784) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 8855337974269622157364) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 81373255860236) (lf 16040927463) (lf 16040927463))) (node (node (lf 106507) (lf 3391821) (lf 9003074050948594499626) (lf 106507)) (node (lf 4228259879) (lf 9297933711458680799248) (lf 4228259879) (lf 4228259879)) (node (lf 131405666967695) (lf 9372026963314640552008) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501029) (lf 9002677718788222386190) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 114362363281476) (lf 7674566190327676371080)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 101165807853624) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 6789194534027151147028) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191075032088930599054) (lf 1116985077504344104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2056363) (lf 9298113868637915480104) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 15839518828) (lf 794719) (lf 794719)) (node (lf 136905775554793) (lf 936845490254381104) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 6789194543922755797030) (lf 1006706695)) (node (lf 128104447385737) (lf 1008922875703066708) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 9298167918430513791028) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 6493992581253686394892) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 43432789811215) (lf 3359063) (lf 9002866888664269963312) (lf 43432789811215)) (node (lf 3288702993) (lf 9298023783451228373008) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412305) (lf 9298239993616737894484) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 6789167509130851991566) (lf 1957999) (lf 1957999))) (node (node (lf 434197) (lf 878294295977984016) (lf 434197) (lf 434197)) (node (lf 16443154581) (lf 8855364983772758523934) (lf 16443154581) (lf 16443154581)) (node (lf 2023647) (lf 1004399484933111844) (lf 2023647) (lf 2023647)) (node (lf 68727597867109) (lf 104463537258516) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 319523) (lf 1008913530458210348) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 9297969755648862617644) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764448) (lf 747685508200841224) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8523833459) (lf 12349341752) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4899020805) (lf 3211569) (lf 8707800042780114944038) (lf 4899020805)) (node (lf 26941055131661) (lf 1144037459110920227) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 8265069192104676802624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 9002776796880513089548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9346855575561) (lf 3162467) (lf 107764085456946) (lf 9346855575561)) (node (lf 91882494649641645356941328) (lf 9298167898639304491024) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123709085573265) (lf 1004399483054063624) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 130851414065166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 153935386148872) (lf 756694358199435294) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543145) (lf 9372062969021915398174) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 1004403883784994864) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028021) (lf 855774099891798052) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8412490009117514285188) (lf 954870335466537012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 9371846803936382615596) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 6272640657369000624136) (lf 1925283) (lf 1925283)) (node (lf 1711436586065756268) (lf 15570567272) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 93469494558756) (lf 1597575)) (node (lf 57727649128487) (lf 954870336271843392) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 9372080991117006307372) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 720654015100207116) (lf 15906676933) (lf 15906676933))) (node (node (lf 80396297311661228071944203) (lf 3195205) (lf 8560118005998136262698) (lf 80396297311661228071944203)) (node (lf 130304007577765) (lf 6346436645261274316816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495239061718728716) (lf 8265069196502723313736) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 15906726091) (lf 7674728317161321299980) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 3342709) (lf 9003074058645175894072) (lf 114910844559503)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 12544182333624451366932) (lf 14966423564) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192107241) (lf 8707601874500905631764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 156132396138508) (lf 1116999920575774750) (lf 156132396138508) (lf 156132396138508)) (node (lf 1116998273120764072) (lf 7822284270745919422504) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1826971) (lf 14966784056) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 855777398426681386) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 3490065) (lf 9002839860469435924516) (lf 9463472261)) (node (lf 92919941079177) (lf 1080973874818842696) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 8265069185507607035956) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 792721504743063564) (lf 16577847527) (lf 16577847527))) (node (node (lf 106501) (lf 3359055) (lf 6789203556619568693296) (lf 106501)) (node (lf 7449600049) (lf 7822230214356251344912) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092566125297806) (lf 9150539936938691559502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 765699907113009166) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 130855037943876) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 7822284265248361283614) (lf 101716973740181) (lf 101716973740181)) (node (lf 974937) (lf 107762877620292) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 96766955749396) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581237) (lf 9298167911833444024360) (lf 1581237) (lf 1581237)) (node (lf 1843423) (lf 5460866824533992112136) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 1098975076840013872) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 96768163708966) (lf 4765048839)) (node (lf 128105521160329) (lf 1080980471888609364) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 9372026952319524274228) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8707601870102859120652) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5301854223) (lf 3539287) (lf 114361021104176) (lf 5301854223)) (node (lf 7583834161) (lf 9298059812248247402512) (lf 7583834161) (lf 7583834161)) (node (lf 5436416017) (lf 9372081013107238862932) (lf 5436416017) (lf 5436416017)) (node (lf 62129856897103) (lf 96766553096206) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117110136283283) (lf 878307490117713936) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825623079) (lf 8855392005370522796062) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002143725928598) (lf 1062972118612672548) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300533) (lf 8781587009179482718228) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368227) (lf 1135001672419401772) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 7822284272944942678060) (lf 69823350956063) (lf 69823350956063)) (node (lf 942183) (lf 828750301493657608) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 12751994942) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4899282953) (lf 3309875) (lf 127554489745446) (lf 4899282953)) (node (lf 59926403964941) (lf 1117024662070427760) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 9371873836529263165504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 7010555458514021908492) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361882121) (lf 3342691) (lf 8781695112063214223410) (lf 44531361882121)) (node (lf 132504104607917) (lf 9298275985030361579536) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178546321) (lf 1044957718224109576) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144046262788374734) (lf 765699907515662356) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 153937533927432) (lf 810734798842003486) (lf 153937533927432) (lf 153937533927432)) (node (lf 8120639529) (lf 7379472340983537303592) (lf 8120639529) (lf 8120639529)) (node (lf 16711950553) (lf 1044957720908464176) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461525) (lf 1098968479770247204) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 335911) (lf 1008913530995081268) (lf 335911) (lf 335911)) (node (lf 175926222979120) (lf 9298086849239174463532) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 16980549869) (lf 1099009161700474990) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 8560081973902582349860) (lf 1335443)) (node (lf 31339370061861) (lf 1008913531800387648) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 8265006135112823734324) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 6272559594774731063308) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3162439) (lf 104465013653546) (lf 13624254603)) (node (lf 15906218149) (lf 6641602564839673528336) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 9371873840927309676616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 114358605185036) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773261) (lf 3424633) (lf 8781532989073698357310) (lf 97317584773261)) (node (lf 31339638579237) (lf 9371720695450234617886) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 1062965520469164052) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 8707610881700160389140) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1288081174635470874) (lf 774711505823563816) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 1116998273120764072) (lf 9298023796645367906344) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056395) (lf 14161576004) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 1062942981286101034) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3408153) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 101716168335497) (lf 1144024267454660680) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 9371873829932193398836) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 882793497290637324) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 3490127) (lf 9002812845468741419056) (lf 774698310208405636)) (node (lf 7449436199) (lf 9297969740255699828752) (lf 7449436199) (lf 7449436199)) (node (lf 5436465225) (lf 9150666037728258162766) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 936836692953399310) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 3408255) (lf 130855843250256) (lf 10134659219)) (node (lf 134702322573477) (lf 9298023791147809767454) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 116012436684880) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147))) (node (node (lf 123708011454609) (lf 864785690951942188) (lf 123708011454609) (lf 123708011454609)) (node (lf 2072757) (lf 9372080988917983051816) (lf 2072757) (lf 2072757)) (node (lf 1843297) (lf 6789032397843495747592) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 1044932980823097394) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 97867675353126) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 1135023667417153620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 7600959383852160712768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751456828358694338600) (lf 8560036924712169029644) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124972175) (lf 3318163) (lf 130853695766576) (lf 113810124972175)) (node (lf 62125695672361) (lf 9298086833846011674640) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 9372081019704308629600) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 8781505941087655018510) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 116560313360530) (lf 954842291477438480) (lf 116560313360530) (lf 116560313360530)) (node (lf 1396180759832100914) (lf 8855446048566051340318) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 8120901717) (lf 1004403883113906214) (lf 8120901717) (lf 8120901717)) (node (lf 112434676543674628493180980) (lf 129752305074196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274378863047984037892) (lf 864790088797028387) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 9298023798844391161900) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1044923083607834632) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 13154648132) (lf 2089211) (lf 2089211)))) (node (node (node (lf 110512261111943) (lf 3408183) (lf 6567833617236861780010) (lf 110512261111943)) (node (lf 59926403915789) (lf 1144050657881211000) (lf 59926403915789) (lf 59926403915789)) (node (lf 614411) (lf 9298113881832055013440) (lf 614411) (lf 614411)) (node (lf 9150666052579048063176) (lf 8707655913298387664908) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389073414974177288) (lf 3342697) (lf 130853829984306) (lf 10035389073414974177288)) (node (lf 132503030800529) (lf 6641584558137745408030) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080978823360086160) (lf 1004392886252634124) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946281) (lf 882793497827508244) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 221203) (lf 900827138461597726) (lf 221203) (lf 221203)) (node (lf 66524816023605) (lf 8855211866882985787432) (lf 66524816023605) (lf 66524816023605)) (node (lf 680011) (lf 950367285460631602) (lf 680011) (lf 680011)) (node (lf 9298276040563618382004) (lf 801732003874881574) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 92370185240710) (lf 1135006070465912884) (lf 92370185240710) (lf 92370185240710)) (node (lf 106115691389105) (lf 9150539918246993887276) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258149) (lf 93467615510536) (lf 7047258149) (lf 7047258149)) (node (lf 2089087) (lf 6494001601647080685604) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 91270471270436) (lf 1138821)) (node (lf 1384489) (lf 1144021519816441908) (lf 1384489) (lf 1384489)) (node (lf 869299194036617376) (lf 9298167914032467279916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564517) (lf 8560117987306438590472) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3408193) (lf 96768432144426) (lf 900799099506311300)) (node (lf 95119232770189) (lf 7379409277394614468624) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315480645) (lf 9371954901322555981888) (lf 7315480645) (lf 7315480645)) (node (lf 9150666052578913616040) (lf 9002812825677532119052) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316511015053) (lf 3457393) (lf 107764488110136) (lf 97316511015053)) (node (lf 1080969475564863632) (lf 9150341752166807830558) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1745107) (lf 950360685840629772) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 1098966279941685268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302683) (lf 1008893184392323102) (lf 1302683) (lf 1302683)) (node (lf 8120705081) (lf 7822230227550390878248) (lf 8120705081) (lf 8120705081)) (node (lf 1007643) (lf 14966734898) (lf 1007643) (lf 1007643)) (node (lf 8523817079) (lf 1062940782262845478) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 8707664933691781955620) (lf 1409359877)) (node (lf 57727112224777) (lf 1144019869408149568) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 7600959377255090946100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 7674512144379207122956) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3457353) (lf 8781695107665167712298) (lf 1155085)) (node (lf 4228259883) (lf 8264916043329066860560) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967755) (lf 9371900862525073948744) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389533805) (lf 130851279847436) (lf 8389533805) (lf 8389533805))) (node (node (lf 114910844559497) (lf 3187075) (lf 130854635290686) (lf 114910844559497)) (node (lf 64324987412501) (lf 8264952079822667284510) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 96767761440816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 9002776801278559600660) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014166282391) (lf 900827139132686376) (lf 105014166282391) (lf 105014166282391)) (node (lf 1466523) (lf 9298086847040151207976) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 15571083368) (lf 16980386013) (lf 16980386013)) (node (lf 113643491687329514818043960) (lf 828759099197292592) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 130852890460196) (lf 13221798021)) (node (lf 128104984289445) (lf 1117005970372755534) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 9371900851529957670964) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 10738565132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 94567664820356) (lf 3473749) (lf 9002839867066505691184) (lf 94567664820356)) (node (lf 1450033) (lf 8265006115321614434320) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 9298167936022699835476) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399415980) (lf 6789140487533087719438) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 172051) (lf 711647908310794256) (lf 130857722298476) (lf 172051)) (node (lf 134702591025317) (lf 9298059819944828796958) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 1826976) (lf 1728711) (lf 1728711)) (node (lf 68727597867123) (lf 9002839851673342902292) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1008911880453079184) (lf 1008900880973791267) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 138551351476396) (lf 8264952087519248678956) (lf 138551351476396) (lf 138551351476396)) (node (lf 123709622460577) (lf 7231790284410349322248) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056315) (lf 1044936279357980728) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1140924423) (lf 3326245) (lf 8781505954281794551846) (lf 1140924423)) (node (lf 1053936882281627786) (lf 1135030262339436640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 9298059838636526469184) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608430249) (lf 7010528436916257636364) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764486) (lf 3490145) (lf 8707718984583891894322) (lf 927828394321764486)) (node (lf 62126769446953) (lf 9298113855443775946768) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 87970057707528) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 8781587005880947834894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 1135014318145765392) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 9298239963929923944478) (lf 3825639465) (lf 3825639465)) (node (lf 8120901705) (lf 14966669354) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576213) (lf 792723705108496420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229469349) (lf 927848737702264884) (lf 125906229469349) (lf 125906229469349)) (node (lf 139650863194270) (lf 8855337969871575646252) (lf 139650863194270) (lf 139650863194270)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547)) (node (lf 1711436586065756268) (lf 13959954512) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1138823) (lf 1148553160883421374) (lf 7010528450110397169700) (lf 1138823)) (node (lf 57727112241189) (lf 954868679756480547) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 9372026947921477763116) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8781695088973470040072) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812294115631236) (lf 3522881) (lf 9002812842170206535722) (lf 900812294115631236)) (node (lf 130303739125901) (lf 9150296708473952649232) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315529741) (lf 9298276011418640646208) (lf 7315529741) (lf 7315529741)) (node (lf 7449960491) (lf 9002839847275296391180) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 3178869) (lf 114361557975096) (lf 114908697059465)) (node (lf 3557187603) (lf 7379472335485979164702) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1062972117002059788) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 6567779561946705330196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 156132396138508) (lf 1080950779503992862) (lf 156132396138508) (lf 156132396138508)) (node (lf 136901614280873) (lf 9371756729744811786280) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056413) (lf 1062972119954849848) (lf 2056413) (lf 2056413)) (node (lf 974951) (lf 792727003643379754) (lf 974951) (lf 974951)))) (node (node (node (lf 2483200005) (lf 3408145) (lf 8560118002699601379364) (lf 2483200005)) (node (lf 57728185999369) (lf 954873085252239432) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912811079) (lf 9298059832039456702516) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 738678309214519308) (lf 16577798375) (lf 16577798375))) (node (node (lf 3020038157) (lf 3440973) (lf 129753781469226) (lf 3020038157)) (node (lf 3288653839) (lf 9371720687753653223440) (lf 3288653839) (lf 3288653839)) (node (lf 131405532717199) (lf 9372062992111659581512) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389500973) (lf 81373390077966) (lf 8389500973) (lf 8389500973))) (node (node (lf 7674638247921714299016) (lf 3416479) (lf 127556503011396) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 9371756724247253647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 122607895838776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 7010555462912068419604) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8191210140627843104918) (lf 1116999921246863400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819194011) (lf 9371900844932887904296) (lf 12819194011) (lf 12819194011)) (node (lf 778319) (lf 16376291444) (lf 778319) (lf 778319)) (node (lf 136905775554745) (lf 1044931881311469616) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 7010555472807673069606) (lf 2617319431)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 9371954894725486215220) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 6567779557548658819084) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301739535) (lf 3424599) (lf 104465416306736) (lf 5301739535)) (node (lf 7583703085) (lf 9371810759746200797200) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434513) (lf 9372026969911710318676) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574827) (lf 93468018163726) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 696341) (lf 774708755769425936) (lf 696341) (lf 696341)) (node (lf 134702322458773) (lf 9150512888952648220702) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 1004403882979688484) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 7674728321559367811092) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 352291) (lf 1116999921515298860) (lf 352291) (lf 352291)) (node (lf 8523358271) (lf 9371756731943835041836) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 765699906710355976) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8523833451) (lf 936853186835775550) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2751602697) (lf 3326257) (lf 114360350015526) (lf 2751602697)) (node (lf 59926672416811) (lf 1144037461594194016) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 8855365002464456196160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 93467883945996) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854089) (lf 3195235) (lf 8560226096787239862322) (lf 26939175854089)) (node (lf 106114751766697) (lf 9150666003643397701648) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595473) (lf 828737103797354504) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762366017742) (lf 134149948997646) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 153937533632520) (lf 774708756708950046) (lf 153937533632520) (lf 153937533632520)) (node (lf 532537) (lf 9372080983420424912926) (lf 532537) (lf 532537)) (node (lf 14564368585) (lf 855780691794182192) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 882795697656070180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8412526037914533249156) (lf 1008905279020367907) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028280) (lf 7822347323339725979692) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 6494001586253917896712) (lf 1990851) (lf 1990851)) (node (lf 208915598835820) (lf 1071986464424575084) (lf 208915598835820) (lf 208915598835820))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 6567833613938326896676) (lf 1204363)) (node (lf 31338833174537) (lf 1008911876090232867) (lf 31338833174537) (lf 31338833174537)) (node (lf 5704851525) (lf 7379562419573154644020) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 78074720927756) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3260741) (lf 8707691958588081111082) (lf 9597722763)) (node (lf 11879686285) (lf 7084306408210998558736) (lf 11879686285) (lf 11879686285)) (node (lf 1495254455284219916) (lf 8855365006862502707272) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 15906726059) (lf 107761535320076) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 3252619) (lf 129754720993336) (lf 88520417976457)) (node (lf 16308936883) (lf 8855211861385427648542) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623764) (lf 950350790772703252) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192107217) (lf 9002749779680795328532) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 19059081228) (lf 1134996726899245086) (lf 19059081228) (lf 19059081228)) (node (lf 136352328261812) (lf 8265006128515753967656) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728715) (lf 14161526846) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 882798996190953514) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10000343173) (lf 3522833) (lf 101166076067876) (lf 10000343173)) (node (lf 101716705222823) (lf 1117002671837872200) (lf 101716705222823) (lf 101716705222823)) (node (lf 15503794375) (lf 8855364995867386429492) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 801728703997820940) (lf 16040911047) (lf 16040911047))) (node (node (lf 368653) (lf 3408207) (lf 7010564485504485965872) (lf 368653)) (node (lf 7449485327) (lf 8264952072126085890064) (lf 7449485327) (lf 7449485327)) (node (lf 8781650092566125265038) (lf 9298113889528636407886) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 792721504877281294) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1204243) (lf 3539325) (lf 127557308317776) (lf 1204243)) (node (lf 134702591025331) (lf 8265006123018195828766) (lf 134702591025331) (lf 134702591025331)) (node (lf 680007) (lf 116011631378500) (lf 680007) (lf 680007)) (node (lf 8255365235) (lf 6789203541226405904404) (lf 8255365235) (lf 8255365235))) (node (node (lf 106113677910161) (lf 878300894926897196) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581229) (lf 9371954888128416448552) (lf 1581229) (lf 1581229)) (node (lf 1827023) (lf 720652915320127496) (lf 1827023) (lf 1827023)) (node (lf 136905641107641) (lf 11812470832) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 6789203551122010554406) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 1117009268907638868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485877828) (lf 9298276004821570879540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487820872) (lf 9002749775282748817420) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 87420906365067) (lf 3359067) (lf 127555160834096) (lf 87420906365067)) (node (lf 7583703057) (lf 9371846788543219826704) (lf 7583703057) (lf 7583703057)) (node (lf 7584096337) (lf 9150666047623862812768) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574799) (lf 7010591488410552565774) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 900827137522073616) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228325415) (lf 9150539910550412492830) (lf 4228325415) (lf 4228325415)) (node (lf 1777753) (lf 14161313828) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 9002947938064399990804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 8265006130714777223212) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 855771899257929736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072827) (lf 936856485370658884) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605864921497911300) (lf 3326259) (lf 9003074048749571244070) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1135039060579942512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 7231916387398939181068) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398541) (lf 3178857) (lf 127555295051826) (lf 44533509398541)) (node (lf 132503030833297) (lf 9372062961325334003728) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 14161084424) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788341966) (lf 792721505279934484) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1261056277933621256) (lf 878300893987373086) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 991289) (lf 7600833269868454576168) (lf 991289) (lf 991289)) (node (lf 16711885001) (lf 1098994319367241776) (lf 16711885001) (lf 16711885001)) (node (lf 139104664330421) (lf 11007164452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319495) (lf 1116991674574110772) (lf 319495) (lf 319495)) (node (lf 12953575609) (lf 9371873825534146887724) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 8781397851398063046664) (lf 7315726437) (lf 7315726437)) (node (lf 16980549853) (lf 15973220462) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 8707655926492527198244) (lf 1597587)) (node (lf 26940786647049) (lf 1080971125838446656) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 8855301945472603127860) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3293511) (lf 8560172049193664806954) (lf 11476787339)) (node (lf 130303739076749) (lf 7084324422609508073488) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 8265096218100487585864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 127552744914956) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 3449251) (lf 127556100358206) (lf 114909770817677)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 14161182740) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 6494019607249497178132) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777399822) (lf 878296496611885096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 9371810772940340330536) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1062965524495695952) (lf 1663131) (lf 1663131)) (node (lf 66528440295481) (lf 1071950180540858410) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 114360215797796) (lf 11074117765)) (node (lf 128105521160359) (lf 1144024269602144328) (lf 128105521160359) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 8265096207105371308084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 936836692819181580) (lf 1908841) (lf 1908841))) (node (node (lf 79174300680324) (lf 3539279) (lf 97868346441776) (lf 79174300680324)) (node (lf 4228210703) (lf 9371756716550672252944) (lf 4228210703) (lf 4228210703)) (node (lf 6510223439) (lf 9372026966613175435342) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 1044923084010487822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3441023) (lf 134154378182736) (lf 10403094675)) (node (lf 134702322573461) (lf 9371810767442782191646) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827033) (lf 129756533358700) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 97866467393556) (lf 16443662515) (lf 16443662515))) (node (node (lf 105563922088080) (lf 878307491996762156) (lf 105563922088080) (lf 105563922088080)) (node (lf 2072749) (lf 7084360466799689891884) (lf 2072749) (lf 2072749)) (node (lf 1585320401457315920) (lf 7674476113383164837896) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1121531563521802424) (lf 1098976176351641650) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 7010591501604692099110) (lf 11208417415)) (node (lf 8560118009301034107016) (lf 1144030866671910996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 7822320312737077985344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487591464) (lf 91268860657676) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 711647915559436422) (lf 3375457) (lf 134152230699056) (lf 711647915559436422)) (node (lf 35737416605713) (lf 9371873810140984098832) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 9372063014101892137072) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 104463134605326) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087049461892) (lf 954870333050617872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396180759429398566) (lf 9150593953745941037086) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 729173) (lf 1062965521677123622) (lf 729173) (lf 729173)) (node (lf 112434676557187076642734132) (lf 130851816718356) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 1062937482117349384) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 1044949473497514064) (lf 2056435) (lf 2056435)))) (node (node (node (lf 92918464454789) (lf 3424567) (lf 6789194546121779052586) (lf 92918464454789)) (node (lf 11068532859376786292748) (lf 1144052856904466556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302214667) (lf 9371900858127027437632) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579048063144) (lf 96766418878476) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389090457605750796) (lf 3309933) (lf 134152364916786) (lf 10035389090457605750796)) (node (lf 132504104607889) (lf 7084306415907579953182) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670224) (lf 950350790235832332) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856946225) (lf 936836693356052500) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 221195) (lf 927831144039825438) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 9150359772062875484200) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 936846584598626354) (lf 1007699) (lf 1007699)) (node (lf 9150688575524852891828) (lf 828753601639153702) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 126455112851618) (lf 1135014320561684532) (lf 126455112851618) (lf 126455112851618)) (node (lf 106115691389089) (lf 9298113870836938735660) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852630117) (lf 6789194527430081380360) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902529118) (lf 6789149506826970382372) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 1204357) (lf 1148555360443678942) (lf 6494019616045590200356) (lf 1204357)) (node (lf 26940786663461) (lf 900825489529700416) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 101164197019656) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 6789203553321033809962) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7600770206279531741200) (lf 130303739125925) (lf 130303739125925)) (node (lf 5033730061) (lf 9150666030031676768320) (lf 5033730061) (lf 5033730061)) (node (lf 1925227) (lf 97865930522636) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059469) (lf 3482023) (lf 8560226100085774745656) (lf 114908697059469)) (node (lf 1080969475564830864) (lf 9371702681051725103134) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1728707) (lf 950363984375562252) (lf 1728707) (lf 1728707)) (node (lf 62129722695729) (lf 10738630676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 1008895937332641822) (lf 1269907) (lf 1269907)) (node (lf 8120639529) (lf 8264952085320225423400) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844098957338) (lf 950367285863284792) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 991351) (lf 1071947981517602854) (lf 991351) (lf 991351)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 9002812838871671652388) (lf 2483101701)) (node (lf 31339370061833) (lf 1144021520621748288) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276495052932) (lf 7822320306140008218676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 8707529812508821061644) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957195) (lf 3539273) (lf 9003056036550084984874) (lf 1140957195)) (node (lf 3288686607) (lf 8855211853688846254096) (lf 3288686607) (lf 3288686607)) (node (lf 114912858300559) (lf 8855446071655795523656) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 134149814779916) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844690577) (lf 3219847) (lf 134153170223166) (lf 114910844690577)) (node (lf 31339638464533) (lf 8855247890182446678046) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 97867272970290) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 93468420816916) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014166282383) (lf 1008898686447255592) (lf 105014166282383) (lf 105014166282383)) (node (lf 2056371) (lf 8265096200508301541416) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 1099008065611399276) (lf 16980353237) (lf 16980353237)) (node (lf 13872496543862660726840) (lf 855780696961564720) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 134151425392676) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 1135020368882270286) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 8855446060660679245876) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 6125057699778824273932) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3490133) (lf 101166881374256) (lf 1171471)) (node (lf 3288703017) (lf 8855301925681393827856) (lf 3288703017) (lf 3288703017)) (node (lf 44535523123217) (lf 9371954912317672259668) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930598572) (lf 6789149494732342476814) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5704425491) (lf 711647910458277904) (lf 134156257230956) (lf 5704425491)) (node (lf 12148056213) (lf 9371846796239801221150) (lf 12148056213) (lf 12148056213)) (node (lf 2023635) (lf 1004393987374891044) (lf 2023635) (lf 2023635)) (node (lf 68727329415253) (lf 101165002326036) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 123158188531856) (lf 1008900885470511148) (lf 123158188531856) (lf 123158188531856)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 81372987424776) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8523849851) (lf 1062950677867495480) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4899020807) (lf 3244331) (lf 104464745218086) (lf 4899020807)) (node (lf 1417261) (lf 1135030259721961539) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 7231889365801174908940) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 927828394254614662) (lf 3514795) (lf 104465550524466) (lf 927828394254614662)) (node (lf 62125695639569) (lf 9371900831738748370960) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858284177) (lf 87970057805832) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 114358739402766) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86871553228934) (lf 1144003925214478352) (lf 86871553228934) (lf 86871553228934)) (node (lf 466997) (lf 9372026940224896368670) (lf 466997) (lf 466997)) (node (lf 729161) (lf 1004400585250062384) (lf 729161) (lf 729161)) (node (lf 139104933028069) (lf 801730904363253796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6641602578041397330052) (lf 954862082686615587) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 9150485875051465343020) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8781388844198808289288) (lf 1990891) (lf 1990891)) (node (lf 208915598884980) (lf 1062977066146562152) (lf 208915598884980) (lf 208915598884980))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 8707628904894762926116) (lf 1204359)) (node (lf 31339370061863) (lf 954868685058244672) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 129751499767816) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3547567) (lf 97867943788586) (lf 1138699)) (node (lf 11879686309) (lf 9297870661063897497616) (lf 11879686309) (lf 11879686309)) (node (lf 7315431437) (lf 9372062987713613070400) (lf 7315431437) (lf 7315431437)) (node (lf 16040960235) (lf 101164465455116) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773263) (lf 3195253) (lf 8781695115361749106744) (lf 97317584773263)) (node (lf 7717937171) (lf 7600833264370896437278) (lf 7717937171) (lf 7717937171)) (node (lf 64327135043605) (lf 1098994316951322636) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488242360368) (lf 6789140490831622602772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 19059130388) (lf 1080950779504255006) (lf 19059130388) (lf 19059130388)) (node (lf 136902151184553) (lf 7379562412976084877352) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810587) (lf 12348710968) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 801734202898137130) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 8707691955289546227748) (lf 4630683653)) (node (lf 97318121824421) (lf 1008916278633300040) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528711) (lf 9371846808334429126708) (lf 4899528711) (lf 4899528711)) (node (lf 15638257863) (lf 747685508469276684) (lf 15638257863) (lf 15638257863))) (node (node (lf 139277) (lf 3457357) (lf 130853293113386) (lf 139277)) (node (lf 7449485351) (lf 7084360451406527102992) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125297862) (lf 9372081006510169096264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630956) (lf 738678309348737038) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 8781713136357328388164) (lf 7674638256168252850316)) (node (lf 11363716797751741415444) (lf 7379562407478526738462) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 778329) (lf 104464342736958) (lf 778329) (lf 778329)) (node (lf 1085497268139327664) (lf 8707655917696434176020) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8191210140627843104910) (lf 1134999476013858856) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16845889707) (lf 8855446054063609479208) (lf 16845889707) (lf 16845889707)) (node (lf 1040479) (lf 16376389748) (lf 1040479) (lf 1040479)) (node (lf 136905775456441) (lf 1062946279820984368) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 8560081975002093977638) (lf 4764803079)) (node (lf 128105521225897) (lf 1080980466318344227) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 9150666023434607001652) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 6789140486433576091660) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2080497675) (lf 3473751) (lf 107763951239216) (lf 2080497675)) (node (lf 4362477609) (lf 7822320286348798918672) (lf 4362477609) (lf 4362477609)) (node (lf 6510223433) (lf 9298276022413756923988) (lf 6510223433) (lf 6510223433)) (node (lf 62129856929871) (lf 6789194530728616263694) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5704687637) (lf 878296495001272336) (lf 5704687637) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 9298086841542593069086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1630359) (lf 936838888017231908) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 9002893894868871446548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 417827) (lf 1135001672419213347) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 7379562415175108132908) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 792721504474628104) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 17114833147) (lf 1044939577892864062) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4899086345) (lf 3162419) (lf 8781695105466144456742) (lf 4899086345)) (node (lf 24741897609229) (lf 1144037459110920259) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 9150512907644345892928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 6567833600744187363340) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398543) (lf 3260771) (lf 9002947954557074407474) (lf 44533509398543)) (node (lf 97318390276241) (lf 9298239956233342550032) (lf 97318390276241) (lf 97318390276241)) (node (lf 132506252353737) (lf 1004403881100640264) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 738678309751390228) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 153937533927444) (lf 878296495940796446) (lf 153937533927444) (lf 153937533927444)) (node (lf 8120705081) (lf 6641602578033813061672) (lf 8120705081) (lf 8120705081)) (node (lf 16711885013) (lf 855780692599488560) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 936838893184614436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028272) (lf 8855364991469339918380) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 16980599029) (lf 1099008062188847212) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 6789194542823244169252) (lf 1335435)) (node (lf 57728185999399) (lf 1008911880586788928) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 7600923348458071916596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 720657313635139596) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3293509) (lf 9002839863767970807850) (lf 10403029131)) (node (lf 15906250925) (lf 7822176171160722800656) (lf 15906250925) (lf 15906250925)) (node (lf 1495254454881517580) (lf 9150512912042392404040) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16846282987) (lf 8707800028486463782924) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316510998665) (lf 3375481) (lf 130854232637496) (lf 97316510998665)) (node (lf 1089970077883973778) (lf 9150359766565317345310) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974708232082422267924) (lf 950356288330924052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107185) (lf 90169885884436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 136351858458792) (lf 8855301938875533361192) (lf 136351858458792) (lf 136351858458792)) (node (lf 2056403) (lf 1062965523690389572) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 936842191719497770) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3358995) (lf 104464611000356) (lf 11074084997)) (node (lf 97318121824393) (lf 1135017068199903304) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490512007) (lf 9150512901047276126260) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 828750301762093068) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3440975) (lf 8560090987698906873904) (lf 95117487743115)) (node (lf 4228210727) (lf 8855247882485865283600) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092016033906830) (lf 9371900865823608832078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 855771899660582926) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3359103) (lf 8781713142954398154832) (lf 3422724115)) (node (lf 12148170917) (lf 8855301933377975222302) (lf 12148170917) (lf 12148170917)) (node (lf 974919) (lf 107762877718596) (lf 974919) (lf 974919)) (node (lf 111830139851395719213236274) (lf 7674647256766074994708) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 123705863954577) (lf 864785690750451747) (lf 123705863954577) (lf 123705863954577)) (node (lf 2072769) (lf 9298239969427482083368) (lf 2072769) (lf 2072769)) (node (lf 2089183) (lf 6493884492663606050824) (lf 2089183) (lf 2089183)) (node (lf 136904835801273) (lf 828760198708920370) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 8560090982201348735014) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 1135023662652096547) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 9372062981116543303732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205487820840) (lf 90169349013516) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 87420906365063) (lf 3391835) (lf 9003074054247129382960) (lf 87420906365063)) (node (lf 35737416605737) (lf 7822347307946563190800) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223377) (lf 9298276029010826690656) (lf 6510223377) (lf 6510223377)) (node (lf 8523751535) (lf 8560117990604973473806) (lf 8523751535) (lf 8523751535))) (node (node (lf 98966046916740) (lf 954842291477176336) (lf 98966046916740) (lf 98966046916740)) (node (lf 7986470969) (lf 9298113863140357341214) (lf 7986470969) (lf 7986470969)) (node (lf 6510288981) (lf 14966620196) (lf 6510288981) (lf 6510288981)) (node (lf 112434676557187077582389300) (lf 114359142055956) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1466531) (lf 1144008874291871788) (lf 1466531) (lf 1466531)) (node (lf 1040447) (lf 8855301941074556616748) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 882793497022201864) (lf 1892581) (lf 1892581)) (node (lf 17114816755) (lf 1062957274937262148) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 92918464454791) (lf 3424565) (lf 129753513033766) (lf 92918464454791)) (node (lf 59926672416805) (lf 1144046259834699888) (lf 59926672416805) (lf 59926672416805)) (node (lf 647243) (lf 8855392024062220468288) (lf 647243) (lf 647243)) (node (lf 132506789159081) (lf 7674638245168773726220) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44533509398537) (lf 3211625) (lf 9003074055346641010738) (lf 44533509398537)) (node (lf 106114751733905) (lf 9372080975723843518480) (lf 106114751733905) (lf 106114751733905)) (node (lf 1080987069898670280) (lf 950340894631034892) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144045712696983758) (lf 801728704534691860) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269787) (lf 864780749256523806) (lf 1269787) (lf 1269787)) (node (lf 35737953542185) (lf 7822194198753371848744) (lf 35737953542185) (lf 35737953542185)) (node (lf 778315) (lf 14161412144) (lf 778315) (lf 778315)) (node (lf 9298276040563618513108) (lf 765703206855852070) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 843815) (lf 1116999922052169780) (lf 843815) (lf 843815)) (node (lf 12953575601) (lf 8265096202707324796972) (lf 12953575601) (lf 12953575601)) (node (lf 7852597349) (lf 6494019600652427411464) (lf 7852597349) (lf 7852597349)) (node (lf 16980484317) (lf 16375873652) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 9002803831672416895012) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1116998271643877440) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276696404162) (lf 9150449850652492824628) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 6567707499954620760076) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3342663) (lf 107763548586026) (lf 13624270987)) (node (lf 15906218125) (lf 7379472327789397770256) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465358) (lf 8855392028460266979400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8781713105571002810380) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559501) (lf 3473785) (lf 8781713133058793504830) (lf 114910844559501)) (node (lf 64325255864371) (lf 7379508364282998194206) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 14966489108) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 6567806583544469602324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1288081174635470862) (lf 810740302842593320) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564843) (lf 7822320299542938452008) (lf 1564843) (lf 1564843)) (node (lf 2056347) (lf 13959323728) (lf 2056347) (lf 2056347)) (node (lf 66528306077753) (lf 1098971778305130538) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3473689) (lf 8781695104366632828964) (lf 13221601413)) (node (lf 128104447402121) (lf 954876381639639118) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 8855392017465150701620) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1044923083876270092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774698310208405636) (lf 3375445) (lf 7010591507102250238000) (lf 774698310208405636)) (node (lf 7449600043) (lf 7379562399781945344016) (lf 7449600043) (lf 7449600043)) (node (lf 7583965263) (lf 9372062995410194464846) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416036) (lf 1062937482520002574) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013707411) (lf 3473791) (lf 129757942218856) (lf 12013707411)) (node (lf 12416622757) (lf 7822320294045380313118) (lf 12416622757) (lf 12416622757)) (node (lf 1777863) (lf 134151156957267) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 7231952420594004721684) (lf 16577880243) (lf 16577880243))) (node (node (lf 123156108132496) (lf 900814488306286627) (lf 123156108132496) (lf 123156108132496)) (node (lf 12953493677) (lf 7379508371979579588652) (lf 12953493677) (lf 12953493677)) (node (lf 1585320401457315920) (lf 9002641686692668473352) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9187586568371679461560) (lf 11946688562) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 3020251147) (lf 1080987068958376032) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614661) (lf 8265042170506912530496) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205353373736) (lf 6494019602851450667020) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600770206283894702214) (lf 3408225) (lf 8707691962986127622194) (lf 7600770206283894702214)) (node (lf 62126769446957) (lf 8265096187314162008080) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 9372081028500401651824) (lf 62127843385361) (lf 62127843385361)) (node (lf 8523735119) (lf 7674728318260832927758) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 1008913528579162128) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1396180759832100902) (lf 9298167906335885885470) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 6510288969) (lf 14161330214) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 134150351650836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 7600959372857044434988) (lf 17114341567) (lf 17114341567)) (node (lf 1876131) (lf 10738532360) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 1062963872007028816) (lf 2056427) (lf 2056427)))) (node (node (node (lf 110512261111941) (lf 3506487) (lf 7010555475006696325162) (lf 110512261111941)) (node (lf 97318390292645) (lf 6346391609265000529936) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772278987) (lf 8855446067257749012544) (lf 15772278987) (lf 15772278987)) (node (lf 8855486620552901755048) (lf 6789203536828359393292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 8781505964177399201848) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 7379454321087469649950) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 696403) (lf 1004393985764278284) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 1044923084413141012) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080595987) (lf 927848736225869854) (lf 2080595987) (lf 2080595987)) (node (lf 8120639541) (lf 9297933724652820332584) (lf 8120639541) (lf 8120639541)) (node (lf 679963) (lf 1062965522482430002) (lf 679963) (lf 679963)) (node (lf 9298262528114529304756) (lf 855775199403425830) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1035920284480454790) (lf 1144013269854748707) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12953526449) (lf 9371900847131911159852) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 7010555456314998652936) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902398014) (lf 8560036937906308562980) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p36282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c04d408b8116000c046529385a20fba90ac667242919fe31586090cfd4a462d880c9033d4a3e365870ea51b1d8c3b785f0a50b0b4c1f847678f2216dc3af87670f9e4a12945c14d243713fc90d52898ec61dbc9415287a4422dc2942c80725071b8437285f0a4ff16bc93f52819272237293fc5c124fb237493dc93910a2066a93cc5b324a148ae2ae84ff245549de9148514a4eb456c939c3ed24e32394937c8e7111549b62ba86730f8149ae2438586a4d32374933c939126d49963e3915b11ba498e49c893724a94986075818ca4bf1f1c92ec5af0f160f343ff525987ae3f4a92ac5af0f160f643ff524187b6066a916c743245a2ddc3b8876924aa49649208b78a4b70e443e0524196fe2dbc1e281b924422be45c0817902961f1c0c79241109949669168b770ed22dfc3b887430b560f149108b810f8e1f9c495892d11be494a92bc6730e5949566a2922d16ee1da45bf87710e860f149108b810f8e49445bc87e7125624b446f85af24a7158c2e052518ade168c2e5524f8ffe493649b893911060fb2925c6d7100148be3c583cd245d49263c5922ea48f16cc90e524585a60fba921c43308e148e6496892aa46f24bc4618514a45b13fc3a19225170248b491c923716f2053491e8af9037248745bf87c70aba1454463924191ce24cc3f3523f815e01bc6da523d829a13fc0bc92190aba145291dc8c1114324b44505237a45a13fc3a18557247648dc28a523b8aae48945c088c1125a237c2d785c0a47313fc3a185b90b662be45bc81790aae48e490d48c3923a230a91cd22d246f054491ac3b316dd48b65b8922517020f349165233815e0652918c4ff246148b63a1878b245e48b45bf52318aae145432f915aa45f16bc3e391f90ffe24ac496893aa45b13fc3a1876b16de05441b1855d245714540b79229918224b441d5227831e211c4968853033548962db87910fb648845b8880907c62be48fbc14d23ed488e428893911ba1702910c7db0f22487e2db83df101148762b9920aa437145490cc8c3123a21240c752178c56201a8c0c7e70b82460449552158f2216dc33085f10fb21b8440352138e861f9a908c75f0ece17c2907c8e710b148364968846a41716942e552098aa21ef2903c8e511ce2482902c3cb22c6480e1f6920190a247fe49c8882a3fb16dc8fdc791101147e63e387e6a3ef05e48b191f5831e47ce428893910891b262d986c8a3e31e448f7c77123db15bc3de41db8062076a8f5c3850ad205ca31cc63b0c72154a100c1d30c7608028f4c03b0185479e49091e591ce21028f1c09901754786437885ca3bf0d041cd51dd820a02ea8e2c29f238921ae435885e818b1fcc30886c68183030400280c4a3b72ef41b58b6ea3b3185c3bc42398c6208e48dd4aff8a7e150457f51d78c561bba8eac5a30a51471601d80c3238a0f128e9c0970185225e46d8896a3a31fcc1e251cf827e473601d81568d5f1bec35751cb880e143c20b46af8d121aba8e4c56d0aa5463e021852302bd19fe389867e8403017c10049138086463a40dc81b12251eee3dd85410f85061e0c48187003d204640880009027204c00051c78c3e1c0432b51c58fee1fc404b51c3921e249c47b51c183a201041a381eea37f15b4294486f924a21ba488c173103f207c42148ff881a109a44ac89511fe244240ac733112a205448883750eb146f60e8803d0532079a8ddc05b03fd21ae493886aa3730744022861b03d946de2ea881b11e546d635f91b38d221a4c2d051b183a2186439e81ef000e0c5a8d7c73d0ef146a611781d1235e07ac2eb85d9235146be001800503fe178413251ad8d2a0992438c81510e146ae20680450c36108a212c40d008a186c21251a983fe0034132491583a2011430d81ea90c3245443051a78d360992364c5a30ad61722362c6c50bb21b228d2c82b234724e442851a18c1a19ea8cfc617083d37e630987f89bef067c072c53910aa247446640e381c600340724df195722b8c3aa8af29bd737c46f58df7055637e26f8d19f1be20a946f6519f856e0a8c6ff519d87e2466e48d891d110d2bfe2d985c5100e166c25746858d0a2bfc5a1864f16812c1648388a4960716cc2b884f10b911a163428b050c9a2c0a342c6510ca62d8a341c6850bae1a0a8ccc2d505962f5a6f2c213040e37928cbc5b30ae6172a8bcc5b522f1465604c82810175464e3ef87dd0be146468b381b30307060c00f4473886a10dc101446d88e614fc236518f881a148c30b84268d2f1a6434b85a08cbf237c32ec92d1181174632f85d10cb94636289918b831a46264619187923a21228c2c18d0b7e460e4239181925a237a8bfc37b07d145f623b84929edb3db41208fa8917738b41208e32903b207445d517b8ae216cc27191770b16171a8bcc433096945de21985b309c612c28bac7db101545ce2d185a516ad1bd66f68dfd042e3802379c6f50bc21bca8b8c5b10ad20e140cf817322df214449c8838a2db1ffc8b5c85911ce25028b4c69d0b41459e0b1818103654596305867aa2c716c40bc915ca2c306140d6515f8ad20dd43d1515d8796066a297c4ff0a5e14528adc5ab0aae17028acc36d06ce307a8abc4d7092545562d584e10135454e2d584d70137158c2de4097812e026c2d051518bd6176402081eea29f04fc18b514d8392076a8a5c03b0179) (ReplayFast.packedGroup 6 0xb44064819d07dd4cc691c8884a53f052c94f922ca2db16bc8b6532f86fe052c3a793278ad24c9a8c3c0af107a461c0c6532d8ad213fc0a6874d0a2a4bf43d1524f8b5e493a98cc4ff029a4c620a9c15502a6007a995c0af03191d963b285f0a5df16ac3e392eea653214449b819b0b0a1ffa993c16f23ce1e8a992c1510ea2486a991c92d12314c8642688e712654c7e0a6922aa63b21643d0516da2da066a967c5b7259d4c6e27f93198e9a145298bc5050eea14a298ac5690e9a4a2a989c19b262348041f8530f8c9a1a947f3530d8956038a985d1ff07dd4c262d992e6a5fb197448c51818b5615848c0451189fe10542885255927221e28eac165012a007a5bfd267122d232e49c88cb0a712df63ca87970be12dee93883f096f3161492a4b778e861e8a5b8c5b309de2be62b885c6911b223c4464a93927e22e648388b8811b02345be8b7b16e22a4c57c92fd16f20dd41db91d516fe15ac5bb9307829a4c163a6922aa3ab02345be837525fa2de40bc85b10f0e0edc5bf91d5123a215497b4b738d4a02bc24a4a93811a2df43c381b503722a4c5bc85ab0ac217041ba88df11ca2384965892d11ce24740a1814d108e22ac490883d16ee1e8c0b985050e8601bc5b9856d0a56104c05791570b060642967c7cf10112e06037817296e302345be8b7106de2e049028af8970302345bd8b8116f206dc1cc92cea3ab02345be8569123620f43d1816f0e861d348ea850516ed4b3e0468b7d16e20dbc54992cf16e14bb6057806f1b7548d61e483ec97032dc41e4808d16fa2dc49598b8106de0f8c1cc910096f702345be923515f22dec9828b71260e2de42b58b7706ea0534915874d25d94c1e2aa92f982f216c497c53058aaa16c40468b7d06de458c4288939107223749788b790ad62ddc981c14d02dd2dee97e8b790b66482c5bd8a932603030497fc0af1c894af62d883d925794bf60bc85b1011a2df497dc56125f3170446e893910a24bde1ea819aa5eb02bc72052f18ac217025bdcb7f0b6602345be85cf09ea13c43628b7b0d062dcc975c6a50c9a44fa91ad2350a864b5497552ef8ffe49a42e052e789ea173291ac5b925de2e0497583e125ce16ac0468b7d06ea4b2c0a59234a5df16e497592ef16f2482c5bf87c725e24bce49c893725c54bc641c8917011a2df43c392d50a9215a41ba915f02de1d0c8ea52ef8b5e02345be85610b82237449c893707ae16bc0468b7d0f0e1ffc3e392ed876e2dfa975c08d16fa2dc41b792e987323f2a959c36f079a16bc3c385610b822374472893911ce21e449b888b10064acc1f852e796f2172c2c6858f101215440d652e18b720f8c8b052b58aca4aa632687a6a4a31b147d7524b8b5e0f6c92545bd8abe136c2de4b6f89da12d242cc53708b502360468b810b5e4ad49288b6f16f206e457c817907b2066c42c88e712824aa45bf87c724a94aa61db92b4a3ab050c0a691d516ed49ae33392dd0be148b60a5818e96df02345c085af16de2be49298179011a2e042d792e696df48b45b792b5011a2e042d7925311ba238449c891d126e20f493587bd0f060edc5bf87c7255149ae92892b5036a2a4c2b1856f0aea2ddc5b9814d25c949460468b810b5e4b8457c817925d22de42d99251243a2ddc5bf84ff029a15743e383d9033621444298939125a211445f88d7031a49ac28952e9a5c22be40bc808d170216bc92992e791ba24e44289240a5cb01bc0b652e38b5e1e2c95452e1a56a4b5c5b7922d0f7a4b7e2a192d4a5bb1ac43e987f8a5b7183c0f452d58b724b5295ec7c7257a066a96cc55f09ba16fa96bc54b0aa24b561ee9160a5a7169c29452d1927224dc92e527ba4f6220a966c50523a949f693e925290b7223c42d52b596e24b3495a8b7906da481457c81b725a14ad65b88b6f011a2e042d7925311ba239449c88e710f224dc44583cd06da4ad488052d195262dc45b792cf85fe0b4486352cd96e22dbc95dc36d1f954aa61eb87fe96df4aec2008b6ea53b247443e4b6fa5764aa41c58b6f06c202345c085af245a3fdc6a292cb16f2494490e929d16ed4b2e2b19253259305bc963c8e1258b247441e52c38d4a451a960c75524554afe3c9878f0be14af68b59254a5772dc41b08391011a2e0492687c707762dfa671c0af0ace01bc2158ce302e64ae629c88391272232a95bc3cd2545480e901819aa49b0f34926925ca3ff47fc49b52a38b5e4a8a95ac5af078e0fc43c5880325670abc1af52b18dd212ba957c5b707c206b42cf8808a5034a0442852ad8fb21f5c2f852ab8076055c00a80c2a50f14243eb8740811b023494352a98716052c5b7526f90b249bc1f752a78b6e1f6c1f1880ea54b036c25852a18a0a14a20cec88b241e0672912c3011f492dd635287ec933b1414292499b91ce2392046c99d133648b43c8808d0f721ef49128af923ee2ddc95083c702f216c41b085b70fb6201c365915d10a2215c49c8907110622e41f482d316f619cc3748b7316ea10ac0698477094548969168791011a1ee44cd899d244a2ddc1f192a0a547158c93985c0a54314142db8809101a16343ec87d70c56149430685f0a53f211c496883b02dd4a763aa8b7e811b15542b785730aea023294dc16f2533063c94bd20d1075489e0bc9226a52b45bc0b7408d96f22ddc5b985ab09fe053426784150a26)) (q (ReplayFast.packedGroup 6 0x370293fd27f0a6645b29acd35915394dae0578e3ca5cf16cc0db92e69cf3023454e8bd705ce0c242718683018202bc73c52a58b7210cc27392a4a68f1e1c3d3527b89fe144a911c0af0321487631e86530e5a1ca45e784b90d3e13cc2728a9d17a245fe057838388ee1252038c08d0faa01c40cb8179244616cc2d29347070648742b983bb037a171c9c484f1070245fc167927b078e47f45e68beb0296159c94d527b82f24c4a8bfc08d070205e41e9917f05ca4c4a8bfc5b127062f1a20cc52508321b0a8b8c14b17834d8c1f94383870602349a3838100e2488c2d28197178245fc2b8868322e22f9c604865107320c0486051718706488c03881970b4a4d1c5e0917f0ae20c048b8517f8b6602342e585c7037a049c09184f10d0645c45f38c0900e6194470051718d0602341c0936b17ca194c1cc90c097830b3c0464383811a4d1c03892230b4a16cc0cb8b71271215041c182cf07760f3c3ea938b22fe2f345df880700e61ba48b880d3178145fe0bc85b124f645fa9c6c14b0ea248aa1c1c071011a4d1c1e9838307764e2e9c28bc8a71316cc2e585c7270f13d40de53858b624e0e0a59226a62716c49895381a41a221243ec855123a21f499b536b8c9e43529a9c0af01fd44b620a912ca68f488c2d285b300e2065c046935317b248742b983bb037a171c5de84f109ea0df45e78bd70ace19449b68685268d4d4e0bc81970ad24d4c41d883f125a241c42388a50ad24dac2d2936d0ad64ccc5e9536d8b66172c2e381bd097213c42758bcf17a201cc9a6c42b08b54ce6459882a92032a740468b7117ae0c2406082e71201488e0388179011a4ce49a692230702458c4288939107221149c085550aba2fdc282876926d94e06981816f17ee4dfe0a192d38ade4b4a911c56324454df61e5927ca6f70dac17283f0a44701c4911934ca437054490d522382f2488a9bcc7910f79488e2d8922322b94cee0a8818ea6530c940c7438387a61e141c185b10ad24cec99448178002236c40b537786d60fc29bac3d324fb05e42d8927ca34f07548d35373814a04b29b8c06d02e54dbe0578aaca6db169c2948143031d49062d89240a6b3030405784d71c794d4e1c39346a5f71e1c1b987a6a5ef05e42d892faa56323748edc93910a20dde2d892f682eb10cc9584071811a476c2d985a502ea2c2c038921d0ae60eec2e38b0906ee4d4c0de482d815e03fc0ca920d10594d4e25c84f509d613c458a8b0f161a052c21580730ace19440b58af988b61a16582883e80e3476c0ba8b17161616942d9808d0d0a06f453f85cb0b9a0b8c036857100e2022c1848dce8d0b476c0ba8b170b4a2c2c04683830d0a4d4c58a82e50c9e2be41dd839a918f239c4634af98b66431c888812715f21a0a9a9c5690b4a16cc5b884f5161a171c039856b162213fc0a6816b107624b446085150ea249de1dd8b088d0b16cc2e68b0309ea1a143418fea920302bc73e407189722dc42748b0d161e01c49ac80af114e03fc41ac88f106905d60468175070224026fac16b258a20ba6f3ce0d1bce08346fa51ad907222ce49c88b2920316cc480921d07760e440db91ad02e924060ba808d06d62402912c035010546b68d6808c920302340ba8399120206dc8d6c2cf05fe431a480c5a50b66023448085cd09ea0b3c17f8fa492030234167922490f316bc3c28900908707548d64175811a0dc42d9884317b2487404681b7153a01b42d28573137226f40c287d502ea1fe41dd83910f7a1eec2a387930f1e18242d086930be105d63a1876b0ed22ef45e9814b09fe157493b8174908706142d285b30faa02342b4838710f24d4c5ee8809101615042a885470d96171c0d985a1097212ac0638475268e2f4442185ad093e223c45e5353a6d60e1c2b4878526a61e9a9b5c5a50c9e194c5eb8b71179d4da61eb9336a6a724844738841268d21e61c38569078e0f8c5ee878503e60d7c43c893910724d1a480c6d70e1e200c9338900a3b702341dd91db16162c4c58485ab06ee07042b1814b24a6237c47288e1125a239c48e8847111620f40ca83f302ea029416282e505c6018c0398b1514fe04cc2798b0ca67f1ee49439214a3b70eec3ea808d269a4ce49a98bc523b647f45e68381256d476e04683c707c62f348ed933ea6a74d34046837726a61f54046936923fa301c1e6933ea6d30f1c1f18c07267f1e2c0f9933f26794d9e92a8882a6cb16140c75353a69a4d4c046536382de4d869628886a5a71414969535f8a660d7a9aec4ff0ab605443a88514a6b702bc26080fca6b3194c2b280710856131c22d535791d24d5644683f2a6734d341dd808d26aa2f248ed8bc50ac21e1c2d5925311ca2384473891d1116248441e933907e54d561bb9353180615a40a5816f107a2474443933ca6a70ddc9a54905920e24129a6d34d17a948262a19208a6a31e4c33087b8a69f154c3dc867308794d361dd8bbd011a0d949a5c5ab02964b2a9a4c64f0f4d2dee2d58b7aa68f05bc0b98143029605340398bbd17a62f3c8dfc5050b4e1dd48df5345829648aa969c76925a54d0e44183f0a6831574981533f910624e443c835e8deb413c11686f4a67b0b3c1f9533b9272220c48b883907e24ce63d3822b02e54cde0f9835ea66b13948bc4b7b96f64bc2999c14d031d480e2d89202a6474c8c495419d8b62) (q (ReplayFast.packedGroup 6 0x107a3a0c5090e8107a60e881e883d707440f541e783a2079a101c1d3040517362d985cc8b9716cc2e545c98b6617222e3c5b30b8d07fe0e981fe83fb074c0fe41fb83a607ea296c5050a59149e28285268a57141429544838822120a210c40d0841108e2068422896316d425845cf8b66173a21ec40f087909960ea8264896716d425944af8b6a12ba25ac5b5096912de2da84b6901f16dc40748078b6e201a405c5b710150c5e0eb8316a29f075c8a741b18b7206c20d5c5b9035545862dc9160835b16e40d641af8b7206ba404c5b7101120362db880ca3fb1f3c8fe51a98f2a4a1a11cc1d3047109fe13f91a8a2cf16e48b3538b8c7a089423689151edd49ae3de87bb26a21e3c93541b38b7206ca9b6c6c50d4a3f1a944c7910f724a24403530397ae2f6c36286a51c1d4bf626a92fb8d4a44e21c1c6a50705485e94d8bd108de104c90b529b8866139c23852538d8a48de3528ff0a4372f4490bc6a508ee12428fdc00f02b93c462b1809b8b5605cc963809a925715d4480c6730f7123065bf87a290a3048c04546538f2e485a22cc65308b11f0e2e085a3120117065e9814d0aba01c40ef85c11256109c2d9857517b6023478882e7036e13c458585c702f216340cd87c30e861ef43c892bd17b91f0e0a6876386e248aa0cdc17906c205bc41c893910a2066a289c7550ec5109e2ba8bd3137a19cc27785130f861f042a6846908e2185c01c84268a270d840a6855d0aea13fc91593030e8620ec3dc892d0a9a230423484130a25066e2d8924103362f741e391fa85cf2f5c03882e701193c460ef85c11256353c5eb85b30aea01c404685cf09e20b9a6a7c5b30aea13bc2e7492b97a602345ea814d123f16ac1b892ca8b832f4c5e7808d029a1702479c83b02d9170620a80730ab213fc28988c1125a20ec2e048e58eaa486a458c9331143239c458476389fe1d8a420c8c7126520f63a187ba8fc710ac8be8457114222aa2e0c37102d514462ac85ab0b82237c49688c10a211d8e3f38151246d192e3de87c10ec64852292d23b08a9077e0388bdb011a2f640ef852517a615ac2b68bd5179e16ac92988e1123a20f49b64525a632230449688df0a4a2f3c2b88bd50c8716ac9294525870e01cc32541df97b202341c3807117b6077c3218bd70c9e14943f18bd3108214a458581b705cd14a63f18bd30b4614142b4817911ca1d0c29481432535211e4968847031d23962b487a912322296496892b16e921062d18bd700e2023458182e68fc715a43a6931925fa1ea2292cbd9011a190c5eb864f00e22f6c0ef8387179e01cc3258bd30b46116628280730ad20e1c9d2853702e620fc420890711ce229449084590f52104c3a185248c9715a40a69319118224b441d81708c87077c0468bd9070e01c45ed864316e2168c9838bd28c872f643c3839903be247c04683870b6e01c45ed8bcf00e6194c3218bd30b46171c27a8a9d011603040578dba8c8715a43a6931925fa1e920efcbd90ad202345ea85ab24a62394473892103be2f5c32792fa83bf2f549d381c7038202345ec807117b616ac92988e511ce2484470891d107a4db45e784f311be24b4460931917a6141445588dd127223542b48387136e26ec9c586430c964eb43d187430e9e1d149d785290a56162c2098915254a2f442d58477097a124c24880b30fc61a842ea88f3110221940ef8d4f1e22062c2c353af8b56050c96540d781aa035c00f53ad8f0e2f629d3c07117b62f642d5925311be24b4460931917a6023447288e71242238448e883d26da2f3c2b48387123e4b2c0b98143274e01b42798a9ca74f14140468bd926da2f3c2b483870f0e1e8c3a18529011a2f641c385b70b1605d45e884bd07323f0a9c5c5ab24a6239447389210ad24bea98cc56926314db62b48387061301cc0b942e7953a0c241738a9d17ae2f6c36280c10d4a02bc73d521d8b5617028cfc17906ed39e63c387a2923f2f640388bdb011a2f742d78785070e15a49968bd3123e15ac2b68bd5179e4e2c929491f97b22f7490e919f123d24de94c816a923f2f645ee878500e22f6c0468387265a2f4c90e85a30b6615a43e385af17ae172c2e3864f0f4e245c48f8939120e24dc45287fd26da1b540db8e7917a1467e3c2807117b602341c3932d17a6168c2828569233e2a7403693a70f461d0c294814302d602bc9d5c83b275324b44238194a74f2484473884102e5467e0388bdb0f0a467c3e381b7161605e41ed916ca74b15a41c380730ca64ba60b991e70f4d48760468bd900e22f6c5ee87c70b5e1e145ea925311ba24e449b87fd0d9615a41c388e511ce24843d388df125a22ac3278bd7243a194c5e7863d25de0f1c97481c7038213cc090810f0b720614238854f03654ba60468bd9070e4ba29d1c17925794e7e3c287c70e9e4e7a9d0c7850f8e156c3a6939f8f462464496892b0fcd467e2d989bd0b96173c2d184f509de2f4c0608a9d179e1d3420a80af1d2a467c753539d87ae4bba9cdc34107214e662d8819aa5b7074496d5397828605aa3e9c14325411f463e987d10be1228e48e88a28d631adc358488f907a247444383ec909f223c42752e78b4a4b9a358c6b10be14e562d28b70a7271e9c48b9391927216bc49b87fea71f16cc905538b8ca64e2a99ec36b26794e2e90387a686fb0df45de5383815e) (ReplayFast.packedGroup 6 0x43c6f28429089610ac5e8928f096937961b085bf11c6241447088a311ba16ac2b78367177a1dc46f2863d08aa104c4ce85a7231a2f6a6f2d2670f7e1e0c3c888cb17ba15f436b87fc9afb077c03580630b7e237c4558bd706c224945e785bb038235f4214844508562f4406d84b1025a11d405284929afb077c03585bf11be22ac5eb8361124a2f3c47088a30ade0d9c5de87710f7618f422a8413133a169c6f28bda924b15bc33c8471124a15345ed87690f7d24b6031856f03be26e44de8143029605a436792d3177a16343b8838d0a5635f433a82fb251209745ee892d235535f65ed8bd70d8a1a948844b6f96de2f52440cbdd17b6232c97783511af91b4e36b83d710051b3e2b7814302964b2c950406b97a615740a6806b0da6048c09386cf066a2f542788880a44f48a493d46d380d62f4c0a6855d03be1b4c0408881979e105493d87359192207c0b646478b7e05fe47092c502d901ae5e9814d0aba13fc4dd89b700c61b4c09386cf066a2f540db84f109ea13ac5858bcf17ae2f442d8817900ce01ac20a842b08ee241c93d80ab117e231446491a3116622044658b05103e126c39a84552682191c0bf46cf97a605342ae81df11be238432e92c524f6145436784150e862f3c2ba867908de15343df836126811b4e0a6855d03be1b4c93d88bf0cba468c46f833517aa06dc8cf8b0a8da7104c20a86d3179d204e36a849a8da719e423646cf97a6077c209927b029e2ef41c6843504ba19e42e0c60d083d10d60f281e311fd05fe36986cf11a20d5c40b817f27310df68d5825c85cf01d4409882283bf170421a81df05ce12e41be47c3886611a2173c1df011a10d454e806d0f860b9c913808b018202bc6da5227953a01b427792fa8f87077c21a85c106fb1b249ac8bd483bf10d42e081df0ade071c1be84b916dd0df62e08435038e168c0468a9d00da077c2b792270f862f3c2b382e709d22f4405787e308260df49c5852685cf10d417352278b82077c8b8c56f16dd10d60468435179e01cc91384b9260645c29d3c5a30b9545c68b88071272f486c5ed5227a2e210d45e785c10d922f542679226a71720ec9b4c1432751489e8b885c10d922f540468435179e01cc9785171886a2f3c046807322e212e4913930389ea4bee5ea92f186e23c42913d171024610d45e7808d00e601c49815171886a2f3c2e081df0ade45c45b784cf17a945c68b88435179e159c046807300e217040ef856f244e04240908b6f17aa16fc47088a3258a4bc431e845b08ba10a4215841317a20df42c584b0a5e32f3c039856f0e5e1cb434792f10d8e18443dd852b06c24e5a1bec56f133a0df429352f180724b663098422a5971dc45de522780e6382a8b8c435179e2f5c2688435011a2f3c0398bd70ca2159c03885c103be15bc5b78bd50b7e238445192c508ba104c1e2816d0ee245c28c8c0350072149a21ac07117b610d48c884f32437494c5eb5191886a17040ef856f011a1b245ea91910ce6486c03c8feb1fca12f45e8843308d224547ba821f041a3ed47c5810b03fe1b9c8bc437d82861dc41be816aa4371b245ea808d25362f4425e8dd927163f728c8c5c123222f5a8ccc4d517ad46463648bd509aa3f928c6c6a50e2110d60388bdb0b82077c2b78435097213cc27384f117ae2f445ea84770d4a16fc46f920d115648e424884130fd21fb49b291858e8645c60a1852a886b17040ef856f00e22dbc0e085b922e219cc21a81210e5a1cbc34786c70c22184c3dc854d08d110d6339856f0a0a26f4238929b0a9e153421a8437269e1dc41e251718b82077c2b78b6f17aa01c45ed8bd709aa379636292fa96df168c2e349398f161ff2496c471253610a45e88477097a1b7c24d4927897e1a94248849b116622a2492c46d2536104c90d44198a0a106248ec37922e1246e2d592ca921f16c49134815863e2052485c5b92321241e27f918c91f716ac8c248f18f164da20bac4e502e923be2da8b6e91db16ac96c41db8c0e076a475c5ab25e11abe2fa86ae91cf0a7c06148db8422379246cc2d123310c460e7831084c707341314417880e105a28bc4ff0a2d12762d6849c8a2b13fc28a47ff8b5e1ffa0d0c5b1034106662d88198833f16c40cf48018b5e20023fec5af0ff920162d78804894716b425144a18b5a128224dc5ad0935127e2d6849e83bb07240ee483791ce20da419c8e710652136473884c919f249c4674813924e204a46bc927121d224e493889290bf249c42f48af920e22ba434c90710d120c648388309137247444d48cd923a246a43bc91d10ed227e496889e812724b404948ab925a22aa440c939119904e649c81389033220440c48d5910223ea44cc881113120a646d8828904b236c41248d3924a234a218c9250861204649288108e6f242c39b45d591de1752469c8eb0ba9234647885d4919f23b42ea458791b2161a466c8d50b0d227e46b85868a73233c29c489d91a614e244dc8cd0a7120de46885388863226c2184829913a10c240cc89f086104e641b8138812720a40494001903200022dec5ab0b7916fe2b183358b5616fa0a0c3350e7a050418b48038b5e200a8afc78722bd45762d8915c8ca716dc329528783764c22905c5b7241546ee0e991baa3630cec8d8447383a611ca8bac5b722e907be0e881ee83db07440f6441f881a)))) (q (q (ReplayFast.packedGroup 6 0xd3e2ba8679231a11ba189cbd917aa4ec40ef89b9137a050c9b68361029a052c5e98bbd0ade1b3c3b8858b0b1e14ac5b7807700fa0204086811923560d3c1d183130146007a5b7c14d17a6050c9698bd50b7e2384451936d02d20d842b1806b03be2dbc17d8bdb17ae1b143528ddca6db050c2b193b100d6077c2df814d029623845e98bbd114615bc969838d0ee214ac9b684130cea13cc27682fb179e46ac5e8825d0856018c22b536d97ae4db45ed53cd925e1f9a9e5c06302d94f2630b8422a76710547a647818b4a17323bdc7810bb61dea435c5730b9d0bae8a6886b05d54ec60358fe4a47748ec22b4af9919622fa47ec63704051ea6063849c80d701ac5ec83750f5121b62b48143029a2f4c2d38775137614b42b68413179e115c22e842b0c9a2f442768bd68f531ea4436806b17b215a49d984f109ea13ac5e78bd717a219342158af902e51ea60358bd906ea21b4088806b17b215a43d485c3036e13c427a84eb0b8a2c2c5e78bd717a205e423b842b11fa26dc5e989bb02de20e48d188b32732126c1e386cb0daa2f74913c7cf101526ee0a1814b25421dd45de49b7829a4d0420a922691fb2f5c5ed86c50d4a034c77447a990da01ac5ec8bd527621abe3f085bf11c24b1445188df115623744598569137626dc9a0816f17a6050c0a58149028a1ea42d38bbd17ae1dd427984ed0a5a2f3c5e8841300ce10ac8be847701561154248849b102e23f435753b180d62f645ed930717a62f542df88e1258a233446f88ab11ba16ac43681230ad205bc0a18149028a117e4598569137626dc3c3915f0f4e1d0c3a587450c7a117c5e780670c9a112c228864117ae232c276857b17a2124c248849b01561a2490bc81711a1117e2b684f30a562f5c22f921690db01ac5ec837510d94c5e2b5931690db4ec4436806b17b206dc5858569259605ca9d8c06b17b22f541ba8f1110db01ac5ec886d036e4ec458553c7a732483c4a093c58dae200a9d8d3c127614f0e41488d0a7834b2c9dec37526814ee62d293a98ae2171a965c17923b620e2436c06b17b20dd40ef93bd05f61be496593b917a62f542df88e1258a233446e85ab00c61f840358bd90ad203a4102816f02964ea44368bce9ae3112c465486d8f0e15a48af87a70bee112c46585011ae21d6c175881b10d94ef69dc8bd317aa4b2c0358bd917ae0dd49de53bf8c1a108a9dec5bf11c24b142b487a902dd4eee37d849a8f53169c2b4814302961ea45de8bcf0eea15b495053b980d62f645ea85bf276f23841ba92c526814ed62b4814d0e6a4c62965c06b17b20dd45ed806b17b24c1c5e993af25964ece7888bd4a59701ac5ec837525954ec69d78bd2a5972f6c0358bd9260e2f4c96593af8b4615ac2e352cb83be01ac5ed806317b24c1c5e98bd50b7e237446f88ab11c2233496582fb03824ea45e793af014a16fc47088cd11be22ac46e85ab0ad21e1c3d384510896232c2bd8492a75f22cc09680c701b62f4421593ad88ee12729d4c2fb11be22ac46e88b30ada19dc94d847108da2f44214841308ee12742499373818e4dca965cbdb17b22f542d5856917ae367c3c387a7119618f43268429179e15b490b47a9919a4b2c3d484130e8614b29c5c74d22bd4d66022861b03dd4c0e90383348f5319343d452fba346237419a52cb9146233432684550a6e1e9a944c569066922063e7880686fb2f4423b86d90935079623b849a80d7077c03581e511020df49448bd50b4606dc27886cf16162f3c49281790ace1dc40b68bbd10764a3e906922ca5130df444081270246079403585630b7e238445192c502da2dbe2b781df0286052c5de87710a56104c8848bcf2356117431e825c86fb22040f281df06c20e345de814b02d64b1447085bf17aa06dc2788b0b179e159c1be488180d615bc5b781e50ac616fc47092c502da01ac2df88e11146158c44081e50ade077c0a1814b0d9e2ef42c587710a56104c9448bcf08ae10a42158e0b17a204242585289810219e4238918d8a9a1efa440c06b03ca15bc1b08f1116dd079603581df110207945ea85a3036e13c45858bcf0ace0df449291718ee21da41e249258ade1eec4ce92a10cde35f21bec17903be0d841c6929f177907960358881024e0df408880630ade077c2dd85630b7e070447092c5125a05bc492867509e609741b38bbd0ee2079489487bf0b1e169c2a887830f222f6c0d98bdd078e4bba492c5630b7e238496288df125a05bc91c85bb0ade077c5eb8de5221213dc3dd863d0cde45c496985a7124945c62df88df24722f5c6f288e3120a15bc5ed86a50e121b2c1b38bbd2252162c25b854d0f7944a64ce92a102aa108a884c6790f7537963a1876916ea2f6a496c36102dd0df6031856f03be050c0a586cf25a62ef42d18771071a2f5429585bf0826237c4559239125a19d4279837c925b2f6c5eb86a5092216043f44881925a2f542b18880925b45c403549259afa2672440c1df124a0bec33a806b0b7607042dc85bf11ba22cc49688e1258a018c0b7836104ba37945e791ab11021114225912891030d842df88dd0b5615bc1b38bbd0ee226743df852b0b4e1e0c3c88339110137962b784710a9a1f026bec043084524965eb806b0b7607042dc85bf11ba22cc46f88ab125a238c48288e1258a018c0ef816f06c224945e78d7d058a) (ReplayFast.packedGroup 6 0x1fe2496c14d1d4e3a7471587510f3e2ef41a08e8e907b4f449a0437d97b6066c9b985c50b862f5c25c806b153a077c057883d17a626ec9698769133a104c02193ef107622d433787bb125a14c42b38bcf09c60df2337c6790cde108a41ec06b153a02bc0a6940b107a21240ca483d8aba4b14461892d107a1452a05c14d0aba01ac54e80af033612e40ef8679179e01bc20a93ef11e550263ea87f8a80f015404254058c9a4f72213c7c70f0a109aa01c6c501824fe635293f8a8030f8c9fd53ff810a4ff600781568f7b1dc41c687bca7f71f6c4044bdb97b62f5c35286c500d62a7406093f9815e3a8a9fbc8b910ad4fd63ea85a0a7e71e045de53b98f8e1ff23c0c37f02dd109e36a87fc833701ac54e9373084e066c9ca93af17a603040a680af0f01066e0358bd7153a4ee40cd53f18b4a171a9f7d20d115606349f6c58309254ee69b993b9084d4fae01d80baa7d348a40b553e39166499c24d93698b021ff20cdcbcf09be066a74bd1a324ce2de65bc92409c4b0dfc3a8814f264d1e065e9806b153a2f3c03784d3082a36f47128e93006a1082213c06b153a4dcc5ed8e97015e03049f18bdd0f02168c5e98e9b09a62f3c21393a117b11e065ed93731d2e01ac0608a9d26d22f3c03784d30f014da69f18bdd254a2f643c285af03be15c433b93a126d22f4a9f2c5f108fe1b8c25753698ad201ac54e80af27ca018c9e58bd50e8620ec9b492a0a7cf050c0ca53e588e211b4214843308262f442608d0b22fa22bc29c53a186ea4e829f1c06b153a02bc2d993e31d36162c26984c1179e05d45e8539f8ad24e7a9f1d2a517b24f5c2e3856b17a54e7e1bf939e8f032f3c2e38e0b0ad62f4c20a878122554f863e393df8f0a1ff274bc06b1d2d4f765ea91e725954f6e41c926727b30f5c3ff4e9797ae2a7426c8e96a7af05349eac37526093a5e5eb8bdb153a030436280af0d4a3a5a9e9c01502ad4f4640f8942a79f02748d353cb97aa4ec68f3915ea6e701ac0e353478f3e05ca98ec7850ffd4c5e36f88028fa71d0c3e944ad8d2e12b424152cb86ea4d1a91bc4330961462e1b3817297ab0dd40b94b0b8f0a4bba46cc42b0939233e32b88cf11ed1e0601c84208a53193498e419b953a0c1446c90d280d701ac25c8bd503361e0403581df0972066c2948bd50d922f4c5ed82fb16162f3c25d8bd110d62f6498c88bf234648dc098806327692c2e17d80810cee04cc098846d007e0254061452997b62f5403584b903361b245e981df17ae1b1426884bf0d4a2f3c5e88571010210cc94d846b0ce223fc0a680431e01066e5ea806b097206dc585819b0b4a4a945ec85c70ad64f045e9419b83be14a417d8bd5036e2c2c0bc806b09722f6c9b985a317a6066c98b8bd883372f540db8b0b0a522f6c9b985a317a605342ae858d03be0bec2d9806b097219d40cd872d0e5e1eec308868f0d8d14a65ea81b7161601ac0ef8bd709a212fc5e78bd10ae2020494d867917b215a429485a523162f4c4dd92cb08bd14a65ea806b17ae13445e784bf17a2077c2b88081253619e45ec863d036e2c2c5ed83750a514e5e4a0920f033d249649288bea6e701ac25c8bd5254a2f640ef82fb02f2171c2b58bd3262f4c649da9181117e018c8d1937303314a962b985c6a3172f540db93c1161546060a6918b26312f5603584b903be2f548c082fb099e12f45e78bd1010219dc94d846d0ada4a940998131007e036447f85d70c36080c12c52a580d62f542678bcf0972077c04091810cee11b425e8bd105f6070495280db090204b401f80c2a5130f6c93e5237818e036c585921b82f206628ccc185036546065ea919900d545c63f885a09bcb48740bc8b6f91ba24968d18198918b02042ba8679253521b632e88df24391abe549849a88b7105493d8491115e2312189c1f104b101ae9d8831309ea2f5c2788bcf08b62f6432684eb17a210ac2b3806b0d5e21b42d2892506fe2ef42928bd30ad61dd49059129133a2f742eb85d90c1a1b543768fe8924b01ac18993b109e22f3c27a8bd709d62f442b3845b17b2193443689250d5e05ba292c4150a4a49ea492c42b08ee20e441f88b3160a126c22a86d5082a2f745e9856b241521b69d8831308b613d45eb84f1179e2f6432684eb17a210ac23b8bdb0d4a1b643dfc49b0e121e7640e89088d5f13d49cb81430b4a05340a58bd3262e2ef222dd3b1062613d403592470d8a2f5c923923717b50c4e22d8bd506264a242b188e1258a117e1ba816e88b70c4c9d8806b03be117c031808117aa158c94488e111462f3c96288dd0b5605cc1bf8bbd10da2f6c9cb84ed17a210ac22d879d0f3e232c2be918088bf05345e981450292050c189806b08be1abc1ba8dd28d5f050c0a48145029a2f4c3df845f97aa4ec4189928911c24b1446688df115623742b185ab06c205cc357845f17b51efe03581691f951ea63c286cf8f8e1ffa189cbd50ac60c4c2df88e1258a4f2c5ea83130d9e2f4c5ec8563276216fc47092c5125a237c91c88dd116601ac0ef8b6f161637948b8856f0f522f6c2d389248f532f3c0c2921b0cea13b43df8bd10aa210ac23b87a90355486e3f0921a9bcb13cc5eb8de522114db60c281aaa31b4d943f34b6f8b7e23748d1919e8d9f2f642b185bf11c24b1449688df0cba077c28a927b0e86104c1a78415179d)) (q (ReplayFast.packedGroup 6 0x1cde4df92c1179913862708737274e27264e48c0ea74f456c46f865d2632077c1d98bc8a7174e2c60444e1a74e1384a42c14d22b6237c32e85150e86247c48d808d06c22f62a26d15b2807237c906942aa74f4884606538b98024e2c605536fa6de27261ba89c8a6df300ca328c0ea60b4dbc58b5181888a4e9c5f249c9829a4c1448d8c0486af01ac1ab9181076e27228f3c78507b64f1a4e4c1b9162227245ff8179257a2ff24e4c1b9162206ec551922117f615a40bc83750f0e4a7c5e189c907be51324e4c5691392479ca29518180d646041ab53db8daa3a92930c1790aba053439a8515117e23248d1884f24c206628c0c3b723014f56a22920f12820f643c593c4a787156422d5349a4422ab28c0c14d037206ec9a48b7396e646049b7516fa77a45bca22536fa7aa2c628c0d47f277924960bc918126324ed4075892496e71e6c5558b7326094d260dc81bb2692490453f8b190df2500a920c14d02f24dbc0c6924110894dbe0bc80af257a2aaa9a4c1bb0df24d24607940315514d2637c922118261b149b780c1286d4bce0a5837f123549960a5836712352f8e01e80ba96e70dd455449c986c20e249a449c5876e01aa4dfc36717990d5e03583b706ad1a8e0a6851489c348846034357a89201ac1ab86a309c22fec5fe88fb8f0e4cbc1d98bc289c301ac2708737980a4f5c60144e1a2b62384962926522b6237c32e88ab029a4c6458b81b51552138439b80af11f5231e30f88d28e6f160c5b946a380d61a8c368cbf717fa512491086cda8ca2ffa351c357289201ac4df8b13180a06d455289c9138a053427f94492442301c2d787c70f16144c5e2838b25e62f8c3a185150e6a22fc46188c700de019493388cb125e1ffc3fe87e506a21b4436686d50d461cdc9e152f3a8924f6a5f1c371011a2a949798839117e05b403793a717c54f6e3c587c727b605ba4dfc06b290e01ac910814d0c86237c906818f02fa05ec2c2814d0c86237c32e927b080e14543a188e1258a237493385ab09fe247c48d816d011a0d8401493a7290a01bc0328beb137e00043c587fd11961b4436a8818a90b2ab4a428a9ea90f053432188df0cba14543a1927b11c24b1446e85ab09fe06d448d816d123e0d840469221274e2c6c58694858f161114465435786ae5214a40c17929022fdaa42c14d108e30149ea8c02908f05340bc8643108e237a932d3bd181d0d5e035835717ee49f491083db17fd0d5ea24806b244249940a68c0712360d841ab548382f252061bb91a311ba190a932c179257a0f6493e8c0486af053427f85b1032e301c93e86431236247c1ab88dd11be238404688cb0cba4b1428a927b02da1d0c22293a724c951fe41c947da34626e2915c367245551ee2c585c6a8f307c412d547786ce05ba9b8c38726e1514e1b0838928a605caa3ac09904c951ce74b88dca8e3495441c546f807223faa36c4110b4151ae22187a4a5230f6c94854698dd212baa33d16b100551963c5939ca8c718f43875265961a2fa49328beaa8c318ac95652e38f8e4b8aa2fc551036550160379404a6934d24046545d8d3a0284132538ba2b62384466938aa483468c920545b90fe4a749078b79927a2de2338c03d03dd199633286710be1516640c8000a8af184434785f0a8ab481c8af545380da02329f9c0cb27e6127aa28c0cb01f5513e0658198a74f018c0b493a7069d51361ea9100a897087486354498aba158c5fb489991322192a23c551101151160bc9240a88705e49cc48d981962362a20d35b0dfa1252a1fc60b22ca50f62f18778a877185c20f54398cee13bc23854378d4a3a8aa1ac85b124550ce8c1921c8e771cec3bc5431886612baa17c8df231b483491c918ca85b160424a542b82f2063aa14c99b0b7d509e3c78740a84b00fc210542388560792436c86d0a29508602d8202a83f1e7c7e3541d8182506e0578e8e8c971e4432554198f9e505e3c88806a82b105493d5413815e3a4a367c78b0d9d504630d88fea81f22e4471540d897a0792a05c413069d4fce2c18198a7a310cc27e53a7882649ea9b9c68f0d854d1e2b593a6a46f016412b4bdd8ae213bc2e74a9da58e16fa0cdc06f17a901ae0358a9d03364c025edc0af27dd26e60bc89b897b319d43dd4bd7917224fc4014bd3807e108a5e8c49b15261ff25e7c81f126902fe04a80be977b15440d649bb89ca48da479c675071a1eea39ac7350a29077e0a787550a29066e0358a9d033612e40ef88f3179e01bc2b38bd7038e170c2e284e917a202bc3f18413082a2f4c4dd899d0ed21dd45ec8bbd06fe05ac41f883106f92f5e0cd806b038e170c54e88f3179e01bc25c856703be13a45e880af0fc6104c2e2841517a626741e2877117b21d0c9e549bd8826050c293445d8ace1d0c2968413268e1172479c1df033601ac27781c686fb033407d41df833612e40358a9d26e6170c2e28bdb06fa2f642b481df17a602bc4dd81951092212c90692c5115e26f45e884e3179e01bc47949bd8ad245f4209899d0eea4fca4dcc0c90331077e1be8bd90ad201ac54e80af029a065442488c324f6145420a8743179e066c9b984e317a211dc0a6806b153a02bc060837d17b22f6c2e184b903be1f3c3fc869f032a24b624a87d1915e212a0efcbd717ba2f4436a8ea503be26e44de892d0ce219943e886ed0d1e) (q (ReplayFast.packedGroup 6 0x533ca198389184e30fc17c856306c2487447092c502e6534420080631f6a391407894b5156553461c4943306c2158c61f921d11c24b140b78173004a0be420080a5243a237c45588dd184e18f461f89e90b5608146a094d111962acc310804f09ae196447a88f70862224c20b917ca9a34e2c279803f11fe184c39754cfa8660e241db936f18861d2c3a2878713d2279c2b183610c82133c19a88dd11be238445592c51393133c2b185ab1e2205bc012844b00ce1144465857b0a06124c24886a11392234290fc7db243d53360408130a997077432c94c991aa2192a63c185035d531662387870da63132a61c5430a9e11baa60d36f188152fe3a19207a2be481c32140d98876036425854bd897a2c82a5dd2c5253a05cc1af831380c60c4aa5cc35f0c7a0c4aa5bc5e70ef94e2e040938aa8b31884a2c52ef8f164bba0c0c18102c606b2918c75524614c8e3569322a96b13cc09954b387ba06baa58c16325a94c8e3d193230fd94ec62b493b102dd52be1ea9496a86750cca56c401290952ae464881f277952a632c8075104a23e2a53c7db25ae2022a52c4ab09f9528e25e94a188ee127a319c4010c65527e3a19326a93b05e42b4814b07aa49a2a1cc5712871526e36a8802a8ef032416a80fca7774834995481389a211dc215881288b7134423b93bb08b518ce1c4838f286618cca3b9485188152660578e16a92f05342ae949582f249a2a49c6d9196d5246a4685cb290f1504957c543255d18cea438632a91f15c42788470a91b163c2c683e1177a522e1f08808a91316bc2d68adca90f50cca42c14b1e0d52062a088088c6718cca3bd43322fd51562b884f10b9d46063a68ff6a2ff05347834633876e0e24a408c3f28ee4b14466856918864b2c8bf91810c9a22a42c68c2724ce15c4a2a86a50b9e31147f884e307be45d434788090c661bc2a40d477258a0e242b482f917ba309c0cd8ab309ea173c2a192d5164605e45ea8063026204cc06380a528ff0664429920d032145fe3268c2716e615c42d285cf18861a948bf54558f0e5152a3bc93d10aa0e24a3b83b7188a1e1ca2a8c42a8ef0f7c3ed880925ae467c591546b919a1e9a8bfc4b909c613c4618917f1565066e2b4819aa30315a48c08b731566066c61354558f8e4f6257cc42b15f148ae0a7922aa8a7179c361544989061682a19c38902b51f663ec880ea27b44f4878832320794e9e35687e8a71719dc279846ca3034a1c58191809cd709a413a8e6aa69304ec0b351fb800647ea94ac041180318640f748798c9a21e23d2cc0102dd145e27f8517117e232432e88cb103e24640b8844b0f4949a694a939896ff010c47f452f90062dfc3d3451789fe14bc28b926902e220e440f88cb124651aa934c44508a2232c48b87a48c5f1e2c4019269066918b6317862d0aa54c162b18cc2853b185414e52c98c7a096214ec29d03dd49069649152a30330fc3268c26a2df21048fc4edd8ea22aea460c7c711821ffa76ad3030f4513862b484e09b7700141324d0b89d21732146c28d10852dce2b885ca939302ac40b48e58866139423846d18ac250ca270c74f28aa48721abc06b06ae13845fc86d1076e2ff40dd8aa311ca15542b3856917c22fec06084ef015e27245e1815b02960d9c2008e20939319cc1c5926d0f7615343b78471124b51bc23448e583722c440bc81bb11f62f0c4728bfb06ea249495e8bfe924b2c44551892516222a8c1ef91750dd2038c1ea80c91da92496a3f945291cb2a8c06088e491f70d9c94f48e58ae602bc2d889c113860e2c3258bff0f8e1e2c1ec944510aa483c4a088050d961b7c5f684e90b8e162c25784290866226c5f084d31a151b465fc944917ee520458886d1036a2a8c4728bfb06ea23ec9a58bc291f70dd4551921d11c24b140609453283523964728bc313921cd2472c76b07164602368cbfd0da223ec5fd4735829651da32fc0af082a3a52270c06b09c206e40dd83570cbe0edc39a47638d961ca239bd29902d91cd603587370b5e15740a684ff124a15cc47287430a2a22fc5b98a7f0f161d8c39a88cb011a018c037842928722c325b9c14d0aba145474b88be924b0534982916f02f24af460748e5829a03049208b1914fe48ac0578b0907161eec33a8673011a022c1b8806d1b751cde5b989250ae61cdc472838b0e863b7458d896d12de192a76ed26126911cde0a692210e6e304a5b9c14d16e524966088b1715520f7c8ba86e901c60f540648edc91cb15742b9838b0f764de433a8673011a2fac1b889b68cbf06e40dd8aa7162a197c1db8c0a8cbf49843a181790aba24944728c09178e15cc1c59379257a30320b0c65f26b9056e0b0800702b54dbe1b092f1829a246a8c0c7bb0cea02344e2c06d09ae4bc2270c9c509c1300696288e122b5272696288e109ae0cd2270c35700d61384a248c01230230142d7878b139205349b7816d2682018c1b0836706e22f2c04682f90cea1eec1a4825ca6df13fc41c883b258a232c32e88e1085249ec19a8413097211045f492c18aea19cc2345181a8924dbca2491809b8f01bc6e35181a90a4602915c755245546063e3851307662f12600cc0118164e2c3e38513178e0e2c0a6915b11be197428a874324f6238496288dd0b5e13fc3c5891f1236232c0b6918101191386a24835709c201aa4dfc6310405) (ReplayFast.packedGroup 6 0x14ac2388c3b1022104c25c80ab22f92726069819e937351cc90e490b878e49f2176c8cd258a0bb21aec1cb039e0d72468c6a50d522f2a320c641139120de2b688e4903305e41ea9399234623743e9864300011f4e31985a30ad60272223c57b093911062b4816e87fb15a4a0242ed8ad20bb48af43fb8b02126a176c7d302dd08d639e80cf8c221de203dc99d00f64a8204ec4010b9501fe950899d027e01ee021815680a70f64a33944480a313cc33b847080030e241c78c490f0e15a4319836100a22ad4000807f185215b404e82d5188e19dc03d883902e6018c02988e51865014e06683c7098211dc067887f06be0abca5088bd10b6014a067c0cd241e20744dc849f164a1b7c1f08c4c813b00041fd83fc80ff00041c48051156a0e3c624856900de2f5441c807ba346014e4dc844080030e240288ab5071e31243c38569019e10046978d31000230a40378bd51baa20e4126823b04a6232c7d38f7f1f9e10ac15782ad088e30cc7e88eb709563f32000c401019e0e240288ab5071e31243c3856913e627bc31983610002014c0c18eb70362106c03f94c31baa093c0768fa680a710041b08389071e31242b4878700a2033c000818113e627bc0298dd5049a08ec03f807b1f4e3dfc00f82a3013a3e4a029c43f019e10046988d2f0712014455a838f18921e1c2b48361040a01a4029835f1efe21fc118823d046a20dc7b58fcf1f4e18842fd82d52995014e1c480510802033c0f88063156a02bc71c80c1012a0bb405e8fa7007a0b5407b82af04b2311c7e687191fa1000621f8d311a5e2ad44f889ed164a03244dc8eb710aa038c962929d113612640b7817306be0d6c029813700d207dc40c8001011e029c06e8e39000602f2332c639040512d62d687870ad210ac037819b19e24ae2240d167051a06cc485859d087612c2146c54f02ca12c4240801e81a312d4259854f0b3a06ca067c40107120f544688b2480a30e244f989ef051a034402883d5164a06d406b405181a2033c14682f707120e3c62487870ad227c44f989ef06c2081420080d71f4e34bc6988b250cca0d7c7bf887f046208f411d920f106e3dac7e78dd5033e014401385fb03ba188422580d310322192332c2af055a3f4475b819f0956215c61988b908ee4dba068c0cf07120e3c62483dd01a20f7c62640d1964a0f1c06887c7076e312a068c7fb01a22504907944481a331343c394c525522012067c38901a2033c220c3dd1649033e06883c70802033c17b838f071231243c3856906c21104098824704a652ec42a944288830f1c3c38361018e067c42a885b253a250c1af82af08811126349848288831e1c1e383df10063132068c401051a0e244f989ef01ae2c941ea80cf07120e3c62487870ad20d84068816f1072468c92a819f055a0d7a068c36107120e3c62485690f0e033c20086331a6234bc7e680e913e627bc1028179028a05249cc8855258a4a7444d817306be0d6c214804f0892018c15782a3185201d47e88f930ada11c4410869b0cca21bc3988310819f0bdc1c4838f1892033c200813301a23eaa067c28d071227cc4f780cf078e0f5459281b529624b548ea8182819f0bdc1c4838f18921e1c2b48361040a033c1fec3fd1f6903466918d250f0e15a4031825301022f547d68c291072111c46540cf81d227c44f68d6d21923e9c6b781b5022a040c5928dff1da205e406880cf24d24e640a4814510aa204444d8821089201d2146c40105190ad6132869b0d2a1caa146c07d0042001417b8389071e31243c385690c6614341028b77007a02e401f8bc5056a04c40638eb9059a311c9c58c29051a12ec61980db08822c9469b8dd71a660f542248df688831e1c2b4844f08822f546738ce525710a367b7827704d23f7c1468f969d73373c7d58f651f52113c30384171132077215ac0b9178a00fc01e803b00fa0014001810729820ad42b684f30a4e311c2d386a9059a494215acbc5185213dc7c38259040618dc75e85e104ca3ae415a8dcf08a23ea275ccdc308a23ae215ac2a7056a3e7275ecebd1f5a0ad47f44f87847a1c7c38c8fb11f0e3abc13b8ebe9f0f0ad41568f869f633ad47bc82c31f6153065e28c4909ce13b46148c470c9a1aa41668faf1f5a182436185e10cf52dde00280030f0e15a41b081290266031c5bb8b2501ce0f5427384ed033e30a462388550c9a51aa5bbc129018e04cc3c3856906c2036c619847726de22dc46692c502de050ca60856d08362ddc29554c18b5a1e1c2b48c2908560fd444d88d11a5d52d61eb86aea86700ec01f85268d5f1b7c21584770d5e20129b7c4b9093e127436c842b188e13cc61440d78302035a189c63d06254aa636f84ed18652a76304825881af035c0c147d7a91a522c967852725421f5c20e8778830706040d881af02ca060a468c3d7294e313203bc07d00ee007a14ec03d053918cea198633071223441b0838f189230f41db9307189527a604a80e093cf2a749a048d1a8660e24468838f298123461b092f10ac648741c494330f0e0edc62189e913ce4dbc2b1836111ba237c47088cd258a4aa48af92cb0e8a1d2c31f817302de009491c88ab0b561a9426a84790f93124420b889111a61f243f444798af611dc23c88cb11a2013c414536f8ac6190c47088cd22be4b2c1c4943326de0edc62187870e96))))) (q (q (q (ReplayFast.packedGroup 6 0x28c41a789a8a9b7059c2a954d99dee0c8c77754d7882a284aa6aca3d082a2972a69c385088153468ea86bf0d22201aa67d20d24724d943f5445b8856159c20a814d24f6149445f88b308b51f0e27287c2a997168c293528b8aba4a2a93fc17924fd4c962b180cb09964c92674cd4719d1531630988fea9872e645c9874d173553062da85b90006001407354bf97e21b7c60854bd991e1b7c637542187ce5082a02c5b9280952ee19883b099d701640414ce999d233aaa55d4c90cad52061f891ff100551ce2ec81ea9b57183c6b0c03d03d5343602c812a9a03358468082711a193586137827b1ac1352667d8d4904e6354a6c4cd6b04f236326b9c7330621071608481c49acb09ec6d54d5b9af2344c1358d648d03182c3404d518c1e092c01b81ea847f08fca234cf3904a218a674cce919e608746a84ce9843e33a224dc4770f8e126a675cd4b19d608946b94d59966610545974ce9845633a26a6c63703f9351e31881fc80b7016c0fd4cef9b12351c6778d6b041208846ac4d479b1208146a58d4d041e089c6a3944719d133be1028207043608746ad944719dd35661028d891ab2511c675546780b207faa28c05903f5511e02c863103fd2c1e1eb83d5160d50866a285b30b7207024dcc55f137150160e08d44a4ff1f1c93f4d09846e016431b81fe99ff33fc1558d089fd31e147f453e38e02187c32c53d98a462dfa9b7c55706694c9619a9281033d46ee31b91ba9b134c946c48d6b043e3532992d3251ae6088c6a55325843608a46a8531f843e08946fe53038aea0222957c02b22994aa621584c309394a6e36c84c9093d494639e8316835306a40d184048faf00cc08087d6a41f0c9c18e9014a3b7476c193831d2049476e817832121bd325625e84cf1929475634786bea1c33c1c7ba83271f9541862b785a70ed22672820c4c128a1409e6428b3525c20f8ca2350118c1218443dc50098abe0cd27f4c55f0856130c36f833527c623727e8c05b13fd3f3e298833525024e6224dc4c90daa25043fe85330a6e0cd4a07849a928324fc4a088b91336126c298833497af1b54409878b17ad0a1e34a8615050e1b0a7e6c285007a030a7d8c1f307ae41727d4d31f14993e9e98f8a529bdb15a40a694ab0a29378e48288e29bc3002400b80c29adb35b410f8213045637826b6cd6d044a08346f64d6d9ada378a7cec105023e12c27c9c0190016030a7c3c83511d13dfe30c81e89e7700f40f34f358c660e5a786c001072d3b4682a9061064a3c626fcd0bd218e0c7c18e831b21ba3ccc94a90208ee7169c3b98df913393af6808904104da407a72ace55208209e480f4eb986463d7a75bd0211cae09e48214dff86363dd26fbd09b219a09a4136826b206e448c14e8e909baf4c0c3d34d6f83e6418a6b6c2191ff534de0f98f7c9a67090c0f34d3182f250ac8ed88449a5f42f4814827721f1348e6918d2f217209a48124d2f84da09c480a4d25802a057a691d08b20f609dc8044ce7812e50cc05d4b219642339c813832b1e19339e19483271e752c868708f35065a408a4fac9f51c9a09a47374a038ab64c924fac26f04d640524f8ce6120f609d480449738c2a07a24b8c03b02bd239605a819291af18dca1048198b4e1adc3b987f88fa719dc472464187c2035a1c4c4d5066901f62bd889a80031f4c000864311c24b1403e838911ae158c1c78ab917aa23349658787080216ac31988190ada190455848198fa600041b0807d0712235c1c78ab90c8623842b1878710322a04200863305da169c55d948d273a2af246bc07d080202bc1da80c11c8900fe01f87d7812a02f239dc56309ba01bc19a92c717a9107647c865880fb100446b88190fa60004319838f07120d8403e8783083a0f843eb89f713ea1cea3ebc78700f91cee06b891b02864abc3eb441d8f0e2ca203ec8d705ee1f4c0008563103216ac319838f07120d8403e8b29240e190c48d88dd11be23840a188ab119a4b143d38bd500c61cec2b682ed07ea107239dcb1f0c83112c4f8441d8bee18f43a1897112e62ca42c685a729022cac29587450826190458f929b164252f423b917d09220294352813309e62c9a03ec8d705ee1f4c0008633071e0e241f0818125aa150c2a88165259e10746738b77140601f46788259040627fc2eb873b2542010c4ce4cf1808201142934ce7a91a235a672c5e50bd21bc220ec8d7291a235c1f092cf03021f4c0008633071e0e245bb8a0319ca182c20e899c99cb18cc1f092cf071e0e246728043133a1ceca454ce587c21f5a5bbc5df001217bc0ab87792541280e0c080d702ae10344fb94bf0a5927fe10187970c6e203a46bc2f710321f4c000838f07120d8446b8b2918ae06d4321878b11ba495493383dd07ae0d7c40182af1f4d27b603e8259007a04ca46bc7d30002158c3198361040a27b448d88d717aa4b14470864291af03a428680250f0e158c2d58361240e190c0a288dd11be238492a9267119a0d743d385f713fe226c2048621009e112c03a88211046209c218881111ae23540be847d0cb2227c21387cb0eb527fe2be93d893db1e1c3e980010ac620642d5863307120d841028b2d036a481c48d8643028a1d0c0a1814911be238445588cd258a1e9c0b989ed13e3350444d49ed80c618f44ff8a0301d210a4027844b185e01d42b6929b1042) (ReplayFast.packedGroup 6 0x153440354238976508aae2c4770fa2124aae1c2e307e557061c29268ab7f13c436455bd848e46f276ac5611da91c3e387879d094156ee1e782d326254d569aa8922a3b3149c8ec92a0a9e7034ca7955b989e61cbaa3fc0cb28fd06760bc819c903b2074445557b8ac2487446e88e923464954446836f2af556de27a85ceab6b02bc4969222aaf71e1c1e5957aa75b12f49d655a188ee5682ad9c4771fa9478e14291e2ab63184c20f55af81a61272ad6c4e9275d56ae3548e40ab5315c427185c6ab4f0b241f5519da33a1e8a34ec69d0905569617483f2a2fb13048be55a38d962032ad0c4c10939125eac4849691b3134c23b88d8ab3f19343de559d8d4a1aa4555559b8bae1bc2966c56b2599566629b81e4ab2f15c421984e308d556561c29310ab27112c44d45258c9a5054292865d0a6e246495a55918ad650ccaaf551387b6544a9efc6d5294222f445c885b127e06642c293de924b138c2198571124a490aac7c63d00c6490a384cc5d18d2193423b87089fbf221c1f84fdd9fbe554c7ee558d8d42485a7eac4d901621aa424a4aff9faa17047ee489f8dd213a46858aff0b8d14d629a889eab1701bc6e0558988261d0ca77558788261242ac2cc6d0c9a316aac1c7872b030dbc3d1557f8c1219ea5d7c2cf05a62ebaabec74d0fcd55ee0cf835f2a3b0ab41f8531185a24c42a89d1a324ce544aa35c7870ad2220c4439255119a4b141ad915f064a05ba481c64d09a21c3a21dc4bf01a65472030c43b00c11efe04084708e131c243df89030a6e51aaabcc5df0bde1de2a1ec5d7287955de2ee85ed0ef155d610184390c6e12daab9c63903fd55462eb9550aae317942f687992a0d55be2ee85e50cf518b6316867aa0df179420785e9082241baab6cd571a3e0c846c2556ba4ce200a232c46508c60974a08c045282144b6326912c8843108420f91ab0072183412e55698e2a201aab3c04103d955960209536aac746aca77556183f607f402e8638aabf15ac96693c92995472693386d2886f10dc8e454538bb6514aaaec25d04aa18c48b2552b87be54ac2e5555b80da193c9ee5559aab2184c2d087df0d7d4efe23193be866704fc1998316a637156c98d55598c261a4c35f55578d4a4452aaac6c51fe1554e304867b2aa3178435f554f8d5a3032aa6c5d90bce1de2aa5d53d019d3f1e02a80829bbb37747e355498c320a446b04ddd9e0205a46ee552784ae549c12e554786363ce2aa2cff51f6a1c047f555438a7a1682aa0c73d2a5154fe30886130a5954f62ed85e70d7d250623b84bd0dbe2504401553b819a5282a9cc4bd066954de30a81eea4c70f64931553585fa1012314c61903d917561ad835f062218a42ea4b7990aa2de2414c17308a63f0a20ec829083954ce1ef9174a46f48dc12e553184d23dd2a97c6b30be148de91b8084aa5b1ab40588494a7a311bc9e8846caa5715049fd4b7f8c262dfaa94c6190ef11f6630891d50fb21afa9c6c37f2719549e02c8202aa4b07647ba54b78bb252daa91c56902e61e9c031863d04b510662b68418aa431d3c3f3551f8db254743ce870ca9030b4c3c286d707a25202a8ec6d929414cc699883eeaa37000c00280dca48715c42719242a62303241e79311033d546623b80cb0332545e9fb849c85cb0b9416f808ca6cf0fc49b3835aaa2b468c9339514a4c705bc93488390b0a498a9c8c78507a60fc498988830b0a4e42a8ac3d32a274c74a88c5852731543e2b4950d870a1e9a974c56925d124264508908aa172c6c5fa80cb15595426a84874f0e9a3062a84cc210ea231eaa83c40f0a0e154aa82c6a90e1902de05b80b9003d10d621a825caa07435438f90d8808f09242318046a1573a9c1918e86a107441488a848f1d1d3af675e908304ee09a48555083a1ae09c4841550192e607a430c87f890e313fc44f45d590e217524cac995132e007aa7fc795062d53f6352864d09a211dc21587bea99b13cca6654fb8b5e499c465857d263953b627585c90a7e150c25894a78b3a06aa9b8c56926e14f2e2b493caa7bb15a49ee45258ab214920cec3cf03394c7e1c794eca60b088c98f46d38f161b4a64ac4d519294b2e1f194a697ab15a498247bd8ad24b2a281c56917a910c62b787bc8273140c09c4409881210c2414c40910513f3604c8fcc9a6700dc69954f98ae64de20efc55d03bd05d62db817483b707240ed54cb8ad6532aa48c1b929214a561a69294a9ef16949524315862a46a2a7ac36f24090fee36a83fb100151360a8944ca55b1e5c3ca92ad2506202a8e4c505239112b62d0809f0959249e23b8926a9e711dc954467d881a103c2f285dd0ada19f2a78c5630aba29324f5d4f113d61d344fe54f18ea21d3c52d54ef8ad6168c4ce5001882217a420785e509d653ba6f3c40d081e17942ee857109e219f6234846b010219f246dc8db1bce08641129000908321043f654ef8dde12baa71cb211e8a0c6c78a506f8dde12da81fc24303d538360638063025135b636c86df14ed236e706906f041640fa10ecd6d29c6236c7ff821d1be553b617c867504b50eb61d685a0a9d753a484a827720f953a613482712185388e0578e22945312f42678a28a9cb13b4a7254e79ce23a2c1368e62a9cb10442079468a9c735b4700901b0416413a960c40d081e4b02a70c2451b55537e2b78526a9bb)) (q (ReplayFast.packedGroup 6 0x2e463c893790f7219d41c8434f80c60d3a26dc37111e1130e26d84c318c1136e26d8b90972f0dc45cb556b80da55aaac2c6a70fd155ae1b88172aa27004c00c840f01ba12c2a82c6670f7551e633b9478a8db12f4acc5271a4e20cd2331c6690cc5478e01e91e28cc7198c2f854698a0e51b29efd56b11b94f1e809904304e6395a26ec67708d1026e26e806f01354ca60a1949ea64f224c47b52e989964fca170c2e12a0914a60378528a563468ca27515b89da51a2706c11d02361cba693c17925620cd2261c4db09852e462648c5a82c305848ad4aff877a01aa4f6d16b03412166af588dc904712f4a50940f06691c268d4928286e71e1c1b98708886b002400d815682e357bc21a882326121694581885902e22e44693864d15fe27b45bc4aff89a231f420a845b15fe13ac6394d278ad231dc7068c8a972305e46338c610f0a319caef93c682e34f7c4118859086a0eec2d895ef086a4c242b486c909d615ac2d2845917222c0c0b88c172b0a31cc1bf814b0f0a05bcae992e882e316c4af78435261215a436484eb0ad6169422c8b91097210ac693864d02e2544c61141718ad205c2693c56902f216c46458c1d0f0a0dfc0a5816f264e20e441d87431196483403f93291a4d05c61bf814b02de05c4ae9c0632bb12e465ce8b971722544e3c29604a7bf208c36484eb0972216421a85a516064c24af78c6718c2316c06993de90b310d42d28b03261205e4af787cf241657a49a385cd0a820f1c275880727321b2c42988570cba22e42b48859284631a40a6941490b3318421d8c5a9047208c42c4e0d882a053493d9513117d21662b481792bde10d442c8c850776306c1bf814b07b649a242cd5ef24fa4bccae983db1845208eb04856902f257bc4118859290631d40a68415282a241c45f88c9014a02d48d1881f00d606640b682ef1c1921662b481792bde10d4b058a1b142e574c60d837f029605bc934883f103e57641e38b051246018c8df8c7f0c9a134442c92b4ac1710d4af7864324fa4bcc47083c7119a574c4ee89e1237e567c60e51bf8f9e20649564823ac1257bc8df882318be31d4040814d2bb24ef2411c2050ad205e4af780e90c8623748d18199018e582ca6683750c86238496288df11564bc448d817318ee28345088149028a012c26a80751042208c4088893015611ec24984950bfe105ab05c64311c24b149de8c5ca37f15a4af784352906317c04091bf18360dfc0a595d902dd46fe0408569237e050c22f95d982f220e441d91a3241a06640c680c7014a5762243c48710e158263cd83992bb9581e44d88e0ac0b134440986d508ee10ac45b8bd10afa226a950d2a10a5a15b48d552ada55a2022261c4c318d9580e1bf8387170558067ba82071f1550363c3836f281957fe215857d113957f692795fbabe60fb2afcc13f2bef01040af55939a8a1682abfc65322cb55fc8b287f8a86b09ec7d7540da2c650d495a53c98a4e4f2495050098856402446e88b328194e4e3c29392aa2b01040f3470f88561314387516d870a15942d887852a2a0f4c8b6891710724e642be87a723d6564c42a55f59bbe3dd41058f8aabe722149069364abe30dbca4053098b4a4c22af7c79b070a574c1ca8fcaabdb1dd496655e9a416150496755e78e864b32af2c2ad1f15533617d94ccab7705e4add55d3877610d299bc58d101121f61ed81a0862b201c18a92828e130f5499b46858c2618444ce437787aa21f41bb417182e21a149a6443586ea10d2292c03b02b110d638494f52906320cae98c7b029a10d464481790ad24d04292883918ca468c4598b030332162c0639177087631c2ae9d4f50e1210d46449483190605e436484eb18e210ec0698fdd917a216c0cc44358e1253d4a418c8302f215a427a86c918f605349c68c211fba4d040b68361070e018c5cd82fb086a04cc63280a52ba53f760bc88391076468c9068199031a031c05280b5025e0bd403549ed919a1ef2384c179262a0dd4af495e513da53d4af386a528aa15a43cd8c5d0c9a13447ee84eb18d21b6438455eb916610eaaf4c17913da53d4af3931518ed579e9a395e5a9ea520c4f68c7f0d4a3fc436281790ad223ec1dc8c1a9a6f1b2ca1149ed82f253d44f684f50d9234dc9eb92bd18f934de27a86c902f256dc3ed8bdd1fca15044048807078e1ba49cc88530cba4c6462e84bb18d127b60bc94830ad253d447d8c1b13da12e469b942d877201aa69bc0b50d5a578c17287d1285927b6a7a948306ea4c1c63a8179257a32142b488fb18361e1c69b8b9505f60f541bb8855119a4b1494e87a702e60d7c31e806303e204cc098825913da02540f080c28f7f15342a086770f7d34de28285b729ea520c3c383750f3608149d2839918be15b410295611a6d578e35682e52bc34c843f455df87b6319aaa9cff12aa63faaaeec3751f95576e3a1852aabb304a405a82ef00d5575e34f94e704e609e483e4435810219dc9c582fb086914962688524abab0fbc9c0d3810321574e20a8906aba30b441698aeeab9f0f2c9895473ab623fc25dbc87510361d6a486c8d312190b9605a819085af0b945db82d718150a1601e8099050a51cc13255cd83e63e2aaa7c6a52a9d572e1f28fd2ab930b7c1f95589a86602f23f2c4912b121f92937c2d324de4e62ae3c89f0dd213a42c5858d095e) (q (ReplayFast.packedGroup 6 0x2acc1c58a890f761dac9ce8ae4951303945618e1915660e2c5448ae10ce619d433081fd173e022c54b81f306e237ba544c8b715be158c0728ac324422b9c544921c9c330d9c45b934b15bd22de0728ac3116e0edc57248b781ca2b0c45b8d3715660394561924715ca056c1b3814b246a2a8c0608e19016a18cc710523581ca0ed45614e19952e2acc55180c1016a1ab40ec8e2712e638626cac3d9270934de07283b3158522de9108ae7037222da585c375256925664ac83f707ea431a4acd10107fe4332072c95901ca598256bc36307d92b3e3218a89a39223724aec3e323f9256e2b0921d11d222344ab495981ca599c573489f8ac22c2a072c89f15c2039456f88bd8ac60db4b2b921c913f227c544956915c6039456f88eb11d222344ad489f913e53d4571489f81ca065c1f396590dd2038c56b87c981a6070c76140e581ca2b9444f8ae70f9222de9d18a88913f227c3e48a8929ea2b8c3c893fb2c260f1c0bc916310ae22e445b926f15c122de2b985cf1a9e585438a87191a6d039645b87c915120394add8ae0916f0d8cb2740e58f922a249ca8acf01ca2b9c44f924715c605e48b6489f8f92595454440e58b4a1f24544895d12b2227c56b83cf01a6039457187678ece53da072d395159e169444f8ad708561f2454485b10aca1e1c45b88bd0b0615ec07248bda72a2b3c2d2889f15ae10ac3e48a89093a12e4b2a85cc916f16c445b88bd1136216ca7647c98f922b94b318ae306de0f9c1de8aa3018202d41dd83951d1d1f26b318ae30f0e599457392351106221c45988cd258a543c281863d00c61f2457085b307c64fec8ba85410aa2153436586e907924b8456b8d952846170c2388acea46b598c4adcae312af0dbc91a47c9acc62b8c3c3836f12ae256cb3592b5159e59a44418885110e48344559239258a5944572856922be543cb1d85030e961d1431e863f0292018c9218ad70d4a11e425f87c8aca315a439a8ab32ca20f0c05a8aa2acd7248c4469669acc62b8c1b7928490f30b4c43c5663aad22b9cb31966795ca59963e3924cacc755a4b30cae707762accb2fc379029659763c583cd2bf9596e02f81feaad31e44a0047678f9e1e44ab487670ff134de69b8acea4030f241f49201139159663c896129a6f34dc397565791d2223494255118dae5442926c36d249949c61bc856324e20fb269bc4e90e5234dc56b565587ce594e0cb81bcab5f211445995aeaca306540a5964f87762acab26c3632625592e8c893c8ac93168c8c8955eac8f18243dd56458f2220323aec6030eb92e7e5cf807300da2b3a44ac2670d851d7628791cb112a1d723acc50f239622543ac5643823e03027b9c321064a3dca131c28f067e07a2048c0910d16098a302c20103fe01742a941dd801a0014043402d8c0a0cb401681dc99e700a46798074ac8300fc3eb846aac7f3f4c1fb8fb4ac7b0f4c487563b86da05bab1cc1b728a94ea627893a89703159c5c056378d4a1f1c40988b524721fa29f4d3e90aed58d68d18179289d571696694ef0286104cae28194abd713acaf54fcf81a60f3c0d08fcf2a2d58ce1fa8394ac6358c4193832121c558c67a3831b1e7958be78383211f7d0cf619e914e8f57182c3d58778ac5b003c00a80e0ac571b2ca504cf399e6076a6ebc5611bad58a690688df0b7d33a6674956083db46e40f6860f08dd589e2b08de4960706dc5814f87a2a63e1c07e5213a4264b3288ec3e3030a4fec8ba8551279e06ca704c3ff219a419c1098211040e447470490372acf00dc8b8c60f03d92066285850502bd1c0e3fb91708e030aa485446ff8e02435437f90d28e031c0c38091348ecb169c40c87650ff10d361a69566ac4b17d431184530e0a1962b11c4cb0b7d054e0a992cca8bf0154042800501c136561f181850fb6365489293fb13ff12b4a2f468793fe3f440b281b2811f023c3438264894322cc93384a0ab0315a4ac055e78286579aa82c7930f1e17c49089504a8db499c45986df28da1ff2a6fc77f29be1de21a2c3450c5140b680b902d04263ff2787cf0f064a40cab10c3e706de4562b0fc78b06bd4d6e23b84c1019a127c99cd33926b558762d387cf0ff1586e7af9119064e411ab0cc13d02ad585e28285090efd4da61e893c4a50b0f249424f0d9e1a0e52250c4a1093e14dc9b456158f22465c435858d0e3a201aaf5c0db282a06dc2c5858f096206ae2a781aaa9db15fc0d040e581ca0682549c8031526128a9f9c4cb27e657aaa20d4ed033d3f7623b84c1019602bc0bc81991fba214c42b88ab10625102832c3d703e64192b09c7db100d584627a886aa6af0ba49ab9154ac1f0534487560d86c60fa29f9c8b323464fcaa76c85725f622e429884a09e6b3cd41ca5415836e53b23dfc4f30f7d15de2ac941488f315dc23c534fa6a24d3a176c37505d9145e2b3851699cf14146734b7780362dda3c0c5690f0137e618c8df88d5f12ec357428d8f1652d20b1c163051926de2ae89b68fc712ec3f1445b897e116ab05c67908dd4ba639e877e9fbb032c7ee849e901f132c99285bf078e237440791a311661b2c97456098cea1f02a88d1a324ce544440055ef8f8e0d8c9265291a3464a42af5c8dd0b7d4a0694085be973f2a5c0378b9eabbf18443bf55d98f8e1fa2ae9c74323f156662858509062d0fee401853707f5) (ReplayFast.packedGroup 6 0x3e646e68f770f3e188cb57865b15ca38c47c7c8f71de600f4b5e4f85ad663d8c2fa8f950bfe008c21f8815040a1a7c13396991f1a5a5c01e969b1f3e19c43078f990e0e1e7c2e888f7112635cc77996bf1b9a0204b4e4d73805e472a40ac815068e00bc77945f5ad663d8c133861b008a24540f78f851f2235cc6e682330bea3dda6b9cf851ae63e427c2d6b31ec60114133861b067e07ba6b9d6b31ec6099c30d91c11fdd008eb598f6300465aea2fac3371f09008e7f396b31ec6507c1228f99045e3ddc3118d730bea0904102869f00453e161a98f8e80473734228802908263e441338815207e3e7c7c2879f0082008c32d8e3111ee5af644996be902b0d1c1a488151de5507eb598f6304ce24547ca941f1f3236acb5a541fad663d8c133941f2a9301041a381e6a83f35cc6e696b31ec6099c48a8f9508a200a47f38ef3283e5ad27c2cef31f0a3732a0fc9151f2a17fc01e954903ce20567cf850f23960cdc19f8f8f102a3e427f3cd731b9a5acc7b1869f04ce5a64b4b803d283e079c1a3833f1fcd507e13396b31ec61a7cb4c9697007a3e34b4d8f9f0bfa35cc6e682052d7a47041a3860f0c363e647ca84510e0e5afc44b88f91d66507c2e856bf8052114420b850d02be00548f456bdad663d8c6b98dcd1de60094b5dd1ab1f29009613396b31ec61a7cb4c9697007a3e34b4d8f9f0bfa009444b88f91d663e127cbc60f0ce13ace102823104923ddc7cc862308a21c1c32c4025804a099cb598f630d3e5a64b4b803d2d363e7c2fe91cb08a23e641248f849ae75acc7b1869f04ce00dc6a88f990bea35ccb4c8f8d2d2e3e5c1198f77055a3accb5cc101017d3e5e13380372d363e7cb4c96971aa23e6448a81e71f2a0c6419b8347067e3e3c7798f910e6600bc3cf8759089a3e5cb5bc1192d3935ceb598f6304ce00dc3bf82430c363e546b996b5891e38c26b9c1171ae5477602b80829ae7077405d4137826e35ca04ac09523b95ace1388fa0a07f099c7bf92950c3230043388045006e5accb4c8241207e3772b59ce172d2e36d412081691c6d5ac63548658ad5b143c7ed56a7849a0e6a81fc2732d591dfe01b903e8be7179c3bf402384ce4a548e083470be618540114fef82d23bca7f3cef31f0b05a47c8402384ce386401180411fde079c102822f2d5e09cc7f396a71f0a188c026865b11f220940588074ad5f3e6cb56c48f1f295aae3f9954d0d8d5aa612087baad4f3f9c2288fd69fdf099cb53804123820d1c307861503ce09047f756a78082099c1398f9f23820d1c30781e71f320904a0fc79f1f213fbe7f7941f1fcd5a967fb8feb0f3e3f2ab51ce451f6a09ac7d056a18bce1b1a28cd1c106925a6c3bf94df0a3233c2b4fc26701815a76133969901825a5ab4dc34918015a66b4c827904e63e32b4ccf9b04d63ebab4bce331c8209b4718537785c64dda958c0cb02f202b416e80fd256220aab4ac0ad1d1d57061e795c0a8f7221c4ab543186f24d2a44cc57109c651eca1846078c0e105c44c81da917f22fc2bb552d88ee54b299fc791267d5a4e009801901c123063a6878511815a469b287feacc30b2cb304b7b86de0f241688b7aad1f053493d568d8b4e4b4c3b490610ff2010c96c568b838205c2b44c3e32bd15a1e9ef8642917f22fc4599422ad0b0f1cb41c79127f55a060dd9196acff06ec9a348b191621fa224bc84b109e22bc49a87e90fda160424b567d85ca16149d353cd89724eba07bc8c30b0a4f32079c14b06f203cc0ca8849241a4b14442816b01ee0fca079c0f501e659ee1f9936102d558d62c28190a08302bcb1a882b208159e60578e2aacef00cc042800d017906360a6818caceb15cc0dc85ceace706e49c75671815e45f222ec45d028605b2a36c7c728d959be2d385a0acdb1b7c7fa566b819a1282b34c143265551fe0bc80af28fd599eb1a8844acc702b40c85661815a03fa9c8c3d112811a661c2939089071a642414fdfa58a3f7a419c8331115595e30687b8acab153423553398aea11c299bc4ab0de50d3630c834ca4971e4499b9196893b11dc99c849c8b631e14401452f87a21b7c3c2852e80fb215c45c88550b6210ac069807d094545ae1ed924b22d6510ab28c14d00e64fa2b27c76b11e549ce9398642a6ff238499dd2c50e6949de1e683f11106499c92f96152a12593c58b878b110a483492e858524ee4cecafe937f1621593e1e683f11106499c92f96152a121e2c44388cd110a19745bd8b1329022c549ca8b0d0aca560c3a183bb16124d74afe8b1102864b32b0acb192a1305e4ae754b3878e4fea803c31b21ed1beea5990068923075c0ea83b088ab124437d845495db0b4457654eda9662ca2803d007165552cea598b690eaa2d52a59c74f0ea22d5a803c74d16453b7613990069be337c476e8a88a73b54246468c790eaa307a76ec74d1db94c9e36b86df17dd49be0578e14a46b159cb1d457f8e6a052c41c883b119648342bf818e9c33091496d4d378dc650c2573c36324092b9601285f708a2143c20b93270cb5098e120826295c70a3c69946018c0209ec9574ae1837252ca56fc81f17011d9e2d28766958722cc93381e50a6e1ff2559c6ad0d4a2fe2544c0e515862a245718d3715660edc572877b06d21d3c79a9118952f0f5c8804a89916e2b7c2b180e515864884573878b1c32)))) (q (q (ReplayFast.packedGroup 6 0x17d2757c4e318163f745f94e3f8ae24e3c1f38e3f0bea51543628aa72b3a3fc271fc0e9260138f60ad8f069c5f38bc71dd301153d38be7178b0d1c622fa4af58bdf29222fac96f85cf09ea2f9436286f30daa38d635291449c634b7c9c74e2f9c5e2f9c923961117d2494c5f24e2f9c5e16942d18be927ae2f82717d28717ca38bca958bea9c5f05e48f3449989324c9c36c8c0c9c2706e41db8b189bb7159c91d968e9bb306dcb0846af8f160f5c3574dd398162ff45f4845b17e517fe1bc85fe9ba305e4b33932a9b9f06f41f383568c2f15cc5b884ef0ce649b42d187bb0a9a185a6e6c56725c9241e20a855d02f2053422d890717e202bc2758aa8879f0f3ca4b4dcb815e384a6e4c68f2b364dca6e1ccf1180136ae3e786530b4a4e3c5b9854111021c648b24d7386ea2c5a686cb15162e19345864bc3a0be3b5c15c90928c2f11a499c861728dd2b962a6878f27c9272600e800b02ae557a48ad1f3273123e68c1922291eb45a41d8473d9ffa0c8482a433d8e7a0cf245dc7930cc21f02449c3491efd20ae3c9878f0e5e515c3964815a52e05b2408c2fd036a10123cfc03527fd1d763ba961c8eb342fc151905c8eaf004c00e81672a0d1c1682f821f20951a2e1ea89c88cb71e44b229461101119661ea93848cab10543f1461b806a05722ffc14f27d117d65ee8b710b460d5a2cfc5630e6906c62b1956a830706c40d785510b3e522a02dc1fd00b607ec2f28003030515e60a585788ba72efc4db8bc28af305345e14539815e4eac5c0450182f24a7a24ec7db030a4474a5d448586861fe220ec06b057e0eec187cb1923ee2ff215fd347270e4eba12fc6df117d073627793ae828f0334215849c82731d8494140fda58e58ea05fc2d1012b1b7c9ad404b8ace10ac2bf402f868257b2012c68f0e2e1b0a011c60d17a50086b598f7500423f6c017802304da5acc7da804504ce186c0f78337122a09cc11780250096590c71b8e3506a638ba025cfc31f720d4c7c0402584ce245411782450c3601140f78337004a3eec7e283531f0500961338915045e186c3bf804503de0cdc18c82052d3647041398705004a10742428ef11f123dec22985d111ea21bc09b4025840a012c6e980251ba1012eb1288f510de012c1a98ef9026e3f22025cfb702d23bda017c021004609cc13696b304ce3dd40178e3b11762452017c33f0ce246f430d8f6c8043008c139826d2d66099c010802f1eea0cfc0258e331f2e3eb2025c33f048238648de8e3e805f5acc7ba802f0042008c139826d04ce012c7d68e3f1f8a02548e083470bb646f41178f83229e0d4c7dd40959f8a05a477f404b805e008c139826d04ce183c8e0804b1c6e05a470b404b84ce183c8e08dab048a3e940b48ef4805f0084011827304da099c280802f1b9e36d4a708dda805f099c6a88fad1c7e045cb4f402586a61072010d6b31eea00842268451087e008c1398025005e36d471e8243024a022a017d69f022e047c6ec402580421134228802304e609b434f8e331b9e5adc7d54021804609cc13696b304ce00840128f651c6600f48de969b06320d1c19f8fb31dea00bc7d240258042008c0128500805f1e7c017402584be09cc345826d039a099c012804b1c720fdc17f8301012a38bc31182b90576384c0858db50052086407e409580b6384c1608e430c6e1c7468681fe80970adc15f82bd1c5e390c8dd8e12804b099c0608267007a07ac2eb8105023e030c00681ff09123e0415c8eba8043008c13996b304ce009401080290096107404a8e2d1b92045c05f82b91d5d0256025841d04e609b412182b90271012e139826d1eca373c119830f05723de2012c02304e609b4b5982670096174c31180951eca38cc7bc803d046208ccb4d8fa51b9e3ecc012831906560c7c3388ef5028e3e8a04ac04b0c46174c01182732d66099c20e8095048208bc7be8e2f007a5a6c7c4802506320cac18f86711de23dec0a3c5db229d0256b59802304e6099c71684892c863dba025c2050bfe008c139826d2d66099c0258147012a3d94719830f1ef200f409c82312d363e947d9879f15ca196c77a88f7068e5af204ac04b028e008c13982670a0208bc71780951d611406b598f7480970814011827304da5acc13382b90a0223e44128539083a012c03a80e90af208bc0608e2c8af303047174539804609b47da4501840a17fc133865b0a023d947198f79007a08c4b4d8fa50f3e3eca280cf75090b09041178f7d1c5e1e7c01e969b1f11107620e8dcb045e372220ec23704863d82187c2671eca38cc75a80372d71051e102802304e61a2c13681cd2d66097c15c82bb01fa04e47da82431ee904e61338dc91b9e36d46e18095807a025207ec5ff080e01342fa88f511ee23e44698811112620942808489082e01d418787890d5212142ae814701fa20ac41888b30272127c2bc841d0a7117d62ff96b0845b235432c402f805e17fc6b9875d0eb2225c35385d311f21952012c79f0bfe08b435686a90eae470c2e8402380463e442fa8f950bfe5acc7b1869f04ce0cfc40a8247048209246e696991f1a3e6401296971f1e3aca40ac33f237a5ad2011c5f51f2a17fc011843f2d663d8c1338e31102a079c02080371de605a46e64e31840a17d47ca85ff004610fcb598f630d3e099c40a8f85207e3864571822f1f3e) (q (ReplayFast.packedGroup 6 0x10fc0f193090c422c5c58a8d0d0aca1e1c3248b1b0b5e12142e684eb2c0a2c3a324d2470b4a11ec7f546218c42491c9848c09090a16949a385cd120e2fea310c48502e24d1c3c38375274a3f2c319808c8afb2f5c5f8457b8f0e0dbc95a89170933499c9b441e380ca0edc242924700d6078c24c82bf077615ea24cc4990afa1884554940d154d188674b836d120515f66088aad07fa30322bdcf352c423f2a24ccb1b1ae62a7c53f41e3890a10fc92385a5241617342a08dab11023fac0f18d0d00d64c341828ec31f6a03241698aa683c7482c2a088810b4a1734af4930d073e078a23dc7cf2afd11066068bf505a6193424c870e86f715e40ad8f46861f052c187434f84124302187c78506f657f216bc0cd1c29078e2d285cd1f423b0c16082a71fea1c747da415389be131455495eb17e1035e1e8887880d31b5c37c87fb00d201ac1e882d301ae06dc0d38305224a4cdc86440d79f6a0c14af581130de63f82034c5a50372173499b8ff480cb054c06b806516320b5c0348485181e05c43c38375274a02340f186331f95078e9a380d780ca2c6406b815305ae06ec607806b061e458c2b585a305da21520a9c0651b91035e03281bf00d3019416b8bdf181d019603283c500d2301416b8c0f0f0e01945e58e2517fa026e0dc934680d301949328bca80cb019403481b7036a3014035809b00ca01a40da83c900d5026e1b6927280d301944ea89d100d2035c1e38441180a190c46e88e924aa223404d806b06da0fc41f18c130f165a1c157961e80d30d3c4ea89d1000600141d9806b06da078c602806902a60d0c69541e3876601ac1b685630c86237447088e924aa2334962888d02e6018c1e483f11b9e0b141678c0f011a1e1c3de81e3297111069a3834e88531e1c3de8d710a050d3e5fe84ff0aba05340348c050c864bc448f886d11be0d841ba808d0e86197460791092d1e10545f4409b93aa27441ee80d680d30194af5848517e610ac2d6844080cb01946078429180a158c555864311be238432e92c5036202341c6806917fa0534b4786a31b9a05b42098743069e2fa2034c065181e10a4034836d1c7d01a63b88c051556190c47092c5036202341c68563013644245f44065885230142b185ab1556274c4e7878706ea1cec5f4857d17fa15b48a984d72482237446f8dd71e223b540a188ab00d201943a1852b082602bcb388145092615ec23d9459119515f62148c05093b0dd49784443a8220962214caab06320b5c60783751ec601ac221888708524a14605444185ae303c1ba85690f0e2274465881f122e4d04220915f2bce2ff2214c31915563d8c03582d7181e0dd4221893d0ad21e1c214849d0afa188444e8adf17d115f62d785ad1826571c5f9449d85ae303c1ba857d24ba304c1f1849d1b1d188622188ad05ae303c2b487870ae213bc3108839119613fc0e68bfc8c430dd42b4937102e6023403187d30cee3bcc236444385ae303c1ba92c517024d045f48bfd0ae2168c176442995560b5c60783750ad210a4221893d258a2e049b8817317d202340319438888710a418c8aab1ec601ac2218be90c42018c03694390119188618c8aab1ec601ac2218be909de15c421482d7181e0dd42b489d3139e47ac9ee93cb107618f42fb86210cba11a4209890d18260f8c24e8e2e88870b5c60783750ad2274c4e78b8100de10ac216883b27ba4f2c5f9865d0c92110c48695c71825243692e87cb0f9a5a3c486875a9ec70b5c60783750f0e06e424293a5011a00047e548f991f2454a77fc0af22a6460c0ca4ef397e63b5e20996709d6b0b449a94eb38f164e42757c36f2a11372658c948318092f7e5558b1917be3abc5e54bdf9d662c645ef92f318092f7e555814b1d6a37245ef8be89d672c64aca8aaa9d5f565471fc3b300d5240e41c8b808a2f1d4428b479d885612ec16986d912061e740f24dd3a8b6587a6e7cdcf0f2252cc6e7879105ae301493e94011631373e60982d7180a17d61b692b685af17d416b4be58ae658222facbe5037206ec58c8dcf15564ebc6e98dc917d217d47574dc982f2461c6e64be59d6a15cc6e442d780d60db46e982d71f9638bc0db8b1902f22f94a4b926917fa159c2d193a917d138bea0e8aaa85af38fc1c6808d1d6638bc962888717ca0fc49bb82d71bb22aaa759c3e7061e585415f82d69c7f0f9c1e24e2f9ba638bc0db8aab17ca0fb471dc885241a48ca717cdd3246a12126e9c143029605345e58bfd17cf1dc496643fba4ce22cc36a84cd07f52f962b98be717ca3726b089455268e173c2758dd297cf0f1cb418c1317ce0f6c58c4be7878e5a0c6098eb503720f440354be5836e06ec58c83cb00d52f7e03583570bea3abc9d74a9f962a0ba493b45358b0a488a213c7c70f0a12fc23b84270daa2f4429a893a890b38fc54f848517cd2a7e71f934717c238bc0358385029a4e347e58f0706822efa242ce3f090a2f94b088e3a890b38fc2428be90d4a1be4aaa44859c7e38bc035924717ce0e142d286f9153e05c458695eb17be1b64a408beb0f9e4d1c7e58ff51e6a37242424a9f8df201ac54f80c11d65200698588009c7f38fc5b94eb3815e0ba41828e329c7f38fc2d28eb328aa3ad606092ff15553ace37c85a524a53ac61c293069c7f2f74a2a8eb09c5f38fc7174eb181824bfc55345f587ce) (ReplayFast.packedGroup 6 0x532c94a94ee95bf10349d794d71d251376206840f0ae213bc26e4aab819a36c2554c06f155215d45044aa9881a103c031806f2c1628224d2c06f00da2692553c575081a002c207926d0ce60e3c8ee846e954701bc51c4aa1871617a42f286f90daa1bb427e913a953f10340a1814d137e2972408c3e110210f661ec8b21063e0c8c7874a9b99ca5062549c6df071524864909019201a09ac7284a7fa5f6510a524c3271f6d2656206800b003a0064009898320c22652523c0cb1b95291620a814d1ea1290e3aa922e948313bc9604a0b8b4a27962b9938893af13cc96049d5881a29748308a7c939f10345349061149925fe0398e0492db1d0c1b094f892b71034005801d299653bc3b881568717256c2d9896d14920e2c52289278ae61e963c8896e8717249c4bf838b14160e144b68a4912b61f6c4a685a50b461e9452349278ad20e2c505838512b60f2c493949492db256c1c58a0b139e20e44b68a45124e534a4b6c9d512fe25b4523838b141610348308a41077627940a8963c93ab256c4b68a4713a716944e849cf92b625b452385a5139e25fc4e8c7d51299273e8d1838b14160f4ca21496d8716599450545138aba144a4adc38b1416290c2b1895b1492273c4b68a46939f256c524838b1416290c2b1864326ea23844bf92c50faa25342d38a4113830534b1d495b94860e2c50589c112b629124e1c3c924e52706521956912fe158c90e88df241a10340bc942b245a050c0a689e5148226fe2b787710a5525bea00875692db0f34977494d8b720614a34438b87160edc523438b929a0e2c1ba8a44929b253447088cd071629144b6874f076627924a6c38b148a25344758a4292db0e2c522894d1486158473c494d924e0e2c522840d0f0e0dd44a6949f29dd25361c58a4506ea1e969838a4087b32c84a71831d064240ca125c24b2acd0e2e1c58a410f4a290c2b983b313ca48ac523967312fe48841ec93848f4b0e2c1d989e51482155c0a783670f490e2e20690610ade291c4a6838b0ee253bc9bc8a431492253e2b19464929b253c521840d20c2291c2b7894c929f1034005801d02ae532a4a6c9e5081a002c00e81572bb620024a0c3db24fd249e2068143029a532c52043d987b229222cbc5970b22154a490c92104ea09bc83f49219ce609a4732490d9c9e398c1388e8a920f2daca3f8cbe9207076480b45018ad20dfc28048c1851e224a456c5a7133922761db83b50d89220635c952e90f315cc3dc481f8856105449348018c86052ca174345848e0d123acc759056e0a94825479d9ce2393c1348e628f2f0dd44604767869218a2313c36702963be20e5c1cb0c4e46da324d1db1e85016e04683dd0c9206d402d95cc8c9302341b881d3036a4b2c1ee92d713ae3ec41ff81d3011a06d4a0083dd13ae10141d983d71c11188610d90528ba70aa4887457d84aa26fc12e444186da4a1216bc2d31001054e17d86750e5d035e3c583d7128101a6032802f03c606dc92384852bd64b9c2d2968905ae38c403583c900d2172425c815301ae30343ce8bf481af4c9c06b85b117de107649f837b9172508a0a9cc110afa3022034c1b71c6201acb4481850faa491c24295eb25ce16942d9853b0a8616849b68475018e0dec6088c0902a601a21bdc441264e57c45f7842b1525078e017806506f638c403581e306f61074b4486210ba62ab2310c62122c2150c9c74621890a0f1c310441d80d65a24554836d090a2e0441c92670b4a0b5c608841d079a200c68594be86f7078c0dc806b06da19241dd837a8c931f5432481e3037201ac1b685a50b6615ac1dd8ce7072a506a324c1e3037201ac1b685a50b66253c4a68aa90ba62ab43e7818507c6500440585410a8e1e5c3ca83bb0d2e17c43b9837a8ba70f3418785d28c430b442bd441d86da302460882e9079a188216bc78b0f0e30420f1d4f7083a138c92381b9272a078c5508aa700d60c1416986d921b6257437941e380d6030432481e3181a2fbc8fe80af034e0b5a324c36d079a1d9c1f88ad705d219223b3c36d110622144439267241a22ac962925d268216143b383fb17f23b5c830476797da59a496941e385d202bc0f1441d883a15e63ea968c883b491c0dc806b06da10740388767218e0e342bc815b1e651d9e92394f7037201ac1b688791546270c4e08be105d2159c5c08bf91072207c3b384e924ce2ffc5f685af0f1657fc92e4879a48e06e4035836d26824b1444382d112ba0eec5568a9b079a2b5a20ec2c5248e06e4035841d116e157448e85d387762a6a20ed247037201c4162806b06da030420e8567123a0eec2e9441d97c21574057891d1d1e0e345df402f80ca0edc017841d00d61c3e1b695ba883b00bc032806b083a2b9c324c3bb178d1076035836d00ca16949c482bf0ae610741bdc39506f518861f89361170115ee037856706da3f7c0b943fb85d20f341fd934283c70c1473e402f805e078c70981bc805f01942d2802f27522c32017c1e3037601ac1b68065087e15ec58d87cf0c9200bc58b968d0c4100be58a843f00d60db42d2879b0f0e4ad4326847b124244448f28395277a00bc588464980ca078c0dd857b163625bc4b68767057e2c5c58887871c4a1074584457b80d60db42bd8b15057e18864db8b108af70f342bd8b1729ee13ac5eb8b0e83c701942d28485248e))) (q (ReplayFast.packedGroup 6 0x12f422a88590b7d11561c5840d001617a400e85e51322115491086ed1332126c36a8997132a4184265c159029a3d7222ac9910716132c4cc86d908a9132e4c884bd093624da22ac38b0b6e1e4425e900912f615d43ab437d81f6093c1c589d714520df422a84cb2cb213e636f899889970e2c12780fb13ae28a41be965913ae132c2af953911ba22cca79445588aa40244eb96590997273451e445593ae11521bec9d714520e2c365837d08ab40244bd437d93ae28a41c585e90bca0df491086f686fb1b2c804847713ae270c50440fb849e0e2c4d6837d01f6033422a86cb0716132ca50940f2c4511562658455132e59644e68a7c88ab27dc5b79659133103ee22a80130032037c4d685bb0716103420784fd09f215d4339846f00c603343f084cb208226542ab8335015e23a441a80fa89fb103426592c109fa032c76f8ebb081a41842dd81c324422734a6a44fd8fc210340058019132a25ec20a80bd282511561c589ad099616ec206840f09fa27f440787e1136a032c4c88979132a2a6c174845526de26644bd88e30daa15d4234890528c526d62dd84fd0026006406f838b136a26b2407c5bb09fa004c00c80df071626b426585e90bba1afc52a87910fb603347718a93101e2642549ca7b264a4fcc1e395a294f71a944cb4a558bba17a435f85bb09fa004c00c80df0716132c53d92fd1dce032c4c849fd8b7613f4009801901be0e2c4d684cb244226d40658991154226624dac4cb1dcd0df6127837d136a0edc1c589ad099616fc47092c50766167c4fe437d849e55a44da838b135a132c2dd840d0016103c00c8a551446418450980bd0aae02bc19a88df11d222ac41a967129ae28242ba8a930ce611bc031837c9527289c1c585e90bca13f43768a1d0daa3a6252ac24f2ad20e2c4d685bb001617a400c85e5017a2a4c27e86ed153e132c52a4a9f8016006405e84cb14ee02bc36c8e989527093c54f840d20c226b4ab489b50716132c2078a9313aa4dbc46f88e9115620d4b3894d50aea19cc23780631d692a4e12789ad0716132c2df88dd152659aa54fc24f2ad226d41c58eb314f929ee53e8aa114e929e6168935a94e719e40414a55815e1b7c74c4a35aad2289a4dac7e10bba17a44da86bf0b7613f41c589ad099610340058019225644e405e89c5891e3a6a4dac9b5071626b4ab484cb0b7e23744e2946d144d27161c589ad099655a42df88e1258a1034207856313ee0db44e28b8102e626cc51e80630cea15d423749f7899616fca3688dc936b0e2c4d684cb0b7e238496288df11560ecca9683b50b3e26d24d6c38b097a26b491089690b7e23741db946d12c9273606986df07b651024d6c38b12a626b44a484bd139311dc4e1c1791f9d26b61c5956912d23acc4a94963879a4c5a49cc6d512711946328934c926f1e2c4bc8991132a0f3436a93df26dd2366b328a5a899b052c54f8a04849f0e2c23b824f0bca004c2668a63097a16fc46e91a3116623643458993040624dc06394c707ba0f8c5108eb314f524de20692a9253628d453984f327163e040f989ac91b30e2c12784cd14c612f42df88dd234623640da868b132523661c5824f099a298c25e85bf11d2223447092c514420db42cf83c913ee569c1dc89cc901b0db44e144cd899a28840dd880d14e6379c51a845b268e2952406c1bb09ea2f749a38a3509762032266c40d081e133453984f511b229542ae814d126e12ec51a857109ba11ac4d68063070205ac41d920d0cba0654245968e926f236452a814d001600740ac84f5081a103c4068efd146a06dc2b884dd08d6264c4d6806302f20e0449b48d989ea4eba406c40d0016007452a8159029a4eca266c40d0df2379c51a845b14aa532ca77834b1391093e206800b081e00644b1880d11b228846098a7305d2133405e8c05015e15c4719836d1c6e0e64126824f08dd133646c81bd12c628841c5880d182629cc17484cd001617a400c85dd017a02bc60285711a16170c4e88a790d7e50da685c40d0016103c0098e7708d611a41288082980b258c057800b003202f41c5880d182629cc2668013146a021427d8c049827258c005801900262c6405e8a35010a303e057958a91b3004c00c80e10716258c4068c0f181a264c0bc819910ae22e460989631632236451a4c139fba29ca607c0c70196264c606c18515c120364b1838b019a006400980e1181e264c1c5880d14c60e2c4b184cb0b7e2374459962a901b061460681c707ba06cc2a8880d14f6304636f83d71db53036a638ec107c63032607c96314c60e2c5b7c4cb019605e45b785be981b1b7c53d4c0b8e9a2932604c95f0016004c04284f9146230160378dbc979715b42d3840d001600745e58526955701bc0578aaa97fb002c0098085003a4d1c0ac8bfd151248fc5164bfd881a053477d8e17082a02bc4aa4bfb951228b4037904097eb053477d4bf394a61d3453a4bf18e9a28e25f7ca7d14e229743c38375097a1d3476a4be992c2379c52f4b19881a002c20780130ae213742778b1897c3078412c4bcb979626725efc41514991156264936f11c2228c46f88ab0abe10ac23b841508aa40225ebc40d00160074a6594ef17971dd40ab4bc7836e4d1ca6a4bbfa0863a8c13790ac9643032c776492d88ee12ec17280b512592c66041846a8d9313d40db86c8961f) (q (ReplayFast.packedGroup 6 0x2bc1db89970d7e29ec3bb874d1d41062e0a688be81fb1e6c005801901ca379c4a480bd015e3a92072c571081a002c207801301c903ee365953309f103965ee84dd09de11ac0dd808281af0e2c12780e501ae03ec07e922113320794520849b12f60edc4cb87c712b6260c36f9423116a22ac23b85ad082a22fc438818b0925079607d80e5049e03f49108999071617a42f289910dda1b544c885e90bba0edc26540fd81ca03ec12780d7071617a42f281e501fa1bb44cc81e513221b5422a44cb8d7e29ec8a24455801600744ad84cb13050796206800b003a29044bd81e509ea4ebc4c1815914890796520800b003202f40de8bfc81f7093c06b85730b6603ec0f284550f4a289a22ac1e501ae093c1c5922102f20edc22a8a41093628f4215951912d213360dd961088ab093c91081e501ae03941c5800b003a006400984552d02037c4b4895b019613340ac8eac88ab29f453b840d0bd217742d186bf0d4a3f744b481bb28aa53547eb41e581ae0394127838b0bd200642f280130ff611540f2849b0ab2037c2c385c309fa1bb436f80d31dc913f6127845503ca161c27e85590016004c06b80850b860e2c24d85e504064c7c70587c5134a01cc4aa47c5934a252a2c3c0190ab2004c07280df0ff60e2c36f838b0b0e034c76045878bd2179437b455981ae093c0f287fb071617a42f281bb2c221bb4b3644fd81ae079427e85378376515227ec0d708aa16942ee85e9049e290435f87fb0bca1bb4072838b0016006400980df017a13f429b86d5148e258229bc40d1fda3f642478e4289fb15cc206800b081e004c2e184fc893715cc206800b081e004c25c886b0376126c27ec46914e611aa24dc4c1097625520f2c0d701f6093c1c581e5097e12ec50e8a411411079607d80d708aa168c50984ff02f20e2c2d685a514461f1c23b8587118621c449d88b5049e079450e8a411412535c2ac968e83cb1b540f285372771115622a80fb049e035c2b9838b0b8e13f4509849b09ea13c450e845b1411126e22a84fd071603ec4a980cb0026039400c80df01ae093c206849b14822824a6b8ee089fb093c4ad80d689371fec1c585e90bca287437686d51dd5115612780d701ca0e2c00c80132d02037c4ad849b116e032c005801908a9126e06b824f0026039400c968101be0e2c0a6800b003a256c0ac80d31d59115605e926e87f716cc20885070b4a4fd207ec24f0bd217943c886f12c2503ee1c580d307960f9c127817922c6214c42d920d128603f492f818f01f6133207ec24f01ae15cc2d980e501fa1e9400c801301ce0e2c2f485e50dee0f946088a7c81fb004c2f2801901ca039c127838b081a002c2f4801d20c20eec0af80fb0dee0f946088ea913aa054450240fb81ae16cc493824e81af039406b824f01f629c407e83c72442286c4c5817906da480a07ec0d7049e03ecb418a7081f7035c07d80e52746262a07dc0d701ca093c4e78a69131605e4286840d29e2053407d9399270a525c429885513e60d8432e92c50ed65a3c0b6806317be0dc4a6e40fb87b6262a072c0d701f6039407e83e7049e071c1fd96652ad229c21fdc95f0016007400c89cf0a1a05340ac80bd2931039607e80fb049e0e2c005801d12b605641fd80e508aa126cab48a768937002c00c8a41017a55a420694d5099a388a22ac0e512b60db422a8a53268220e4933925f13a629d222ac36d0f16256c2d6800b0032004c52080bd010a11546718a2c88ab0db43c585ad09fe15749a0883924ce232c92f842b13a628e2072c95b01ca25841b68a41136e25521fdc24f12b603f407d838b2ad20fec36a837d01ca0f343c5836d107a200a1fdc95b12d2297417484cd0aba0e261b68bc086fb0db41fd40fd81f6093c07e837d12a6002c00e801912b60564509814d017a59e21bec0190026038460640fd81ae286c1da80fc851b002c00c80bc81fb035c127922114e20f7407d895f0716002c2f480190bca272c05d80ad01fa46641468a5f0dda4f6a146c55101ae257c127838b154e28c42638c0881fb5a4c07dc0d7049e0e2c2f485e5002603ec07e8a1b07ba488453886f704061b7c1eb906513520e3c87f8367076627ca07ec0fd146a06dc92385dd0bd2376435f838b081a1794a4886ed14ee29f4a2a8bc70db21a9489740fd9bb20e2c2f485e50ff61bb46ec828d0dbe03f2146c4b9097e59d450e40fd836e491c2ee85e91bb21afc07e84f12cea44dc50e86a5144503f620683d701fa0a343e287c7129a288c2d183dd14b6105488d40fd941228cc51c83dd0d4a447a07dc24f071617a42f280fb0ff60df407e8dd90dda1b7c005801d12b605649238f03029a236207ec38b049e035c07e80fa86fb0e2c12780d701f606dc07ec78b079a0db407e9665139d03f69a089b7107228c493389d72936297a07dc0fb2ad2093a07dc0d7049e0e2c2f485e50bba29c46ec81b714ee1bb49238a7d0d7e1b6471a40d7849e0e2c07d837d01ae0e2422a84bd2ad2275c51e855f066a133407e4455aad20e2445e8a76871306141c5847708aa55a453b8a27036a0f740d780c70ac64a6ca07838888ab002c00e9569144e06d41ee82fd076610141da8157071e27642668ef5058e26ca06bc0d707150df6127837d093613f41c584bd08aa48844e48a1c89fb0e2c25e84550936273453b449b8716) (ReplayFast.packedGroup 6 0x3966058a6881bf37b49038a4c819700bc06b879b0bda177406587772cfe17b401785dd01ae1e6c065840d0eee532c0a185a30ad603841c580df031603942e340fd8f8e45aa072c5bb01c205e401780d7071613ec6e8879b0b5a2fa44b2842712d1037e20694cb028603949d784b908ee37444aa842b01a6545c34540cb805e038406b879b0716032c0728de701be25940728fdd14e9037e1c580d701c200bc06580fd0026065c00c879b01ca379c06f85dd0e9a05dca9991d516424b0c4b0417781ae038406581970f3615c42d985ed0bca1e643ab40fd881a53bc3cd80e51bce2a247ee8a528197038401780d707161034a77800b003a05640658493145a05349308f0503762552065c42b081a53bc2b485ad0976032c07e8bfb037634fc7f184f50f0e0dd424d8fa7122e2c2a07ec00b081a53bc00e8159082a05347a740cb801600740ac840d01961d3420a833503762fd2065c4bb0f3617a42ee8a5b17f606ec06586bf17e655bc98740cb837613d47f2402f805e05dc07080d707160edc07d8a1a805f05dc07e87e101c2065c1c585a5272a0ef40178f9301964a1c27a8a09016a12ec56f40cb81c2065c0bb838b0032004c06f83bd1f26065c3f0802f016a0df40658e1486fb0edc4a9417781fa1f84070819707160f9c1be83fb272a05dc1e9849f09720ef401792b112aa11dc172842b2b5d127e2d281bd0b990f4e06b80e101fa0df41fd8177272a13d49d7849f09420f4c8b68385292e28b2250ca3d14ba0e144db449f86fa03f427a93f10a820fec1d092ce86fb006407081970026039c1f380d707165a2c1f381970f9103f606b80e129ea03f41db80e101ae0e2c50d8a1d0f3616b43c38fdd12a6379c5eb8a09142615a421584ff25724ef207ec0e101ae0edc07e957b143903f607080d70ac20e2c2648d2681f7034cb1340e181fa038407d80d706fa127c50d838509ba29347d48751077627ca24fc3b706fb03f407080d70f0e29a41be932f13e50df606b80fd01c20ecc3c38a6914364cbc4f98957110a483491c967d0772272a19ac96514b628e455184c1085610546ed40e181f6061400c801306fa038419a838b01ae03ec25084b5030a0fec511878706ea4cb49a38a1286fb0df419a838b01ae03ec25084b50aa206141fd879b1bce33949538d6d093e288c50e94fd1411127e3cd85ed0bba161c3bb83b309fa3fca1bec38b01ae03ec25084b50a8656dc1c580d701f6061425084b5066a00640098b1906fa03860708ae086fb002c0098085003202f44a9923f14110cd61c580d701f612842a184b50ab216c40c283fb07ce173c9a38bdd093e13d42b4837d078e599419a45b181ae03ec2ac838b094212d42f485e50dda35b47fa455981f612842aac551280112d62a8818507f606dc0dc81a50aaa4fec1bec40d070a0df4b32849f299653bc3c3932886fb002c009896514fa0df41e68a751632021425a8a388aab06e40c283fb081a288c27cc78706ea4c1c50994cb265253ba250c0fb0032004c25083e325c246640db80e0894303ec0c283fb0b72035c3cd95710aaa15c42b584a109f24b548b08a231426289c1e3879689f306dc0dc89531446284c504806f2769128606b879b01f616e4ab8856b0ae212840db85c50016004c04283e701f606141fd80d7093e17b43cd85dd0eee0e2c20685e90bca1bdc36f8e11229244ec899844f0925128606b879b01f616e4ab8856b0ae215540c283fb071645841e3833507ce06141fd9665093d0cd62d68a5b0f0e28e453e84ff0dbe10ac44d893d0b6103f607d833501f9126e3c388ca866b035c19a855909350cd626e8335036a0f7406b879b0032004c07091990a86132a19ac4f907ba531c06380d70f36161c1db92d72802035c2b085bb071628a45f7833511ba1b7c2504587a5aa150c26e84cb8766132a2acc3b309f913e624d80d70f360ecc27c84fd876e27aa27cc4dd0ada132e206800b003a055cabb852a8937481c06b42b3829a21b207ec0fb01ae0e2c07e84cb0566289c26e864311ba499c36f849a8567035c1c588eb070a11dc25e82b289bb169c4e844cb81fa035c2b0838b09ba132c52e44dd81ae0e2c26e8785272113762b08a1309974edca9c449f944e29747588a7c89371e149f0880307a2288a249cbf1145911560e394c6856723a444688dd116649cc1f982b30562127a0f2d15f230a117a07ec7db07c6061406b85610716500440585510d9606cc063882281f7035c07d898b071603f40f28996849f1b7c9f041e58ac212f419a88e1119a457c3a183751236050c2b084bd066a237c32e931913062374459840d0a5614b42a0856d0b1a25eca1186cb1fd2201c4cc40fd931612f44c585610b5a0edc07e81c112f61e1c4758d410856581a07ecbcb06ea279c4c140fb81f6265c06b878717ae260c71283bb12e903ee206800b003a03eca6594ef0696055a07dc0d701f625e41b780fb12f2260c06b874d0ab61f842f6879b0bba1ddc00c85e50026560c491888d01ce080c77683c92a3a41e207dc0fb130603f45eb899681fb03ec4c185a30716002c00c801301fa2dc4943897b1292037c05e8085155503f606b838b0bd217944c8818b13321bb436a80fd29fa25ea0c5c5e90bca1bc4a9940fb8a1a035c3cd838b001617a42f680190bba03ec0c5897b01ca26446f38949017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58047da4d53a37a079c01b81289aa3421413b90ac8fe3404c68590208e831fcc3f8874099c713b425847418e821ac256fcce315bd352e859902304ee437a56fcadf202d29ce0108d4b14e63eba6a5c0211f3529ce1348f70845329cc1148f7104ea3902539cf65286a38ca411c82314e535060ad917e9a7f00dc6a88c010f7534de0a58f46915b169c9ac8dc3115934ae2d3852c9a4b09e483d4d159a2a3c8484b8325210d345668a8f25063a423268ac32b063e3c7a686cd0d04d609cc7974d0d9c3a09b47134835aa6e20a641a8828933b370c4ce4d0b84d209b48214cfb84d209d47364bfd97fa408267ac68f0e26475a539ca7319ea09ec76e4cf59c9609c472f4ce3a9d6338a675c2a5206d339600380c299c7402c136902e98232aac1368f129817302c6088cfa8c9309dc8ed95470c91272eb1889cb1e2d304e13b8e8306363a2a608cc1104ee360418d8d8c982335ac18d8d66981736246058d5304f2352a605c31b04f63602604c2771eb530166028c091e560c848594c09864e0c6c7944c05a02e483c7854bfda10a09bc73e4bfba1b22fe613d8e7c97eb00146924bf3813247a25f8ce57204209ac8094bef806a055a5f6c2791ad11986330921097d3045405d4bdf84f240ba5ead61b17aa0ca41958f1697ab3d1c1969034978f183c8e04bc181823a3a5b7c6190ce12c866fc909904d209b41359035222a0a747474b19806e079a570c2711e5d2b7ea74907c95573c8c78e82771e112a9e1628eb704ee09d47514aa393925864a244aa19fe2100c86c4a9f87be3f4a54ec5571a4d2a6e36c935a8c17182c2374a93a4420e5a53ec49f288929ee3ed92ac93db12bc25886cb018e27b44024a77836e491a53ad29929a529ce411901d210209bc73d48a1815e213445093ed2445297e16883c926cd125626c80af0d4a12549114a5da7020fa23d3c36f26aa1e9a52dc31b063e411a52ac26528ba06242d04a53ad325a5a526cf611ed60d647b34a49921a09cc13d900a948f025c8f449ff8a8e27fa522ca45148e42ec18d901e948f0ca418f9014948b431480b8323216524062ba8791120129065ec82f910561f0251ad4ef1afa4b32519d1890aed28b62008fb4945349b42ba839106861ee2502c5fb044a45323afc75f0e8127f67f28fdb091639124fbc0211c823e6c1378f7093d715bc2a949e78c2a0a6c8e048b1ac52065224ac5830b0a22c424a49d98aba2f524eac07b02b5273e4d68fd292b3256481b831b21cd273600193fc939740d418e9028939300149e949c5aa52558a4d9c56f1365270e3aa923c936b103c017858701ba1ba425b49b38c1a1db43dc49ad880244024d4c37f029e1d447a2460d8c1a182c4ce49a5a6621fa24ccd521126647943c049978ad647624cad3a90379264630c94de92eb01048b849698c2a2a724b2cbf917da1b545ff49619a36369c2878d9692bf0d4c6c149499292361a437c86f026d255612b8223011925362829410929705a467a4949891e362a49bc3531a29249e1a98d5c924704247e348e38a0a142cafb48d9847633aa45bc0392989226e282850b0682186a43cc5090a0a182c3d9877c90e3046c0e3486d846e511a40cc03b10311eae3f987aa90b314ecaa1483d84ce09b48e08e1a906b575ca73826b212920a6aeb90c29047208c13a827904d6403a411c80f1ca609a4734480f84da09dc72447c98652401a3d5c6112c2d0376009801901b91e9685882bb20f11e763ce8e9522561234898479d8f3a44e42458ea28f3b12244e243af9e4e37ec0b49098875b0ebc1d646418f3a190480b826b2015190613a826f20f9107e20f943b2cad105e22884168c0f06d432042b38aae0aca22fc56908bd060e1f08182806300c430347998aba5a3a3cbc56b2c911c160dc8e308deb1e4443c4137864a04da351c55d0d451bc623f8d368ddb1ce43d544cb8822132a34ed06f005d17ce800802e8b9b036ca0a4345806e0d122d8c0a10d39161ea72802e88f30b44165806a8817102c23c4561805e4d3a294c5650a510c563ed83148ab3159c41444fd8b5e581227cc36928d5135e25f951e808f094c02344658f0a53ea170c4d905c1108623284208997544c017405181020142264c3852c0512d62d1959089430d1c0208156893f47cc911449389ae3e1a213c4270b061604af09222884f02bc24a95b5115e161449887e8869f02bc9069239244606542c28143242508ae0bc9662845309dc13c8e2c842f0c841929046842b40bc13c8e4e8423084410a86f50452089c6f94215842237bc825822b20bd084610a82170422084c7024217842a37f410c90c0842b083c10b82151c01088e111834f205a083c10b901a8447109c382821b0446413a213cffd1ff608a47ff434f840e08341a743fb86b2408a1e9c69501890f3e2ec85f287173ae478b437da1de3d5418e910a866b3884714831f1c3d062e260952c81f70c8452440e19f6a3e2c1578ff481af4b842a892a681970f7406d94c6805f0e2c06b80e101f6035c070802f019605e40c5833514460e141be83cf14b50df62b4840d2996050cae0433581ae0384065818b081a13e406b94f501c1062ea7a8a1a81bf3efc1ac8f8a81970e2c06b80e1005e032c0bc80df01f629a495e8a7082ef1f1caf140df8716035c070802f0196037c3cd921f0a82132a06fc0df01f6) (ReplayFast.packedGroup 6 0x58e985925c82a7469490d41318b620eb2097c56509f904b62d1856b287e183451a40ff8daa1f1c3528477158622a449487e481b3159c039865081a30eac1d485b10b4102e62ef9579146902de2b5954b0d0a28d203bc6d929f901c603783791bea03fa030c64311d2223446e925506da1e2cb0f83f1055e5a1a024cc231836253c610403386ea4562011c0db0196008c276823f0b36149c6d5803326da15442a181ab0e36018492d80db004613b42cd852700c20122019c131006604ba030c23f05f601dc09840498196008c1cd862e8047032c2cd852701b608fc011811b05ea0bec1e283910faa012437386e30e2e1c6c8d380612a021fe490884c90b3a01c2030c3c501b608041c887f50f761324107404985ea0f1406d84ed05f60e4411f80d109664cd4477839d0b1611fc29f854d08721d0402494090d021c9a024d21124d5008e06d80cb0b36149c11f84ed01d215f41e2826701b2058c030866100ee04b414f8299016e012405c825d0cee008c882910d1c0e40d42278cf28173054c1ca406182c60364065857d078a036c2cd8527047e13b4af5821300ee04b403080b9053e08f4706421384262e6c5ce894f1729084e1098bbb256e2eca109d5ef26962ed20b1c36702c502e61e280db09da04b414c83c501b608fc276812d017212040ab8207873a272a0b1c36101b2032c2be83c501b6166c293823f09da57ac3308077025a0a6405c825d090219d41e3962122b2308460d889f184503664d0836b09da036c11f80cb0b36149c2be83c5040a08040308bef022a0e4439580d902c6278c4e3839d180a084c1038ec520620b0480542138e7a3c620b1c24b006e0814240839d0ece24345e182131da1018606d812d017202dc0b1806081b3268406d82050402032c1c8857d078a0364104c20904450366102859b0a4e036c11f84ed2bd6128414c812d006e007c240876701b201e41e3858b2542280461e9651185128061f6888b133649d42df84cf184d268606d82050402032c1c8872b0afa0f142cd8527047e13b4af58a0109420a640968037003e12043b380d9073a162c95083711342306c9788c189343268468a4a0181b6081410080cb140108066a6820111dd28061028391044608141c8820893c7081406d823f09da120406880b91a9a271e150871304451cae065857d078a036c2cd8527047e13b4145828905060e8c0968bef00ee0e4439782090722272c330cb8b171a59945c1457d81b613b41de857d04ca517437184b28afb0ef4065859b0a4e036c11f89c7022a35cc00f803d09da0ef46b986610afa0e5433a8ce504b119861de80db0b3608fc27695eb07221cac37386e31a9a35c433080c50e2647a410e87bb17aa2e245c68b8325662e1a330c3910faa2b7c39784c90cc2199c90495050be246641ce875e8e57036c11f84ed0e55271e1de80db0196166c293823f09da04b403b94511632271c395c0d111de0e742a684390e821caa4e3c3910dce1b8c4e384c90c8202341048954938f48443dd87131046296a4d0c5ff1d9e0ae4825490d9e56431419290b28bff0a8c1538ec68b37036c27686e907c60342293c1d103ae032caf58527086a166c2ff82fb0722272c48689dc8bff061406d81d503a2075c27695eb025a278c1e287d5076226842ff8822934301ac40689c68bff17ac06289a1078e0f14031843503a2075c48683d9072258cc04092d3140228bc2ff8a4a94030de42b1888f2315278e1de89e31343277450b89a12695278e486837913c64d2c536490d86da24324f1c379079a57bc9518a648b3707440e9811b022a166c12c82550cea0e522cdd5eb0b3626841b58367133d26861b389dc8b370e4421a859b121b27744f792b71401166e0e881d71395149e00480db09da16e4293812b02620a549b685490a9e338c2c5859b23a5149e0d580090022032c06d84ed0a4e04bc17d871b26da15441c88089145218be2648fca8b3b292484a890d04de40ba293c1ab0196036caf58dc30a86153c671858b0b3a06bc6e4852714ca29b4b328a168a4f045c0e881d30a4e53341c8862f044626c44d089af2bde267a317c1d103ae19cc104957913e2267a293c3c70d96281c2ef8bd3078e10d429389e30abe133c3174a07944a28046e58a3a93c728dc51589e31486281a6e5c4cf24e137261de8de09b87036c9b641ab81b613b425988ef0b3a06aa6d5c0db003e058ca5380d8819706d406544c9899245624b8c01512e1365e282943323a51f266cb8d8d04ee1f226cbc31b063e39524f8c9f121c640a419490fc9b1b393480a827920493626411895494b7082404649f59fee0cb478349f194b640d41919118925727d44f846b78d6e418495f804312564b626c0cff11c8a123c7ed4d73800600340614d47809a188ca544ce591fa1cb2310c07704b108fe2088ce4844f351c10d908520a60adc866421b8436419c152904884370a8c155909a841f426476c82b920c50826107821b047e0824863820720c508261048620841f40d48108227041e37a411f90049ae30234110c21b206a40841138de884370884703821b1c050886110944a895f103c20884af005d35ae2078411005e13b46b54d6d871e1eea6b5c4af279e51742584ce5881e338c01741699ce236dc0b48e1c802b00546724c1198223c2a6b4c5d90ded359e282966e9abb)) (q (ReplayFast.packedGroup 6 0xc2e2d28c790f0e15a463b830b18fa0d5c5998b032bd6317427e8c6886af1e1c5bc8053119a4b1436a8b0b0f7a140c634958f18b90c2e2d28c790f0e15a463b93a918ba11ec3268b0b09a2368c6d08917226a126c275842b18d10b5601f8a890b4a56a463482d515350b1e01f8c7906ea01dc63a934b011f0eec60c407780ee023c6678cc906da59949028cd116aa0c2c1f186a506ae2a240db95eb298e0b1c659430b86da333c9028b552cca10e4668408f80ee15a41c28421149e2944665878729ea59949978b53199a30fc0c287db07c60f244ab8883110e495446692c506be0d6cac187bd08be140c026862306161ccc09b874b029205141d8887310ea0ee440b808f236d108603b83850ad200fc210843b030a098454482e92ab657c448e8bab19a6310c3ed83e30d0e4a1444388cd258a1ef428183b90c7a018c182868088770e14add8b56884301dc1c2826115120d5ead28885241a1252179d2052cca2d62130c0e9070a15a43c3928505a60f244418887233a1e9c92a92c50c9e19341af835b08be140c0fa814900ea21bc41040a7acca331a03bc03f18f601dc63a872b0127190c46f89ff285901de01f8c7918f631dc04980771481024e01f8c790f0e15a41ba8c7b18ee28445068b3302f20f548cf837724d2214c42a8149028a2334962929d1616457c3de850306be0d6c62e874b0e8a18f431f806303ea04dc921887310ea31a44128817236e034c03a847d014e098404942d989e2317203bd5eb2c7231a403b8c5c84fb0af413e42cb88764fdc34542c7818e0b4c26b41a9821e433206cc0d900e62444453417796a62b3c5ac41698cea0784a93416586ca0b1c48140ef96a223bc662403f8b6200fc077818507ba06e460681ad17ba150c0b285cf09ea13a454480af035227a4a2f82f9173e36d2077c3b7007e16c40778bdd02d22a2405782cb05f20bcc0bb42cb82d200fc2d880ef17ba28ec51787e483532a24057803f0b622f740d4840482d316c401f80ef099a149a077c3f9076a03ba07ec6b90cd21cba077c5b103762a24057803f07ce03041ab80fd2b8e13a426583b30806100416c815b0c2e03bca8d9407059605a216cc5b103762a2405783b3115205e40c88107a8fa211207ec5b1037600bc07180fd01df16c42b981bb01822a24057803f0766100c200815b0c2e041c2c6858f0b8612441098b9f011636dc6d880ef1b79041e2b988bb0c2e0f9c1ab81bb254a041c4288d3f0cea549a07ec3b302b6100420185b1037600fc07e8a0708fd06a61da863302ef03045cf8a36820f2a24057816905b2041c5cf8b85029636ca083cbe50cea2f64210878f1322097207ec15b151202bc1f380c106ae38ac0a58c43164605e40bb403f8b6203f4a4883dd037230348b08165020e2a2405781a9199a12241eb8e390fae00fc6ea959700de327a0d4c10701fa16c40dc8705076a06a2244c3bf0de627a472141a9951202bc36280c114562acc97a41078b6203f4a4895eb0de60efc0dc83dd22c2150c60687050b9e044c08381a9076a2274319805b016a122474f40fd876e03f21dfc9fd0dbe1b5c658415389c6173a07ec0fd151202bc1df8ccb16ae13640a943bf81fa2a245218b5312ca05e4064921b10a6483491683bf187d290e07e8a418e7a2a220a9c0c902a651da4b2ca89015e1b140608ab30766056c61f814b1c4d03f607e8a4112ca16c24d0c6f3194a333465b89fd09e212fc7f04965837651543f2c9a1167d122655986a9199503f62d88a41087e06ec4b28e45284a3f6c07e84eb10d63f9422684892aa503f63798ff513fa1b7c3f28cb501fa32c24fed4931999259621f81bb014a02d44b284eb1fca27f4246947292cb1bcc7fa83b512c929062d881bb2442149e1d9852694770f7c20283b30c662a4a51bc08b1b6928be54480af00de3914b3b8dde94571b1406095ab00d128963c8901129a1149e79a95dd0a4d281e54480af0b620f9c06083571cfa1ab44ff842710a61304077921b16b2571c5a445b1876e16c2366d26725c516c61d985b1198a499462145b18766056c2d883dd0b52088c50385630c86237c4ff86cc940f30f4663814b13b30f5c7a5473d8d4a136421346cd876a1b322d8c73d13b2190c46e91a30b62253c500d19f16b127fe91c920d2cf91cf64ec864311ba468c91083b3233e1cf22d8c64311ba468c2d849d996a233140bc92bd198e48844ec88fb076630f24f1d56b138f51c426d49a1994a4e8c651490f8ace23ea315c62b0f8123be9d18cc691532c8c5ac8b57273e2d5244fc27121b11f9636b8b528ecf50a4445474195ce30fa39ecb5716aa1384591424f98f631e4634824f18f91cae60c92f318f105c62b18b3318f237940b880c915111b9e2208ccc88ff310c23f8cce8dc70f6c48746618fb6190c47092c5119a06142dd956918f21ef4281863d00c6198434082fb1012071c5de468184b60cfc12c466198f20dd490394c3073235ba328c64311ba468c8cf880d166518be3c383752a45189eb3185852b0916c68cf8b568b3b472449444998932220a2cdc3c9220115f639a8b228aab0ed488e453f815a0652293cf3502b6189c620448187b6544223fc14b06fe3d1a21cc5a904450eb62aa92e084471f6c10742138cea2902107c1850b720f8ca0089ff22e908063a1863d0de906ae0b893111511) (q (ReplayFast.packedGroup 6 0x52c18544b1896200ba163c6a5058d1a661b6891a8d0302fc5a641cb8396219233fc6d5117d19ae2fa8c568cd30b241dc8c02861f468c1874661acca2d7a328c0af0c65135e1e695d509ae0fba327c3d125250dae1b595c282d30bc40b44645816a38aa319ca33032916c633993510b6117561dc80c08b631ee42a6933908d200e445b88ff12461c9c2ec89bb0ded110e0a685730c2e13bc33983610f72153499c846900c6104c221816a8af702d40ca920d110a569a29fc6db0dba46da297c6d323fe1102293c3cd2c1914562a986392cb5135e441858525a1078e29f81e281ef4a2c07b86a287030e04036967a88ff23a4446847e898f074c0e88254895b0b4c1e882d72be60fba24dd2190aed12568b78514891315744e0448586c6597216bc6d707a20b5a23fc3c9252511f619b882288f71ba499a447385a62bb222ac65d0aed114e0a6855d088f0f241164443a4521e6221fc1210216531a21dd167062d10e61d681c70843043c1f543fd838e0eb21f5d40107c615448cc437787c602060c283b080a30e446a78673037a0bec028938b010211cc221420185a608041f54357aac23de2187c88326790c2e1e484412be606aa179c5a909590b562d294190f9e1daca7c86f50ff20e3433f42c789aa1c32100c6a5110a222491c890516ea0804385422d86da223cb1d41ab85a61a944d240a7979e1fa2047c9290fd1014e04780a700a62d5407ec36d2409014e053803f00a6070404780fd0ca22d4207ec3850355014e04780a700ee014cae383c901f9089e3f081f1877a01a207ec38507da15a41c286f91106221c8d19255119a4b148b187bd2b0658ec2818b490f0e05c42fb81490b5a0d7c54481f31a8e13d42298d9f0851014e1c280530fc20ef403482c907e6220c8d1916316b20f4418783bb1645014e1c283c90f0e0bcc6698b570d32014c1578dd2814f029c01f8077011e03f44068cc281fb07c466883e32b8e0eb48ba80fd196507c6b328ccf25ce0ef49ca8a8908f20b5465040fd836e1b2c53c8a88814f061405387db07c6124403b808f01fa00fc0f89227075a500437486e10dca071c2a88795005e2df48cc86b1021e0354088872f0cd6089c1de82b483e3029c03b808f01fa0f8c3ed81850d0e203437c817115121e1c1e48385198a4cbc1f68c3d1106221c92a88cd258a0d7c3de850303e618f40318ba705f61a02053c0a700ee023c07e81f1101a331a0f8c3c9061e01841dd8c3c814f01dc04780fd014e33146698a5714b2093a053c80d014d03f637c80fd075a06dc0f840fd81fa4b9c54487e1077a078c16e80ad070a0fcc4428889241a20c40ca814b058d03f637c80fd03e32a240b8c2d10ad20e141e487870af60fc452f919d1106221c92a88cd258a0d7ca87963b2ad607dc2fb822d026d03f637c80e909ea06dcaf587870ad20e141e480fd19a632d436f852f12c624f449f88cd258a4a7445c87a32c76140cb0f88f1284617dc0b840fd879215a41c280fd07da10fc441888724aa2334962835f2a1e1e8cb1d850303e61d2c0b8c1491a8d03f62b483852cca0fb465b8ca51106221c2d6842b119623349628d392a1e114c281408f80ee00fc63c80fd1666023c0f88c75038205c20f8c03f02f215a4ae38c690d160f541ba885324d248340a58c1903370ee4172806a811f00fc5998c7d07b6510c42a885b258a250c3d48c7b011e052c3c040fd807e01dc0f880fd18ea0f8c0cd9227075a4fec37481c70aa231a48cc84bd02220eec1ab419b83e200fc03b80fd18ea0f8c3ed81850e561a1c33040fd83e200fc63c8a13141e01dcae38c6907c60eb48ba8a7b036e1b2c54480cd0446066c9ad85c318ba0b1407e8478833716b42b4819b098e10ac41c88b3088e126a0f8c03f18f228445068c7d03e231d4127c64311c24b1446688dd24ce49543c2856907ae0dd4903859f0f7a117c98e835b08ca1ccc2fb81450f9a17520f8c03f18f201dc0f8939525ce0ef462e8a8900de093c41792c50335093e03584d32cc107c601f8c7d18f201dc37c8c7b03e22a243e387850ad20f5c1ba86cf13c64e4c49e88cd258a4a743d1819b08be587c1ad874b026e07dc116c22d10e907c663e8c7918f64e7c60c87c70ad206dcaf58c69049e24ec49e83d706ea48e494e88f12726587c5c9863d03e20bec35793a718ba12140408be085ab0f342bd40f9870201b41f9883301f10b1e9ca83bb184e01bc269935284c3052c4cc41e187c6115203bc2c70616332403b81e1199a0f3418782d483c3078403b83fd04c10786163830b199201dc13081e116a50c4e4ca8b7283c305e41c287e10f0e45741e58ae72b9e21541648377187e0b1446692c5253a01a45d4950f23d60d7c0f08312861709841638077061610841b692851106499c36983fd19a1108618582c706da56ec5aa430b858e0db403b87e10ad21e1c18543fd8faa1694107430ba50a0b4c1e48883110e13e48ce9255119a4b141ad950f29a604dc3998645176d098603b82611982190c47092c50b3e0b561dd8c3e84c30b1c13088bd19850986163803f04c22a240e382e907fa136475795f116f62a2464e8b51198e061406b92e107c606bc2a1854f294a59049b5426184c20b1e163803f18ee31e403b830b15120ff416a8c5c85c30b844848fd486af00fc63c837502b60e5460c814b1e81) (ReplayFast.packedGroup 6 0x3bc174937d05d222f4a188b26861b0b4cb2642f3878e4e12174c0fd05bb2d6c5af86b1164907deb328b6682630e3495d40ef901a03f4026836d16be2d6c1dc81f7162502aea188b2280c32d445738c3c801b114c026806128420f9c05581c10b52596437487910fb620246a1813107423e8417985a11d86120c00688fd05723e2a055c0ef26fa17d45ac407189aa4a048b1406180c20f2416983ef1106222c8d1899b22c6190c5a8406196a64df4660404d88a6018402680ab00e2078e9698bd7083101c654494f7097216943f095690776078c1de8b7109d201a405782dd00e20ba41e8806902960de42bd42e9812a30c20f1c1e32cbe14bc61f41e38b4a1f841de81e280e33114652814b00e1078e5448069015a0b7425c8ccd188a052c03881e3194a212cad488af2b6632da055c45300c202ac0264163910a193a055c30d0b4602ac174816307e24a945b884e906d6115c1e6878b06da052c1688527110e14cc96286df1702326222bc0bf18710fc60b195d10f160f341b6965f07e21264628436b8b5e2aec56d8ad30f16012a0b1c5a32ad215cc3b892cd29de050c0aa841302c64a945b89351277e23cc25c84e9146a46ac3dd808b0bb20d840fe86f706d602fc5ed8ba510f623c21c0c56713c50dae54c8adb0dbe236a0b1d5d10ee24b340a1836b079a0db40b183f10b0a4eec442436b87a22bbc3c5836d0e190cbe3c583cd06da57f2188d62d22cd0c36055830d2cca2a2405783cd06da0c44621814b032a2114424920d11664b1444287351b9a05ac1f485311946018c07695a10ce6490c65a431181560c34b328a892ad215cc1888ca30c2e353c2778b710ce60e342c585b10ede249405f8cb486230db454484d300de2e0441f88311d690c3618880aa85d3599405540b38e8600c419740ab815602cc18685a32ad20ba45b8836b18b232bc0a583790a710dae2d192a509d22dc41b581430296532c6178c3b0826115a1b5c5a3254a13a425c8b7106da0e046178c9b015e109cae281950d5a1d0c424884b241a21dc4578885065e59c41b5803087030db429c42e9aad20e0466f8c5905d2052c1bc8e3b07e50e06ab4836d08ea052c1c0873d015e06544228849241a22cc962888502d658ec1f9836b00c603b42988bb92b4219e49218cbc88eb1cf4629438186da1cf429c8caa81670c342d195690ee24b340a180b316e223cc168838088af02bc03785670fc50e061c083890ace2e8a059c30d2ad21dc4a778413259a050c1b680b319be02bc26c93ef110a4a12059c771259a050c0578195092e0ee4aa740678ace4ebc25c814b0b4623ecb1d857f02fa05ec41d883f0f061e343c4920d160a26cc0ca8a3501661d0ca6786ab0d42123c90b806708ad0c36ab480f3157a2bdc2d1830d254a2dc42748ad515ba52242b3842b0296168cb1d857f10761e0c8c689b30e8628d2186d56901e62bdcab48af10d622af2171c14b11f658ec053c585014d03ce3b892cd02aa53bc2d192a5277e0d043dd40abaad2334c0558c4502b603ca07cc41322f903ce0a58a8901e61cf46668f57015e13bc7158ca52cee371a055d56906da2a2405780ab071a2eb403682e306d603e44438889018e4b144188b8126a63294260917b196d02ae2ea8e8e809b01340308453061a02ac54485f505a20db41e6878b07d2220c442925524ce48344789369174e3304b278c3d029606541de80ad17ed0c36030804d0bea0f34186836d249a0b442c280af14b90c36b328aea826b02bc8a988f911be160c4559156809b01842298135009a12f496985b90a0a1f540c285a70b4211d4830841302860c3405791570fa20652186c4dd12ba259c18644bd89ba2574536830c88ff02bc2b791531dfe237c0a1920d115648e491185830b0a455c209852b0e861dc43f3814b18b10d7625e86dd294504d65449569198e11fc8a9406188a604d40308a771bb20c440db95bf2bd629dc6ec878b079a0db4b3286e707da0d74441814b1166314461c881318591b9e3b892cd028657f2188c36d2cca332c36991ff2509018609a85f500c102ae26e870480c3114c09a80ab06220182299c883110a499c906936510090d76afd853286231e2c1e6836d2cca57f40a1814b25a6312a055c453026a0c64030878b079a0db4b32924d07da57f42c287cb110622140a18149028a495490692d32c3e0d6c1ae819114ce0c44055887303ea205a299d24f07da14cc9b1406180c20db41e692a30dcd1c3694291ff278901861dd83cd2cca018466246e7acbe30f209ac1350dce1c2e0db93468d0b141434291b48dcf04d422995691bb257ac65b81b713420efc373881d284504d62299569026a0132382d2d308330eec21a830da5a61da42d385050b7206143ea85790ff20ef48d986b7083104d6406813485cf4b4c0a18698826b03a466392d302861da42d3856f14de29ac1dd8c4d00f60de409a83c907da08b44418885110e14cc2b39255241a4b141af819502d607cc0fa80ab01660b9a026d569061a013236ed40f0b7d0136406804d19b50116022846c809b31340a5837914de29ac1e4804c8db702ccac6430d901a336c1b683c907da22144ff83b9180d07de4ff88852b91013656b822d11062214443853324aa483491c918d258a0d6c9af922d032a4d943a9874902d60c3402681f702fa02ccac687e88d63)))) (q (q (ReplayFast.packedGroup 6 0xafc2b58a8d16c60b4c1b692851106499c3698b6b02aa482c9d78395024e431a0cec02d07ce0afc0ce81f18e1e07c20cec02d001a2d8c5b483c9033907c600680fd16c506ae1a08343259906a605784d92b4a2214445920d114226f40ca419f8d5224b20a3c2d1001a32fc0a38cac82ef05dcaea419d85a606ac1f78585110a483491c818f2bce2dd20bbc8850b0a483491c93e7242505563ba94ef2bda05542d2875d06264b620b1c4eb275d03be0068163033a05dc077419d8296313a0b1c0af02c6065205fc02d001a56b4973819d028657b40cf80bf02962ae20cfc14b186d067601695ad272a1f84006819d15b22b4436f9423116a48340ca80b503e10676016856b0b4a171c25c95ad272a003416880bf192e01bc4164177910a483429a82d68193003448383d102ee05e4064849f033d05de006868082c748340b14169a86633c4150404da4ce48343ff858505c900b60b4802d009a190c47092c50776167c006866a809b00340168cd92cbe01320b4c02d101a003466c966519ad00b6406802c80c32d342158b42805b003401680fd16b900b600683c906da2984531845300a601841f387db07c6061421c91bf0d0e0fb444392c5005a31241ca814b217e1d640b582cf078a42440318bb105060952016c3e3079219a485f904d06860cfc198834103e6432c80c90b51e5a04dc8f0802c80e333645ae93a319ad018603880610c8623a444688dd234600348b1844116c501c6030800d19aa1c3c5ae406180e22034030407187ce01c41fe40ab87c6166a038c80d001a335403082d307920f8c7e983e303520faa030c00d19b25994b2f8cd7009b0eec62440118ed202aa006c453009a0034008806080a305e453e401180220f9c15f8a0b01fa0672008c1f702f20f9c15f85730022280416a865910a63114906838d05ca22ec0b48bfe802305dc0fb83e70ae64e242c6858b057e571cb4289b5282e1b2c37086e5002201c4028861680234a3400881d3002e075451f80e706da034c90083430bfe3b2a0bbc1f707ce0afc0bb820105ab28041878bac840353e41b0920483ef0f9c2b993890b1a0afc505898313022d5c5ac87912b8e505c4048b490d961b8437283c708ee07dc946815b16460de40a5857b162208043a1920d299e065434f848d015e2a2427a8f4105ea1ecc397420196460de4442883b116a21ec1f4857d26be14c415684a283ef1e443dc8667062a2e420ced66516ad05de33a88f30dea0f2c9c28c4480cf464c47a85f080c303f400680610b4601341f38067062615e2033c00d00c2168c02683e702ee06745b28b27131a263c8cb93af062606f45a084eb169616b42158066833b05dc030800d009a0f9c9a393af037a07dc100819d16d908061f385a306261e44b4189b3078e28d43a18201168a2cac1698567123908061b683ed114a22120fbd6652cbe2caa0cecb2d09e22d1c2b386a505c505de030800d009a04e40bb81f716c905de026800d00c204e43b892cd028612b40a1830b16d904e63b892cd02aa53bc37a93bf275d01c60bc9399270a215c613837b18610186229804d001a018407e83e7248e06f4a7b84eb0b4a0c4c5a98b3f1692159c0388b590f1613f2038cb3f0ace506416a86cb0afa46b4a11406181fa0034026845316a62d5cb32836d16b21e44b419613078e1b2c100400d801a01c409c8060815715bc9a885a725ba02ac9694139a0c210342b7876926a2169c96e92d3077610d4055c6b70faa1d92030c00d009a114c1dd806126fa02aa030c3bb00c103be1e8924480e30134006845301de01c4173813125a6050c07e8b25090a2d82098d061081a4b4c3b485a70ade1e448fe94190f9e58744d987b90d1e194c1ce875f086a17c2038c0ef026201840388b59079a04e2098c0ef23fa0f1c098813900e301c43a0413996a62c8c26a9270826303bc8fe83c7187a33045a88179061903be07782e701de04c49be817682631e4409892d3068247ba098c3e7038247f41e380ef026249f45a98b0109aa1d9c9bd40ef81de04e40ce83cb05ba0db40bc8baf26250b760ce838d07960f9c0e083e506da3f020ced2d302860cbc5b0413981de33045a893d5198d03be07792d3068247c2077ccc116a2458c1b691a3110647f41e383e905be0f0c5fb400d88a6013400680ef027206741b5890b2d0506760ce8430827311fc16e83e7038604e41f3841905d215bc2db87912cb22e443ab84570dd21d8407192831d8603344be41398ade0f9c21e898713161e44b2c8b9108ae04e223fc0fd164650c45a842dd81fa0b72218cae715690b7616e841906da1a649ab814b164d1066a188a8081df0134006845301de03f420c87fb0bea10f220cc0fd07ce070c24c84bd083211fc54844198ee215bc28294210f2224043ab845708624d44045860508320c5225ec771087a261c4c5879108ae0c5224cc80d16a111d601784ed095d115e2b7876d0cce1ee21b5d37d07960dac9c283f085d317d4a188b2c801b2034006416793fe237a006c04d001a0ba40b380fd087b19845b0416787ce115cb2c86e50dd2161c3c885b70ade14140e08b910ec21db49418011002e006c07381670aa610f493694cd0721115e2c387910b6e15bc28287710f72199c18a80110036059c2b086e92cb110660e895f512d50fc69d18c4c86d72b9c62542e9809a) (ReplayFast.packedGroup 6 0x2a3407b8b71026d03deb3f8a8d168601bc07b41378e7a2d8a07bd67f151a033618a830f270502ce9338938813706e404d80a79a8200fa025c7851c4900b6016804b014e003460d8c83190a02cc562878b029600341eb80cd028a31ac94e88c509b62e52066c78b02961f1c1eb86df0d9e051449d92c5241a48e439a81950fd214c424680cc8167003460d8c83029602bc0ca86cd1089029e0068c1b001a317c6418c85142a2864047c56702961f1c47d8735011e05ec0be883b085e10b49069239231a06543f487490ea61b6a047c5af0f1615fa025c00d00962c7459d8b3d0f8e144c599808f15060afc59b80ff02c62cc2047c00d0f8e144c59985a301d206f48cb404b801a012c6108c230f8e029c55795eb1bb2305c60e84bf0daa1a94561808e814f0034610873d183a029c60c814d01ee19443a184431829029e00680af01d2168c5b881371829012e006806b0296029c025815b016631ec0b78acb2bd637646388c89097e1b5422d8c6509e21bcc7a9416f8096003403580b318f615740a583408167029c3e3851302b6052c00680b3151257ac6ec8c6918ee1bcc1df84bf2c6e0b647a940b38f8e144c00683670f16056c0a5873d015e31dc0ca88451e8e38ac9338391053e0a543fe86750ec5012e053804b016504de18a830f2b1502ce00683670f1602cc56595eb036e3764adf8c711912319407ec56709f902ce286814b001a02bc0ca8849109621dc96288af1b9a05ac632806300da2e6c33c924318e21304b3880b32b8903363e38bd10ffa160c947893a8097029c3e385a3019a012c07e86a50b3a1fa207fc4bf01fd03f60068ac72bd606dcadf8c6d0d5e3182025c5af001a37649528b7109d22afc3c5804b15810336053834f12764b8a053c00d1922029c9158c7c814f0034648800d0296033464583670b4603f45668b0318ce1a942b3816f014e4a7a07ec00d0296033439e8c8a819b168c0068dd916e22b341a78c6710763732016c00d019a00b46418c1b190a4e7c64040cd801a2c7459d8b3d273e2ce2016c00d072a00b4029815b273a1dec0a680331e8900b6006806b019a15ac2d18395001a00b42e580fd183e3074176893d0da503f60a5878b06ce0f5c8808145073e069c94e90991db20ae41af402d819a15ac2d1800d0d9200b46108c1f0f8e0f5c98e82ed127900b61ca814b06ce04dc1eb80fd05e21e2c006802d028a4b1494e82ed1b9a05ac1af8c6300c651e20a2c849127a5a42016c00d005a2b2209bc00d07ae136c43f929d23ca24f43678c8d26e22b2a07ec00d17364e7c5cc40cd801a308c6488c8f01570d9c0a5874f276102a600687871846389463e402d801a2b2c5578acd0e9e4922006c0fd101a0034055802d0ad20e140668b13130a262416487870792255c116836b1106221492a920d03ea0d6c0a48145026e21cc40b80a902fa06421c4c14d02e34d0405a93aa801b203400683c902e202ac0168385223a0f8c173833122010cee421827b21b105c6016838502e20b241f9817105920c640168787005a15a41c48887258a122446695812a1e17dc4419255110a0e141e4835b026e1ccc43a881b13fe1d6a0b8c0cd0156301cb3283bb00c90036406800d02e102ae1de80aa82e30f34102802d0f0e00b42b48385019a255c1e48883110e13e419d822d24aa499c46692c5189a05241af86d30786140c23281710bee112c6a343cd901a0334016838512ae0f2444184f924aa31344788b868193018c0b940ab901a03241dc800d819a00b42b4800d01fa02ac0a5844681570f9c1ca838501562c921e5c3e3220103261dc880d019a03241e58c4a81930334064966518990f2e0a5848519b50f0e3c3950c846b08d44e5407d8aca01f21bdc02f01b608fc34e41f583ea0d7a1bcc42107590ddea1d95b10ff10dbe0a6849a819b114c066436d836e0eb21b5c78706de4d543d140cd819a00340294341815e065499d884886770fb48cd9580865f02d474743158f3e1e5a187c56b0b4650cc05e89c909690c360d494ec86170ffc51642f584f2203a174c5f9082d0b9e3ed837685c70a245f94027804e281216fc28b07a50b7619d954085af139437842d58ad210a2169c56508b907962b481e485a3137c29442cf8f262b92130c8192389083e2db896e8403186428c41f78c225aaa0d4c79b0df5067604b958882ef1834316415583e206f20a3caa721b103be9ac8b0e819b00b42d1856b05da51ea064c02d04c2052c2c28a74805b114c006802d00a502fe0668b4c805b05dc0aa802d03ee03bc9ca95ad275e032425c80bf028d03be00683c902aa03a42398177005a0fbc442920d2466050caf6800d02aa0f9c8ac80ef03ee055401685a30ad600340d48cdc82ef06740aa802d0b4600340bb80af05a2135c1118ce082ef0f240aa802d06da0fb405782d102ed07de0ce802d03e3168c111419d82aa00b407483e7037a4d1a0aac00d033a055457a81f1005a597c55c95ed02860cba0aac1f102aa00b42d187cf041d06760f8802d0ad605540db920b0b462c0c2e686c9001a067466e8cbb19521e2c36f841d12c5067600681f1005a15ac0aa81b72416168c2e68b030882220c459852f197e067465641f182aa00b42d1800d03e22bccb32822315e907c6385802c833b1b64a114155801a00b40ce815507ce0afc0f8415587ce)) (q (ReplayFast.packedGroup 6 0x5c68fd808281fb18c43db80fc82c71a6c0a9c28128e9051630a82930efd04de3098bd281fb1ebc30240f783e62e52076c57102a5037e25f84d1192503363528b3a81530d241a392a0813b3bd477782771e0101a66088aab04d22b8201dd31b1192230c427892f03261614abe402d805a003401d8069076e308c60d8267001a02740ad8c19029a02a43718b1d14ee0bc455740a9983e0e541ba8f46813b1f542d2800d013a078c969835f163902769a3856b001a16cc1338c1f072a0dd41768b79163a06dc5578ce72d2901a60168267078a01a401f814d00760274626815b070a0f744ec409d84ce0f1401f814d0aba056c04e80cd1e0e06ec20180a91e6605e40c788451092468c962921b02da03b407b8abc813b00fc0a6815b0ef602747af80df0dc60c3206fc03f029a056c066c1b91e0d027662c93d718ad01a60168267078a00ec0348c4d033a2c941ee925904ce0f141ee8c4b080206d404e8c490ade2ad405689ef13e6099c0608e8f0d5a1cf41b88427188e2e1c25c8212813b0dd41eb89ac80d3099c1e293472cfe06e4200809d015205e40348a7d01ed01a6b3f8c5900d22af2054cb2b019a2a0204ed347037259fc2b585a3013a02a407b835f0ad6168c2d98267259a265c3a187dd19ce058c06f8c5481ef4e8c55d40df815a0dd474740a998ae2af41768849045502760a28b2a80b714848d9404b874637e201dc03b06ce016a01dc03b02b652b4025405b826e00ee02583b706ce016c01d856f005a1414025814b013a10041c79485139a4d244e683f50802273c0cf8d45027e55cc06f409d8296099c7a380a9206a027407b40a9978e4a543dd409d84ce09d49558e8e80b70d9c02d407184ce408473e833b17f9016e016804b0296016ca58819f1f95016e13381b5080202d40b8403b805a012c02d814b06ce00ec04e8071015615a49318b5e813b33642808b60807700b4025805b06ce099c0a583dd013a06d4a5894c701aa02a41ff80fd07ae3d2c8668df70942055c421803b154d067e783830b0942055c7ba803b04ea3912054c1b525aa153c2a183dd298e52c47a384050942055c17b843f022640d40218e0708d644340ec9105089e2e8204ec02d04ce012c0a5809d015202b40b8840129623c1c8e68e4482e33d1c74789c927d502a60548aea81fb0d9c0168cd919b61e1c2b4874f264502a69cf8ae8813b33640558cda80b7016c0ad9485029610041b38f4680b70d9c2d1856b013a099c077967f0b9640d420190c704ea2f02025c02d04ce0f140a5800d0096321450d83670dc62cd402d870502e231d202dc00d029632043c5805b08bd012e13383c5029600341df804b29ee29dc27584f509e202a4371878b166e2cbc07e8b308153003459e8c731916319c0bc819e80970efc13383c50b4a1f540a5804b072a02a49d48f4702b615ac0779347275e1dcc81a81b709ea049c0918a3503b2557419743c184ea2f7a197c00d0dc62bf2054c3950096099c1e285a50b661f540a5800d191e02a42828f47148e0cba1dfc267078a052c1df9247037a078c0ad80c10c890efe1ca804b04ce03041974385833a2c921bfc5db2d410dae0ab89ca86bf050c371435b863639ba0b1c16304550d3e35486ad19110bc605680c11c5507d620a8c6080d302b411586ad092d00b601681f505e236545e28179257a01a21a0c3b700c90bc6006806b02f2065c6038bcd00d2052c915922d007e211442485a32cfe468c9628aad24363734a8595a917d50b668fa921a83eb0ed40fa40f781ee431a116c3db2c1d07d6016822d03e90b269698c18845b00349d18d95077a30820fac02d001a1964611419d87e2312a0c8c505033905f6565865118c905eea3f8c6e82c74c848fc402d805a0edc0b1416b8fc20f040344163801a01ac1de802c826f056c69b4073826e2a540398abe826f01bc0368b8e814f2b340368b9c811f1da40ad405ba58a04da025c37f22b100b6016804b00b60ed45e2405b811e00b4025805b076a2c4a046c9cd2449016e05383b5011a2a940b1838f00b5058e0da836707ba032ca9a86f3264e0f5c87f408d87ba052c1b38163071e023403689c702d5058e1b38a9681ef100c7e5408f805a012c04783b500c9023e053939f011d029e1da8c06811f0ed4601404b8096058c0478b2b019a2a040dd967f014d033607b817b163e01bc066803f02df0534328408f8096058c047816f151e06ecb3f84cd28aa21ac01f8b65168a13ac22d8b4e82df2db40a5857301d205f45b2816f015e13640ca884503222d3c271843322f6590474d41919166136436a953a82df052c0b7417d829605bc0bdcd4f0802185a0b7c0af01d22d14328806f007e0c541878dc0811f012c0b1816f0f8e144c01f85a32cfe05ec0be8a8b011e2a14ad480ff150d023e3e38513007e59fc4a38945011d05f63e38513007e59fc4a389450b462dc40478a8482f705ec1da873d162905ee3e38513007e59fc2d18b71062a0c3c1da8c0f161905be1da8b1a82c706e493c80a681371b5c36f8c348097026c0258b2916562cb40a293a1007d05162d1967f150205145b880f6828b59fc5408b1f00de033207bc73d164d0336b3f80cd1501012e04d80f716da2da4025803f0ad645cc3c2814b05da04de1eb814481ef052c04d80f702b61dec1868f5e81ef026c2d1967f0156) (q (ReplayFast.packedGroup 6 0x502a04ac00d00a203fc6ec80f3159a31f40a68651068e319a028c5bb00a200b2039c14d001a05e424d89c31829014607f809500a205f4006807303ea02cc3b882ce83eb00349d485a3016710c49d18c7a80e703fc04a8051001a097c3a183b900d602d41c0814d001a18cc1168b2e80a30afc0288221001a01cc2188c5d141e284ca22856704aa21545c992c506e20c22039c00d045a25dc4bc842d136e0dc412a8afc80a30afc0de8bdd00e610c40288a88812b03fc04a817d2bd658e40db886b268e12e400680b318d2317463d963718ed02ce006814d069e1f1c0fa86a507a610a449480b318b507d62ae84ff0b5e00340fa8c6118da1e2c57c879882fb003407f83d1079205f41f782cf8ae6168c0d591290c1a1eea0bec0ff07a20f240a682cf001a05f431982d708550f4600687430ee20f341f743c9801a03fc1e483d107df31ec544873d18ed0f469d781ab29de118c3dd43c981fe0b3c1c0c14d001a0fa40ca8361109e1eec49a867907020f4c5cb438186e22e6a167c00d0791025607f834701e63764006857300e631ec5448c5d0f8e0e045c9867511e60e343b787c1012a13a43578c68812b19d40068a0f14260b3c4158c69058a0252039c0730e860f3635188c9109e05340068195079302d4a16407391e60034039814d079219449f4837115290f2621580af087d05f6006817c868f03fc0798dd90ae613bc30b8673071a0d0c51493510a9a11a42388039116e0d1c47f872722f635a212fc00d0aba48f40a684951675095627a867505f623cc1c6882b17c908862b98dd9057e13d4b0886170ce60e34514854d08d2523c45b81212b71068e6cd8da9091e344207fc44b01fe00340d18ac9191e09542d293a918c6088463c93af268e13d427581b706be31bc59c881302f222d490682e515fd088600693a90442318a12ac0ff001a323c0d18ac9191a095463c93af09e213d4275825e84ab003407f8255191908860a6800d079257ac1108c6e8793126c0bc8b3884bf0d7c637963718c509562dd802d01fe003464781a3159205341e88b392bd658e46378c63044352f445f41e98976105428688bf1e9a1b2c2e095b10e4d04be006938d182903fe2dd802d077616ec01683b3025e03fc2dd802d001a324411081e918f908862dd802d001a4ebc9a385a3015206ac27884f50246049c1108177173907a600683f10d5a50b2097c5bb005a0ecc07f85bb005a04bc9d0800d00a64ebc9a385a3015213d408e8127028f0ee40a34177aaba0fba0a3c06b0d8a1ab40a3412f8f0a03fc006817718f64ebc27884f509d63194644812f08fd05de07f800d029a0f34af5963908fe097c63240ff8b7600b41d985bb005a00340d185b3159a2b2c3c2842115124ebc2b585a3015206ac25c842703d203fc1e986a5158224bc49884e3119a241421585650c9a1e843888743058a53bc1e4817704a9109e9d784b90f8e1e1427484ef158252d42154421801a4e84565434f88423222170cf072d5a3fda0d1c44b03450b5e39e8c608347003417085bb069e12246478c8d0f8e109c035418b80d602bc50f8a2101d216cc0a68651032a318c424884b0ae22dc45ee88c3115e16242c5858d0b1e06f43cc818b22ee104c44c843305ae1f0c0d181a7279e154c331873f0761109e35680af274e109c49984b9109a4ebc0ca814d00a50d3e05785a5077a0eec0358c1f0296065442588af069e318c5b895a906be56cc637434f815e307c0a5819510924b141a5c5670e690b862dd802d0772003403582e10d5a109c9e6844085c316ec0168569001a03a41dd83b9192201ac06080af05c211fc1a586c5069e3a8a1a5c0af01d213a49d78e9b00a6134c23c843f18ca39f403185710fa60bfa170c0af1c8a13041708e9b08ee170c2e28b7118ca01bc32a8dc100a6592c1a595c4892f1dcc51a4489877200b2242c00d191911fe0068c7088ef00346444473801a2cea232c5850fd511763c885730dea0d0c3e04459982a31741b3934488a716ec01643ed829a0dd47a2406196862d341f680610ace37342d68367107233b4465444fa7822caa21ac1790869112e2dd83b30059062e0c58c6e85c311dc36a82e0888f0f941d840b1951e2d5c5a28b4f0ab602c432a4443906a1902220c79b27ae014a21fc55d029a20540ca43f18e9a0fc221ec143029a2f9c63e44358aba4ccc0a6881488630034599442f801a2a0a216c00d165d10ae0068abe82ef4644282808b010a48dc02b8176885315dc9e188c30b0224bc3f44421992231ec632867f18e110761ea960e820f041c11543e798f2318c1f38c6e88333dcc7de832d1ecd105e0558b1c87fb4e743bd815b1e890fcea578b3c87e3210498c43efa9de095612e825508c618c48d043ed968601bc54643e9829a4eac9a043e78db2207a1e9c6a52bb10f463e381792bc650b21e6d3a1045a2cea1e4ca9508b22afa1e1c14d00750efe2b18de4870b175c2f086c685d300a4174435f801a321a1a4cc95194e12ec65c40df89aa037a1a3c08b1f8e15d401c8468867715bc3b087b8865f003450b42f1881e104425842ed8faa359a140c6112c8d05c601a8170844b099c132421385222f8a0f4c00d158d078e0f481e70bb236ea0dcc00d18fd058e0b19532833f188c2fd865729924aba0cec5fb044a52ac01341938a0a27aa0c7c76123d9) (ReplayFast.packedGroup 6 0x196460c40a9801a11cc0ca8b1c814f01cc030805100660e5404a807702aa4d1a04ac00d0a1a05341fe40738776018400680510b6602a404a80a7017201cc2b9879108ba04e45128c771426283c35280bf18ba13442b382cb18d213ac2e38d9d0b1a505c40486530dd60f1c946944329f221541b0838d067e03f49628173172640ec105906a817f014409c800d141e284c22e81790cda196c1e3944310a648340cd407380e601840068c8700ee4ebc27582cb18dd029e04a80a900e6014405394af12da48f2053c179001a583c053843526660f1c6318063109215c49d484f1118616343cc88090826595204ac0a900e6018402880bf019a04e404a8430819b003459c870b00ed02fe054807300c20034028850d017e15cc3c88a2501b2107c04a8b371ab2033489840d980a2003403080730152143405f845d2c7219e457e800d077201ac1b88388817f321c59c84852c7257ac1f340a980e6018402880a9032e05e40de9347016601dc544924b24460f1c48a40b3832e06f4059924b078e583a059c197037a0034564817b01da02ca05cc073001a0144242813918f502ce006816f18c502a6039800d00a202a45649569150502a6054873d00e601442399569090902a60398061001a01441af9569166d01ce03080510f3601cc0cb80b300ee168c05487cf062603ca054c0610f3602cc03b9347275e12e40d585a30152003405c93a909d6049c08e812302ee051c23b8c6508fe2e6c2b4838701b102e6030879b016601dc9a3965300e502ce9e080738f360184006807300ee168c05481ab01662cdc2d19347275e1e6c0de83130246049c21681770c9a2bf4341838712fd02ce0f8805080e70034039809500c22cdc1dd800d08e603341f8409586da0142039c061001a01cc59b842f07761cf4239407387760034a16806100a2099c06086c5223a0c1423e82e680c3038c02880b301de01840b595c7005e02e403980e300a202cc07794912b8e00fc05f841d0a6e13d45948b4d012a2d0a05fc0b302b603bc01f807301c60144030816b2922571c20e8b2902a202fa071c0ef00a215cc3c8968302fa596205fc0e30ef62a3418680bf1d5501ce02880b301de01840b595c7005e1e6c03980b9a68e15ac2d1967f017101cea48803f03164e34039418b8f361dec79a815b03520fb205cc1cd062a02e4200840307f229ec2eb85db0c1a271412e81fd076a2552077c0b3001a014407782bf0316014c2188c1905e65a0a0c5c0ef031602cc02881df0ae64e242d28b910e86003491e8b1d245611ca0efc00d16724564a5740ef83160034030806b00a202cc3ed85b303be03bc1ca803300a615ac2d181cd0d9206446318ac9062a4bb20efd56900a1062e028879b0316077c029418b80a202cc006806100d61e6c077c50d02b605343ed800d072a00cc1fe85a5272a1aec3fc874328763cfc20a845881670ecc03080b1801a50b2030c0510162488405880b300a20184077841d007d01ce0bc807281df54cc370921f0a8e1f6c13385b301dd01ce98a844e80c301440589491031601cc5b480b31652487c3c195c702960d9c0f4803f268e59fc0e68401151a0c5403041e98a1a1d543bd815b1e6a3d120c5c3b7016101ce02880b10166487ca9985470dc21f6c13385b3031602d4a4882670a1a01cc0a6877b061a056c29b80c11c51062e01f80efa75e168cb3f80ef039a0c3c38e871514aa208a058c0510166099c1e285a50446279402880b304ce0f1400680b103d2196460f40b18b4a088c9ca95c7001a2c745988b39165e16b43c383690296077c28b805280e7571c0a680b102f2029c98a807301a63262059c3b3016502c6a4895c7029a02c494384f5037616342e78541100e1b2c0c586ad0e9a4c6446488c3109e24bc23288e483172d3c45f8b44816314343cd80b5078602c20bdc00d02f62b22059c00d00a2077c0c58053141e02ca0c5c051077607d413395c7001a05340c5822102f248f4a5788e50e860d8442294f923461a2c637418b86da062a110c00d12ee02cc59c418baad212140c58ac883eb1e6c0f4c05103be014c05a837507d1077e2d18223057d02ce02895c7005e15cc059845c836f234488a40d1877a089c2d280510fb616cc28293af268e15ac4568d9709d6049c068864082d316cc28293af268e168c27884eb024e1a5c0b48aa327910656915843082fb0fe41fa886b0e321f020a7c4031fe102c65478b4516d201bc05840ff9fb6123c7f840f38ad61dd424b40b38c9648541a183312351029e0bc836e812b4ebc01f815b029e07a2039c17905b101462dd802d076601441dd845280a3003407f80511922025461180a70166003463380a7167a05e4611814b0ace01cc39b8c7d00de4ebc15f8acd191613ac1658c728167003459e83130b46270c63e40a7801a308c006814b016631f49d79347036e2b3405380af1092212c96288af01e60d2c63340f3897213bc2718c8b070631ca059c00d0296077c464884f014e57acb1c8dd918e6319c22d8c8a814f00349198acc812b003402880ff01e631f404a800d167a05e41f9843d247a0d8424d874318ce1eec33c837117390256006805101fe03cc63e800d00a2025464580a72bd658e4639845b18cd029e006805101fe10f456680af0ca206541e68c6710921d0c461843f07d21e6403180a706c2))))) (q (q (q (ReplayFast.packedGroup 6 0x6c45c6838f17b21d0c1da87e7179a1614b31418b809a253c0c08c53012a0ed45e64183871e574c5ec41818c8623849628563013601344a78735157903562aa82e681971384032409b8136032c02680d500664d2a04dc04d0196003406a8c1f013616ec32188e1119a4b1428187bd00c618f41ca83e3030a1f6c00684390d0e084412d8b8281ab55a404d40cba4ca013404d83e12d063c3403d81b50fb616ec32188e1119a4b140c280d725c2032ca638a9f09221a1c3658543005e031c30380d503021ef41ba81e5083613dc1ae8559184906061ae8c3681ab00fc0ad814d25e20d54778407b87c25a0c0da8181076e1f6c2c382fd10225234a458183290e0e5c79a879501aa3f4403d8b772a521bb4310409b8ac6190c47092c50e6a01340c785630c862384962818b032a026c00689df13b61e2c0cd819f849e307a0cdc00d13ba278432188e1258a237c32e88dd0ac616ac00881911832247c3cc80711706104c9c58c14832b4994026818f0b760034024418f813606d40c783dd26960d84a9a418f809a026c32188df076e063c1da8195179a27fc62c41958ac6519462a89fb13f2093a0c7c1b525aa15242a183dd05fa16e4a9a8fd31f6a0e3cab082ab1f15026e2b1809b009a190c47092c503162b3c0c74191801a050c0a682c8831f003439a8c1c8317003439a8c22813706d4026818507ba032c0d7818b0ac61bcc3218ff511c24b1439a809a8317158c32188dd11c24cec0c5409b8136314a0c5c0c7239230ec36c835c82fb08340cf409384f2024a0bdc04d23a105de026826081bf037c1a44173809a00b20b7c04d03ed05ae01f843082d31e3c19d41678f1e063a0aac04d0789051e02687aa8273013440c4131809a2b8a097c04d237904b61338b20820f0b143e440fd8432351a066c04d1aa502b63ef88f4812720f417a404d87760132038c4ff029a1e64465844502d90136028804d012602b2026c04d012601c41d980cc8163237446f9267241a58d43ff404d81260f5c3c583b900ca190c46e804d11bd024e00680b1012601c402883b3190902c61d980b107ae1b3c4ff893a81ef003450d4093801a0ecc04940f39d6e2a9c5fc8aa081df2a9c5fd8eb681db2ff467d8bf081b339b413d9012815b0ecc05640d1801a2cd2066c00d192101ce0e08fd280e300341d9807100e6033406c8051166a2e541b885b7038252bc63a85050ade034463f83b900d60b6c07b830106ad03463c887710ade115c8f8890127360cc406840e38ade1ee2068c52b081a108c004933e80e701cca1640a987f20fdc53940718766034403880511902320c06c8b3501521d0c3b8923d18e902a61dc806b00a223cc63f86a7077202a403540d980a203440389569190103461d980cd877201ac03980930c86237c90680cd2ad22cea066c17905c903260b3921c80e300343cd83b300e250b2056c00d190501ce1d98073090a01c60068073076601443ed80c907c6061403882671906078456580c7015a11e424940c980e601441d98c8325ee2cea05fc051038101c6343837900e101ce1d987db001a014403980bf01922ce421c83e3030a1a1c038c07107590326006807307660144a418c80817f00346408ac9038e02fc1d68b38817f02541af800d02f208ac422920d2346237c90d944f11da031c637847b18c501c61f1826707d6447410d810301aa01c4173407380e60ecc0068051017e033459a843907c606143ed868700a20dd42b480d1067e0e644ff891910761ef406492c881a300344ff8787123220ec3de85032a4618f403182111729033602880b8817f00343ed87fb038e2b14083902680e30cdc03840b9832e5a2a05bc0211fe102ce15882bd210902a605a817905ca211442591a310d2510c90d82b104f9029e13590ac80e7059c475406f89be01bc46688a3258a01ca04ad15511be483491c862680e70b4c16840619d1e431c13c911480a301cc028922100e60edc054807300a2029cb3f803f292201840598095083a2da2059c41d16c5025603986a5076a025403980a72cfe014479a815b00c206ec362921f07be150420285cf024a3772054c05100e6029c04a967f0ef600fca48815b1e6a02a44d4844e815301ccb3f803f03764602053c073076e014403980610b66029c28293af268e15ac2d1840108060fe404a87db03222024405854d0f2a265c4e680a909c612ac2529575016e04b44e285a1076a0ea46c440a99392141427d84830b4204f403d8bef231e182c3bc40a780a201cca48803f012a107479a815b0ef60c341f68b6924562ca204ac3b300e701840288073012a169405394f7016629dc9d484eb02625a0c1e380a9270a003405c40a9801a02a460c40b9966e10c4598845b085902ce0288095014e491cab481bc814f0254028807300c2029c0598033072a0342059c5a527521f6c03b815b029a0db40ef812f082a00cc1ca83771e7d02a6006960f1639029e04a85a500e6014411383bd044600cc1ca80b5018206f471b409580a201cc03083c5014e0db404a968307420e7cb4183c70fb6505c2b98a2502d202a4b07800d017102561b6800d00660e5404a8077275e168c27880b7016605e405f8c1f121e318a05fc0bf2aae0034a4e8c20817f00342808c1c8167003459c841708e5029e0288073014e1e6cab4800d037a4d1c05480b30173) (ReplayFast.packedGroup 6 0x56a204dca1d0026288420685e50bba19ec8968a0880eb0034017840d0822103c8ad8175051a018c32f8a0880db00bc27482f1018e132c9438a13141225e490d814d0321004e03a83b5003201b42f485dd0d863e4c00981e4810b0ed407980648027004c9108075810a01d407b806d001a287426a801112f210348308a9d1425004e036809b00da004c089869c8157289c5118011128225e2042c075002600bc04282f1018e036c00680bb01ed0216042807501ee01b4009802f0972139c05580c701b6003405dc3bf12f102ae07b802f0822103c25b86cb01560b140068a1d1412288c06b85bc815717742f486bf001a28745048a230d4a159c0088faf1d7e25e41588a7e810b01d407b8011038101d603680130ae617cc3c8820e80db004c0178587047e13b41bd80c700da1334a7b82bf001a289c4bc8a23142616bc0bc921b0f8e0634429406d801a004c2c3806d010a289a036c00d081e00bc009858706f613b4208806d1316286c1ed83b7015629a43e3817913d901b6036800d0026161c1bd8075010b0ed417e83b71ad60ed42f485dd1f261b1c0f04075937225e2036c00d0026161c1bd89d7141228c44bd8a3d076e250451c40138176018c0098143081a00340a6814b142626fc4f04063801a254a009c0130016018c04180bb001a268c036807480c702ec017800b0026056403180850aea19e40bf84b909c603dc2b1864682b302ec0068aa900eb056403a80f682b302ec017840d001600744ad959702b22824a6b8dc481770ed400585dd019606042f483b5003209942ee86c3076a002c00c80bb00ca07c40f04181876a002c00c80bb005e10442f4840f04ca060426580dd03d212da0c0c5e9076a0064132800b017601942ee83dd0302078417c81eb03e3100c4fb418183021c8c38b84ae830317a41da801904ca488400585e50bba0ecc0f781f1071e06020f8c02f00161794009808303fe37ac0fa84e50e3e07c20fac0130bca07fc0058083095e4b0467a81f1843a1f120f4c7150e3a07820f2c26503c30ed4032800b0bba208c065c04d03dd02ae3c58a7080df58bc7ba406b80de23b2032c065019605ca032c00d00d602ac1db806524420044a41894f1635032e006806b244202ae02880cb015601346018501178902ae065804d001a01ac01680ab03c2300a055c0cb00a202ac58940cb809a0034035801103ca07a458483b7019507a697b81e58022520c58b41e1a9222c5a055c00d002201ac0268bc501560d020efc28928e90736008802c837f34046a441bd8da20b920ddcd571aca344a0dacf752c7e09a47d0411d823a026415a41b186523fda0d7d15104c906ae13c8e44835309cc842419fa6b226720cdc89d1fe106567ba8ff104f639120c8c45510a5063632e920d031a121c3cc40e7825204cc25480e6831f139c33e418b8f2618aa0c1cdad1b36143c68e417f881e1034234416d87aa2c920a4c01102e504d639f833281af378c16340d5a8a233a203dc7db00f60352057c0dd0d3901d62b1817f0c8501c67b3831d1ed101be03788e0809f16ec008804f01d200fc026814d015d013e01f8847009e0ecc01f855700e24dfc90e407180221274594404f876600fc910804f076e155c038921d11be23840a69239258a1cd40088b2b123e060c57d404f876e48841d9803f0aae0044038921d11c24b1402787351655013e1598557243a237c32e814d24f6180c3e3804e80e300440a68b2d24622db2027c7470aae487446f865d0f322384962814d02da00a448f840711ba499c27f80110b561e2c03887fd1196189402780751042209c20486d5131a14fa057c15b037e3c1a04dc5e50bd21bbc25740959bfe3efa024cfcb1f7e0d4c7c54011a4ca0254006804d01362abc2dd81c70c86238446692c5002206c45c180d703c255a421c88d7183e0e543174011812a003402689db13be308c0cf804d012a00342dd809b038e190c46e8c23239230744ee89e1009206440088e3c812b4994026809b015e1f6c04a80d587c2522c40586e9062253fc06a40958292013405783e12d06190c47092c5119a0edc04d85bb012a31540c587bd277a140c31e8135007d02560a4864311c24b1446688df0cba013404d85bb012a4c6401f818f0e761ef42818c2b0c7a04d6031856d27a2104c09a418f8e7a052204ac04d015e0f84b418149189e02541da8bc88293013405783e12d06190c78688e1258a233446f88ab11ba06141db87db013616ac55d8ab90f7a457c22f850306ea17dc6f88149031e1be43438d8f20c60b5407e418f80c6457c3a287bd0bee18f43c389510ac616ec55b959f0c7e2ac42b693d10d4a135420595868317315439d8c2c815f0edc057418197b219d417c95270c3207bc69f800301f3080c98f40af8c8623849628563009a02bc07c873518b103e607c80af0c862384962856303021cd402689f913f6062c1278c548317190c47092c511ba499c3c583d703621ffc4018b8b0b0a1604365867505f21ca4396869f097256d20c0c0af0c8623849628563009a1cd432188dd24ce1b4c62840f9815e190c47092c50ac6026c0268735157502be32188e1258a158c39a894f0302190c47092c5119a237c32e88ab009a062c0c78c57263200fc057873b0362140c6178b8d00c615b43e981e501f230ea0c7c64311c24b1446f9239241a)) (q (ReplayFast.packedGroup 6 0x1440e08106825b01348a7801d02aa0a6c1d0812c80b701340a3805b2bbd04b602689f1019e577c3d885210d0a364c6ab831b1b09044e7e581b11ee9041e00e8155053635147e58f750d0a0c6c1d28fbe820b358c6bb826b1a2103de823826f1d4d03ce20183b5009e019206bc291045e3582042c00b11762202025c04d13920ed40d7401d81ae012c00e83b5010a01941b380211f9a0372072c3251f91024e07280f3063a024c78e40f39a4a3982072cd0d04da09cc18e8e6e81bb0ed40328fcb07fe06ac7da40c19052037418e80c0817702ec07290df064a444a072c0bb06560c7487b40dda1723a0c135908a81af012c0cd40cb9eb60c7487c404b803a021444e804d076a10040258aa1222a032c7ad92952382451c2ed831f229e43e2065c04d076a0194195831d228e43e45b783a3014e3a8a025c3b5080610041fc801d010a0134032804b019619c400a8fcd0bb60c5c1b3812c8197035c065404b876a019413982790096421206bce7d1d2209b41a88e6d07463a1a065ce8f04f2431a060cd0d1e4502ee7ac8f39063e3d0a00ec3b5009a019400e889d059a0ed402683b711a22a8204dcd8d217209d47414085913a0214026801d013602ec1da804d076e234405ec3b500ca410c86c8269215a0e8c1cf8d2f06a2448a05dc085076a01341db801d11a222740a7409b810a2274026801d01360ed402683b7036d026e04283b5009a0edc00e88d1113a10047f840858176227404d8085009a0ed403280ef2556272c1d187f1064e01a204dc89d076a019420080b7076a0134032889d017603bc95584010746026a042c0bb113a0ed40328adf206a0e8c04240bb913a030405d840307ee0ed403280bd00ea0414a639525076a01945838163016d03061fb82c5076a01948918959206e09c41d1909a817b22741da80c100e902ee1da82f70182227403a40af876a01940f8882281571004539409b9a5e3dd41908c091e6501b66c6806d1e2d021604282e3013602ac13d835b1ce102ae85c831b2185026e13a8c12810b1924602406d863a0852035c4010451018e1ff89f0807729140838d4b07823a341918e4e8037426488a82731d1d005e137903480131aec03240018002003400b801112ee27742dd801b0012074c0eb81570296070401d8ef706b23bc2027cfa11eea09bc72240499eea3efc1918ff6802f014400b403b80024e144ee402f842e0e2a00bc32f00030edc01d802f03a2074c000899f002e10046ae4017805e00044cf81d103a60822000c02f00020ed42638049002e10141e381d100ca07540da40178012005c5f4404983a20ed403281d501d900be1da80650bde07540e881d30bbe075c01d802f00d60124490892b009e018c1ac8323071e1de47359050809300bc01d85ef0012005c2ef806d071e1de4473804880db01ac017803b076a002400b840517d2131a035c1d1003600240eb83f506d5018e0e881d304ae0ed403285ef0bd6075400485df03ae208c49584430d820c6c1a9831f0cea1de4801404f83aa07440e981d7124224ac1ac8ffb1ff209ac723402f876a01940e881d303ae013c03181d9005e10045264063809e01444d789a7002225ac4a084e113625a0c4d5404f807601441da806507ea013c03189a707be0f744d8894112d5018e0e88164809f07440b289ae80930ed403281d503a2006c00481d71a463af4192815700d100ee1ff840303a6075c024402f83a2074c0eb81d906ca40ac1fd8ffc803b00740288c46803b0044a418b268033431c84c826d2229004e0068c1a8017004c1db801d0026169c005800d13a225e2005c01300da00740058bd70171002e00680630016287400e80130b4e01b45e58bd7141201ac07b400b803a004c036802f2b5a002c1db80b9081e00bc208800b22b60dec00983b70175002e01d804d0026013c0058019017a00bc00e95ad0bba021403281ef09ba0edc0e189f6810b0ef4009403b8026007401785b508220ea41764013810a00ec0558013005e104420780dd099612dc38a809a810b00ec042801101ed00ee01d801281570034009823f018e11d4365840f005e10448ad837b010a01b45118a2712f24f841ed93968027021403680130bd217942ee86bf015602bc33d800d1412288c9758a1c815f0074009818f005d02ae2ee85e90d7e021400e840d003202aca65914b00c6003451193f9143902ae2ee85e90d7e026e042840d0016006405e81c71b0102161da8f93076a002c2f485dd0d8e032c03ac3b500ca0214201819480db004c0288a6300260044a418992809f00742d3802f0b6a103400584110a0e01343f987032c3214b201dc01d2b5a00ba00ec05100da004c0178411003a00ec0068a231442284c3a685111412013c0ba80aa809f01b400e800d1446004c5108a130e9a17b42ee87770bd21afc9618a1c807703dc00ec3b500ca01b40278a690026298c072803f0bda17743bb800b003a01340af89f303de4d740a888c31e2a00ec497827b0fd901b6009806d001a01d4531804f144101d6006806d013601d41db80f712f2289c475817911ba468c240929110fa287403180c7047d01b603a806d0be6026c05740bb801a25e2036c5a501364e54006806c81370edc00889d301ed01d61db800d142601d450e80131442156c017809b017603dc26a800d0022349c4bc40bb8b4a) (q (ReplayFast.packedGroup 6 0x396c19190711226122c83441418222036c02180ab0356004c0a0848b0546422419181968283074c74e41118222010c38f906d00861c4c38f81ab22760aec85141118086075c34f81112a064342088d073008606ac15182af21421c5485240db8222013407080da8223079413e8013009a03ee1ca89ca81b7004c13e8051038207940374043808606840d5804d05ce073202dc0130fe600ba021c39d00a209f414981c7034216e402d81d7009a010c3f98611028205341d291af036655a43d981110212036c0ab806908da1bfc37980fa8087010c0d581e503ae004c0bf828b054a07a680981e91e4d0a4e0d0804300b6079400981ad045507a619690b0835b05041d2839d03590686021805b03ca075c009804d00a209f40e0806f1e0e3dd41968ff70fe618448d787b3034105fe8108f33065a43720b1c41929b23c12083cfa1054a3ed205ec00d1a622bf203ad02121ba0c8c85e404380b60134000827d02b60e541c8856f00ea1fcc05e81e920c205fc021866f0f7101d6026805b02b609f41ca856f020e273400080750b1e04f40b189d5006a0a52083d53d066501d613e804d00b60e440ad8505139a014403a8299038216e408381ab03ca075c0099551040625a48ea8293052f0a5c3d28323211e0aec82d429983ca004c14a8048852f43ec1919148852b09f4026805b07220e544e681e503ae1ecc12c95510405041e3088521236901d6026805b04fa0e54028807503820386ab481cc80eb07940098049009a016c13e8391139227340008035003e04ec11d815b072a15bc30887ad0a42038408385b900e903ee07d913a820f09f4026805b072a1eb42b7810707c903860d581d7009a00041d881510b2e18d4070405b802606dc02d4293a0264114148c2bb20090a3e6c28d57064636ba146c31b2219027e04f8448832f42749ec90a6805f00bc814819721f90a2e8939037065a3d2a144c013045727d47ba41a1873a18448ea91752a8a01a20cbc32d1e7903ee00680fa82db06bc026802102a60e8c2ec8221019301bc009407da11e0c8c858407ba0f24014191905a8027013402880c9002603240268051005a4884624801d00f601f4592407b809a01ea03ec19700a20324026827d2a66487c36586e90f0605b40bc8c3301a60684429885500fa483494e8c2904560dcc55a87bf170d032600894830191095611387ba8193013412a83b701922caa12ac04d001a2c72064c04d00a22c942b180c904f902b60568254850705fc0c940fd8bf2114407e42679d0e38ac1928ea681633ccc85e832521b901d62b7868480d301a4a4180690c8600445b3878b00ea0f5c058407580ea02d413e4075801a01d41338b37251201a2133c01100d10216133837e80cb0214032428184ce3cea0cfc267033d09f61da806484f7099c1c241e384ce078a138c2672a29099613393ea84c3099c58c425f84ce25c200ac2670029033613380cc84b7099c5e3425784ce2dba12ac26714a905a60b48064849f099caa4423f84ce4b6a11ac2672d3508061338200845b099c449417b84ce05ea0b7c26702dd031613380c4804b099c012422984ce4d62113c2671c3108861338670843b099ca2e421984ce300210bc2672a6d085613395648423099ca29420f84ce5402105c267279d082613391a6840f099c6fc41ff84ce34ca0fbc26712e507d6133929483e3099c95541ef84ce47a20f5c267236107a635a806483cf099c8a841e5853601920f0c29300c9076613381ee83af0a5c03241d5851e01920e9c29f00c906e614c8064836f0ef403241b5851201920d8c29100c906be14a806483570a2c032419b850601920cac26703d5064613381e6831f099c17f418d84ce0c0a0c5c6b300c9061e13386c482ab099c36340c384ce030a08ec2a100c902f635e806481571ae403240a984ce055204ec2ef00c901d60068c8a80d3014400e81b880cf0ed4032801d05fa01a40558069076a0194054806900ce050c1da8065003a0bf456f8823080a1fc405e811504e20eba034c06900ea10041da80651fe209dc185407588023dd2033c01d05fa01341da806500ce100403a822880cf0ed4032804d003a0bf4034806680eb4aac04e4069803a0e7c17e840500ea0bf41da811c80cf208c95580688017002c033418180161c220bfc00b257d05d60058a7a82d3002c440416580161d920b1c00b030d05660058b7c82a3002c8c9401f8016007a06ccbbf278e09c406c414f863200b207dc4c318be31ac2628c7e80b7053c02d856f01f5016e0a8805b003a055414d804d046903ee00581510c22053c02680010ec203ec347818b0be103ee02d801d02aa0a6c10380fa82af141428e955881f7591400e805b02aa0a6c028804d039a0704870407182ae03ec03841579dee3be418d8eee82a3016c00e815505362f520a7c05b003a055414d804d17aa272c0a6c61125d1016e026805b02b5041e2db87d907421a1202dc00b029e15bc083801d02aa0a6c1458297009a00043dd816905021f042a592bf229e1a3c0a6805a829f00740aa829b009a54f4aa5914f13e105360a783a10299053e81090c7063642f20a6c14d22020a9484c414d825a0c6c87d82a9211d041ea9e8106825b404c1549044820f002c026914f0c1200740aa829b05160004aa89193025a0ec42c7818513e2033caef87b1003a) (ReplayFast.packedGroup 6 0x9e403040a786c2081c00940619d0e0c747154003818e02a4001804d04ae08b4055806104621fbc3fa80a721b2013412b8003045a02ac03082310fde1fd40538e7d04e642140268257045a02ac001806104621fbc3fa80a71af235dc10e85a0814f029c1d180a7073e02b489182ab20ed02b606880ad04f233f41558d0681a309e467f40a7819e09e405340cf9cda09b475140c780c210040268257000602fe7228ff104f23ed2030c04d04ae000c03040b39a0a2fb46c54003817e08d401b8003016608b205fc7f3030d02ce3f9816f02f609ec07c40ab8b1e02ac3f98085040102ae05583a9009a095c414840114a502ae0268257030a01440e083a914a502561238260811f0044562408180a2071a03dc3a9015901d617e801c80e71fe42d3825e80cb004c13e807300224be4032407380e623748d1827d002600448cf806480e716fc25c827d002613842af8c63002201cc03a806518de031c0bc92bd22f2323c37484d506bd01d6009827d002201940bc8199251e214a039c27d00e6004c0088065233e468c46e8857117254e429893ac80e7004c13e801101a601962708b3880bf048408a811c8087004c028827d008603449c283c72d0605ca021c27d00861d0c009804d0296017c0478f0680bf004c400814b0c86500c239405d9a4234b418d8d2880b302547e5404384fa02fa015c0b31d9a0a94769400984fa014401581c1001206ac0eb810700e500ae00480430156013400081750399003e026839080130e74021805d03a60794004871501b600ac007891300bd00ae01580db03a60794021818b0156002402c806500ea06ac0964075809a000400987130e2a18dc0c086f71cae44f403a823b28cd01d6245903916fe20dc6be40658012036c02181e503a6244c02e871500bf395c81c848b2079017602c8009035607940964059801207940eb9020805700240d581e503ae401480982a32041002606d81e500b218f40eb802b00ba096413e806523be1e6c00480430df2074c009807b02fa42aa02ec02b00ca002402c80db00861be40e9804d002609f403a805d072a08142fd879b040618740ce865711ee217c957808080bb02ac0c5800104fa017c02e91fb03f205a41ca94270b220a0a03ac04d04fa0e44032402b8056019406d803511b201d406780090356004c151807c819f00240f2807b002500ae0158075801207940eb8074805700ac00481d32156004a040cdbf064636e2015c059043e03a42fd80430df200ac0a0406583ca0024007c9f100250026007804d0086036c48980590bf6072400481ab03a6075c06a806510ba219446a8081019e1cc407a9085219e436c3468407118d03d60268043001217ec0eb81d31226019443288d501021dec286871501ea00c486740f5a19e113486940d58086035400780db1226016437c81ab03a6044489987150bf63a54895802b01ea050600682ea82230aa484f40d581aa003c026804300b217ec0e480090356004c20381db10ca2354088861f238e4f8c3cd8451287a033c39891b70d1a37ec8479467063608ec84c4111801e076c431889701aa013402180db1226016400481d3002605343cd943d0ef614340fe803105d204442268140829b003c0ed886511aa035402180db122601642fd86f903a6004c32b85d10c3a114422681fd0222050638a81410476382a088c01321f6384418d823b222d035600780db122601642fd81ab03a6075c06a8081009a010c00480cf0e620164088800f01b6244c2fd81ab03a6004c0a0871506ce418c8829099222e101c0ed868d039504460268111027b09f41ca411181b601640eb81d30356244c00780d50bf6020206ac5fb11ee217c0ed92af00ca39641518e6681031e6c02186f9009a000432b861d02d21d840ad406583b64abc73a400f809a010c06d814700b207940eb821f041a414c1028009001e04f406a400f840a18f46779305001e0024000803528ce178ca1e930300c90166088814d00b2004c040832322850206088814d21e90166088814d01b6010c0d581d303ae004c489808102a20c6c85b908900b21c5415490f282a343048818e892126122c88387150ba501668768e81091643a2007c00100ba016412e800f0c72145439c8168801f003c001851b02b902060a38111029a036c021800903560134000827d02ae05fc040805f00ba07e40b487390aa604f63da851b0ef5020613e81ab022205fc0a380810a82154433240818222010c004804d0102080ca1e86372cb1020613e81ab022205340bf814700860024026813d01020f94101943d0c761ed42a981a51fd504f602180ab0356075c026800102a218dc8a0870121a902060d5808104fa06ac088817f01b6010c0a38009009a0ec409e8203287a18ec3da94da82ff16e42db85910b26111a0abc14702fe055c0fd417f8a82152cab0415780ba017c02180ab001201340ab95df0ef236940c941578bc607f20a6c043009a000431881690a12036c0f2801304fa05344f8828f047a55843db91de829b09f4021871f01b6074c0268013122605043d9823d073505060bf828d21e1044606d80430356074c009811102821c4c0a6891302ae05fe0bf831b1d0e122c875417fa20a122c7474157809a09f43d98394829b0a5c009407580ea004a0a0c14103ae43520a0c11101b6074c009814120ae)))) (q (q (ReplayFast.packedGroup 6 0x50c08f8205005a01047ba807f1fb64184054800900623fc4267848f1161010602881c1009a1284020813f1f7e053c10c8042829f004c7fb8141063e3ed47e582311f160aacae5411f829a013408f8975069a051a08fc051002601340a7833d0722047a0a7c0510382004c02683910225053602881c1290a004a0a3c3910f750516026829d007a38320a0c2452d5101fe291851f00fe0122070c04d01c1028e051801282731fdc8d941198152010a072c3392bf1035e07280d71e0a0c747de40d7863e0cac77b40bb802601341408257048205b405d4077801a01da069c013001a053c069811901ad04de120824e819f079c06740e59f6e039477c412d8026302c1d181be8143046c05b40978312025c2d080a101b1047e0e08058807b00f430781d8811f023c009411982f206f2069c0d318f104461b18076811f0034047410780a23204032848481fb02ec07e8279020e2432036c06d180903f607e833480ef01dc06b40d3801a004c028801101a62ce2086c00d18f102f60f980bc819f2724112409b86c20df4195831f1e6d00a65538029019e026c752820b073e38541588e9080530b1413c826b215a004c0019147005201041d180a2805309e4026822922620b140019147002609ac85681d90322183c1d1913f21f20c7c88a80950462383c014907681372a9c16280cf1d461bf4344804d0026000c1148ea71d2a17f4203810d040a026c0ec860f07463a74743861f039e0c7c3998e8f119e234c123875111220ba46e0409b8026010404d410d8026093c04dc3a304cd01b6036827504ee3a2c18d809a820f041c195831d2175041e798831f1e5103f607e8e85063a3a3207ec32b064a39fa07cc0f9017608c408380fd20ea0aac89041079e920aac78d40fd864a416415590e481f3435c7978325217103de124823e81eb007405440e98b42036c1968d1c814f029c02340778026014403b8179289a280c64040d78026014459a8b3902c205aa069d44d1901031e3ea807b873e0e8c03d40c581ee42c2047c14b011e34c454140b3a2ea20243478158811f01440474045806e0112053c26704e6451c051d0f9064a3d6a023d08f1e4e0c94858403fa08a42bc1378ea480430264061401f8a0a011c01f801f01660084121811703ba084a010c0b30042046c0404021816604e406380a3016606c405380c505f60a1401040c78166007c2ca85450b1214ec06385c901a603147ce80df1a75034e09c80b2818f02cc282850b023e1494062c0a3016606c401e80a7232a0082059c0a7003e141421281a2814f078405180a71b22031c10a822f0672257c6af40a7814605140628d1c808f011c0538147016503164a58d908167141400f84250305029e4f38047808e1424285804d062d011e6d480a7008e08bc13f8d630026075412788c104e603d2023c5050a16011c020804d02bd011e05380a30a0a007c21280130166011c6c340b3818a02cc68140c5863a24da059c505003e10942478d7a814f04e405380a30272141400f84251b1635fc4b0861901ae249a053c05102da100c43840a38146090409740a38482013403c801303aa230413880a70146004c284850b062e03d2053c5090a160c5c07440a3848201340ea8191000a098c2ec8273044a358a03cc1f703c1014e026822903a9007e4a6804d003d011e2478d04803f014c06288e3008e00dc00f8219042e025400980b301fa03e467b832b1a1d007e0e88053008e00dc2a2853b049611a40cd801f00120144053401f8b3216542858079021a028c00f40a784fa071c05340478a761514237846b11c603140298013008e002408388792b32034c074848f01e9041e009836712923412023c60f03b208fc02386770cf2007408380330165041e143810481fb02cc68d832b1b4d03e634f82790166345c1958d7481eb33dc68783251a0503a668d8da7064a35fa069cd991a320c946bd40c580a6151429d80c508de11ac3928227048a09f40f080a7024e0c1a062c0530a8a14ec125814503fe090c234827d024a029c0e384ef060d029e67c8d3d091e34d2029c819007a151429d80a708de07b430786790a0a14243be85050306014a053c5450a76092c23481192d3e06e2014c0f1059a00a2042c27d016a031405384011d1e034c13e80e9009a076400383b7010a279c00980a7062e0182074c61501a7034c053827d01da100c06240db9aaa355c2d040d38d2a034c13e83b702a9034e06284010c22185400983a313e1031613e80a7016a3912053c04d053a002400981f101a6029c1d182df07b1029e069804d001207c414e801317aa007400483b7010a5a7c069804d03e20bf414e8013014e553430886910d1e031409b94df0b1e036c1d883f900e1036e00483b7010a013406ac015062d034e06a82df01a50356200804d001207c414e828881a70fd400e83b700120214b4f8015009a07c417e80a72a9a1844348868f018a494409b83b10b1e537a068d69f04f900860108ddc818f18540208194818b13cc92b40c186163f2a014c02901f902b60bd80088157208c08e40a7818a0022001c00306ce004a049c0930006013412b823503ea029c16e954d02de0d840028013044a0302053c003009a0edc0194093814e1a7c001804d04ae004c0fa861903d6024a008c0111901029e1d18003009a095c0fa8013014e) (q (ReplayFast.packedGroup 6 0xe401f803504fa0ffc2008054805f000c3f8802f1aa100d60098039008200d401f8057022a01ba02ac0031f4201547ba4057873a00e40208115022e040402680831d863ed41cd823b2bc90106001804d010201041ce80830736093411d821b1f6901561348fb4808300e4040803f006a032201fc04d2b7900e602a8003009a09f41ff809501d900d601a804d00720e5201dc115010100e60268361000609f420080951f4254c406040358006013401a827d07fe0e3c130803a806b00fc44d8035009a00e402a91cd139a056c020813b0ade1e443dc855308c2022202ac04d0722000c126824700ad00fe1a2803f071e015202bc0ed00bd0156026815b0082020c1f18030807f0d14001804d001e09f41ff803b83e203b201cc5b7008100ce001804d014a00cc01d803f04fa002408e8055049a00e404096a71a8a015a01cc0390006029401f80090066047402a824d04fa00ec009804d00a2070c037839d01060e4a01cc003014a00fc0048033023a0154126803b009a023402a803900a200fc13e803b038e06b401980c880ab00fc13e803b0066004c02a808100b1015601f827d007601440e38039007e0024019804d00aa04fc8c780fe80ab438400940398006029401f80090066047413e8039009a0154126807f0735015601f827d007600cc0098081022500fe01980a5000603b4079803e8097000c062403f8066000c05280d9015a0294019800301da00ec0c7823701b2015438b803f0072012c137829080ab00cc00180a501b203b401c803b003a02b4025826f01023dd201cc03b00660294001803901da03641288721031900e601d8033014a000c13e8009023a094401c871b060d00e600180a5001200cc08e82510076017402a80630072119c0434063800602940048033023a018c392879c80c7000c052800900660474128827d00760c1a02ec003014a0024019811d00ba21b40358063215e0b0c824406b80063b3477582bb1d91018e00180a5001200cc08e827d04a200ec1838725091a0b0489d405d8012000c856914505823ba201dc05d00660294001803b01da09bc0908f748077017401d8033014a000c004811d02163ba416091451a120ae483b405f8012047202ec03b0066029400190ad001203b4090804e8097000c8098013009a01f485881e9027e0ca484c861b2d4e04d4071403b8066000c052869f01560364092805f091a3f92019c0a5009a04c401b8049001200cc8dc803b0f3a048c07f403b814a04c401b804904fa0204098804d014a00dc0248009006646e407f4033814a04c401b8049000608cc019908520920ab47668fa1021209f40404033826202941198037009200ec82982b91da60adc86680331f6901260268217005100ee151826b0466000c153821b1d923e2c019c27d00a2069c0e2402f80061fc4685889e8053000c01490d9035239f2010c04704ce09ac0584003800606dc001827d073e020c026801303360e8c07d804d000609f41cf8083072a000c1cf827d01060134045877b0a4600240da80332105002e0098daf01b60cb468f40038006002c0bd808a80170214001c00300260e8c005808b0096018a005c00b07560ea41cf804d043a008411a8619000a082411291750bce01043bc877d0fea21640cf4021843a002c1d583a9073e000c02680210fea020c42c802f0132054ca5b9433018500be1cf800b0042020c3fa821d07560ea41d1804d0376359ca5b822517ea004cab68049012d0086054800b803a0e8c00183ff08060be4116800b044a004c02689c900e1002e02683b70bb2585c1e7800305f208b420183ff07560e8c009805d00e2148403d4003805e002c0bd802f00060084077402f8016022a010c00b01160084005804d073e020ca5b81de8043141401787f5004250cc29e80c6805f02a4005c085005e00ec001806b0076000c0178093009a000400983b707460e7c1d4812d00da056c07a850502ce14842b7876d1176002a017c093005e000c03380cd00060e8c04c80be819b000c04c840103de0e8c06440938076024c077803b009a0edcaa681de817f004c13289ca8077012c1d18013017e01ac01d40bf80960e8c00980bf013207ba044c253011102fe1ec840102c5012e045827d009a033c07b83ff017e082c02540bf8e520072025c08b019e10041ff827d0096033405f404b8096022c067840107fe0d841d1839f00263f3406e80f88097012c04540bf84fa478c05f40cf809a022c13e83b707460e7c00980cf080a03d408c80fd04b61ca413e89c9041104660a291e2819f022c1d180130806035c026808b04fa09c401ec2f9003900be045827d009a00bc01e83ff04a900f6045802f007a09f41d18013019e1eec12d80fc819f022c017804d04fa0e3c0f1403d84fa0134097803d1ad900be04583a304fa004c067802f05c603ba067c0630025022e1cf8083009a022c0cd80cf0231047e093879c8233022c0cd80b501160e8c0098fcd04cd022e1d1801313e201341ca4083ad06010203fc04d028d015e01a827d009a020c045817100ae10dc3c880408093004c6c18d5506423472020c149005b004c0268051038200b40ad9484806301440e0801300624b4c08c822a806301440e0856f0026013403f8fdb20c202a400480431fe2012424791cf1c8900b62b7850d00a20704009804d029a) (ReplayFast.packedGroup 5 0x1440fb82fb042210ec0e04025802a0024001804d01b200a4114811e8043005400e80a90faa00240018013005e008406c8029004a2304120801b00c2009c06540258006029c00940218026013402887f70fe6016c1078021042e185417d8241044e043c0938025112a011434984b301be00ca017c015003a02a43ea8013009a00ac3fb87f300b6083c010824101ad00ae00180b6802b0024026802b006a00bc12b8015006e00e408d80ba8073004c058803f04da028a01bc04d005e08842ed80d4802b00d4026802f04ae08842ed80150006004c18b8046805f00ac0048003005d00d602681f080570074028802b280a05da015c01d01521fcc026829d0012000c009805b073a0a2c01a8103023600aa01ac01d0152013414e87f30511002e009800b0b4203a46d6402f814200ba019c09b22190086001802100250076004804d003a01d40428067005207c40a28034801300cc004803704fa100c0428028806f0204004402780a6000c0ea8273091e427a004c0330032000c7228fa11bbe00dc04780eb01e23b0c7da8039009e3dd40048ff10122219c4308601004e57d411c8fea807300cc72280191bbe00dc04780f11f6a075401980370006013405496a3016e08a4113818f0fe6085412087bb1a560b84b52810c806f000c026827d2d4602dc027803d00f100ce0688032806b09f40018013009a02dc14e90e107fe0152019c003009a01440e38033006a06e414e80b6806b004c02690e100de0e740418394806701344e4914a8033004c0268035007200cc00c80370076473c02c40378026006401a89cb008200dc01a8033035e431c0019099073a0a9488040418026006401a89cb006600dc0d780030082404c810839d19d501060198037035e004c1938f3300063c9c00c803513960e741528f4a806f00640198037022e045402a4037ad3e00ca00cc033006a000c02681b902620a7400c80330372013414e813104ae00fc125800300260cac02b8041006e09b48544041809a00cc14e81310372095c01c803500263ccc020820680af004c01981b9009a0a740988257007e0cac18f80391eb643e4020c0a9074e01ca01bc013006606e4026829d0262095c01f832b063e08842ec85d70072000c000826d0e0e3c9c84780a9074e0394b0e816500d100ce01c80350066000c0268e6d1d1e01040988037049639f41518e5d046618a43dd84c8808300cc01a8e8f0026013472b8327063638ac743813f17dd00e60018039008202140574041807209f40988037009100e613e969f007209f4026829d0006045405b403f800642c48a3826d21b900e6042800304fa00bc20180b6806b))) (q (ReplayFast.packedGroup 4 0x16000827d000a0144004800d000e02e459a4007801a000413e8065000e06dc2394007a5ee0016000800d04fa06dc08340018026013400e80a9002a0004003800500161fcc10a804b065202d472b400b803a02a43ea8001002a000c06c81f50ff2169c014824f0282002417d8007000a002c0888012800f000400a8003000e007402880010016070400a8003009a0854027400b80020074054804d02b6169c11181cc800f036409b8028800b000c026801b1d1e426410a8016800300040158001003a00841d280150152002400c8003000a001c095872300161a4c44a8615009d002e000801d004200240548015074a00143f987f70faa002c00f9592800f002400e80a9002a00841d28001000a1fcc3fb87d5009a001c0058217003e53042d0400780120074054801500420e940008005009a1a4c00381f70c2a0bec44a400780020054001804e800b006400181051ab604cc0948703094e027a000c01d00420e7404183a5002a02a43ea80090006013400080250fee1fcc00781051ab603b409c8703009218549508005000e02cc44a84490046034a007c01d015200943f980210012004c0138bd5005e0bec007402f803a02a401287f30012008401387d50fee0e940058693021e0e74041804d112a0844a9f843b00ed009e087839d009a) (q (ReplayFast.packedGroup 2 0x453c173400b809a000409e40098026000413e800500a201340e6800d000e00441b483ca800f0384002c00104fa002400c804d00a200140168791038216dc3ed88071a86001c783815b139227342b788fd26923e2c2a980bd013a00c40dc80e6800f000413e8051000a0704041839d1f7e004c19280431fed) (ReplayFast.packedGroup 1 0x814b00250006002800104fa000c009804d00a200340e687db000e00441b4800b1e8e00241e388090f2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36282 : (runProg 6 (evenMask 217) (s36282,get4 s36282 0) p36282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h38 h64 h76 h78 h87 h93 h94 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s36282 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),Z7408,(R u1 Z18 1)⟩,⟨(R Z986 u91 91),Z4466,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u94 Z1663 94),Z5499,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u49 Z2529 49),Z6824,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,Z3613,Z7574,Z186⟩,⟨Z1124,Z4771,Z1124,Z1124⟩,⟨(R u109 Z1931 109),Z5780,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,Z6987,Z2678,Z2678⟩⟩,⟨⟨Z380,Z3826,(R (R Z7747 u64 64) u128 128),Z380⟩,⟨(R Z1249 u87 87),Z5202,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6052,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z7184 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u109 Z657 109),Z4230,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u12 Z1430 12),Z5326,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2309 45),Z6520,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2998,(R Z7314 u16 16),Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R (R Z7433 u64 64) u128 128),Z35⟩,⟨Z1003,Z4580,Z1003,Z1003⟩,⟨(R Z1779 u102 102),Z5615,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2578 49),Z6907,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,Z7618,(R u65 Z239 65)⟩,⟨Z1144,Z4806,Z1144,Z1144⟩,⟨Z2021,Z5804,Z2021,Z2021⟩,⟨(R u38 Z2742 38),Z7032,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨Z396,Z3863,Z7813,Z396⟩,⟨Z1315,Z5240,Z1315,Z1315⟩,⟨Z2200,(R Z6236 u16 16),Z2200,Z2200⟩,⟨Z2879,Z7217,Z2879,Z2879⟩⟩,⟨⟨(R Z750 u11 11),Z4274,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u94 (R u93 Z1495 93) 94),Z5385,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,⟨(R u109 Z2328 109),(R (R Z6685 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z7484,(R u65 Z69 65)⟩,⟨Z1026,Z4652,Z1026,Z1026⟩,⟨Z1838,Z5640,Z1838,Z1838⟩,⟨Z2636,(R Z6928 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3708,Z7647,(R (R Z297 u78 78) u102 102)⟩,⟨(R u23 Z1164 23),Z4861,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u38 Z2053 38),Z5853,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2782,(R Z7065 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R (R Z7847 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u94 Z1345 94),Z5281,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u107 Z2229 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z7251,Z2942,Z2942⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4346,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u94 Z1560 94),Z5436,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3103 u128 128),(R Z7354 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3491,Z7529,Z139⟩,⟨(R u23 Z1058 23),Z4698,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨Z1873,Z5757,Z1873,Z1873⟩,⟨Z2659,Z6960,Z2659,Z2659⟩⟩,⟨⟨(R Z349 u87 87),Z3760,Z7695,(R Z349 u87 87)⟩,⟨Z1217,Z4890,Z1217,Z1217⟩,⟨Z2069,Z5872,Z2069,Z2069⟩,⟨Z2815,(R (R Z7157 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4036,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1413,Z5306,Z1413,Z1413⟩,⟨(R u43 Z2248 43),Z6436,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2975,(R Z7293 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨Z1608,Z5475,Z1608,Z1608⟩,⟨(R u113 Z2511 113),Z6779,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,(R Z7385 u16 16),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3260 u128 128),Z7412,(R u65 Z22 65)⟩,⟨Z991,Z4556,Z991,Z991⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5503,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3617,Z7583,(R Z191 u76 76)⟩,⟨(R u94 Z1129 94),Z4778,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u38 Z1955 38),Z5784,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u49 Z2682 49),Z6996,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,Z3831,Z7755,Z384⟩,⟨Z1253,Z5209,Z1253,Z1253⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6072,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),Z7189,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4235,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1450,Z5349,Z1450,Z1450⟩,⟨(R u109 Z2314 109),Z6552,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7318 u16 16),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3363,(R (R Z7443 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1007,Z4596,Z1007,Z1007⟩,⟨Z1784,Z5620,Z1784,Z1784⟩,⟨(R u49 Z2591 49),Z6915,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3671,(R (R Z7626 u64 64) u128 128),(R u14 Z255 14)⟩,⟨(R u23 Z1152 23),Z4810,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2029,Z5811,Z2029,Z2029⟩,⟨(R u38 Z2750 38),Z7045,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z400,Z3873,Z7818,Z400⟩,⟨Z1322,Z5244,Z1322,Z1322⟩,⟨Z2204,(R Z6252 u16 16),Z2204,Z2204⟩,⟨(R Z2888 u128 128),Z7227,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z767,Z4296,Z767,Z767⟩,⟨(R u94 (R u93 Z1500 93) 94),Z5404,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6698 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3078 u64 64),(R Z7336 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R (R Z7500 u64 64) u128 128),Z88⟩,⟨Z1030,Z4672,Z1030,Z1030⟩,⟨Z1844,Z5644,Z1844,Z1844⟩,⟨Z2642,Z6933,Z2642,Z2642⟩⟩,⟨⟨(R u23 Z308 23),Z3715,Z7661,(R u23 Z308 23)⟩,⟨(R u23 Z1203 23),Z4865,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2057,Z5857,Z2057,Z2057⟩,⟨(R Z2786 u102 102),(R (R Z7094 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3984,(R (R Z7852 u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u94 Z1351 94),Z5292,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2234 107),Z6300,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2953,Z7268,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4351,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5440,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨Z2483,(R Z6764 u16 16),Z2483,Z2483⟩,⟨(R u45 Z3113 45),(R Z7360 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3531,Z7547,(R u12 Z152 12)⟩,⟨Z1096,Z4704,Z1096,Z1096⟩,⟨Z1884,Z5768,Z1884,Z1884⟩,⟨Z2666,Z6967,Z2666,Z2666⟩⟩,⟨⟨Z353,Z3764,Z7713,Z353⟩,⟨Z1221,Z4895,Z1221,Z1221⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z2821,(R (R Z7169 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u12 Z579 12),Z4048,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u27 Z1417 27),Z5310,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6454,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2984,(R Z7297 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z931,Z4447,Z931,Z931⟩,⟨(R (R Z1646 u16 16) u30 30),Z5479,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2516 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7389 u16 16),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,Z7421,(R u65 Z26 65)⟩,⟨Z995,Z4567,Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5507,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3632,Z7589,(R u1 Z200 1)⟩,⟨Z1133,Z4783,Z1133,Z1133⟩,⟨(R (R u38 Z1964 38) u46 46),Z5788,(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,⟨(R u113 Z2712 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z388,Z3847,(R (R Z7762 u64 64) u128 128),Z388⟩,⟨(R Z1279 u29 29),Z5216,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R Z2176 u46 46),(R (R Z6098 u64 64) u128 128),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z2866 u64 64),Z7196,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),Z4240,(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5375,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2320 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R Z7322 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,Z7450,(R u1 Z45 1)⟩,⟨Z1017,Z4604,Z1017,Z1017⟩,⟨Z1807,Z5632,Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z6919 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3677,(R (R Z7632 u64 64) u128 128),(R u38 Z263 38)⟩,⟨(R u23 Z1156 23),Z4829,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨Z2762,(R Z7054 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z404,Z3877,(R (R Z7829 u64 64) u128 128),Z404⟩,⟨(R u94 Z1334 94),Z5270,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2212 43),(R Z6263 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2893,Z7236,Z2893,Z2893⟩⟩,⟨⟨Z775,Z4310,Z775,Z775⟩,⟨(R u93 Z1518 93),Z5409,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6713,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3092,(R Z7340 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,Z7510,(R u1 Z101 1)⟩,⟨Z1034,Z4679,Z1034,Z1034⟩,⟨Z1853,Z5648,Z1853,Z1853⟩,⟨Z2647,Z6938,Z2647,Z2647⟩⟩,⟨⟨(R u23 Z317 23),Z3722,Z7673,(R u23 Z317 23)⟩,⟨(R u23 Z1209 23),Z4873,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u38 Z2061 38),Z5861,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2792,Z7110,Z2792,Z2792⟩⟩,⟨⟨(R u14 Z478 14),Z3997,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u27 Z1361 27),Z5298,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2240 107),Z6332,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2962,(R (R Z7277 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1581 23),Z5466,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2490 49),(R Z6768 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3137 109),(R Z7374 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z160,Z3559,Z7559,Z160⟩,⟨Z1102,Z4708,Z1102,Z1102⟩,⟨Z1888,Z5772,Z1888,Z1888⟩,⟨Z2670,Z6972,Z2670,Z2670⟩⟩,⟨⟨Z365,Z3773,(R (R Z7722 u64 64) u128 128),Z365⟩,⟨Z1240,Z4900,Z1240,Z1240⟩,⟨Z2093,Z5997,Z2093,Z2093⟩,⟨(R Z2836 u87 87),(R Z7174 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u12 (R Z589 u11 11) 12),Z4201,(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R u27 (R u12 Z1421 12) 27),Z5317,(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u107 Z2273 107),Z6469,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2988,(R Z7303 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z936,Z4451,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z5491,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u94 Z3193 94),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3327,Z7426,(R u65 Z30 65)⟩,⟨Z999,Z4571,Z999,Z999⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6902,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R (R Z7596 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u94 Z1138 94),Z4797,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1996,Z5800,Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z7024,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z3859,(R (R Z7768 u64 64) u128 128),Z392⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨Z2195,Z6206,Z2195,Z2195⟩,⟨Z2872,Z7205,Z2872,Z2872⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4252,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5379,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2324 109),Z6646,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u91 91),(R Z7327 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3432,(R (R Z7473 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1022,Z4616,Z1022,Z1022⟩,⟨(R u107 Z1827 107),Z5636,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6924 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z3684,Z7639,Z285⟩,⟨(R u23 Z1160 23),Z4835,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2049,Z5843,Z2049,Z2049⟩,⟨Z2773,(R Z7061 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R Z429 u11 11),Z3881,(R (R Z7839 u64 64) u128 128),(R Z429 u11 11)⟩,⟨Z1341,Z5274,Z1341,Z1341⟩,⟨(R u43 (R Z2225 u11 11) 43),(R Z6269 u16 16),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨(R u113 Z2921 113),Z7244,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z813,Z4330,Z813,Z813⟩,⟨(R u94 (R u93 Z1550 93) 94),Z5414,(R u94 (R u93 Z1550 93) 94),(R u94 (R u93 Z1550 93) 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6720,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3099 u128 128),(R Z7347 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z7518,(R u65 Z117 65)⟩,⟨Z1038,Z4687,Z1038,Z1038⟩,⟨Z1861,Z5652,Z1861,Z1861⟩,⟨Z2651,Z6952,Z2651,Z2651⟩⟩,⟨⟨Z333,Z3737,(R (R Z7684 u64 64) u128 128),Z333⟩,⟨Z1213,Z4886,Z1213,Z1213⟩,⟨(R u38 Z2065 38),Z5867,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R u23 Z2797 23),(R (R Z7136 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4026,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z1371 27),Z5302,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2244 43),Z6356,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2970,Z7288,Z2970,Z2970⟩⟩,⟨⟨Z894,Z4368,Z894,Z894⟩,⟨(R u27 Z1591 27),Z5470,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2507 113),(R Z6773 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3145 109),(R Z7380 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z174,Z3572,(R (R Z7566 u64 64) u128 128),Z174⟩,⟨Z1111,Z4724,Z1111,Z1111⟩,⟨(R u45 (R u38 Z1898 38) 45),Z5776,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨Z2674,Z6977,Z2674,Z2674⟩⟩,⟨⟨(R Z374 u16 16),Z3799,(R (R Z7729 u64 64) u128 128),(R Z374 u16 16)⟩,⟨Z1245,Z5193,Z1245,Z1245⟩,⟨(R Z2097 u102 102),(R Z6038 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2840,(R Z7178 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4216,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u12 Z1425 12),Z5322,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2305 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2994,(R Z7308 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z972,Z4461,Z972,Z972⟩,⟨(R u94 Z1654 94),Z5495,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u49 Z2525 49),Z6810,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3205 u128 128),Z7398,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3236 u64 64),Z7409,(R u65 Z19 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z4467,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u94 Z1665 94),Z5500,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u49 Z2530 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3614,Z7576,(R Z188 u76 76)⟩,⟨(R u94 Z1126 94),Z4774,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R Z1939 u102 102),Z5781,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2679,Z6988,Z2679,Z2679⟩⟩,⟨⟨Z381,Z3828,Z7749,Z381⟩,⟨(R Z1250 u87 87),Z5204,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6058,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2850,(R Z7185 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z659 109),Z4232,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1431,Z5342,Z1431,Z1431⟩,⟨(R u45 Z2310 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R Z7315 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,Z7434,(R u1 Z36 1)⟩,⟨Z1004,Z4584,Z1004,Z1004⟩,⟨(R Z1780 u102 102),Z5616,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2579 49),Z6910,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3654,(R (R Z7622 u64 64) u128 128),Z244⟩,⟨(R u23 Z1149 23),Z4807,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2022,Z5805,Z2022,Z2022⟩,⟨Z2745,(R (R Z7033 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z397,Z3864,(R (R Z7814 u64 64) u128 128),Z397⟩,⟨Z1316,Z5241,Z1316,Z1316⟩,⟨Z2201,(R Z6245 u16 16),Z2201,Z2201⟩,⟨Z2882,Z7223,Z2882,Z2882⟩⟩,⟨⟨Z755,Z4276,Z755,Z755⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5389,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u109 Z2356 109),(R (R Z6687 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3075 u64 64),(R Z7332 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3439,(R (R Z7485 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1027,Z4656,Z1027,Z1027⟩,⟨Z1840,Z5641,Z1840,Z1840⟩,⟨Z2637,(R Z6929 u16 16),Z2637,Z2637⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3710,Z7648,(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1167 23),Z4862,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2054,Z5854,Z2054,Z2054⟩,⟨(R Z2783 u102 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z459,Z3886,(R (R Z7848 u64 64) u128 128),Z459⟩,⟨(R u94 Z1346 94),Z5282,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u107 Z2230 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z7253,Z2946,Z2946⟩⟩,⟨⟨(R Z827 u78 78),Z4348,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u94 Z1563 94),Z5437,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨Z2476,(R Z6732 u16 16),Z2476,Z2476⟩,⟨(R Z3104 u128 128),(R Z7356 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3495,(R (R Z7530 u64 64) u128 128),Z141⟩,⟨(R Z1067 u29 29),Z4700,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1875,Z5758,Z1875,Z1875⟩,⟨Z2660,Z6961,Z2660,Z2660⟩⟩,⟨⟨(R Z350 u87 87),Z3761,(R (R Z7696 u64 64) u128 128),(R Z350 u87 87)⟩,⟨Z1218,Z4891,Z1218,Z1218⟩,⟨Z2080,Z5953,Z2080,Z2080⟩,⟨Z2816,Z7159,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z551 107),Z4040,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1414 27),Z5307,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6446 u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2976,(R Z7294 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z923,Z4434,Z923,Z923⟩,⟨(R u93 Z1614 93),Z5476,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2512 113),Z6781,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3163,(R Z7386 u16 16),Z3163,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u128 128),Z7413,(R u65 Z23 65)⟩,⟨Z992,Z4564,Z992,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5504,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3618,Z7584,(R Z192 u76 76)⟩,⟨(R u94 Z1130 94),Z4780,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u38 Z1956 38),Z5785,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u49 Z2688 49),Z6997,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z3840,Z7757,Z385⟩,⟨Z1254,Z5212,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6077,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),Z7190,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u14 Z676 14),Z4236,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1452,Z5350,Z1452,Z1452⟩,⟨(R u109 Z2315 109),Z6554,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z7445,(R u1 Z41 1)⟩,⟨Z1008,Z4598,Z1008,Z1008⟩,⟨(R u43 Z1789 43),Z5621,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3672,Z7628,(R u38 (R u14 Z256 14) 38)⟩,⟨(R u23 Z1153 23),Z4811,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2032,Z5813,Z2032,Z2032⟩,⟨(R u38 Z2751 38),Z7051,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z401,Z3874,(R (R Z7822 u64 64) u128 128),Z401⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨Z2205,(R Z6253 u16 16),Z2205,Z2205⟩,⟨(R Z2890 u128 128),Z7228,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z772,Z4302,Z772,Z772⟩,⟨(R u94 (R u93 Z1501 93) 94),Z5406,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3080,(R Z7337 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,Z7502,(R u1 Z89 1)⟩,⟨Z1031,Z4674,Z1031,Z1031⟩,⟨Z1847,Z5645,Z1847,Z1847⟩,⟨Z2643,Z6934,Z2643,Z2643⟩⟩,⟨⟨Z309,Z3716,Z7665,Z309⟩,⟨(R u23 Z1204 23),Z4866,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2058,Z5858,Z2058,Z2058⟩,⟨Z2787,Z7097,Z2787,Z2787⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3988,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u94 Z1352 94),Z5294,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2236 107),Z6304,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2957,(R (R Z7271 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u27 Z1578 27),Z5441,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2484 u128 128),(R Z6765 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 Z3117 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3546,Z7553,(R u12 Z156 12)⟩,⟨Z1098,Z4705,Z1098,Z1098⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨Z2667,Z6969,Z2667,Z2667⟩⟩,⟨⟨Z354,Z3765,(R (R Z7717 u64 64) u128 128),Z354⟩,⟨Z1227,Z4896,Z1227,Z1227⟩,⟨Z2084,Z5984,Z2084,Z2084⟩,⟨Z2827,(R (R Z7171 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),Z4190,(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 Z1418 27),Z5311,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2269 107),Z6456,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2985,(R Z7299 u16 16),Z2985,Z2985⟩⟩,⟨⟨Z932,Z4448,Z932,Z932⟩,⟨(R (R Z1647 u30 30) u64 64),Z5480,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R (R Z7422 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z996,Z4568,Z996,Z996⟩,⟨Z1731,Z5508,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z6885 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z218,Z3633,Z7592,Z218⟩,⟨Z1134,Z4784,Z1134,Z1134⟩,⟨(R (R u38 Z1965 38) u46 46),Z5797,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨(R u113 Z2713 113),Z7016,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z3849,Z7764,Z389⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2177 u46 46),(R (R Z6100 u64 64) u128 128),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2867,Z7198,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),Z4244,(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,⟨(R Z1461 u91 91),Z5376,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u109 Z2321 109),(R (R Z6568 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),(R Z7324 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3397,Z7451,(R u65 Z62 65)⟩,⟨Z1018,Z4608,Z1018,Z1018⟩,⟨(R u107 Z1815 107),Z5633,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z6920 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3680,Z7633,(R u38 (R u14 Z265 14) 38)⟩,⟨(R u23 Z1157 23),Z4832,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2046,Z5840,Z2046,Z2046⟩,⟨Z2764,(R Z7055 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z405,Z3878,(R (R Z7831 u64 64) u128 128),Z405⟩,⟨Z1336,Z5271,Z1336,Z1336⟩,⟨(R u43 Z2213 43),(R Z6265 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z776,Z4312,Z776,Z776⟩,⟨(R u94 (R u93 Z1546 93) 94),Z5410,(R u94 (R u93 Z1546 93) 94),(R u94 (R u93 Z1546 93) 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6714,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3093,(R Z7341 u16 16),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,(R (R Z7511 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1035,Z4680,Z1035,Z1035⟩,⟨Z1856,Z5649,Z1856,Z1856⟩,⟨Z2648,Z6942,Z2648,Z2648⟩⟩,⟨⟨(R u23 Z320 23),Z3724,(R (R Z7677 u64 64) u128 128),(R u23 Z320 23)⟩,⟨(R u23 Z1210 23),Z4874,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u38 Z2062 38),Z5862,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2793,(R (R Z7117 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z495,Z4012,Z495,Z495⟩,⟨(R u27 Z1362 27),Z5299,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2241 107),Z6336,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2964,Z7280,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4363,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,Z5467,Z1582,Z1582⟩,⟨(R u49 Z2496 49),(R Z6769 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3139 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3560,(R (R Z7560 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1105,Z4712,Z1105,Z1105⟩,⟨Z1889,Z5773,Z1889,Z1889⟩,⟨Z2671,Z6974,Z2671,Z2671⟩⟩,⟨⟨Z366,Z3774,Z7724,Z366⟩,⟨Z1242,Z4901,Z1242,Z1242⟩,⟨Z2094,Z6012,Z2094,Z2094⟩,⟨(R Z2837 u87 87),(R Z7175 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),Z4203,(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R u27 Z1422 27),Z5318,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2274 107),Z6476,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2989,(R Z7305 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z4452,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5492,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2522,Z6801,Z2522,Z2522⟩,⟨(R u94 Z3202 94),(R Z7395 u16 16),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,Z7429,(R u65 Z31 65)⟩,⟨Z1000,Z4572,Z1000,Z1000⟩,⟨Z1772,Z5612,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6904,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R (R Z7611 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u94 Z1139 94),Z4800,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2017,Z5801,Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z393,Z3860,Z7800,Z393⟩,⟨Z1309,Z5221,Z1309,Z1309⟩,⟨Z2197,Z6218,Z2197,Z2197⟩,⟨Z2873,Z7211,Z2873,Z2873⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4254,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R Z1465 u76 76),Z5380,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2325 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z7328 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,Z7475,(R u65 Z66 65)⟩,⟨Z1023,Z4618,Z1023,Z1023⟩,⟨(R u107 Z1828 107),Z5637,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6925 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3686,Z7641,(R Z294 u78 78)⟩,⟨(R u23 Z1161 23),Z4836,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 Z2050 38),Z5847,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2775,(R Z7062 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R (R Z7841 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1342,Z5275,Z1342,Z1342⟩,⟨(R u107 Z2226 107),(R Z6270 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7246,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z823,Z4331,Z823,Z823⟩,⟨(R u94 (R u93 Z1552 93) 94),Z5417,(R u94 (R u93 Z1552 93) 94),(R u94 (R u93 Z1552 93) 94)⟩,⟨Z2435,Z6721,Z2435,Z2435⟩,⟨(R Z3100 u128 128),(R Z7348 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R (R Z7521 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1040,Z4688,Z1040,Z1040⟩,⟨Z1862,Z5754,Z1862,Z1862⟩,⟨Z2652,Z6954,Z2652,Z2652⟩⟩,⟨⟨Z335,Z3756,(R (R Z7686 u64 64) u128 128),Z335⟩,⟨Z1214,Z4887,Z1214,Z1214⟩,⟨Z2066,Z5868,Z2066,Z2066⟩,⟨Z2801,Z7149,Z2801,Z2801⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4027,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z5303,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u43 Z2245 43),Z6364,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2971,(R (R Z7289 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z906,Z4429,Z906,Z906⟩,⟨(R u23 Z1592 23),Z5471,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2508 113),(R Z6774 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z177,Z3574,Z7567,Z177⟩,⟨Z1114,Z4728,Z1114,Z1114⟩,⟨(R u45 (R u38 Z1899 38) 45),Z5777,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z2675,Z6978,Z2675,Z2675⟩⟩,⟨⟨(R Z375 u16 16),Z3800,(R (R Z7731 u64 64) u128 128),(R Z375 u16 16)⟩,⟨Z1246,Z5195,Z1246,Z1246⟩,⟨(R Z2098 u102 102),Z6044,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2841,(R Z7181 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4220,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1426,Z5323,Z1426,Z1426⟩,⟨(R u45 Z2306 45),Z6506,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2995,(R Z7309 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4463,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1656,Z5496,Z1656,Z1656⟩,⟨(R u49 Z2526 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3237,(R (R Z7410 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z989,Z4468,Z989,Z989⟩,⟨(R Z1676 u128 128),Z5501,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2531 49),Z6843,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3615,(R (R Z7577 u64 64) u128 128),(R Z189 u76 76)⟩,⟨Z1127,Z4775,Z1127,Z1127⟩,⟨(R u38 Z1949 38),Z5782,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2680,Z6990,Z2680,Z2680⟩⟩,⟨⟨Z382,Z3829,(R (R Z7753 u64 64) u128 128),Z382⟩,⟨(R Z1251 u87 87),Z5205,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6062,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,(R Z7186 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4233,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1432 12),Z5346,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2311 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3005 43),(R Z7316 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,Z7440,(R u1 Z37 1)⟩,⟨Z1005,Z4586,Z1005,Z1005⟩,⟨Z1781,Z5618,Z1781,Z1781⟩,⟨(R u49 Z2587 49),Z6911,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3656,Z7624,Z247⟩,⟨(R u23 Z1150 23),Z4808,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2025,Z5806,Z2025,Z2025⟩,⟨(R u38 Z2748 38),(R (R Z7035 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z398,Z3866,(R (R Z7816 u64 64) u128 128),Z398⟩,⟨Z1317,Z5242,Z1317,Z1317⟩,⟨Z2202,(R Z6247 u16 16),Z2202,Z2202⟩,⟨Z2885,Z7225,Z2885,Z2885⟩⟩,⟨⟨Z756,Z4280,Z756,Z756⟩,⟨(R u94 (R u93 Z1498 93) 94),Z5401,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u109 Z2358 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3076,(R Z7333 u16 16),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R (R Z7487 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1028,Z4664,Z1028,Z1028⟩,⟨Z1841,Z5642,Z1841,Z1841⟩,⟨Z2639,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3712,Z7650,(R (R Z299 u78 78) u102 102)⟩,⟨Z1201,Z4863,Z1201,Z1201⟩,⟨Z2055,Z5855,Z2055,Z2055⟩,⟨(R Z2784 u102 102),Z7072,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3981,(R (R Z7850 u64 64) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨(R u107 Z2232 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2947,Z7255,Z2947,Z2947⟩⟩,⟨⟨(R Z828 u76 76),Z4349,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5438,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨Z2479,Z6757,Z2479,Z2479⟩,⟨Z3105,(R Z7357 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3496,Z7543,(R u12 Z146 12)⟩,⟨(R Z1091 u87 87),Z4702,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,Z5759,Z1876,Z1876⟩,⟨Z2664,Z6963,Z2664,Z2664⟩⟩,⟨⟨(R Z351 u87 87),Z3762,Z7708,(R Z351 u87 87)⟩,⟨Z1219,Z4892,Z1219,Z1219⟩,⟨Z2081,(R Z5965 u16 16),Z2081,Z2081⟩,⟨Z2818,Z7160,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z556 107),Z4044,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1415 27),Z5308,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2250 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2978,(R Z7295 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z924,Z4444,Z924,Z924⟩,⟨(R (R Z1623 u87 87) u91 91),Z5477,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2513 113),Z6788,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3262 u128 128),Z7415,(R u65 Z24 65)⟩,⟨Z993,Z4565,Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5505,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z6875,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3619,Z7586,(R Z193 u76 76)⟩,⟨Z1131,Z4781,Z1131,Z1131⟩,⟨(R u38 Z1959 38),Z5786,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u49 Z2694 49),Z6999,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,Z3842,(R (R Z7758 u64 64) u128 128),Z386⟩,⟨(R u27 Z1257 27),Z5213,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2155,Z6088,Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z7191,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z4237,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1454,Z5351,Z1454,Z1454⟩,⟨(R u109 Z2316 109),Z6556,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R Z7320 u16 16),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3393,Z7448,(R u1 Z43 1)⟩,⟨Z1009,Z4600,Z1009,Z1009⟩,⟨(R u43 Z1792 43),Z5623,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2603 113),(R Z6917 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3674,(R (R Z7629 u64 64) u128 128),(R u14 Z261 14)⟩,⟨(R u23 Z1154 23),Z4812,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2038,Z5815,Z2038,Z2038⟩,⟨(R u38 Z2754 38),(R (R Z7052 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z402,Z3875,(R (R Z7826 u64 64) u128 128),Z402⟩,⟨Z1327,Z5246,Z1327,Z1327⟩,⟨Z2206,(R Z6256 u16 16),Z2206,Z2206⟩,⟨(R Z2891 u128 128),Z7230,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z773,Z4304,Z773,Z773⟩,⟨(R u93 Z1506 93),Z5407,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6710 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3082,(R Z7338 u16 16),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,Z7504,(R u1 Z91 1)⟩,⟨Z1032,Z4676,Z1032,Z1032⟩,⟨Z1849,Z5646,Z1849,Z1849⟩,⟨Z2645,Z6935,Z2645,Z2645⟩⟩,⟨⟨(R u23 Z310 23),Z3719,(R (R Z7666 u64 64) u128 128),(R u23 Z310 23)⟩,⟨(R u23 Z1205 23),Z4867,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2059,Z5859,Z2059,Z2059⟩,⟨Z2789,(R (R Z7106 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3990,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1353,Z5295,Z1353,Z1353⟩,⟨(R u107 Z2238 107),Z6312,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,Z7272,Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4360,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u27 Z1579 27),Z5442,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2485 u128 128),(R Z6766 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u45 Z3119 45),(R Z7371 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3551,(R (R Z7556 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1099,Z4706,Z1099,Z1099⟩,⟨Z1886,Z5770,Z1886,Z1886⟩,⟨Z2668,(R (R Z6970 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z359,Z3767,Z7718,Z359⟩,⟨Z1238,Z4898,Z1238,Z1238⟩,⟨Z2085,Z5989,Z2085,Z2085⟩,⟨Z2834,(R (R Z7172 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4194,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u27 (R u12 Z1419 12) 27),Z5312,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u107 Z2270 107),Z6461,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,(R Z7300 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z933,Z4449,Z933,Z933⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5488,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z6794,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7392 u16 16),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3324,Z7423,(R u65 Z28 65)⟩,⟨Z997,Z4569,Z997,Z997⟩,⟨(R u38 Z1742 38),Z5608,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2555 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z7593,(R u65 Z221 65)⟩,⟨(R u94 Z1135 94),Z4789,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R u38 Z1967 38) u46 46),Z5798,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,⟨(R u113 Z2714 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z390,Z3854,(R (R Z7765 u64 64) u128 128),Z390⟩,⟨(R u93 Z1287 93),Z5218,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2178 u46 46),Z6178,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2869,Z7200,Z2869,Z2869⟩⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z4246,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5377,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2322 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R Z7325 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3399,(R (R Z7452 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1020,Z4612,Z1020,Z1020⟩,⟨(R u107 Z1818 107),Z5634,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z6921 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3682,Z7635,(R u38 (R u14 Z267 14) 38)⟩,⟨(R u23 Z1158 23),Z4833,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2047,Z5841,Z2047,Z2047⟩,⟨Z2769,(R Z7056 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z406,Z3879,(R (R Z7836 u64 64) u128 128),Z406⟩,⟨Z1337,Z5272,Z1337,Z1337⟩,⟨(R u43 Z2216 43),(R Z6266 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2904 49),Z7238,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z811,Z4320,Z811,Z811⟩,⟨(R u94 (R u93 Z1547 93) 94),Z5411,(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3094,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,Z7512,(R u65 Z115 65)⟩,⟨Z1036,Z4684,Z1036,Z1036⟩,⟨Z1858,Z5650,Z1858,Z1858⟩,⟨Z2649,Z6944,Z2649,Z2649⟩⟩,⟨⟨Z328,Z3733,(R (R Z7681 u64 64) u128 128),Z328⟩,⟨(R u23 Z1211 23),Z4875,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u38 Z2063 38),Z5863,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2795,Z7129,Z2795,Z2795⟩⟩,⟨⟨Z505,Z4016,Z505,Z505⟩,⟨(R u27 Z1365 27),Z5300,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2242,(R (R Z6346 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2965,Z7281,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4364,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5468,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2505 49),(R Z6771 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7377 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z164,Z3561,Z7562,Z164⟩,⟨Z1107,Z4716,Z1107,Z1107⟩,⟨Z1890,Z5774,Z1890,Z1890⟩,⟨Z2672,Z6975,Z2672,Z2672⟩⟩,⟨⟨Z369,Z3793,(R (R Z7726 u64 64) u128 128),Z369⟩,⟨Z1243,Z4902,Z1243,Z1243⟩,⟨Z2095,(R (R Z6026 u64 64) u128 128),Z2095,Z2095⟩,⟨(R Z2838 u87 87),(R Z7176 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4204,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u27 (R u12 Z1423 12) 27),Z5320,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u107 Z2276 107),Z6486,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2991,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z4458,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u94 Z1652 94),Z5493,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u49 Z2523 49),Z6803,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u94 Z3203 94),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,Z7430,(R u65 Z32 65)⟩,⟨Z1001,Z4576,Z1001,Z1001⟩,⟨Z1777,Z5613,Z1777,Z1777⟩,⟨Z2575,Z6905,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7613,(R u65 Z232 65)⟩,⟨Z1140,Z4803,Z1140,Z1140⟩,⟨Z2018,Z5802,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z394,Z3861,(R (R Z7811 u64 64) u128 128),Z394⟩,⟨Z1310,Z5237,Z1310,Z1310⟩,⟨Z2198,(R (R Z6230 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2876,Z7215,Z2876,Z2876⟩⟩,⟨⟨(R Z748 u16 16),Z4256,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u94 (R u93 Z1493 93) 94),Z5381,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u109 Z2326 109),Z6658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3061,(R Z7329 u16 16),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R (R Z7478 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1024,Z4620,Z1024,Z1024⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨Z2628,(R Z6926 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3688,(R (R Z7642 u64 64) u128 128),(R (R Z295 u78 78) u102 102)⟩,⟨(R u23 Z1162 23),Z4837,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u38 Z2051 38),Z5849,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2778,(R Z7063 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R (R Z7842 u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1343,Z5276,Z1343,Z1343⟩,⟨(R u107 Z2227 107),(R Z6278 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4332,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u94 (R u93 Z1554 93) 94),Z5433,(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6725,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R Z3101 u128 128),(R Z7351 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,Z7523,(R u65 Z128 65)⟩,⟨Z1041,Z4692,Z1041,Z1041⟩,⟨Z1863,Z5755,Z1863,Z1863⟩,⟨Z2653,(R (R Z6958 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R Z347 u87 87),Z3758,(R (R Z7687 u64 64) u128 128),(R Z347 u87 87)⟩,⟨Z1215,Z4888,Z1215,Z1215⟩,⟨Z2067,Z5870,Z2067,Z2067⟩,⟨Z2804,(R (R Z7151 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z509 u76 76),Z4028,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z5304,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6386,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2972,(R (R Z7291 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z907,Z4430,Z907,Z907⟩,⟨(R u93 Z1601 93),Z5472,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2509 113),(R Z6775 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7383 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z179,Z3575,Z7568,Z179⟩,⟨(R Z1119 u30 30),Z4732,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 Z1905 45),Z5778,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2676,(R (R Z6981 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R Z377 u16 16),Z3816,(R (R Z7732 u64 64) u128 128),(R Z377 u16 16)⟩,⟨Z1247,Z5198,Z1247,Z1247⟩,⟨(R Z2099 u102 102),Z6046,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2844,(R Z7182 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4226,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u12 Z1427 12),Z5324,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2307 45),Z6509,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2996,(R Z7310 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4464,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1657,Z5497,Z1657,Z1657⟩,⟨(R u49 Z2527 49),Z6819,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3232 u64 64),Z7401,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3258 u128 128),Z7411,(R u65 Z21 65)⟩,⟨Z990,Z4554,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5502,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z3616,Z7578,Z190⟩,⟨Z1128,Z4777,Z1128,Z1128⟩,⟨(R u38 Z1950 38),Z5783,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2681,(R (R Z6991 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z383,Z3830,Z7754,Z383⟩,⟨(R Z1252 u87 87),Z5207,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6070,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2853,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4234,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1433 12),Z5347,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6542,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7317 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,Z7442,(R u1 Z38 1)⟩,⟨Z1006,Z4588,Z1006,Z1006⟩,⟨(R Z1782 u102 102),Z5619,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2588 49),Z6913,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3660,Z7625,(R u14 Z249 14)⟩,⟨(R u23 Z1151 23),Z4809,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2026,Z5807,Z2026,Z2026⟩,⟨Z2749,(R (R Z7036 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z399,Z3868,(R (R Z7817 u64 64) u128 128),Z399⟩,⟨Z1321,Z5243,Z1321,Z1321⟩,⟨Z2203,(R Z6249 u16 16),Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨(R u94 (R u93 Z1499 93) 94),Z5403,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2361 109),Z6694,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3077 u64 64),(R Z7335 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3452,(R (R Z7488 u64 64) u128 128),Z87⟩,⟨Z1029,Z4668,Z1029,Z1029⟩,⟨Z1843,Z5643,Z1843,Z1843⟩,⟨Z2640,Z6932,Z2640,Z2640⟩⟩,⟨⟨Z300,Z3713,(R (R Z7651 u64 64) u128 128),Z300⟩,⟨(R u23 Z1202 23),Z4864,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2056,Z5856,Z2056,Z2056⟩,⟨(R Z2785 u102 102),Z7085,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u12 Z463 12),Z3983,(R (R Z7851 u64 64) u128 128),(R u12 Z463 12)⟩,⟨(R u94 Z1350 94),Z5284,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u107 Z2233 107),Z6296,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2952,(R (R Z7256 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4350,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1572,Z5439,Z1572,Z1572⟩,⟨(R Z2482 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 Z3108 45),(R Z7358 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3521,(R (R Z7545 u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1095,Z4703,Z1095,Z1095⟩,⟨Z1879,Z5760,Z1879,Z1879⟩,⟨Z2665,Z6964,Z2665,Z2665⟩⟩,⟨⟨(R Z352 u87 87),Z3763,(R (R Z7711 u64 64) u128 128),(R Z352 u87 87)⟩,⟨Z1220,Z4893,Z1220,Z1220⟩,⟨Z2082,(R Z5967 u16 16),Z2082,Z2082⟩,⟨Z2819,(R (R Z7162 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4046,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 (R u12 Z1416 12) 27),Z5309,(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6452,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2983,(R Z7296 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z930,Z4445,Z930,Z930⟩,⟨Z1625,Z5478,Z1625,Z1625⟩,⟨(R u113 Z2515 113),Z6790,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7388 u16 16),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,Z7419,(R u65 Z25 65)⟩,⟨Z994,Z4566,Z994,Z994⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5506,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z194,Z3620,(R (R Z7587 u64 64) u128 128),Z194⟩,⟨(R u94 Z1132 94),Z4782,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u38 Z1962 38),Z5787,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2708 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z387,Z3843,Z7760,Z387⟩,⟨(R u27 Z1270 27),Z5215,(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨Z2175,Z6094,Z2175,Z2175⟩,⟨(R Z2865 u64 64),Z7192,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),Z4239,(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨Z1457,Z5373,Z1457,Z1457⟩,⟨(R u109 Z2317 109),(R (R Z6565 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),(R Z7321 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,Z7449,(R u1 Z44 1)⟩,⟨Z1016,Z4602,Z1016,Z1016⟩,⟨(R u43 Z1793 43),Z5624,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2604 113),(R Z6918 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3675,(R (R Z7631 u64 64) u128 128),(R u38 (R u14 Z262 14) 38)⟩,⟨(R u23 Z1155 23),Z4828,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2043,Z5816,Z2043,Z2043⟩,⟨Z2756,(R Z7053 u16 16),Z2756,Z2756⟩⟩,⟨⟨Z403,Z3876,Z7827,Z403⟩,⟨(R Z1333 u30 30),Z5268,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2211 43),(R Z6261 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2892 u128 128),Z7234,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z774,Z4306,Z774,Z774⟩,⟨(R u93 Z1507 93),Z5408,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6712 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3087,(R Z7339 u16 16),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,Z7507,(R u1 Z92 1)⟩,⟨Z1033,Z4677,Z1033,Z1033⟩,⟨Z1850,Z5647,Z1850,Z1850⟩,⟨Z2646,Z6936,Z2646,Z2646⟩⟩,⟨⟨(R u23 Z314 23),Z3721,(R (R Z7672 u64 64) u128 128),(R u23 Z314 23)⟩,⟨(R u23 Z1206 23),Z4870,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u38 Z2060 38),Z5860,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2790,Z7108,Z2790,Z2790⟩⟩,⟨⟨(R u12 Z475 12),Z3992,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1357,Z5296,Z1357,Z1357⟩,⟨(R u107 Z2239 107),Z6325,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,Z7276,Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4361,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1580 23),Z5464,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2486 u128 128),(R Z6767 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3134 109),(R Z7372 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3553,Z7558,(R u12 Z159 12)⟩,⟨Z1101,Z4707,Z1101,Z1101⟩,⟨Z1887,Z5771,Z1887,Z1887⟩,⟨Z2669,Z6971,Z2669,Z2669⟩⟩,⟨⟨Z363,Z3771,Z7721,Z363⟩,⟨Z1239,Z4899,Z1239,Z1239⟩,⟨Z2092,Z5992,Z2092,Z2092⟩,⟨(R Z2835 u87 87),(R Z7173 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),Z4196,(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u27 Z1420 27),Z5314,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2271 107),Z6463,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,(R Z7301 u16 16),Z2987,Z2987⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5490,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z6796,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u94 Z3191 94),(R Z7393 u16 16),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,Z7424,(R u65 Z29 65)⟩,⟨Z998,Z4570,Z998,Z998⟩,⟨Z1755,Z5610,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z6901 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,Z7595,(R u65 Z225 65)⟩,⟨(R u94 Z1136 94),Z4793,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R (R u38 Z1968 38) u46 46),Z5799,(R (R u38 Z1968 38) u46 46),(R (R u38 Z1968 38) u46 46)⟩,⟨(R u113 Z2718 113),Z7023,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z391,Z3858,(R (R Z7767 u64 64) u128 128),Z391⟩,⟨(R Z1304 u91 91),Z5219,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2179,Z6186,Z2179,Z2179⟩,⟨Z2870,(R (R Z7201 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R (R Z1463 u76 76) u91 91),Z5378,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2323 109),Z6638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),(R Z7326 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3401,(R (R Z7467 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1021,Z4614,Z1021,Z1021⟩,⟨(R u107 Z1819 107),Z5635,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6922 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z3683,Z7638,Z276⟩,⟨(R u23 Z1159 23),Z4834,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2048,Z5842,Z2048,Z2048⟩,⟨Z2771,(R Z7060 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7837,(R u1 Z414 1)⟩,⟨(R u94 Z1338 94),Z5273,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2222 43),(R Z6267 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2916,Z7242,Z2916,Z2916⟩⟩,⟨⟨Z812,Z4329,Z812,Z812⟩,⟨(R u94 (R u93 Z1549 93) 94),Z5413,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6719,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3098,(R Z7343 u16 16),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,Z7517,(R u65 Z116 65)⟩,⟨Z1037,Z4685,Z1037,Z1037⟩,⟨Z1859,Z5651,Z1859,Z1859⟩,⟨Z2650,(R (R Z6945 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z331,Z3735,Z7683,Z331⟩,⟨Z1212,Z4883,Z1212,Z1212⟩,⟨(R u38 Z2064 38),Z5866,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R u23 Z2796 23),Z7132,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4025,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1367 27),Z5301,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2243 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2968,(R (R Z7282 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5469,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2506 113),(R Z6772 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3143 109),(R Z7379 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z173,Z3566,(R (R Z7563 u64 64) u128 128),Z173⟩,⟨Z1108,Z4720,Z1108,Z1108⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5775,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2673,Z6976,Z2673,Z2673⟩⟩,⟨⟨Z372,Z3794,Z7728,Z372⟩,⟨Z1244,Z4903,Z1244,Z1244⟩,⟨(R Z2096 u102 102),Z6034,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2839 u87 87),(R Z7177 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z618,Z4214,Z618,Z618⟩,⟨Z1424,Z5321,Z1424,Z1424⟩,⟨(R u45 Z2303 45),(R (R Z6490 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2993,(R Z7307 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4460,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u94 Z1653 94),Z5494,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u49 Z2524 49),Z6806,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3204 94),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3339,Z7432,(R u65 Z34 65)⟩,⟨Z1002,Z4578,Z1002,Z1002⟩,⟨(R Z1778 u102 102),Z5614,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),Z6906,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R (R Z7617 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u94 Z1141 94),Z4804,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2020,Z5803,Z2020,Z2020⟩,⟨Z2734,Z7031,Z2734,Z2734⟩⟩,⟨⟨Z395,Z3862,Z7812,Z395⟩,⟨Z1311,Z5238,Z1311,Z1311⟩,⟨Z2199,(R (R Z6232 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2878,Z7216,Z2878,Z2878⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4262,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u94 (R u93 Z1494 93) 94),Z5384,(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u109 Z2327 109),(R (R Z6669 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3067,(R Z7330 u16 16),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3436,Z7480,(R u65 Z68 65)⟩,⟨Z1025,Z4650,Z1025,Z1025⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨Z2633,(R Z6927 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R Z296 u102 102),Z3707,Z7644,(R Z296 u102 102)⟩,⟨(R u23 Z1163 23),Z4859,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u38 Z2052 38),Z5851,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R Z2781 u102 102),(R Z7064 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R (R Z7845 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u94 Z1344 94),Z5279,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2228 107),(R Z6285 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z7250,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4333,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u94 Z1556 94),Z5434,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6729,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3102,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,Z7526,(R u65 Z130 65)⟩,⟨(R u23 Z1045 23),Z4696,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1864,Z5756,Z1864,Z1864⟩,⟨Z2654,Z6959,Z2654,Z2654⟩⟩,⟨⟨Z348,Z3759,Z7693,Z348⟩,⟨Z1216,Z4889,Z1216,Z1216⟩,⟨Z2068,Z5871,Z2068,Z2068⟩,⟨(R u23 Z2807 23),Z7152,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z510 u78 78),Z4032,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z5305,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u43 Z2247 43),(R (R Z6398 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2973,(R (R Z7292 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z908,Z4431,Z908,Z908⟩,⟨(R u93 Z1602 93),Z5474,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7384 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z183,Z3578,Z7570,Z183⟩,⟨Z1122,Z4769,Z1122,Z1122⟩,⟨(R u109 Z1930 109),Z5779,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2677,Z6982,Z2677,Z2677⟩⟩,⟨⟨(R Z379 u16 16),Z3823,Z7745,(R Z379 u16 16)⟩,⟨(R Z1248 u87 87),Z5199,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6048,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,(R Z7183 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z631 45),Z4228,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u12 Z1429 12),Z5325,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2308 45),Z6518,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2997,(R Z7312 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R Z985 u87 87),Z4465,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u94 Z1662 94),Z5498,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u49 Z2528 49),Z6821,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3234 u64 64),Z7406,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36282 ok36282)
