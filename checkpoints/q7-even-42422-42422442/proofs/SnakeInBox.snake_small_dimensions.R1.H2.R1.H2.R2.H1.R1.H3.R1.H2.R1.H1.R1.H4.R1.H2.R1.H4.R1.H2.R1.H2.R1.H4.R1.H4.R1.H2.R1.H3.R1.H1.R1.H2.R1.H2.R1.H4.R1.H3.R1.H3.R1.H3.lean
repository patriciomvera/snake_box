import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s33966 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3178857) (lf 8707908141265799938108) (lf 90119)) (node (lf 8633913990596238000266) (lf 819749693805658142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 7822320309438543102010) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 6272532573176966791180) (lf 1925227) (lf 1925227))) (node (node (lf 900803497552822404) (lf 139651063988254) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094058517) (lf 1080980466318344222) (lf 4094058517) (lf 4094058517)) (node (lf 7583965257) (lf 9371900862525073948744) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792527921232) (lf 8781316789903305113614) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10182981044251920580612) (lf 1008916280780783688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010609527555859234970) (lf 1144008871808188460) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 122607358869524) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 9002866873271107174420) (lf 17114816747) (lf 17114816747))) (node (node (lf 1466531) (lf 954846689523777560) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 1144024264971190318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1099000918584492112) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 1071953479746830378) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 113254932529182) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 9371900854828492554298) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722712141) (lf 6936714439023520940044) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1155085) (lf 109964249595950) (lf 1155085) (lf 1155085)) (node (lf 4228309043) (lf 7822194198753371848744) (lf 4228309043) (lf 4228309043)) (node (lf 1080987069898670280) (lf 9371954907919625748556) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1990771) (lf 8707628892800135020558) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 1008922877850550356) (lf 12282175639) (lf 12282175639)) (node (lf 1548461) (lf 8265006130714777223212) (lf 1548461) (lf 1548461)) (node (lf 761931) (lf 1099000915631702052) (lf 761931) (lf 761931)) (node (lf 14093884496544365527102) (lf 936845490522816548) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100616656707719) (lf 8855274908481676066840) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 1117024657037197358) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 7674485120582419595272) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 9003074050948594499626) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 878301993096364056) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 900822184887795742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967755) (lf 8265060184905422045248) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 8707628891700623392780) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5301723147) (lf 864793393975787578) (lf 5301723147) (lf 5301723147)) (node (lf 991287) (lf 9371765736944066543656) (lf 991287) (lf 991287)) (node (lf 134704470204565) (lf 9150666047623862812768) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 8781587005880947834894) (lf 2023543) (lf 2023543))) (node (node (lf 2080595979) (lf 819738698689265688) (lf 2080595979) (lf 2080595979)) (node (lf 69823216705583) (lf 9150539918246993887276) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021966727823514) (lf 116010423550002) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17114800321) (lf 7674701308757696561188) (lf 17114800321) (lf 17114800321))) (node (node (lf 2751766537) (lf 9150485864056349065240) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614661) (lf 9150449851752004452406) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 7231889363602151653384) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 1044942877501489220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 107213926793246) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685164) (lf 954873077803057182) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843434573) (lf 9150666030031676768320) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452495) (lf 8560136003903971360780) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 149534520999944) (lf 927848738507571264) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638710399019) (lf 8265069178910537269288) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 1062965519932293132) (lf 2023641) (lf 2023641)) (node (lf 8121131113) (lf 846773496901500948) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960965571011592206) (lf 774702701878804504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028284) (lf 954865381221548078) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 1098994319501459506) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 1071953479478394918) (lf 3293443) (lf 3293443))) (node (node (lf 8560081976655523119240) (lf 9150593950447406153752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 9371900852629469298742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 8707709954294892953608) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539279) (lf 8707718984583891894322) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 7674728344649111994430) (lf 1204357)) (node (lf 24741897609229) (lf 918828887084204062) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 9371846811632964010042) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 8559928838321111941132) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 1008913530189774888) (lf 2885787659) (lf 2885787659)) (node (lf 7852154901) (lf 1117015860944044062) (lf 7852154901) (lf 7852154901)) (node (lf 132505178595533) (lf 9150666034429723279432) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074417) (lf 7674584203072756809742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876933) (lf 1144024269602144328) (lf 10268876933) (lf 10268876933)) (node (lf 9224218816401005428890) (lf 9150404810258172526636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 950352990869733412) (lf 8120901705) (lf 8120901705)) (node (lf 2056437) (lf 6936723459416915230756) (lf 2056437) (lf 2056437))) (node (node (lf 95119098552453) (lf 1143997876691910680) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 1117004865827602478) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 792710509358055432) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 8781451913285289263146) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 136347495284766) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 9150666026733141884986) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016382146554406048989228) (lf 8781388846397831544844) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 123158389325870) (lf 5167751181) (lf 5167751181)) (node (lf 105015642841239) (lf 9371720700947792756776) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 9150539936938691559502) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 882802293517877262) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 1144030862041055299) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 7822320301741961707564) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 116010289283114) (lf 614427) (lf 614427)) (node (lf 17114816703) (lf 1098975077108449316) (lf 17114816703) (lf 17114816703))) (node (node (lf 819747502366670982) (lf 7527136356769936703512) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 7600896327959819272246) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 1098976177425383474) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7231862348606289805445) (lf 900827138058944536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61027123585067) (lf 1080966172666970142) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 7822347334334842257472) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906480301) (lf 855780695619387404) (lf 15906480301) (lf 15906480301))) (node (node (lf 5301985295) (lf 954870335869190202) (lf 5301985295) (lf 5301985295)) (node (lf 532521) (lf 7527136365566029725736) (lf 532521) (lf 532521)) (node (lf 1098995421161226388) (lf 950352988990685192) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 6272631656766815633428) (lf 8523800631) (lf 8523800631))) (node (node (lf 1532059) (lf 918817891967811608) (lf 1532059) (lf 1532059)) (node (lf 69823216672799) (lf 9371954890327439704108) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 116011631509572) (lf 794719) (lf 794719)) (node (lf 2040001) (lf 8560226089090658467876) (lf 2040001) (lf 2040001))) (node (node (lf 97318121824421) (lf 8265060162915189489688) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 9371846809433940754486) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 846773496096194568) (lf 1908841) (lf 1908841)) (node (lf 3375433) (lf 1062963873080770640) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2751668233) (lf 107214866432030) (lf 2751668233) (lf 2751668233)) (node (lf 102816619585683) (lf 1144024264971190302) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 7822338331533634011208) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 8560145011103226118156) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 149538950201352) (lf 1008913531800387648) (lf 149538950201352) (lf 149538950201352)) (node (lf 94905178124558541550665754) (lf 9150539916047970631720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 116010289053710) (lf 1728663) (lf 1728663)) (node (lf 16712114409) (lf 1098975076034707476) (lf 16712114409) (lf 16712114409))) (node (node (lf 86441664369572064459407374) (lf 7379472332187444281368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581245) (lf 900825483422728238) (lf 1581245) (lf 1581245)) (node (lf 876647) (lf 1004417078730031164) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8707709970787567370278) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 9372062965723380514840) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9150666024534118629430) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 8560145008904202862600) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 7674701321951836094524) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 8781587032269226901566) (lf 1204359)) (node (lf 59926403964941) (lf 1080958476085461022) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 7822347331036307374138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 792714907673067532) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 864785697394393132) (lf 11476770955) (lf 11476770955)) (node (lf 303125) (lf 1144050653250650142) (lf 303125) (lf 303125)) (node (lf 123709085556937) (lf 8855365009061525962828) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177961) (lf 792724803412082702) (lf 16175177961) (lf 16175177961))) (node (node (lf 954846693886673028) (lf 1080976073842098252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094124077) (lf 8264979109117012951084) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 1004400584444756004) (lf 14564368585) (lf 14564368585)) (node (lf 2007277) (lf 7010528450110397169700) (lf 2007277) (lf 2007277))) (node (node (lf 8412490009117514285188) (lf 8855256894083166552088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1117005965339246638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 8707493781512778776584) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 8781496949281563050026) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 918834384642424862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963875027648652) (lf 7600959383852160712768) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906726093) (lf 7674593209172499939340) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835723) (lf 864791194952532022) (lf 112711552835723) (lf 112711552835723)) (node (lf 1107989974220161190) (lf 954855485616799784) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 64327135043605) (lf 9371954909019137376334) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 1071953477867782158) (lf 16712114419) (lf 16712114419))) (node (node (lf 84122774184073) (lf 1117015865977405536) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 8265060173910305767468) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 1004406082405629994) (lf 2056415) (lf 2056415)) (node (lf 140204578824383) (lf 8707664933691781955620) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1035927981061849222) (lf 8855301930079440338968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 9150422830154240180278) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 7674584199774221926408) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 1044938479454978108) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 918839882200645662) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 9371873836529263165504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 1062946278478807052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113259295359110) (lf 1080971125435793466) (lf 113259295359110) (lf 113259295359110)) (node (lf 991273) (lf 8855301938875533361192) (lf 991273) (lf 991273)) (node (lf 729111) (lf 950373879711924232) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 7010501419716539875348) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269901) (lf 1080947480969068568) (lf 1269901) (lf 1269901)) (node (lf 105565935583414) (lf 837769590141796398) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843423) (lf 122609506582608) (lf 1843423) (lf 1843423)) (node (lf 16712081633) (lf 8781713118765142343716) (lf 16712081633) (lf 16712081633))) (node (node (lf 128104984289447) (lf 8855364980474223640600) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 9150503894947532996662) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1044931879700856840) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 1071984266475061352) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001325703) (lf 112163272884254) (lf 92919001325703) (lf 92919001325703)) (node (lf 1089971177395601554) (lf 1080976068271767582) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395977) (lf 7822347338732888768584) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 8560226075896518934540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 1116999922857476160) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 9372062974519473537064) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023623) (lf 1004417075643023374) (lf 2023623) (lf 2023623)) (node (lf 8523833459) (lf 8707664924895688933396) (lf 8523833459) (lf 8523833459))) (node (node (lf 15101075609) (lf 9150359763266782461976) (lf 15101075609) (lf 15101075609)) (node (lf 1630403) (lf 1008911876090232878) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1098994320172548156) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 8560226090190170095654) (lf 3293453) (lf 3293453))) (node (node (lf 90068884532266470469812234) (lf 864783491727163422) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772262603) (lf 7527136375461634375738) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 8560226073697495678984) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408225) (lf 7674728343549600366652) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 8781587035567761784900) (lf 1335435)) (node (lf 59927477723149) (lf 102258474074142) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082829) (lf 9371873833230728282170) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 9002677717688710758412) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 1116999921515298860) (lf 13624270987) (lf 13624270987)) (node (lf 7852236837) (lf 7084324435803647606824) (lf 7852236837) (lf 7852236837)) (node (lf 8855446076609906966728) (lf 9150539935839179931724) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175145137) (lf 792727002435371022) (lf 16175145137) (lf 16175145137))) (node (node (lf 2080563207) (lf 1008919579315667022) (lf 2080563207) (lf 2080563207)) (node (lf 12685107373) (lf 7379562415175108132908) (lf 12685107373) (lf 12685107373)) (node (lf 16711950553) (lf 950373881590972452) (lf 16711950553) (lf 16711950553)) (node (lf 137455329968316) (lf 9002776810074652622884) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 88858040197222780681601030) (lf 7379535382582227583000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302198343) (lf 1144030862041055278) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 6272532570977943535624) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 8560172049193664806954) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 1080963973643681822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100948774286038799349235726) (lf 9150485886046581620800) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823949) (lf 6936741460621285212172) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758734477) (lf 1008913531129298998) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 9150593983432754987092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114389) (lf 8781505941087655018510) (lf 16712114389) (lf 16712114389))) (node (node (lf 14563877001) (lf 1144050657881211000) (lf 14563877001) (lf 14563877001)) (node (lf 34638576148527) (lf 8265069181109560524844) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728667) (lf 1044951123436044330) (lf 1728667) (lf 1728667)) (node (lf 2089185) (lf 8560136017098110894116) (lf 2089185) (lf 2089185))) (node (node (lf 57727112241189) (lf 7600959361861928157208) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 7600923349557583544374) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 6936723444023752441864) (lf 15638257863) (lf 15638257863)) (node (lf 3506497) (lf 936853187909517374) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 1116999920173121560) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833321) (lf 1080969471201902622) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092016033906830) (lf 9371900858127027437632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 8707664920497642422284) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1006739465) (lf 1144016570873266234) (lf 1006739465) (lf 1006739465)) (node (lf 8120705049) (lf 8265042157312772997160) (lf 8120705049) (lf 8120705049)) (node (lf 974871) (lf 116010289037324) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 792727002838024212) (lf 17114783927) (lf 17114783927))) (node (node (lf 1548437) (lf 7084306412609045069848) (lf 1548437) (lf 1548437)) (node (lf 139650863194294) (lf 1116992771199516718) (lf 139650863194294) (lf 139650863194294)) (node (lf 12986944728738600517712) (lf 130856045117550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 855780697364217894) (lf 3187075) (lf 3187075))) (node (node (lf 128104447385737) (lf 8855392002071987912728) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 9150512902146787754038) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 8781451894593591590920) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408207) (lf 7010609522600271380530) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110511187370117) (lf 123151745310750) (lf 110511187370117) (lf 110511187370117)) (node (lf 417829) (lf 1008919572671741982) (lf 417829) (lf 417829)) (node (lf 6510223437) (lf 9371873840927309676616) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488510992464) (lf 9003056020057410568204) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 1144021520621748288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 927836086473179180) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1098994317085540366) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8560136008302017871892) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 864774695634190360) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 927851479636181038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1062965523690389572) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 882802295396925482) (lf 3522833) (lf 3522833))) (node (node (lf 129204227498123) (lf 1008898681950502942) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772246155) (lf 8855301948771138011194) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 8707908112678497615880) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3514795) (lf 8560226102284798001212) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 8781695117560772362300) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 837764092583575582) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 8265042167208377647162) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 792711609138135052) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812293645844612) (lf 774711505823563816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852236851) (lf 1117009263874179102) (lf 7852236851) (lf 7852236851)) (node (lf 7584096337) (lf 8855446071655795523656) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107241) (lf 6272631653468280750094) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876947) (lf 1080973874818842696) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029098) (lf 7084369473998944649260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 950357387842568212) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 8707800032884510294036) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 1008889885857529880) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 927853678659469358) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 5239505895649074839560) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 1098975077511102506) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 103915460059301) (lf 116553870065694) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 8855446063959214129210) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 7010501415318493364236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5167489035) (lf 112163272884270) (lf 5167489035) (lf 5167489035)) (node (lf 3691405351) (lf 8264916056523206393896) (lf 3691405351) (lf 3691405351)) (node (lf 1080987069898653896) (lf 9150666036628746534988) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16577896691) (lf 8781415869095107444750) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 1080980471888609364) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 950352991003951142) (lf 1007709) (lf 1007709)) (node (lf 14093884494345342271550) (lf 1044931881579905060) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127005875314855) (lf 9150422813661565763608) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 1144046255204073518) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 8559928836122088685576) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 846774598292176946) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 878304192119652376) (lf 11074183301) (lf 11074183301)) (node (lf 34637770743847) (lf 918836583665713182) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 8855355995265201438784) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676941) (lf 9002776796880513089548) (lf 15906676941) (lf 15906676941))) (node (node (lf 2080497671) (lf 878307492936286266) (lf 2080497671) (lf 2080497671)) (node (lf 4362526745) (lf 7084387486198430908456) (lf 4362526745) (lf 4362526745)) (node (lf 1098997070630109380) (lf 9372026976508780085344) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 8707908115977032499214) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959676955) (lf 837753097467183128) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 9371900847131911159852) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 116011094638652) (lf 6510321749) (lf 6510321749)) (node (lf 17114734817) (lf 8707718976887310499876) (lf 17114734817) (lf 17114734817))) (node (node (lf 7046766629) (lf 9371846792941266337816) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 9371810780636921724982) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 7674611221371986198536) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1062957276011003972) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 13086605342) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685160) (lf 1008916274136809502) (lf 131954281685160) (lf 131954281685160)) (node (lf 5436465229) (lf 9372026958916594040896) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017742) (lf 8707709956493916209164) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1225023080049508360) (lf 954868685058244672) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 33539064487979) (lf 9150512894450206359592) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 1071972719187050508) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164312) (lf 855780696156258324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399830) (lf 6715389545532692463640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575601) (lf 1008908577555300398) (lf 12953575601) (lf 12953575601)) (node (lf 1843417) (lf 1099000916571226162) (lf 1843417) (lf 1843417)) (node (lf 3350935) (lf 7231970444888118886438) (lf 3350935) (lf 3350935))) (node (node (lf 1044928033423917192) (lf 9371954879332323426328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560226109437932765320) (lf 8855446061760190873654) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 8781496930589865377800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375445) (lf 9002866889763781591090) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 8560172060188781084734) (lf 1335429)) (node (lf 59926403964965) (lf 927836086473162782) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 8265060181606887161914) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 1144021519011135528) (lf 2885804043) (lf 2885804043)) (node (lf 499749) (lf 1144037459110920222) (lf 499749) (lf 499749)) (node (lf 123709085573321) (lf 9372026963314640552008) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194321) (lf 8560027918612425900046) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295441557) (lf 927853686511222860) (lf 14295441557) (lf 14295441557)) (node (lf 1548349) (lf 9371765739143089799212) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 116010289233956) (lf 5973286937) (lf 5973286937)) (node (lf 2056429) (lf 792727003911766052) (lf 2056429) (lf 2056429))) (node (node (lf 125905692598437) (lf 7084369463003828371480) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 954876376337989678) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 6936606350433440595976) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 9002812842170206535722) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 139646432821278) (lf 103915728511141) (lf 103915728511141)) (node (lf 936861435992506508) (lf 9372026955618059157562) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429720636300764741676) (lf 9002749775282748817420) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9887797121270128132100) (lf 131954482479150) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505322675) (lf 819747494782418984) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 9371900865823608832078) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 936845489046421518) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893641) (lf 1144030866671910996) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956091) (lf 8265042159511796252716) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 122607359049770) (lf 1007643) (lf 1007643)) (node (lf 17114783983) (lf 6936777502612443775012) (lf 17114783983) (lf 17114783983))) (node (node (lf 1035927981128999074) (lf 7600923333064909127704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259987013) (lf 7822257256844736544822) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 6272631650169745866760) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 855787295105073212) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 918823944382414872) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 1116994970222805022) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 8265069192104676802624) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855504637150434525356) (lf 882802293383659532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863667727) (lf 1008908582051905594) (lf 43433863667727) (lf 43433863667727)) (node (lf 532505) (lf 7600923341861002149928) (lf 532505) (lf 532505)) (node (lf 729171) (lf 122607358771208) (lf 729171) (lf 729171)) (node (lf 16712130803) (lf 792723704303091732) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 927825091356770328) (lf 12550627475) (lf 12550627475)) (node (lf 69823216607263) (lf 9150666019036560490540) (lf 69823216607263) (lf 69823216607263)) (node (lf 778319) (lf 122608701276228) (lf 778319) (lf 778319)) (node (lf 1974497) (lf 8707800041680603316260) (lf 1974497) (lf 1974497))) (node (node (lf 92919941079177) (lf 8855355973274968883224) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 7822338321638029361206) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642313) (lf 855780695350951944) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408201) (lf 1071971072335528016) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899151881) (lf 105564055535646) (lf 4899151881) (lf 4899151881)) (node (lf 133603213631667) (lf 927853678659469342) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 8265060189303468556360) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 8707718963693170966540) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 149538950184968) (lf 1080969474624847936) (lf 149538950184968) (lf 149538950184968)) (node (lf 94905178124558541550600218) (lf 8855446054063609479208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 122607358820366) (lf 1827015) (lf 1827015)) (node (lf 16712114393) (lf 6936777493816350752788) (lf 16712114393) (lf 16712114393))) (node (node (lf 1581209) (lf 7822194189957278826520) (lf 1581209) (lf 1581209)) (node (lf 1581233) (lf 918839882200645678) (lf 1581233) (lf 1581233)) (node (lf 106994141370981130044981282) (lf 1062965523153518652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8781496947082539794470) (lf 3293449) (lf 3293449))) (node (node (lf 32438747504683) (lf 774711497837576222) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 8781505937789120135176) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391835) (lf 8707718990081450033212) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 9002947961154144174142) (lf 1335431)) (node (lf 33538124849165) (lf 1116987273641295902) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 8265069188806141919290) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 6567707499954620760076) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 878307491996762156) (lf 13624254603) (lf 13624254603)) (node (lf 958501) (lf 774711497971826728) (lf 958501) (lf 958501)) (node (lf 132505178579145) (lf 9150512914241415659596) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 7674593210272011567118) (lf 16175177937) (lf 16175177937))) (node (node (lf 1237015) (lf 1117004868713644108) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 8855274919476792344620) (lf 4362575917) (lf 4362575917)) (node (lf 16711885013) (lf 950362886474530852) (lf 16711885013) (lf 16711885013)) (node (lf 2007229) (lf 7674611236765148987428) (lf 2007229) (lf 2007229))) (node (node (lf 1026913085091496068) (lf 9150404799263056248856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 1144027563506122798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 8781280757807751200776) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 7674701312056231444522) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 927841584031383582) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 7822320312737077985344) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 8560036924712169029644) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 878307492667850806) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974220161174) (lf 1008898681950552104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762974726248130400632900) (lf 9150666037728258162766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 7674692289463813898254) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893321) (lf 1144037463741677664) (lf 10268893321) (lf 10268893321)) (node (lf 35738356146207) (lf 9150503889449974857772) (lf 35738356146207) (lf 35738356146207)) (node (lf 1826971) (lf 950367284923760682) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 9002812838871671652388) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 9150449835259330035736) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9371783759039157452854) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 8707601867903835865096) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 1062952877964492860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 927847081589604382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191291231262545068174) (lf 8265096213702441074752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 1071953477733564428) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13825597578) (lf 1116994970222805027) (lf 13825597578) (lf 13825597578)) (node (lf 991257) (lf 9150449844055423057960) (lf 991257) (lf 991257)) (node (lf 778263) (lf 1071972718918615048) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 7674584206371291693076) (lf 17114783987) (lf 17114783987))) (node (node (lf 1548443) (lf 1116976278524903448) (lf 1548443) (lf 1548443)) (node (lf 1144019871287689398) (lf 864791188308672558) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1827023) (lf 127558315540584) (lf 1827023) (lf 1827023)) (node (lf 16712081601) (lf 9003074047650059616292) (lf 16712081601) (lf 16712081601))) (node (node (lf 128104447402121) (lf 9150512885654113337368) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 9371864823832450269238) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751488355205487820872) (lf 1062946278210371592) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457357) (lf 1099005864239333480) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187370119) (lf 113262784528414) (lf 110511187370119) (lf 110511187370119)) (node (lf 1089973376418857106) (lf 1117004865827602462) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843418185) (lf 8265069196502723313736) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946257) (lf 8707800028486463782924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403111059) (lf 1144019866924613667) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 819749693805674540) (lf 103916399583387) (lf 103916399583387)) (node (lf 1630359) (lf 1062972117136277518) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 9002812830075578630164) (lf 8523833403) (lf 8523833403))) (node (node (lf 15033958552) (lf 9371720692151699734552) (lf 15033958552) (lf 15033958552)) (node (lf 1663171) (lf 1080969471201902638) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 950373883335802942) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 8707908129171172032550) (lf 3375377) (lf 3375377))) (node (node (lf 90068884532267569981440010) (lf 918826688060915742) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980235) (lf 7600923351756606799930) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 8707800026287440527368) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440993) (lf 8560172059089269456956) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 8707908145663846449220) (lf 1597579)) (node (lf 97318390292645) (lf 105557411610654) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 8265096210403906191418) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 102265520603182) (lf 11476885643) (lf 11476885643)) (node (lf 7852236821) (lf 7379472340983537303592) (lf 7852236821) (lf 7852236821)) (node (lf 1008921229322191048) (lf 9371900864724097204300) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132506789224625) (lf 6936741461720796839950) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691241495) (lf 1080977173353726030) (lf 3691241495) (lf 3691241495)) (node (lf 1548475) (lf 7527136367765052981292) (lf 1548475) (lf 1548475)) (node (lf 16711885001) (lf 1004417077119418404) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 801737501701455908) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553314) (lf 7527109335172172431384) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893181639) (lf 1080987063388209198) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 792711608869699592) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 8560226092389193351210) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 1116992771199516702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 9371846814931498893376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 7010528436916257636364) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 1080963977066709046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532535) (lf 8264961092519480180776) (lf 532535) (lf 532535)) (node (lf 102762974726246480931749908) (lf 9150666041026793046100) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 7674728318260832927758) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972861642219094152) (lf 756688302966554648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148511) (lf 9150512896649229615148) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 1062965521945559082) (lf 2056395) (lf 2056395)) (node (lf 2089153) (lf 8707709969688055742500) (lf 2089153) (lf 2089153))) (node (node (lf 2751782921) (lf 7822320290746845429784) (lf 2751782921) (lf 2751782921)) (node (lf 99135754491495030974873608) (lf 7822284278442500816950) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 7674593206973476683784) (lf 15638257831) (lf 15638257831)) (node (lf 3522881) (lf 1062953977476120638) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 1144003925751349272) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607913) (lf 1116998268757737502) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 9002812825677532119052) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435940877) (lf 1144021520219095098) (lf 5435940877) (lf 5435940877)) (node (lf 11511308769138040963096) (lf 7822338313941447966760) (lf 11511308769138040963096) (lf 11511308769138040963096)) (node (lf 1777875) (lf 122607358803980) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 6567806583544469602324) (lf 16577781943) (lf 16577781943))) (node (node (lf 1548429) (lf 7822176175558769311768) (lf 1548429) (lf 1548429)) (node (lf 139650796044470) (lf 1144014369366392878) (lf 139650796044470) (lf 139650796044470)) (node (lf 12986944728738600517712) (lf 130856850423918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 936845490657034278) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289417) (lf 9150539907251877609496) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 9371873831031705026614) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 7231970428395444469768) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440975) (lf 8707709977384637136946) (lf 3440975) (lf 3440975)))) (node (node (node (lf 110512261111941) (lf 123158389325854) (lf 110512261111941) (lf 110512261111941)) (node (lf 417813) (lf 1117005965339246622) (lf 417813) (lf 417813)) (node (lf 7583965261) (lf 8265096218100487585864) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510992464) (lf 9003074034455920082956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 954857684640055340) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288981) (lf 950349691261059092) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 8707709960891962720276) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 900803493190025240) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 954873077803057198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1044951125986181200) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 936845490925469738) (lf 3178773) (lf 3178773))) (node (node (lf 837764100167843978) (lf 1116985074618007582) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634004080183119200394) (lf 9150449853951027707962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 8781695088973470040072) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539297) (lf 8707800054874742849596) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 1106053) (lf 3309929) (lf 8781713131959281877052) (lf 1106053)) (node (lf 1417261) (lf 864785690750451742) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 8855337977568157040698) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 6936615359831718608908) (lf 7315742795) (lf 7315742795))) (node (node (lf 900812294652502150) (lf 878296496611885096) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3422855189) (lf 1144030862041055262) (lf 3422855189) (lf 3422855189)) (node (lf 114912858317001) (lf 9150593976835685220424) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107217) (lf 792723703900438542) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108257235091) (lf 1117002669690388552) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 7822239236948668891180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 950362885400789012) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 9003074038853966594068) (lf 16846315707) (lf 16846315707))) (node (node (lf 3020234789) (lf 1080947480969199640) (lf 3020234789) (lf 3020234789)) (node (lf 125908377215173) (lf 954875276826345518) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 6936777505910978658346) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 123151745138718) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9150593969139103825978) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 7674584201973245181964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005381) (lf 113262784528430) (lf 3020005381) (lf 3020005381)) (node (lf 4228309031) (lf 8855211866882985787432) (lf 4228309031) (lf 4228309031)) (node (lf 696403) (lf 9372062994310682837068) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 846773496498847758) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 1117009268907638868) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 122607359016998) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 1062946280089419812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127004935774343) (lf 9371783742546483036184) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503777927) (lf 1144050653250650158) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 8707502788712033533960) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 936846590839750706) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 954865381221548062) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 9150503900445091135552) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676909) (lf 801737500090843148) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154370575) (lf 927843788759089210) (lf 3154370575) (lf 3154370575)) (node (lf 8120705079) (lf 7527109343968265453608) (lf 8120705079) (lf 8120705079)) (node (lf 972894631594852500) (lf 9372063005305799114848) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 8781695092272004923406) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 864774695634059288) (lf 1269907) (lf 1269907)) (node (lf 34638307647519) (lf 8855446056262632734764) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321741) (lf 122608164405308) (lf 6510321741) (lf 6510321741)) (node (lf 2040049) (lf 9002866882067200196644) (lf 2040049) (lf 2040049))) (node (node (lf 57727112224777) (lf 7600977376260437671960) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 8855337975369133785142) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 8560054936911655288840) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 1071964475265761348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 100066497314846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564863656) (lf 1080973869248479262) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750412361) (lf 9372062987713613070400) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 8781496932788888633356) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1225023080049508360) (lf 954870336271843392) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 67624059232299) (lf 8265096200508301541416) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728711) (lf 1004392886386851854) (lf 1728711) (lf 1728711)) (node (lf 16712130805) (lf 936845489449074708) (lf 16712130805) (lf 16712130805))) (node (node (lf 10551960982613777399822) (lf 6862963498122637312024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575601) (lf 1116994970222805038) (lf 12953575601) (lf 12953575601)) (node (lf 1843409) (lf 1004407183125233724) (lf 1843409) (lf 1843409)) (node (lf 3514795) (lf 7674692302657953431590) (lf 3514795) (lf 3514795))) (node (node (lf 1044931881915957384) (lf 9150666008041444212760) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262138234951729288) (lf 9150593966940080570422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 7231979435594699227144) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391829) (lf 9003074055346641010738) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 8560226103384309628990) (lf 1597573)) (node (lf 33538124898317) (lf 954857684640038942) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344237589254090412032012) (lf 9150503897146556252218) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 8781289767206029213708) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 107213926809644) (lf 9597722763) (lf 9597722763)) (node (lf 499733) (lf 1117024657037197342) (lf 499733) (lf 499733)) (node (lf 132505178595529) (lf 9372062992111659581512) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194289) (lf 8707601871202370748430) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235077) (lf 954875284275494988) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575931) (lf 7084387488397454164012) (lf 4362575931) (lf 4362575931)) (node (lf 8120901657) (lf 122607359000612) (lf 8120901657) (lf 8120901657)) (node (lf 2056381) (lf 6567806592340562624548) (lf 2056381) (lf 2056381))) (node (node (lf 774711505958748292) (lf 7527091320773662916632) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172896167502018) (lf 1008919572671741998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 7010393326728413020168) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 7674692304856976687146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 837769590141796382) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 9372062984415078187066) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177963) (lf 792724803277864972) (lf 16175177963) (lf 16175177963))) (node (node (lf 11610988683) (lf 136352529055790) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 864783491727212584) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 8855446074954330406990) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 1044931880103510030) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 1080987066810892384) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 9150485875051465343020) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584825608356753915930) (lf 950357389318963242) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783935) (lf 7010564478907416199204) (lf 17114783935) (lf 17114783935))) (node (node (lf 1035920284480454790) (lf 7822284261949826400280) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 8264979114614571089974) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 792723703497785352) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 882808892869345340) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 1144016568389681182) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 8855365002464456196160) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 936845488912203788) (lf 1957999) (lf 1957999))) (node (node (lf 9597698182) (lf 1008913531397734458) (lf 9597698182) (lf 9597698182)) (node (lf 991297) (lf 7822284270745919422504) (lf 991297) (lf 991297)) (node (lf 729159) (lf 950362884595482632) (lf 729159) (lf 729159)) (node (lf 17114800375) (lf 6567779561946705330196) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627467) (lf 954846689523646488) (lf 12550627467) (lf 12550627467)) (node (lf 106115691405495) (lf 9372026947921477763116) (lf 106115691405495) (lf 106115691405495)) (node (lf 1040479) (lf 114361021128784) (lf 1040479) (lf 1040479)) (node (lf 1974465) (lf 9002947946860493013028) (lf 1974465) (lf 1974465))) (node (node (lf 128104447402149) (lf 9150503878454858579992) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 8265060179407863906358) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 882802293115224072) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424585) (lf 1098992670099800144) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899282953) (lf 107215269134366) (lf 4899282953) (lf 4899282953)) (node (lf 837769598262853778) (lf 954875276826345502) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223439) (lf 8855355999663247949896) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 8781505939988143390732) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1204243) (lf 1204243)) (node (lf 105016045559987) (lf 9150593959243499175976) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023647) (lf 1004406080526581774) (lf 2023647) (lf 2023647)) (node (lf 16712016089) (lf 7010564470111323176980) (lf 16712016089) (lf 16712016089))) (node (node (lf 1843353) (lf 8264916047727113371672) (lf 1843353) (lf 1843353)) (node (lf 565315) (lf 927847081589604398) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1062972120223285308) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 7674701309857208188966) (lf 3178765) (lf 3178765))) (node (node (lf 90067113590792198824411146) (lf 92362064068638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302231115) (lf 9372062982216054931510) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 7674728314962298044424) (lf 136905372803273) (lf 136905372803273)) (node (lf 3318163) (lf 8781505966376422457404) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 8560226106682844512324) (lf 1597575)) (node (lf 59927477723173) (lf 1144008871808172062) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082885) (lf 8855364999165921312826) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 6936642381429482881036) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 1008913530458210348) (lf 10403045515) (lf 10403045515)) (node (lf 958485) (lf 6715389554328785485864) (lf 958485) (lf 958485)) (node (lf 132506252353741) (lf 8265096220299510841420) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177905) (lf 8560036925811680657422) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080579607) (lf 1117004870861127756) (lf 2080579607) (lf 2080579607)) (node (lf 12953559227) (lf 9150422824656682041388) (lf 12953559227) (lf 12953559227)) (node (lf 14564368537) (lf 1004406082002976804) (lf 14564368537) (lf 14564368537)) (node (lf 1941693) (lf 8707628904894762926116) (lf 1941693) (lf 1941693))) (node (node (lf 1026915284114751620) (lf 9371765728147973521432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1080980466318344238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 6051171642093026263048) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 8707718980185845383210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 954863182198259742) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 8265042170506912530496) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 792727002301153292) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472325) (lf 918841538581725238) (lf 13758472325) (lf 13758472325)) (node (lf 1107986125593821334) (lf 1116985074618056744) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762089264516544363790356) (lf 9372062995410194464846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 8707709957593427836942) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876937) (lf 1117024662070427760) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956079) (lf 9371864818334892130348) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728715) (lf 950373881993625642) (lf 1728715) (lf 1728715)) (node (lf 2089209) (lf 7010609514903689986084) (lf 2089209) (lf 2089209))) (node (node (lf 2751782949) (lf 9371810764144247308312) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874249) (lf 7379562420672666271798) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8781388844198808289288) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 1071960077219250236) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 1080971123154092056) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 954868679756480542) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092566125297806) (lf 8855392024062220468288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 1098975075497836556) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13825597574) (lf 1116994970222878778) (lf 13825597574) (lf 13825597574)) (node (lf 4362412057) (lf 9371810772940340330536) (lf 4362412057) (lf 4362412057)) (node (lf 974919) (lf 1004380791624548364) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 8707601874500905631764) (lf 16577880247) (lf 16577880247))) (node (node (lf 12684845205) (lf 1143997876691779608) (lf 12684845205) (lf 12684845205)) (node (lf 1144019871287689398) (lf 1008906378532012078) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 2089183) (lf 129756533489772) (lf 2089183) (lf 2089183)) (node (lf 1144050660901912768) (lf 792727004045983782) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 97318121808009) (lf 9371873814539030609944) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 7822347328837284118582) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 1071953477465128968) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539277) (lf 1071986465498316908) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110512261111943) (lf 116561319460894) (lf 110512261111943) (lf 110512261111943)) (node (lf 8929061901273685835922) (lf 1144026463994478622) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436448841) (lf 8855365006862502707272) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 8781587004781436207116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 1144019869408149568) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 837764092583591980) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 1071972719321268238) (lf 2023575) (lf 2023575)) (node (lf 8255266875) (lf 7010609506107596963860) (lf 8255266875) (lf 8255266875))) (node (node (lf 303139) (lf 819738698689396760) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1116998268757737518) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1099000917376532542) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 846773498377895978) (lf 3408145) (lf 3408145))) (node (node (lf 102815948431499) (lf 927833887449874462) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 7822284280641524072506) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 8781587002582412951560) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473761) (lf 8707746011679214305340) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 8707908152260916215888) (lf 1335443)) (node (lf 103915728511147) (lf 109955994992670) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 8855392020763685584954) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 792723703766220812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 107214866432046) (lf 13624500363) (lf 13624500363)) (node (lf 7852040213) (lf 7527046293573482151976) (lf 7852040213) (lf 7852040213)) (node (lf 1080978823360118984) (lf 8855446073854818779212) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16174948529) (lf 7674611224670521081870) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893331) (lf 1117005970372755534) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 7600923344060025405484) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 1062965521542905892) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902529118) (lf 846773497975242788) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811084653856798556166) (lf 7600896311467144855576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 1117015860944044078) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 6936615357632695353352) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 8707800044979138199594) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 107212584501272) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 1144014369366392862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929432590) (lf 7600977398250670227520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177933) (lf 7674611223571009454092) (lf 16175177933) (lf 16175177933))) (node (node (lf 1171471) (lf 1080971125167358006) (lf 1171471) (lf 1171471)) (node (lf 450601) (lf 8855256902879259574312) (lf 450601) (lf 450601)) (node (lf 134704738771141) (lf 9372026969911710318676) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 8560226076996030562318) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 774702701744472088) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 8265096202707324796972) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1062972119015325738) (lf 1663131) (lf 1663131)) (node (lf 17114800369) (lf 8781496945983028166692) (lf 17114800369) (lf 17114800369))) (node (node (lf 7046766631) (lf 8265042148516679974936) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877768) (lf 8265006136212335362102) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 792727002032717832) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 1098982774495150142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 105564995944616) (lf 1144019866924613662) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523156041) (lf 9150593972437638709312) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 7010609501709550452748) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435940873) (lf 918839888039215168) (lf 5435940873) (lf 5435940873)) (node (lf 1531963) (lf 8265060171711282511912) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 950367282910494732) (lf 1827033) (lf 1827033)) (node (lf 9372063017957968363702) (lf 9002776801278559600660) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12684796045) (lf 8264898033328603856920) (lf 12684796045) (lf 12684796045)) (node (lf 1581121) (lf 864793387331960878) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 134154580000884) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227907) (lf 1044931881714122790) (lf 3227907) (lf 3227907))) (node (node (lf 792726454291169416) (lf 9371900836136794882072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668906121) (lf 8855392018564662329398) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 7674692286165279014920) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 9002857882564526833714) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110512261243017) (lf 131954482479134) (lf 110512261243017) (lf 110512261243017)) (node (lf 958515) (lf 1144027563506122782) (lf 958515) (lf 958515)) (node (lf 62128917192777) (lf 8855392028460266979400) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171728) (lf 6567707501054132387854) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5704425491) (lf 927851487487967304) (lf 5704425491) (lf 5704425491)) (node (lf 102816351084699) (lf 1008900880973807660) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 950352989795991572) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 9002857866071852417044) (lf 2056379) (lf 2056379))) (node (node (lf 1368227) (lf 918817891967942680) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 1008916274136809518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1062965524495695952) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 1044931881982558250) (lf 3408153) (lf 3408153))) (node (node (lf 1053944578930204834) (lf 1144006672784883742) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 9371810782835944980538) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 8781713103371979554824) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162467) (lf 8781587031169715273788) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 1138821) (lf 3342697) (lf 9003074060844199149628) (lf 1138821)) (node (lf 33538124898341) (lf 900814488306286622) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458639373) (lf 9150485882748046737466) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 7010402336126691033100) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812294652502148) (lf 878301994170105896) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7852154917) (lf 1080987063388209182) (lf 7852154917) (lf 7852154917)) (node (lf 123709085573325) (lf 9371954905720602493000) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194345) (lf 6936714440123032567822) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295408787) (lf 1117002671837872200) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 8264961094718503436332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 1004407180440879124) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 792724804888477732) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 1116976278525034520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 1008918473160097838) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 6272523563778688778248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 8707664936990316838954) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 131948911902750) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9371954898024021098554) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144620) (lf 8707601870102859120652) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5167489029) (lf 116561319460910) (lf 5167489029) (lf 5167489029)) (node (lf 105015642841255) (lf 9150359772062875484200) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 8855392031758801862734) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 855780695753605134) (lf 16577880243) (lf 16577880243))) (node (node (lf 819738705199775878) (lf 1144030862041055267) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356244527) (lf 9371810775139363586092) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007691) (lf 1004406082137194534) (lf 1007691) (lf 1007691)) (node (lf 17114816751) (lf 1071953479344177188) (lf 17114816751) (lf 17114816751))) (node (node (lf 127005875298439) (lf 7379562404179991855128) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 7084387493895012302902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 8781289765007005958152) (lf 15906676901) (lf 15906676901)) (node (lf 3359023) (lf 1062947380406353970) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 878307490654584856) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 1008908577555300382) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 9371864829330008408128) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307497500845) (lf 846773496364630028) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5301854223) (lf 927848738104918074) (lf 5301854223) (lf 5301854223)) (node (lf 8120623129) (lf 7600896320263237877800) (lf 8120623129) (lf 8120623129)) (node (lf 1098997070630109332) (lf 9372063014101892137072) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800679) (lf 8781713106670514438158) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 900803493189894168) (lf 1269899) (lf 1269899)) (node (lf 69823216672815) (lf 9150593961442522431532) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 122608298623038) (lf 6241820749) (lf 6241820749)) (node (lf 2040033) (lf 7674728330355460833316) (lf 2040033) (lf 2040033))) (node (node (lf 7046766601) (lf 7822338305145354944536) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035271) (lf 9150485880549023481910) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 8707628889501600137224) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342661) (lf 1044949474571255888) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 107214597963806) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1117002666804314142) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 7600977402648716738632) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796814) (lf 7674701295563557027852) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149538950201356) (lf 1008911880586788928) (lf 149538950201356) (lf 149538950201356)) (node (lf 34638576115755) (lf 8855392010868080934952) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 950352989393338382) (lf 2023635) (lf 2023635)) (node (lf 16712130793) (lf 1062946279015677972) (lf 16712130793) (lf 16712130793))) (node (node (lf 10551960982613777367054) (lf 7084324427007554584600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581247) (lf 1144016568389681198) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 950373883201585212) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 8560136018197622521894) (lf 3178761) (lf 3178761))) (node (node (lf 1044931881915941000) (lf 9372026936926361485336) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262142083443769480) (lf 9371954895824997842998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 7674701293364533772296) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473749) (lf 7231979464182001549372) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 8707800055974254477374) (lf 1138823)) (node (lf 59927477723179) (lf 1008900880973791262) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827885064449117683724) (lf 9371864826031473524794) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 6051198665889813790732) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 878301994438541356) (lf 10403029131) (lf 10403029131)) (node (lf 958525) (lf 1144046255204073502) (lf 958525) (lf 958525)) (node (lf 132506252353743) (lf 8265069198701746569292) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 8781388847497343172622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 1008918479804039244) (lf 14295408773) (lf 14295408773)) (node (lf 35738222026797) (lf 7822257251347178405932) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 950357388916310052) (lf 15101272277) (lf 15101272277)) (node (lf 16846332141) (lf 6936741473815424745508) (lf 16846332141) (lf 16846332141))) (node (node (lf 1026915284316102818) (lf 8264961083723387158552) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7822338331541218279556) (lf 1080977167783411758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 7674476113383164837896) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707709972986590625834) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 864791188308672542) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 7527172407557188288576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 6936723446222775697420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 139651063988270) (lf 13758472331) (lf 13758472331)) (node (lf 855784546461073558) (lf 927833887449923624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1744981) (lf 9150593980134220103758) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 1062946278613024782) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1080987068958376032) (lf 10268893333) (lf 10268893333)) (node (lf 35738356211743) (lf 9371846803936382615596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 950362886877184042) (lf 1827019) (lf 1827019)) (node (lf 17114718399) (lf 7674647265562168016932) (lf 17114718399) (lf 17114718399))) (node (node (lf 8486322021408760414342) (lf 8265006119719660945432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 8855274924974350483510) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 6936714436824497684488) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 936852088397889596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 927848735823216664) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585063) (lf 900825483422728222) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717199) (lf 9150512907644345892928) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 1044931879969292300) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113259295359110) (lf 1080966176089964602) (lf 113259295359110) (lf 113259295359110)) (node (lf 335897) (lf 8265006128515753967656) (lf 335897) (lf 335897)) (node (lf 974937) (lf 1004406080123928584) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 6936714443421567451156) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269909) (lf 1008889885857398808) (lf 1269909) (lf 1269909)) (node (lf 140200551866551) (lf 9372062976718496792620) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 116012436815952) (lf 778271) (lf 778271)) (node (lf 1843393) (lf 8781695104366632828964) (lf 1843393) (lf 1843393))) (node (node (lf 97318121824393) (lf 9371864807339775852568) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 8855355989767643299894) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 936845488643768328) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 1062977067220303976) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605869319544422404) (lf 109964249595934) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1089973376620322978) (lf 1008918473160097822) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583965263) (lf 9150503904843137646664) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 7674728317161321299980) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1116998271643877440) (lf 10134659219) (lf 10134659219)) (node (lf 138001528627387) (lf 9371954888128416448552) (lf 138001528627387) (lf 138001528627387)) (node (lf 1826967) (lf 950363984509779982) (lf 1826967) (lf 1826967)) (node (lf 1121531563521933528) (lf 7674647256766074994708) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1843393) (lf 8855211858086892765208) (lf 1843393) (lf 1843393)) (node (lf 1614019) (lf 954868679756480558) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1071979319478042684) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 7674728331454972461094) (lf 3244301) (lf 3244301))) (node (node (lf 90068884478223274941366282) (lf 819747494782369822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893214411) (lf 7379562422871689527354) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 8707745983091911983112) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375457) (lf 9002866895261339729980) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 8707800059272789360708) (lf 1204363)) (node (lf 59926403915789) (lf 100059182383134) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323595) (lf 9150512904345811009594) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 8559955859918876213260) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 1116987276527599660) (lf 11476787339) (lf 11476787339)) (node (lf 4093943829) (lf 6862963506918730334248) (lf 4093943829) (lf 4093943829)) (node (lf 132506252353737) (lf 8855392030659290234956) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175145169) (lf 8707610878401625505806) (lf 16175145169) (lf 16175145169))) (node (node (lf 2080563219) (lf 954876383787122766) (lf 2080563219) (lf 2080563219)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 15101272265) (lf 1004407181514620964) (lf 15101272265) (lf 15101272265)) (node (lf 16443613373) (lf 8781415881189735350308) (lf 16443613373) (lf 16443613373))) (node (node (lf 1368103) (lf 7084387477402337886232) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1117009263874179118) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 6124958618387998687240) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 7674728333653995716650) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 1008906378532012062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465414) (lf 8855337980866691924032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 6567806579146423091212) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835717) (lf 927848737836482614) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220062870) (lf 1144006672784932904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632852) (lf 8855446078252865290324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 7674701296663068655630) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877013) (lf 1144046259834699888) (lf 14563877013) (lf 14563877013)) (node (lf 69823350956063) (lf 7822347323339725979692) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 1004417077522071594) (lf 2056403) (lf 2056403)) (node (lf 2089201) (lf 7674692301558441803812) (lf 2089201) (lf 2089201))) (node (node (lf 22542605918217) (lf 7527172385566955733016) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 7527136373262611120182) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 6272640657369000624136) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 1098981674983522364) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 1116982327987077144) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 1008911876090232862) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125265038) (lf 9150539929242110165056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110620845065368920025317422) (lf 6936777489418304241676) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 113259295359110) (lf 1116999922454822970) (lf 113259295359110) (lf 113259295359110)) (node (lf 8120705065) (lf 7527172394363048755240) (lf 8120705065) (lf 8120705065)) (node (lf 581655) (lf 950352989259120652) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 9002749779680795328532) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220749) (lf 6346436649659320827928) (lf 1220749) (lf 1220749)) (node (lf 139650863194298) (lf 1080963973643681838) (lf 139650863194298) (lf 139650863194298)) (node (lf 1843297) (lf 129757338796140) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 846773498109460518) (lf 3162371) (lf 3162371))) (node (node (lf 128104984289445) (lf 8265096191712208519192) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668971721) (lf 8855364996966898057270) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 7674647250169005228040) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359055) (lf 1099008063262589036) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92919001325701) (lf 123151745048606) (lf 92919001325701) (lf 92919001325701)) (node (lf 499763) (lf 954876376337989662) (lf 499763) (lf 499763)) (node (lf 62128917192781) (lf 9150512912042392404040) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 8707908114877520871436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 1144019866924638272) (lf 12013756563) (lf 12013756563)) (node (lf 138001528610995) (lf 864785690750468140) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002143725928598) (lf 1071979316391034894) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 7674692292762348781588) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 837753097467314200) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1144019866924613678) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 950373883738456132) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 855780697632653354) (lf 3457297) (lf 3457297))) (node (node (lf 129205167038635) (lf 954855485616750622) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 8265006138411358617658) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 9002947931467330224136) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490145) (lf 8781532987974186729532) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 8781695128555888640080) (lf 1597587)) (node (lf 97318390292621) (lf 112155286683678) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 9150539925943575281722) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 6567779557548658819084) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 107215269134382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 7600833269868454576168) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670284) (lf 9150593979034708475980) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8892402629997261095088) (lf 8560054940210190172174) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893319) (lf 1144027568137027662) (lf 10268893319) (lf 10268893319)) (node (lf 1581245) (lf 7822284272944942678060) (lf 1581245) (lf 1581245)) (node (lf 16711884953) (lf 1098994318561935396) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 855780697230000164) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120682653817520134) (lf 8264979098121896673304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 1144037459110920238) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 7010402333927667777544) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 8707908131370195288106) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 107212584632344) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 864793387331960862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 7822338327135587500096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 8560054939110678544396) (lf 16175177901) (lf 16175177901))) (node (node (lf 2080497675) (lf 1144021519950659638) (lf 2080497675) (lf 2080497675)) (node (lf 450585) (lf 9150404808059149271080) (lf 450585) (lf 450585)) (node (lf 134704738771093) (lf 9372062998708729348180) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027414004498644) (lf 8707800029585975410702) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080595987) (lf 83565970964504) (lf 2080595987) (lf 2080595987)) (node (lf 34638576082975) (lf 8855392013067104190508) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056347) (lf 1098994318964588586) (lf 2056347) (lf 2056347)) (node (lf 17114800353) (lf 9002857874867945439268) (lf 17114800353) (lf 17114800353))) (node (node (lf 57727112241161) (lf 8855337958876459368472) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 8855301946572114755638) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 6936741458422261956616) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 936856486444400708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 94568939094046) (lf 13355835527) (lf 13355835527)) (node (lf 1080969475564863656) (lf 927851479636181022) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750412365) (lf 9371954901322555981888) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 7674692288364302270476) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435924489) (lf 918841539252813888) (lf 5435924489) (lf 5435924489)) (node (lf 34638710399027) (lf 9150503887250951602216) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 950373879980359692) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 801737500627714068) (lf 2039929) (lf 2039929))) (node (node (lf 103364428988556) (lf 9150341748868272947224) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362592317) (lf 900822184887795758) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457348688) (lf 950362887414054962) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3252619) (lf 1062946280223637542) (lf 3252619) (lf 3252619))) (node (node (lf 1044931881915957412) (lf 8855446045267516456984) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443769540) (lf 9150539923744552026166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 8560136001704948105224) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490127) (lf 7674701316454277955634) (lf 3490127) (lf 3490127)))) (node (node (node (lf 756688309476966532) (lf 136352529055774) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094058533) (lf 1008922871206674462) (lf 4094058533) (lf 4094058533)) (node (lf 6510223433) (lf 9150539933640156676168) (lf 6510223433) (lf 6510223433)) (node (lf 1657386792662138960) (lf 6936642382528994508814) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5704458261) (lf 954873085252239432) (lf 5704458261) (lf 5704458261)) (node (lf 138001260109995) (lf 1116987273641312300) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 116010289102868) (lf 8120901717) (lf 8120901717)) (node (lf 17114816755) (lf 7674701299961603538964) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400995) (lf 927825091356901400) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 1117002666804314158) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1071979320820219984) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1062946280492073002) (lf 3424537) (lf 3424537))) (node (node (lf 1053936882281627786) (lf 94561087356958) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 7600959380553625829434) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 6051171644292049518604) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195235) (lf 9002947960054632546364) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p33966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1a892c8310f69061e0198186a2471444262512186fe131288fc3f720a54476048909a8b8b17142e184f6a237185c33250d982fa171486c51198afe160c07b82728bf7167c83a85faa22f18440488229040143ce15285b321e5445604d8540a227146c27b5111804636c41458da99bba008c6d882911b51443e30881fca21b423c2a0510b8b6e1a9c155872d0dce1b72408c18110214426305823ea20f1824125808b03dd44162dd81d1218d440e04c844d2203033487fc05b09ed43f62da8664a1f7022c12281eea1f31a341b28262a1ef1b4487ac51b0be61bba879c175036a093c0cd50f1812e07fa848c023212143be00280cca1db060435282708f8b1fb43e250eb8f2a1e2a20fc41f0a8143a61ce83e69b5305646d450e7883a1502872c5b70b0d437e33890dea1c70e7c01050e1811202aa86fc6030c4d437633785f6a1b7144427b50d980c606ba836c04520d9435e0a6814b00411d5e3ab8002a14716d434390a28eb71d6c00150d58c321502406c81f10190e561b78427072940960bd90248837106c2a050d38a7610b20c9c17b0b42064a868c5a7219f05ec0c950cd86de0e52865c06309ed43262da85f6a18f01740d650c58b5642be0bd818ea14b05ec852509982f64262408c0f121611d8e3b188108f2b20a43ca479982f6011c2d681928047008c6e7475f8ebe1e62851c72f0cc937de306860f0a81375e35487189b770dcc2a047fd8b0e00840d3858700421b6c126c125056d07ce1d28020832b005c0fa8272831b05ec2d586a5032a0024138402382f6008c3fe8da904f6428c1468295031a375c6e18ddd1bee06cc0e481d70d4a05e42d58dbb1be206542d88009007e42c41388d8f05ba0bb414f8de7049a066c0f987a18f2e20ac3d0418d804642ac6f6817b031e42bc0c650c38c2207fa0f9c08903e6181c38b8df2849b090c1268dc2a18305ec0038194a13b0524182424d849e093484e50bf82f6065285ec79f0ed942ee1b780470b5a0e4285cc36f008e16b41c950b782f616840c7479f90521e7a3fec02302f6010c3fe8df30b4e06523fec7fd02ae363a3fec02302f61ff48518dc28ffb0844050861f0086008c0bd8195031a15c42d085ad0b5607246f88ded1bee1024370828f1bba10c4599827d1bae03c481182730da20bb4377837d89c60ada011c17b045e08ac116821b1be637746c78dc300460df46f6836f0b5a064c0eb87fd1b5242dc85c8393101242d285cc4c1051e37da85ac36f216a0e5285bc0f104ee375a85ac02121430fcc216480980220e7c088851d07cd1ff61468ddc8ee3418c0af47598fda1dc2350c511098d0df61168d8f005e08bc6f984090b260db41158ddd0436370c01180890c0e05e4102817b0d42064c2b885ab1bee18ac404880d0eb21d7c3cf87c303e20df416e82e30962375c8508da88d4308b46c7802f045e37cc204822b0436370c044820502f606cc0e481d71b7637c42d886a10eb2427a350cdf31b1e164c1b680890c0e05e46ee87950f3e1ff484b81f10ad6368416e82e30d42375c13990b38022005c06640238112181c0bc820502f600240118047008637b46d4836d0b261024055876d0ede1d643af879f0f8607c41be82dd05c612c46eb8df721631a9413950af808636a401f8d8f0046001c1b6817b0ade16242d385ab1be637dc20484b106fa1f0c3af876f03fe370c0448211015542b60bd818ca15705ec02385ad032142a6406878f903e1e3a853c61b013a0802851d0a31b520a3413d82951bba375c6fb82f1214b16ac352827300120652851c043032a15c42d58df7051e09f46ee8dd705e242860788272a13f1db4055509d9b4237d404b909b8c2e07fa84cc26d04de00242b88194a12f05e40288245033942563b980d590621e02069c0d3001e0352849c6a50d7d42466d88ddd052e36a2847c181028a0524139508d809e16c40ce508b98720b2c4e050898bea075c2cd823ea10f137426d9085828e420e04e8540a10302642a0507f89ba136c047814702bd41f604b8611040541ee305866c8f9f20643e745ff802a00142d483928bfb17fc2b685fca0f31a7413150778aa2129c28784f6a0ab154c82a507587a20f0c27b4d4b8c2e199a6a4cd4b1a9213da839c61903fd41c63098662a0df0c241f4c7070e0a161a1f1c3e909be0f8a836c36f098216a41ca506b82f616b40ca50698e5a1d524a5c0c51295184e30a86130a81419e1fa85410c261162832c51d0275252e49f80c91295418e0a28147004141863f8905f905a1f9282ec36706d23ef41478faaa0b70fb420647df87ee11623b2c7650fbd134e26c84d30e3d41662a9839b07de121422950578aa2122c82ac39b08ad414e1cd85510916114a828c6fd0e31413e1f784288cd7185c10146698cd615dc334504d8db20d5a825c54f02861bcc0b290498e3e411e3c387f91071411636d8586a08707ec0ff83038292186430d854085e70bcc04d820086030c0c29f8300a08316742fa503f8c62190c2c3503d8c6619142c3503b80fa0f9281cc32f205d40de33a8673200140d62a484fb0a861572819c54508f2157a818d03105960afc5e0503193660aec4c9502f8236058a816c54508f21032815c5490906141c2b050298a8a152423c85070ab1023e04780930a81409e2c1856f204b010c0ca502381e209c2810c175030d) (ReplayFast.packedGroup 6 0x9ca391c54d0e4540e62a79038a2bf06048af5123894e448a883c179220d43c60bf90f0a18f05f4863511d82fe447283ec17f20f946ee2d59092a163060485851b98b82352a839c17f20e51f7e2a987de8cd705fc335438d86de0e321c9c36f07251aae25586aa85e705fc17940f9895a03e20c8c17b032106be0be81ae836305f40d841fb82fe07ea0d6c17d035906ae0be81aa835305f40d444c9894e1322262c4a709890fee1b983fa871f0dbc1c7439186de0e42229c55308a50e9e1b883a6840705fc10141fd82fe07f2100c17f040107fe0bf81fe88ab154c22a44518aa6114222bc55308ad11662a984588e6715543994db1804636c2139c18104e509d60c0827484e30604138426d830209b2137c18104dd408e0c09022a2db1b4c8b6511782fe445a882c17d2209429e0bf90a6a36f00ec03f51b5814203aa57bc33f15ed46ce1ce84f6a36305842948438a35f004408851ad87de10b28a8c4a50a8645428d5c5790bed130e25386bd098546762a9839b09ed35262368b1c901b453c3c143c98a361ba41ea83c9233a35223e1c80d0f8546a6090813aa34f1f2c1db455d8a9215728d2c4870851468e2a7811502c5468623e867ea33f1ed41b0519d8962357427b519b8df61be42c3512f8a7e1c623e6c8270f9920be418854d105e1c7a3d7d12f0f5d44b6896919989a2133c15851978ca62bda8cac5050de60d0c89651938142104225ac4a5096946460638b1c898f144c263518f80ce03a28c6d02f0e6a2c9a8b4c34b15ed453682c8b1ca277194457b476180061fb43b051218a9e44ea84dc17f21352a5e2538a96a05f153c1a4902ea187129407d84b6a093031457b4f558d821b1427b87bd82422c0a3bcc7bd0ef11f5e41887d6954b15343618aa4954f05fc8614aa58ca219fc39191431029131e25384c69547129c89048179032205a549cf551d22092c7b044c3870a130a263c6b9098d27ae24690548f5320643d449578c7a1c623fcc54f018a45a41b0418fa29a063a3c3c34305631534824418f85622a94551818f154e141415886c313d605ac4ab811515261e062a4834b018a1e040b388310f0e1fbc3fc855d1072148c38f518b87de15028c2c10500411fde3fc87f72055460e1f58540953302d40af47818f0220bc0b1852b0e3d0ac654c818f059a2a9a157c2af09ea0ac2824d04902c5460622480d2a2df44941b05153a0be208a350c4a70d41453e41687aea27b12941bb84b2955300d405d4aa58e762aa2550c6d30dae161a54fc31b06092a76295913c9537129c0858a978a2a131a54ac0fb110b150c35791348f771ef43dd4883906e1f7640c87dc831f063c8b747e581fe04b20c7c749031d15662a6834b22a513e6281847d0ab1063e0c7851f04bf155c0b9418fa306255c2838a990e6a2aa44f583370e8a2a9427c8a97031e154c549825f0cd219446ad44f98e8a2a9439a8aa90de6050c3f2912d094e150c550418f831e13e454a86d10dde461454d85dd0e8a2a948c189570a0e220c442814906361bf438c9181229e11ac54e8a9f07de462681f9187895615028c2c745154a460c4ab850708fa46028c1c18f0e8a2a94241918109f62a848b0c4a722c146063a28aa515321cd4554818f09f22a5436886ef13d60cdc2e4854d0ac21fdc3fc87b910360d84340830b0c3e1c6429b86fd0fca2a5a27cca990e6a2aa419884f913d545fe04780208fcb1cd4554854d031e1bcc0a187e5225a20c42a185450fde2a8454e8561098611f41bf8a9aa2fb12b42538110a2f701ac09651798a0611fc2ad51598f6a1ee441887f90f021fdc8ac8162a27744ec08a87fb02c61e263de8788a2ef1fcc3bfc8270efd45c636786cb0b0d13e639a8aa90a9a063c8b8913d105e20e441887f90fde1e1c27c8525205d45d641887e4a2e71ed43dc88310ff21e043fb81630a4a15728b8c735155215340c7852b0a4640bc38084f8a2df1d1c5515125a24a20ba8a3c5490286156c3f78831022a0cfc8a3514f88ee11c455285ed15351c068a787808dff1c0437f8586a2db12ac37f86aaa2931e1c8a48360a2d70a4479b5163894e131a27cc549206a157455084f90a0e129c8b151698f72449c0b25167894e130a8b2c7f90fed458e4ab91618216131a8afc0f104d9457608a9132810f0e7c27b4085810a0014043515b8c9a19fa8acc4d10ab9063e0c787351551455e40185d6a2ab12948a8c0ff096d063e0c78a970d72454455051538ca21c828a8c9eb0de60d0c0a1914d1546150c27d912d8a9a44b28a7c8310fdd45360b7816d15320b2c4ab47e58a9a1f928a3c78102c544b62ae87ef10621f963c0882f2259063e8a689570fca2a6415d8a9502421b4444186b7031e1bf435c8aa1228e147c38986ad110a05240b68aa3226a03ec148828d04f604ec0af8d151a263cac01a808f09ee09a402c8020a29b1f941658a98a2971fdc8a4c7f90f71451e2a1816d15451f960b589570d722a840b78aa30d5a1f928a2c7ef228720c441751418fde40d289fc28d025944f62a686c906921c7a89dc5070ab944e60848103004144de1cd83e68fcb140425285430fc944ce2a783290286058a3f2c0ff22651f2e3f2882d0f9544d625284fb226712dc898d061206944be41688328efb1f94416877ca25b058c26c871ea257031c07451298d621adc2c351278ff2)) (q (ReplayFast.packedGroup 6 0xe5c27284eb07360e7458e843907d610a41c085fb2336460a6a4c9670a3a150c27d85ed231a0f9c2ad839b1a9146461cd919123b1463e1ba83e4a31b1fc482f89670bda47d28bcc37522f140b64b38121160628147aac33b0286470220bcb230906150c27d855b0fde03548a18735153a2c9a1e4cb2116462c7c241854309f6259c2ad8a050ff61fd43bc881707922c9420b8b1b205a127c7aa806700fa0f3c1ed818f04ca17347e080eb08121a027aac39b0aa62c845918483164a493c27d85430ab61fcc3f587f112ce1474915837507ca172435786e31eaa13a4832502d963e105c5908b23164a120c27d85430ab61fec3bc87f120be1f443f787d7205a41248c7502d96362c7c591848312ce14742a184fb23ee40b48ec9250882f2c84591848309f6150c2ad87fb0ef21fc482f87ef0fae03548a68417231e463220bc485163a496c59385550dee465c26b816102ce04f42948143064610ec586864d06361ccc20b84e70a8146365908b2309062c9492784fb0a86156c3f8905f12ce14748c6925187c20dd4914518d89e641928c1c3e307ce0e0c1cb84e5073e418c8c1843887932c84591848309f6150c2ad87f5102e1fec3bc87f120be1fbc8a187d701aa259c502851d24ba1cd459383c9093e2a7458181210da2467429b918d20ca01f41ed82650dde33fc389828d1a85463607d8159096e354635686ef0e32187c9284a9d953a46321e4cb23090613ec2a1855b0fde03543eb87fb0ef2497458d87f10fa2259c28e9255026a04cc03e818f04ca463c7728d510792031c7e38b1d03860e6c79090ab07bd4956591848323ee4954816c9670a3a02f406380d9163a0e6c22983e107d60dd4816525d9646120c8a68735164e496c58e8485231e495292dc64f24b310f421d84d724af14a40b05255a3ee2c8c4b3851d0e6a2c9c92a83e107ce17cc0c78265215607047905255872e0e6c58e864f0879494e1cd849ea4a3172434051f5a3ea4192927c4fb01f6474a926c60b0c95492e02b81dea32f465c21e520d80d64832924c53b0e31491e0638818a48b0d0c8d1524380820e42920c08d017547d628d84f309ea0f948fa86eea47f14ec217523d83461b6c2e3523b8076020291cc5f30bd20e4291bc56502e5476e0a191daa46b014c0405233822a031c82152318fba1e12043c05b010d48be8cd8540a187109405d44178832105c38c815f0d5a430a916c50701fe474a915d05f24531abc25952278ca21c824b3c1730e96259a912c3f10851488e293871c92cf2c8c0b98967140945a6295854ca277023c05d49678e8e2c9439c8b270d86259c08a9169209244ea910c0d5228640be54e902ea29b02f4063914ca27744ec0b3521f8b0e48761fa865908a1486e301858b0baa486631487ed8fda200a90bc6c30e394856062834b02ce411c2a65213806e0202908c37507bd1f2e3e584b2a3fb02bc8fe520f812e426a3f2c1150fc9483628385cb077e0ef426b84d5025a12c4371520b8c3e19f2904c6f3240f1b0c2a652058c26113c1fd52038dee1d52900c4090cf947fe0578020a3b30e5c1cd91d8a3eb1ab48fa51fd87e610aa8fdc399087147668ec8b1ca3f300ec1c751f784c2373a8fac375096547ce1f88540a113049484451f181aa1fbc2ae5061a0c212ca8f7c7ef01aa05828f6d1450ab947ae25a91e9a0be1fc42ae51e786ee12d420587d30fcd474e2a191d2a3cb12d482f87f10ab5469e2a38377234e12d23b2c7651035478e2838560a3c304f40a48b0d140a0cec0b151df8b520e428eec3ef08a1476e379833b056147661f68438a3af14a421c51d58b2240828e9c55b0fe2417c8d851d18ab6418425b513ba24e20e489d8722a39f167c1c8424d834209328e6d1cd0dc51dee3ab877aa0d7011c83551cd89aa0eda8e5c7f30ac1472606a87ef0ac12a7e37e8a9ea38f0fb421b51b18d5e12da8cac045072145e6050840ca2e70fbc22951598ca20d1c3915147882e150289ac6b922cd443e36886eea1f70e6c1ef50df806e00ec26250b5824a423602c84f6a113048c01043c98dce0f22833c0452169412e84485fca087152c8d850338a9240ca418c54922e520b62a4915890130014404482b82fe410a414c1432329209e2839146904b150c89a481f8aa6419a40cc3432095204e2a49178830f16640c3480b8b16437a403c17f221d1ffe0bb90fa832b00640ca471f837e42320b2c54f02c906660bb81988ac315242b0419d82ee06720cdc177033507be0bc81ee83db05e40f641f182f207c21bcc36d06f10dee1b6837a8973129425c44398a9610e225bc4a5096d12ce25284b28977129425d455f8a92157a2a6c54d0e3d05a62a7816882c3153c0b041678a9e059a390c54d0e411c762a6871c8e4b1534392443f8a9610fa21ec54b087910de2a584368877152c21d4003903e000a2b5c82b0ad51d6e415875a8f8320ac3e0478d90561e323f6c82b10151f4e40c87d28eef20643bb47eb904e20923aec82d0eb91f4641687d08a5b20c429647ad90621eb23d3c8310f4d1ece3d988128fd31ecc40347c78f661f1a3b5c7ed0ed51d5e41487568ad71ffc2b5452d8fd214b23aec7eb0a59000e3ae8002a38b1b0c3c3c6f302861e1a8e1c5b1033f05dc0cf44f98a9213e28e0c11b02c7153c0b1455b8a92156a8dfc2f503fa15fc0fd91bd802e) (q (ReplayFast.packedGroup 6 0x40d43f787f101aa450c82f8af312c61cec4b9914d105212dc4b280fb20fd2bce817873b12e51e0628d8af324aa283408a873b16861b0c3c0507f863e137426d81490dfa0d34183854120fe186c0ff4af3863e137426d902b0fde035439d923315e6052437e834d24bf1504183925d8c3602740ff5233a4662c2292bc33f02c94956241922c872f0f241cb896d0e92493e1698b46872f0f2439d8b2107920e5c4b58973127a150c927896524a3050c1a186f32259493e4b58543206a1fc482f893d229a12dc07d87ef228603548178963063e052437e834d060e0c140af874901220a34148924f2376344c68a882aa49f1c6479f85a7248b00fc85f514d8e921abc4b8439787920e5c8a6874922a30b4c5a0514da0561fc482f915095e72d3c5098b251629226603d8020872f0f245798749072e2d0c5068b410d8604543c0c78115f50e5e1e484830d5a40ac3a487f30efe1fc482f87ef0fae03542a186af063e226444b8b4f14260e5c08a8b25162a052437e834d0e320c1c182861104d603fc09682cf229a063c91fc5e10bd6161a579d02b0fde1fc406a914320be48fc2a18af322a948fe5a18b05205e2832579d02b0e9248fc5008b0916160454361878115e548fe3f786af2467450c06a8b4f205e284a8edc00723b548a63818304a3b702bc3b8509f8eae427a8ecc0c724ae10ea8a6c067025645321cbc397073648cc59d5153818e038a593c0c702c12c960a192449647064400281ac96432c844b5850716792c8628084fb12d91f1e3e38792963b198432f8586963316941c84b0d874e13da581c11b23b5281625991530dc5259e1ba842e87930f240b68966912747640b0489181aa0592404c3f3085d1ef68b2855c8793259c1e485151642042c26384c522c6281459285a90a0a20240c787bd163211fc2b087ef0fe603543e68b0316320dd44b383c902162c8c28a8891112604ec033807700e20ee41c89063072e0e6458e8553091248a4593814316191ef6404818f0792259c08584c70f7a2c92404c3c912ce042c2638808a4571c0c39952299642140c5918967079214542538891112613141ba83b9072e0e6427b8b1d09120fbc22885410b7a0fa28ffd24302bd2c0e09082c1160547de27883e69647259c1e4810b1645472e1cd84509647259c1e48b230a2a2c8426384c522c62c941ba86ad0a0a47dc58c847d0b96471c8e551f78792131c592896705a2063c3dec07d12ce0b043de9064a3d3458c26286ad06ea47328f0c5270821471e3f587cd2399465e8b2855ea32301c408f918ea31301041c751838a7a10b28b9c0410b520e4a824c0c702c9410e1cc91c6963f150c27d847106ee479258dd1e9096d105e1c985a508590f2620b83c916322c8458f84fb206a1fbc3f987fb01aa1f5c3f5877908fe1d14592904906ea0ddc58d863d205a2c741cc86af140a031c821843909b20fac371842f076646d2827d23f0e31412658f8b2109f6150c20b90350fe2417c3a29229164940b6244904e9a930d3c3994b2789ae0e640b08b1d017a45ca57bc7010ab52a7613586aa8d0f137c279813a882f2c841e48b19164611f458f84fb0a86156c3f8905f0fde450c3eb80d512ce22444498a05082e03ec09b8157029e12d425b837506ee1ab43578b1b164a465c39a8b27153a460c5818b1d0da2154c1f786ef085e177c3859188882f281420b896716422c7c1e48b191646019c343818f00ee01c423e84fb0a86156c3fd87790fde035423e88911126412407180a10ee20c6c586814315ed17a62f485868d0f11f427d85430ab61fd440b87fb0ef21fcc3e69190882f2c841e48b19164611f458f84fb0a86156c3f88d4916360ddc3438967231e105c3de4d4996420f2458c8b2308fa2c7c27d85430ab61fd440b87ef0fae03544b3902d231e2c942e5813b09b6137426f87550dee352425083ef0a8204f40a48b0d20922bde57b8164a2b702f48ad84589a9341246a48b1d07de456c228502d92ce224444981130242047c08e902d16062c348f0831b02be02d48ff519796420f2458c8b2308fa2c7c27d85430ab61fd440b87fb0ef21fcc3e6818f00da46462e783bf077a03a433f8377072e0e6405e864d16362c741f78458a31f147c09d5183a09235261cc91968bf716b486643c987922c846a485faa14318f424980af214135264b3807d031e1d14404c2d1164917ee58f89671122224c2fd85f11a9203ec4048b1b12ce14742a184fb140a11e42ad87ef0fe21f5c82f9191229b463c25a48098c7a124c4044d4992ce14742a184fb1122224c5028d491636124c8a683e707c613ac1cd839d07022c748cd846d0ab6460c8fac7dd0fe9476626b8438a31b117c8e3480982060f8c404838120ce02bc89c45fb963e150c27d8a050bf62c6c23c855b0fe2417c6a480fb096e1abc3a28b249a9311e427d85430ab61fbc3eb91910fe21f4406a89670a3a35242468b1d07da031c21c84d702c204f40a18b0d0636057c050905b06ea1a5c1f24d4988f213ec2a1855b0fde1f5c8c887f112ce14741f08d4906ea1a1e9158b248bf7259c58f88910c7a124c2fd85ed1a920f8c404810302ae0e0483345fb92ce28148a684930a3a17ec2368b1d07360fbc1f3868708a117ee59284930c7a259c28e854309f6156c3f787f10fae417c92889670a3a224444984f309e2) (ReplayFast.packedGroup 6 0x7ea9c9c5a1272300fc0c841ab8b7606aa9c7c35906094e3666d938b9a1a084c6a24199a1d606629c4c14323454e1e2d081d9007206429c2c5770c954e0e1ed8082a703155446188f9068621b29b3d36714b94dfe1a18ba69a4b34340da8d24a6fb181c0f7537b9aa64dec1a58341147d4dee2aa8a5d067e2ff29afc2270e3106a602e81a89aa74d7c6a9537986962ff25c7c553144e031c5c75377818e2db29a5c33706922d4a6a9c5551aa62d9c19b8a189aa71554194832b1455332e68681b5038206cc6a98d251582332a9a3c05703592b0602b89fd8b7606b24f7d347012e4d2c0ee4347868e27f41a28ac0868f0d2c1a389ee96071b2458153758aaa0bd41ab5373866e0cc41958a2ca6e306b400a8586a69f4d3c67b536f834e0ad29b6c54324a10cf61a4833d147d4dae2aa8b5d14360d0c5bb536986ae0aca9aac04f26a94d9e19d8bfca6cb15bc1015363839e015c2e081ac83370a940cd53618aaa0d5a9afc555066a0ccc1938a4ca6bb013c0cf534b8aa64d2a9adc5530aaa19a29acc5af0ba94d5e028825126ab16cc0ce5107a12e1e84883534f8aa6155430b934ea6a71a2c3345351812e19aa590c4fb16414d3e2e0866ca69b17543f4879ca697014c06753498cde19a29a3c553268b025c9a1c05d01ad4d0619f814323914cfe14682911e7d354e6a981c31a1904c60988126a67b00a4810533b8e9a4c4a99cc611044243c2314c595266e42a43145337805a408299ac3cf21754726063846d23920592999c6550e414cc61cc846508714cbe329846b087531d663a8c6d08ca3242996c29104f63c6a777d32d1dde0a44797532d84f209ec769532b81ea0aa4138532788ee4c9a994c46108ce31aa993c46b08fa319a63ac45f08e231d2781cf0305223d2a89ac51322694c9632d83a108a14c8e1f784890c720e24214532187aa167c01d8392a63f140c2b049658de6259298ec4cd09ae156c3808162a63702e40af51c78a12172c8e351f588d6193c98d871d099e13542ad91f5086d4c6e41b88390fba459421b84cd0ab54c667238f1d042e3eca98bc1fd0406024412053158076167c1ea8390a62718442d382270c954c4616082d3131d4be608584c49e1b205c3fa4e579e52084c72a4e379f623c8c1038f7c9c3f387c72b8f85042638da72bc2070412395a70fcf0d1e56083470f4f159e2a3cdc1048e5e9e2b08341038e249c833e3471e82131e2538e67208f151c72082c7104f1584224be2720ce631e7608247c74e279c4e08341098f149c4f39041038e26a61f08447fd530d81a60192985c09501994c260b58396a60f24c42e58900a60b109424f53038b4e0642980d2ff2602240c23b88faa60311f42388910a5ff24bc48084671231474627d91d0a5fb03ac97dc7790ff549ce27d9272a5f3085c78752f7807e42b297ac1d52159396697a92f70416082472c52f79e62084470f52f59f0e3c3410b8e36a5e7169c81252f1a5e23ccc14a8ecca5e30a4c1488ef2a5df169c85752ed8b6e1b72975c43b25d314842ad527b8be249ea973c5450ab54b96021804709894b8e2bd85810ccd4b862b78666a5bf046c362850506924a04930d2610ab94b76288927aa5b70e7c1f052d98be20f9a96bc3f700412a8e2888aa2a5ab14441f352d381f20082968c5770be94b3e01e804109894a4601f9290a59b141c2ae52cb8baa4b263f48792a58f1bcc41752c58a7610a28e0c4e309e60f924b4c96923814b0e2bf86be9637150c58d47c78f8e0de2960c649085d4afe10b8ee6a57b1dac40252bb87da10ea95cccab0ca62e6295bc57f0c954ad60a283fb0a8125be4b78168a56739541048f82a5631e3c3b7507d846e41f412052afa55e4ac47ba82131c694ac610382091c8d4abe78e8e1d041a3c2a956c20704163eca093c0ef024d4aae2bc86bea5533edc72a820d1f0546be00291aea54f010c952c5ab217d4a8e2e58aa4a543001c00b8110a533141494c529f808a433294ec5230ab94a6e3248240a53313fc28689d687af151c25b43c787ae0f1c27b52978b7216dc27b52958a8612da949c9db0a0e32e2417c82f0ab54a462d38235217d4a3e37e8304a51b0ddc25a528b8d861b145f352898d4e408a943c6a520454a161148aa6a5071bf418452818a4a148c158527f84ae090293ec1f70b0d49ee1cd848d07cd49e6241855ea45305249145277870e043c8915233a4660f7a93ac63d205920be41787eea4e71c0459052718c7a10a22f6c51b0bda0f7a937c34b0ca21f948d151e789fa479a936c6510e4549ae328867ea4d3025c010526780ea00824b7d23108790e5e1cb896f0791499637983410a9925be3a492650e9a25ba932c74d05a62d2a931c09103fd498691087eea4ab408c138815f002e002405d523380764332916c06d01d1489e3fd877901d145461a587809643150c2ad49698e0240d21cbc3c902de0e5a3f2d0470e450e5e1cb896d241a493a1cbc39716420f2439d87e512d225ac4b9854310261fcc3f5874912e21abc2e586c30dc52bce1d986808fcb0e5c590920d22a240ac3f9877f0f9a1fac241922700d62bcc3f28a12a44f48b4596520d8e920f228a6c0c501d141fe2e4867ea05f0ddc7f84af3890648324b2c341244d258e1a28781818a059a1cbc3c9072e2c843c0896d0a36493a3c0c51b0f0225ac49e89710a86)))) (q (q (ReplayFast.packedGroup 6 0xc14183925528f605240af80910cde1b7c82080b303ee4c44a1ec18104d21ff292ac36f279213742625041a4aa51a401f803524ee50f2209c3150292057c33783fd28e24104a30864a881f103c2908412a91f0b045f3545f8e760b4c4f1945f133d51860599460a91b2c444b6945d1691410630786fb094e05442a084dd0e22458a0eec1e703ba16ec82054618e2251c4a3051cf879a473aa45c5ad204952260a48703060d521e914943f03020082a42c2d31379520e0218110a87b0774a1e81e6a9030e7c03a83e4a8ff031c21c547d80a601faa3dc2d305a22572a3cc21f28d151de2d4947580824332593c115164d0aae15582a909ed51ce26e8540a8e3168c2d284c8a8df13fc2848c7aa8db195406492baa5cf0e7c1f3445f88be4b9aa35c5a7217d51a604880baa8cb041c0878241047a062c0fb81f528ca499a0c2c1851e39519e0fa8306a8cb1ff436a824ca8c716ac8675459a8b20d0c1a58b62a8b3516461354398d4250e2a30c6a107221322a2fc6c3103203144c1545d8d864deaa2dc5530736436aa2cc33f173d10363e8840ca8af258c4c4524ba496079aa23c5050a8a511aa2ac74d2861514e1a58976a8a30d04417437d89c20df2925d24b010150de4d29437067e2622904c343241150de4d294371311513e06280e68f0304543c054478d5e4182a18d43118b62964a23944f28a6515435694512862316ca238a59289e514c35794558a0a151461b812107fa4184a268c54a8a7511ca188c5b14b2513c09094550216514aa2ad43118aa1abca23943118b62964a2781210a0a15142ae87f120be0f5c07d9452a4a70f9492983e2a8a71474168813b00fa2b42a28ca9b18a9513e5df85050a8a15743f780d512c62dcaa26c5150216512ea059449a1be04eaa23d43102e551161a58b72a887169494f506188e20ddc830855aa883115422c839b094550fe2aa870321060c1aa1ec1a3208150ee2518450a87342ec264543182d650c2a1bc143285950c6a18942aa86b0d9c182543383d60baaa18c2d313be151439d89e70d8614142ae87ef01aa450c4c2834b0a9a50be295942d818a0592a15c2d312a150a6890854ca84f0d0c96354258d5a1c62a11c6af22794dee08a878697670cbc1948bb2a6e74dcc9bd8a4ca843194ca0f87650cf9507e32992baa83b001400380cca837145c2459136a8330fb40638161246210e28f0c52323c1505e36d83a120ed499e083810f0041188e28b848b07360f7c1f3803b24cd15ae31186210ad550562b28faea82703548a181650a56481aa08c4091f7d2816284854706ee1abc5024fe19e4a4ab47bf4f878d8a1b0c5e14e8d9d6a3a341038ea085c30b847ca8fe105c63faa170c2e11f1e0b7c7c342e185ce0b847ed540f840215bc85f52b5802e12b495a540d8c4a19f2a05d2f90a2a477c8b054099e523f5c1058f82a80f39542588e10a80b047407c5403828e0fdc04f5401830205f415a53ff89ce12ac9fec27305694fee7d68fb709623b827f3cef51fce12c47f7537b86524dea9fcc59f21994fde25285470eb91f2e3e583b690cf193c391888325752196432886700414b0e2b792c2a51b151c946537b864a0cac51e537182fa4dc2314c2170c51469e27e91a68ff30ccc3fc505d86d6417219ec33106794d2e1a5934aa6d74dec9b54c75a64e31d2994c46b265145663649158a3a3150c8e8533f852a4cfa949d2992525258e08d8962a7d715549f553b58b524ed2098c05502614bd601c92f4830f025c0fd417582ea061a8f2c4fb0a8647929fac50f0989130e28884c2a7af1bcc19592068f630ba43d8914f224e20cc9eb52d788ae11541d192d689f313e423e87f5102e1a0286dc4a721b54fce2a09205813248129f8c059078a0e9a9f7c06b01d14fb61f69330a7d712a41b8851f0d9a13da8fac6f323e94fa60ff8306a7cf4f9c147900705263cea9f3cf530516401a8d2c36f06e646929f2c50f22cd4f8e2a993c8a3a714148e953e1a5e209e476b53df8cca11629eec1d503214f6e32780c71d894f66329864f115d4c1e983892e9e2b0dbc1b8851d07c9390678a8e40a7af050c9eac34327a715349e8c4d902c54f3e0c18e39042a389a17cc2f90a814f3628e836f06e217c481d53cb8aaa12a41b893b98db24ee29e4c37309524f1e0a486fd0a8141261a190489217122493848fd88b617b4938890b08be11c447e490b9216119447d527186de0dcc93853c58a4210ea97cc51525f14f0e3e987f4a7830dbc1b9863d085d40be22e902e8bdb0dbc1b885eca77f075c9c953bd8a2613129ddc51f09520dc436893b9824213da939d27302c543ee24690faa76f46d43b853b589820e4a2f4c5df0bd1282e2a98af9141603244ff4af9818e031457c51218a4614ac89053b38a5244b2942d3b1271a02449428d56a763351468682071a554ebe002800f0175355e6a28d0d042a355a1cac0410b4a0e529d6cc4108ea30d29d5cd1b275334dc1038d6899ef193c0638cf6a60b154c2a89304a74f019c07553a5818e2e32591c5bb039216845914cd599ca084c66a539783f607f40039396a747032c32a8cf6a74307fc184539f830205fc1844d3d81224a12698cd3d1a62082c6b64d3d840e085469e471f82ee1c7a9cec05700fd4e6e0bf82010b0200829ccc54524a14c0e01f9302a72f15bc0c853958122) (ReplayFast.packedGroup 6 0xdfc55191fd28c1532e0a48540a8c349dca309266a97b190405c842c8ecb19fc3b2843ca977155436c81212456111427b482388e6208aa59c14306524722174c65d13590396174816d01c94dfe1a4937ea9470b045e1549fa4122fbaa4ac2d115a9208e2a383770b96208a072c2cd01c9521e18587f8a89713fc2a384b2a82f0c343fc527ba9ba1502919c68d04c546ce07d80a11069458603e927a99f31b6c8d94abb89561b5427b48e785ae0b1455d4891844a51a2072c0e52466224418d94170e6e0ba437e83fd294614748b0814911d2239c36c834f060a48ac183826904d6185c1688acf108a01f491f8109049a2dc49299139290e0314836809719f1505e07282e92466512ca0b949f18a5508e102913aa82f512c0728c5f05d248cc28e916109fe508c42280fb282e0f5aa25c0e529452246072889118a6528c174810b24660394a25489181ca528c27f80e505d248cc28e916117ee050ca11884501f652545b883d7018a22443f1542381ca508a8b0c6ad0d5e4584629549f8216512e422942385a22b3a919c0e5246630d423a942318a6151c1bb86af1046172c39b8c5aa847039417483fd1356528a919c0e5186a142417483fd18be48cc9238c530a8e0ddc35784b3282f1f8c5b89413818a0d2ca0952478a2a042ca0592cf106948ce0728c5f186a142417483fd17ee526437992071066417c1608bbd1356508c629511d8a2a512a829c31702bd26b636c834f245526ae28a810b2816437c8d448678b4a0e32411c5091045211e88e8306908b048403e9064906b052418d815e85d30394174949e8c47031431148218a12151c1bb84b30dc20eda311c0c712fd0ba616682e88bf71b0c92342e985a60ba439c89b485d30b4c17489ab08c6031c361874b1362534443342e985a60ff417489ad094a151c2fd89a70c46265c18d86fd106a172435782d309fe1b0c371882129a252ca41ac39b0916145c91983df0b5252ec38c46238d86153c0a183430de6206490380bd1066414c1f5875c8bf70b4c17489ad0e9626c436185fa85d30b4c3a589b108f61544253850f05d2269c93b84c32972505c4cb81490dfa15041fb83f5297a52cc3b98815106a49dc23d8845108e17242e6941b12b2019c3118075020e4edaa5ec84706460d2418294c71315505e28784a70d86211442382c1103247144c580bd0226414c8ce86d529950ba6169850f094e1d2c4d88845108e15441fe83a90a12172c174899702920c6c37e94bd0a82043c1fb83f524ce0e8c160898b211213dca0b86d50b0e1af49f285a50e3120d6935897885d31b0c0a183430de6481c4198835229e1fac371828f04fa0ba2a6fc31b20a1508e2a39422a9671b0c8a1941329661c8a8c9c239046e187c8c954c98a4a148c0b29047240d473685d94c90721208e25987e720be1f3c41191cca9ab0cdca6a54dd8e0650fc18394db8c360feaa6cc46320b5535e1f48540a9ab0ccc4c454d3818e039aa68c34b12f1533e2879162a99b1494206c40d0ee9532e1fa94170b0d438e1b890e2a993169411c47d58ef21f52a10c47b2841531e135943ca98b0d145bb54c392c62ddaa60c61f081d52fe062877301cd52f60af850f259e4fd2919c48b0736145c919941aa97716942cd83dea9731c4c0ac9162a96f0cdc1998b66a96b02b484454b3817a193482b54b1a12a039aa57c75d0f0552b619f8b76a107420c41545f58b3617d29fbc3ed27ed52a619b94a8a95714f40af54a986662e7aa53c6bd0c8a1c62a52c6bd0c6e1c62a51c2c1177952862e584730cfd507e23080cb283d527e0728172a93b19aca49949b828e1502a4cd49917ee0cdc613549986520d0c62f54978a7e057aa4ad49506660ca45b1549597ee0cfc5b85491807e518aa30d08928c151560d883a10b8211629efc5730af617d2988c57b06e216041b993de81cb05ac07252998aea15f42fb5087811a281282ec121056d2a9611692f4940b014c066495d856e0abc36a827281cb05bc07245fb8b962812209c0470bf509562b785770bed065e312868081cb0dac209835d28aa4a6416989d70e76278c361847b0a8e260c062865106962a9439185c90b9a1b84419883712ba417c3bb87a9102e12cc12a867d032e10240f2806701c909d60a28274882705bc20986ad063e4174828905d02920d74a2a831f0cde104c35683fd23fe1bf41b38307060a4c44a4886fd021e421c13586110c8a07d4a1e549186de4f2426e9166a10f184432581ff0b4a421c8b3547181e209ca82ec4130e761ab482e51ff89921a84a3891fea0bb516482e548d8db61b5481e54858aea160c325524ba49601d40f3441382de104aa32c11524294fd6287916323be4fd2a2fc3cf21be0e427dec62501523942209c36b06ba51542098fbd0dfa052418a8107021e51ec988834d060a0c1c0ab818104d60b4c429945f28ca25b2a2fc62528bd51960fa946503ee19143fe545f815239443888e549f7b1cec988836b06ce5244209831f021e0d74a2a815728be09047de866f07fa41b425f881128c60abc0e681cb24a65164251948508e63ee2a2fd48d0c4a3f5c953870928bd524e04e8202a9231c441b38fbca8c30e7c86d4fbda8b23ef295bc571256d517e2538157029e5234957938d2083429c2a04413a8be0c540a4835d28aa0ff420986fd0e321af435a836706d6)) (q (ReplayFast.packedGroup 6 0x1bf49cf85050c7a1c6435695230a3a211424990e329f653cc2e49211286d54c61349404aa4730eca098b68a9a74be41bf94d328c351845f754d3a5f20dfc0858149106a1bf4050925b0aa64d7c61854c985a22b0a423c14902b602e442354c39126314212fc7a704bd414e0ac9052a3d31f343f5851523d1518692b8b68a84b495c5b95249a4ae2dba8e4c07320c946c63248718a317120c2b048b1858222c28adc5432361414e218842d09824922781c14920a52ee632483212a86474429d942491630b3428287a71e062efc24185610fe2417c2ab81730fe6515ca308bbb0a861abc25983750fea205c3f79143116222cc8ad8ba7028648245e186f717724724aa24bb98a0a2efc24185610fde1fc43f99461177612942a1915b174e050c5dc914324122f0c37b85552316057c38a842e9773153c1f583ef0eba224c5dc5461a5f22a6c55183750d5a471c5da518b977e141424185610ff61de445888b3014202bc05a925b2315456e5df8505090615843fd8779116222cc0a486fd106a028405780b501ce031c5dc855307de496c2a0915b095a0082a2bc0fb0216548aa1bc54309652d461948b50a84f0fbca688458a393187c32186310cfa13e4550864d176a1ccca9c832323922ee28c5c0e722b6031c0108bb9095a462a8adcbbf1776120c81a87fb0fea1de440b80e7017a031c5dc83ef074641648ad85cb17693c0e1668f02a6bf11b4a694f0385823c0a7c3d0350fde0354a614f038f4e3c0c39b8f869e071e9c7818ba726be1cdc5e1535f903203145a94f038aae1e9c0b9863d0a0a1bf418d87190d5a3c0c41a80fb02162c6c5dd4f038f4e155c0b9863d06361bf439b8bc302ae05247818bbb206a1fbca098b529e0702e41e480b525f22a8c1c4925b08462ed485f847f1e0635a410a8d1aa6470fbc244842ca4b7129c87392f8a08b495c5a949dd92c62dba4ead1650ac126562f883de92ef129c2a983ef09124c9499149758aa6462a449c46d018e1f5c06a852b0a4e224a42dc38b09891e9e3a687a68c73154c1f78489264a40b431c862f230d1e9e0b585050e761e9c16989e7130a03141a594130fde53242ae483f87de1214a9847a78a0a120c2b087ef05a605ac42d92df282625d424185050ac21fbc06a87d710b62604a0986c305a605ac4bb8149062a0d343d384a70dfa4e7c182830704d609a441f897f0aa6150484183f707ea0fbca2b85050ac21fcc3f5855712f6128c2e586e305260a3c356935f1e6d2606063925a8f4f25dc1a683150292216c1698505090615843f787a70dfa0c1418381e904a61bf418a816b0dbe26048e980fb051a0a4441a8d3d0e3246ec1b58f1c92ef120c42d873b05a605ac28285610fde450c904942712ee148c2ac485b8e760b4c28284830ac21fbc06a816b132a0c7c39d82d302d6217428284830ac21fd440b87fb0ef21fbc3eb80d5286e05241a686fd060e0c1413589dd094e216c4e185cb131254f4a27868113aa028430f8553106a1c64841810f0d7a07d40fb943c90b7129c18f8149069a1bf4182826b060e05ac42d885d09862624a9e944f13aa02842a98835210607d40fb904528c127760b58505090615843fd877913ba474c07d88350142513c4c454378a0a120c2b087ef01aa0b4c39d816b286d094e062834b0ca2094aa2bc4c324ee1ff2a29c6111a7a07fc9508834932b515c4ca54278a0a15843f7914301aa50dca13925128a5552620c8540aa8f1924897931aaa8b14f40a8842eaa87192498d953b81f6055c4b391e4a3b354ec8ec55418f82200a998c0c72661476623691d8a4b3031c92c553f8c2210ba905c3ef090a54e4216864d241554f6062865324b154ee26b843c8c8f02e432382410b5a10ba92bc14324ad54e61f7848523954ba63c280d50fba1fbc9748438aa67154c9929186a9af258c5ae455b88da15142ad87ef01aa1f5ca995323a646535aa9bc48907de4c942a9839b243a461c31c83812059461e2c383e9230d54d6292855aaa670fb40638892aa630dfc551815708554bae3c280d50fba1fbc9755257818a495aa55c4b3096e0dd407d94ab085545e69488834a24745e489154278a0a1b0c39194270ca225daa97c26901f13dc68e98c549be337c47a481b71ee113e62e584f8a29f453c419552d8d5e208aa95c4e9023e45faa94c65516e5549e1d084f6aa4b0b045db5523a3a62eea566cc550b9a2b328a7d14f05d554862d290ccaa3f50c4621551d82924e7a4acc2d305a22562a84c32f2a11352636c8d48aa3710bca8cc0452769545e0d08064aa2b0c3c1b0447d88fa15823d9c7b30f3946862e591a0aa2713148ef9162904311c4410518d87324c7c3f787d7231954460728adcaa1f4fc427b47bd8f7a1ee2a86c0432159542e81f8718aa130ccc19b8b5aaa0f0c4c5974b51865e2d425d9c33717655416786867eaa071ad454e5501a4ce1a822e6c5cd0cfd53fe0c0817f060153f60219462a9f71b8c3619494a9f30e6422e83b88ecb194c3b247e18fc21e240b054f787ea1142a22d44518c553d62e585d115a153ce1688acca9e32a8427b50ff80be43fa20bc417085553be84a80e8a96352c40b24b5186662d42a76c389099153ae3dd8360a9d3050c82454e786662e62a72c08f07f5538e02e80cca29345240b1504388ba410aa70c37f25f153462728540a3fb) (q (ReplayFast.packedGroup 6 0x15148f89256a13f0ccc0628ea6804b039c0748025213d42460909495108a30ec88e9045a88e3162816cc4728262daa7e9cfd31eaa41127e9d4d7174d27764ee8bba9ee32dac92b8bf09b7717642c34d3597764b7c62c4bb7988e4b7c5db4bb5976a4b7c61d4ad5823e04ea565c6d928021bdc1a78d49060a0c1c13582b70c2e552a4eac333285923ae423883491c7192411f48b1895236ea449c3a5247919e624189d51071190e09a81e48bcb052418d86fd273e54c441a80af016a428401043aba4b620d2132c0a1274d038e16687a70a0a038c81a856104ca097c39b83aa84cb14140718561206a1e9c132825f0bca18f41d5c3a729c20eaa2f2c45b086210b41f7847f030a0dfc2368c3084cb14140718561206a22c43d3855702ae05440b98265074e2a8c1d5c48318a90e9e23f8483186d099623f8265074e554c41c912724910e9e5518c3b17de1b0c40c80c516d1099622d927101720f243218c3311c654dc0c2c46d1891038e3d387ef0fe21fcc06a905f04be099407183ab030a0e9c39b85bf0a5a11fc1d485050aae1c545618375286e471c62a45bf8a2a52e21d6c5bf0ccd0e9e0c283ab01c6099412f87ef01aa1fcc45887a70a0a1cdc23f83a70a5a14143d388b10fe6097c13283ab030a1cdc23f83a701c60ea43e687eb0fe2417c3f780d50dbe0eb4a7a85fd0dc653cca6484d909aa4a540a18161077a0a3406c8e60875b14143d388b10fe6097c13283ab030a1cdc23f83a701c60ea43fa88170fe2417c3f780d50aae49242a19437252a52ac1ba80fb0942057c1f781472a8a187c324880707920984957946b000a01dc066868708b219341d6942517f10eb62e58678874f145497c810b071647a49e5815f0b9653d40a3814511d617920c2c3ab0dee155407182650752097c3f8905f0fde035445887a702ae05440ad80af017202d492d83c908fe061435687192522109420f91171a3207766b382071a6906161e487370dee141436f81850e6e1bdc36c8555024250049248261252a0eb438c8893118215041f78419254a0774777813900e21a9427b86bf0ada0e9a460c4db095a179625b8020875b4a44388933e8757038c13287f120be1fbc8a187a70a0a1b7c2ab88c12aa61abca1b9295075a17941d58754958710bc21883ef09410eae8a195530d5e0dd42a184a50fae153c31e902d085e10c41f587130d2e1a747e983ab2985179607d83750dbe057caa2863d0ea90eb612f88b10f4e1fbc8a180e304ca1fcc3f588c12aa61abc1688ac30a0a1fc482f9295286e1fec3bc87d70dbe155c0a8815b01721d541e480a106ea18f4816847f075a1c6429d84290d2e1a747e983b31f6e0c448a98bf2875b18f43848375205a11fc1e480fb0752141436f8ad50bfe42c435290a5002212b435f856d0bca0e9c56584dd027215041f5841907592b2e0908acb09ed0eb684883ad076655341888ff895ab1b7c27384ed0d821b542a086e30d7e1064148828d075e16ac79b48c18f4e1fbc8a180e31182097c458851525f2042c1c5836f05a22b0c25b8ad529721dc2460c8f52412230256ad2f907160e2405c90bf01720f2497c842702b60544085851515362b2c384925a959713b46ab81212352073c1ab82b695872b0c9048ad48bff04849b440e384ca22c412f81210fea205c3d3814906361bf49cf80e30aaa1b6439b834f1a924f2423f9229060e193430b826b108e20d407d810b1ee20adc2e586790b8246e430f921081c71e9c36f85570eaa1bf418d82650752097c3f8905f0fde1f5c3d385050c7a1c6435680e3106a03ec0858109276a4a54217902d18920fac99840e38dfa0c6c31e87190d5a05249cf82650752097c3fd87790fe61fac45887a70a0a1b7c0508157015e02e405a95310792190c44980210bfe40b485094fb0ba22b2caa8846d018e0ecc07150a1824212dc03881a109be4c32449c5730b0a1afa321c1492a6202d405c80af06361bf431e939f0a2a4954a52925b004242fc6ab825d096f01c48d4426584be1fec3bc87f120be1fbc06a88b10f4e534c85084b7293e1cdca3082650a5b1abc924426581aa1414aad94f3252a03ec28280d52ab653cca1b83750a861294a6481430a9e099438a842f07d60fbc296889305a22b2a132c50502be14f40a394f3286e0dd421786430c62192410083c904ca42bc957555b908a03ec94a9249a4922fd2a4fc4b70dee22c485087a70fde035412f815702a2056c05c80b50e6e0f24a308845030b42b4132855529920c440c284831a8655247d74185830a2b4225bd0a10f4e22c43f780d522861fec3bc825f29a61fc482f8505293e554c2a186af096e556607d88452aaf53249049494aaab18f42498428aaa731649048bf4aaa31fc482f8505286e53caaa7c4ab0d7d530eaa681432412530c296554d97e6031c2368438a93f527c61d50a19162097c090814906361bf49cf90a10aaa1b6439b834f1a924f24914830704d6185c42382b72a9717048dc903f2423161c1f787190b5210ba423c6fd1a920d3c42350a18f4e1fbc12f87f30fd6141436f8557242220d409a8109020604dc8508754aa474e3484150a182920c6c37e939f0c7a1c6435695232142124c87183e70b9217c4a7d521182920c6c3d388b10fde03543fd877904be534c3f987eb0fe2417c36f855702ae02bc05a87552a62) (ReplayFast.packedGroup 6 0x47a60a4831726352d6e197833316b5475e9a594c51785471e62c92211775470681a81850abd02d605a85570e7605ca05ac557016a0d740b951b38fde2ee606a91430e421c8c29593d090630cdc3da87b91062450c8b2929d09a502d62ab80b502e5215e11e90d1046d1ff68a180d50696134c8a840b5816a1d343a483150292038c4f289e9090646cc07d87fd13b613ec2a18b1b24c21ab44c986fd17720d3438c9453060d1ff607191b310ae21644f483150292043c08386fd23820d341828307238e19240fa81f70ffa1c628e3c6fd02ae0c544b883890dfa0c540a4834d060e129c1b59522a3831bf418a814913260d248e086490e3243b4a1a51c18dfa0c541c4836706d63eac1458f1ea367279424183150292057c05091c113b646cc81a51c193ca120c55189c10a0611f48d9c7fb0ef2513c4c3515b8fde157a4f7c9630e02157a096c0f1290502d605a81572246038c2ab817313de1d2407d8507022a331c241902b0fde1fcc3fa877f102e04b40358c8d174a456c9058cb4a347155c8cbc74902e53f4e2d0902493df448c05a89ef0aae05cc0ac815702921bf41b3836b060a03c4088804325360e5c0ac86fd071205242ab817302ae0d9c1b58307271a3f4a4f7c55702e627bc087815902ae052437e864922a61c6426086b50d7a0d9c217830507e60fc4a1e902293df155c0b9874913dd45de8bb812c93df0b3c0ac86fd07120ac42ab817302ae0524071836706d60c1c8cb84ef09da154c9c68b3b16122d2c0c780c70c9e0adc4f7934ea32f052437e8fd3060d1ff635a86bd0ffa43b21c4d2a725e61c62176c2ed056d02d6891855702e60e2405a5189a06a15842418cba816b052418a815f016a4c6c07187490142462407f812b1976120c97e902aa3134624952929120a146268d1828b23110e260a4855702e60c5498d815f016a46cc25380af07120a3414891968713052418a815f263602d41c451b3a54a53b485f5197862a052468a882b06ce1bf41834389a32e1ab4147829309920e247675197a32e468e1b58ee0a32f0a2c8cb84c91dae0e261c490bea32f4a948c4c36b1d95456e3eb80d501960584294932ea2a70dcc1b7842ea297120c65951238aae1d340b95091971645446555045895a12ac138496f8e421c8c29584d909aa25ba816c4e508b13f4e84184ad094e14d4950811103fe0114a9f4f7186961944890872110723d568b29127259a14948d142b18a0e04541a486c924c2448429282b09a6b1b241584bb7a32e20e25dac34b26651c1e38386590a592b3600a801b06e203342294aad8fae035406389dd82ce059426b91d6935704540b3452d8aa60fbc24494d123b9038e16680e2849b120c4d540e382c6038c3d3850504be09344ee8acd176a15142ae87ef0fe2035482f92490a5a511c1eb946101f62114a6482d124ae2ab25dacf71159b048436c8555094e145497c810b09ee51341e2906493bb1e9c071816304be09342828fd32a49093637b85550a0a155c0a4831b27924e7c5da89dd0e6e0d3c36c8d492a3e0c1c3268bb70a8a11dc2ae87fb0fea1de440b8d35049a474c16880fb106a2114050944f155909365b7940d289e0f240508acd03ea20d412691389a6b14142a2855d0fea205c3fd877908ee34d4a2391d32366470269ad4a118652ede2ab87372a3e30fc241903523a61fec07d8779106a0284a278b6a93bb1414a9285450aba1fbc3f887fb01aa417c3bc89dd0d5e0b041eb8b5301f611e441a80a1289d2ed60a486f70aaa14142ab84a7248e042c56487370a82547c1f595250a8a11dc2ae93c3224620d2564c55502921bdc253854106364e7c9e4834f0db23524183943f29ba540c58e94a71055262e16982c1131526ae8a5856082c70b340b14821814253020b1c0e30f4e141412f8163135620848f485450aba3d543f787f12286417caa986af2ab20f5a410c9ab0a0a042c41085450aba3d543f788452286555a410c821176d26ae4d591e9208a15149288bef288e2fd24d5cac90a8a26ac7aa4ac993562eda0b1c7a70dbe155c3aa87a704be058c0718ac9176a34d428285450aba1fc482f902d212231643579210a05b14142a2855d0fde40b4a0982d1155940b628285450aba1fc482f87ef108a03eca09850522b62dba69acd350a0a15142ae87f120be528c23c92df28ae0b443578ab9289601f42f8837522a52ed6564814906361bf49cf84a715364be4085927706de20d45da81212a622114a31902d23920082816c091015a023c1e4825d27612ed628285450aba1fbca51941325be2d4a564cbb7205a042c410c84505a22b220b1c25f01c61e9c282924724aa15142ae87ef0fe21fcc06a914320be1f348228bb5240e14ac0b184d728262da44108b6e976b1e9c071825f248e4954822834b176a141418d86fd0dbe4624084838f238d41168228c3aa313491c18d86fd0a0a1b7c41a909123120d2c8e3cb69238e2dba5dacbb5288e34d292ad247205b30fc81a902d0fdd484607d9294a41316f436e51f18a3a4f2a7e9c5450aba1fbc06a8fd29ee330fc81a87ef01aa3dc27aac5050aba1fbc06a8f5525be49445d351e997e2311c9b68c3ea38f15142ab847120c20ddc35687190eaa1a543498fbe9b77178c6dd4f5597fa3d545e151c1a89e2da2448c03f1121454e28e91c10275447619f8ba6a143))))) (q (q (q (ReplayFast.packedGroup 6 0x2d43c4883b0eb627a44e989e50686031c236864f12dd1d6e283902b0ac211b46594707934640ac6144161991240ac4e040b5816a05821d5c0d501c60eac92b8ba50bcb050c8a180d50de64f521d5c0e3004a03544d18c2d022a45445b24161996a2c944e940b5818e050c8248161022a27a2052c1490dfa0c6c9cf84e709da1b3c3658541279240fc1f88af2804b00942aa93c906361cdc05a81490e6a02940908847159502960a486fd01c602d40b58025014a0eac4ba83ef0aaa0b6c18d87370bca41143ad82611a8609dc6a043ab8aaa0b6c37e83ab0bca150c81a91d90fde50945ec45e585762f7a2a6c0c7018a2e421d5c55502921bf418d84e70da61cb418383052106408c8f442db8dfa052408583aa814b00942aa93c906361cdc0a486fd273e02d40b580e30e6a318405284830db20d3c6a49461060a19343f7826b0fae4f1462783ef12ea198425388eb207e54ec62b40a58e6e2f046308483281a5182012c2db0c9a0c6c37e80b502d60524052854d024217943a2949f0da219a447b897506461c1c012903524224f445cc8cbd190214940628483090a05946a7878504c2205c05c920a804b0b6c32680a5016a05ac2a6831b0dfa17943a2949f0da219a40a4812111ee0c8c383897507de1fec3fa87bb102e00943ad8261124e120c1b0867d0c3e54ec1468cfe8eb702e4324954308b610b2012c7f5102e1fec3bc82db0c9a029405a854d06361bf42f28745293e1b443348149024223dc191870707de147c5cc8cbd018a120c0128b4d01cd1c1e5dc87b50fde40d49088be107de31f4242836106262cfc31cc0b90c9210b22f2c0b502d61534052831b0292155c2f285532792134c3aa454d814a052437e831b016a05ac071854d0e8a527c47944d387de1bf49cf8638814b0b6c326831b0dfa02d40b5814901c6134c09087070e8a527c4c086d107de25d447b832317761d6c62c8c6316ee40d424180c52a86029413084851a9d2eee3b987ef102a40d49088c5516de30cc241944f169b0284905475ba2861ff4390872316de1d6c5b948f7860e0adc2e0911a8e0f052437e831b273e155c63288f128a60fbc3aa86398c7a122438386390e3216a4a9944d385b6193405a816b01c6134c3a2949f23ae23dc62c8f8717852bce894871891ef23dc3f7903527862eec29285231253046c69a48f7a28652848e387210e461d6e241852b09b249ca269c6fd029231945e09453244225d43f784a7206a315a16dc31b0dfa02d40b5814905b61d6c28f8745293e23dc09086d117aa154c1f789752a72509c27280bd29464774191845b004a40d4908855f0ac249546404025816a048418d814907fa1fbc3f887fb0fea03548a1905f0f761de440b816702ca134408c81170a4a14ac0a084d3004a550c493836101d2541c033813b01f654ec25a861f15e5249e94e8b4c804b249c494802506c12f56a4f874517aa40d45ed87ab1956329c5f0c48324f249542b04bdb866e539a5ead49f0e8a1fbc3fd87bb17aa2f6c5f08c4919552f865ed914301aa31245f047fd81aa50bc3fe4be1994e2e2c848865109b21c8a5edc33706662e4a5eac7f5102e1fec3bc87ef0da2527c18d86fd0e8a147c2369249066e0ccc5cc84fb17464d7c050883501f6354458d48f7a93e0c6c37e8745029223ce47b88f3206a2f6c3d58cab17aa329c364811b250249e25edc32f066e2f82479c7fb0f7623cc5ed82bb17aa312627d934e97b70cbc19b8bda91e71fbca8492488eb70b6c37e80b502d6052407185570a9a520c2f2c0b501c6179481a92110eb60cdc4794957a9c231da3adccbf29c232322f2c0b502d60c6c37e80e30aae1d6c2f280fb021632a441286ad12ae1d522f2c91d0bca0b24571475b8fde492419b92de8a9b0c6c37e81490eb6153447bcc4912e915362a687ef206a4844479c7ab18ee538465447ab818e11b490385610a4a14842668165246251fa2a6d2490a991d6e197833717d9153665a922117b10b6e18d86fd016a05ac0a480e3292a1d14a4f89810aa60fbc4ba9539284e13a427383a7017a3124a518323014a40d498f8c32814b0a7c05a816b074e0c6c094814901c61fbc3fd80d522861de40b281670a56050409f84d90232153447b88f318b230ec5bb9543289e0f2407480a500da1d6c3d582daa9470c1c9c7c2b72383025ca714c49a08a4e3a4c0d49f0e8a26043f790352382315462c8c49030a1494290864f0ac21f8626887e0930303548a1898118a231345b69445869650bc2ac49818fae03542369249288a2604a9e8b76a943318c9108bbea93f042c26354958dfa05242ab8c6528a6520e2968754a8a7313c236945328c340d498f945798ae538461c5453989e1fbc924834b16e95136292855ea87b0ccc0628cee804b0c4c01247e1818e1f8421d53c5818e4f148ec542d8c3e2b0a8ecc0c708da481c2af83230fde1ccc06a87d70c9a4762a12c0d512c62e42a09c65d0a5950363f780d512c62dd29e8d03524f232f29a7d34f06c14f0e62a91c70906456a9dac4fb269f0a341478b1aa66753ac3fd5331a442456a990c1d104c54c361cc92e8a5fb190421752df86662e9294ec31306c14a6e1858360a4b74c8401d83930b521bba92ac4d1099e4a028bac33722e949262368aaca48f05940b3852b09a5484623f931ea40f11b42af8aad0fdd) (ReplayFast.packedGroup 6 0x4fac47c535d864e54529a7d0a70c224454100531f8e52150285ec0ab217a07ba205c4ab04e50ede2058671076d4c7643680e511bd1d96064876496a3310c52c80e518c10c965a88325145a0c9c50b4325864a0cb450c53198aaa4ee2986c095019d4bae1088f0aa5d32d7450d833b16a50eb627b861307594b7e0908350a55b0474a954afd8d3a09824b0cafd255a05b44b052ad95fa1d1c57f816f05b20f22889c5f90bee1b448895037a55a40dc7fc86711ff54ab67fe90030cee401294ecf1d255a3dd294ac27d05263caa949c1d7216d4a3601090d728cd196632c91caa503009c2c683b309620decaa085d6a1d700a49ae90eb204149ee11592f4a4bf0484159525b88ee157a3d8c6f302860d0c3d847bd8f7a0d828f9d1f30b0d496603181aca48f12ac27b51ed89562c728b4c50523da4f5a418c7b5106220b48a184cf22d12ece5d985e50fdd48c609780ef0221436619082609fbb0cdc5dc919e816302c405b80209e7f167c1c94f33840a192a779c59f28e938e6090851d19f1389e30381f0835f43640d7806109ed386e71c8e1b1c4e0a6413f8ef29c7338e47998f3f05123caa799c28105363cca71ccecd1d9e0a0c76b4e279c363bac1438efc9c370a7414b82851fb9067671c8e270432083c70d4001833a00040f752238a3a438c010807307c1482e3f7914312c9146628c9205a4a6128a8eec39d07c947662d492428a33146c28c84a2a3af0fd422c51c78022005c06851a384721c6482886fb040546663cc90cf0b420f928c4c479015245d6819914ba5f6039a868d0d1047a42b2896c3ef091252f2891c58b0b620ed433b85d4a1e3163c38f83790f821e5a60cc09704052c3660c8b0ca1231c0c2aa927aa0931864100503fa07e3ccc1458fdca07f09dc13c8f3e9f0f354c8a293d69aa714142b04d518fae450c21d4cab88a211541d180cc995300e40c94c199832394410993189833085410b8e46961b3c9470e82192631206e2e28b0c8ef70d7416690308a4318640fe41018ef6040221bc81510361f5c8b2855f0ac214842668436982b0cd49364af789024fba441c47915ee258a3f0c6d90e6510ee21e843b09aa488a392c46d1aa21fbca2687e089b3059c0b284d709b214a4295843f11061c92608c7ef1a912fce004800705e2088c100857f04e52f861d9837897770bd43354bb7844e51aa5d4cbb722b12b1e18d8ac6972718448784ac78dfa497a556c31b060d23160a1832902c90e2e19b8aac816b038c0c2838b016a23140b58025242240d45638b930bca527c3a28bba972730eca708c58958f2fbca708bf4918b05ac908903528ad0e2e1c587351189255e09086d1280123163f780d5118a495c5c9816b0bca2dda462c38b0e6a00945c9816b17fa32a43f747ab8c921c1e190871887172e4c0b587ef01aa00940718bfb24ae2dd20c2c185206a255c5f0838b08da120ca4f8745194d06161c5895717c211b423f8483030a1c1c19487fb0f762b1a383c02507161c1c3a28956830b05ac0128bf318623134a70818522821cf446245cf865231f21c5c9570e6a2f840b58957004a0e2c3d585cf16422ea45d9949f19552ece0a186f3233215825d4cc1129c248445ff45cf804a2f840b5838b0f561fbc3fd87bb0b9e2314563c30d06c123162f28c508b9f1fd440b87fb0ef21eec3f7802517c205ac1c587ab12ae147c2ab8bf31832231c462922117520484368949f18221d141b0830b1aa604ec5d98067158e03ac050815f0b9e01e403990628b9f30545ff925b0b9e50b43404d5381f60a3c8e84bb3824204ec25b806700ee4eda556d14301aa491a3d5c7ab06860ca462847ab97e60cdc60c438b97c205ac4ab8025155a2c845d987ab06860ca419d8c5907162f0a5d9caad16422f840b58957004a2ecc3d5838b18420cdc5fa4bb382d600945d987aa9a93059c0b284d12a692ab65f0816b0fde03545568d4924ae53a41948b769a9300945f0816b0fde35245564d518fae035492c4d49a96e2ff4654c3ab16b90e2e368832302420adc159851f094e4be454d94e102160e2c35982730276004404181a311ee543a5d9cbb326fe2ff25f0c957016a155c3a0817297b71e1497587dd099a10f23f0c55f0ac214843f0495781c6255c5ed846d0e6e452a5edcb9301c62f845ed8b211952538498f8c7697b72f6c07187ef01aa495c5c84be198fa2f6c5c9816b01c60ca419f8b7497b72e4c0b5802501c62fec60b846d018e2f6c55687ef1642307ca708c0710261ff4292816497b70ccc5b24957972605ac01280e31a92255c2368be092af038c5c9816b004a35245ed8143189e32d4379912d22ea150c3f78ca92422255a5f0c0e302d62f6c5f08c329a9330b45fd8c171a830cdc69ac46d18fb2ab4619c7ef0f552f6e1a18bda97c30354a748aad17b70ca46324b938aae2e4a5eac55702522e4e0b9873b01692d365d9937295e714f49024acb89f64a520a5c14b2a612a7627d943693031b5454e496f8a0a51ba493c4fd251923de6a9936a91e7186ca4948eb88de19fa423c3430286031c2369049263a4ba23fec5030ff920fe26a87248ffb11fc063930c8eb70fc430e4707890611b460a43ab86961ff205ad1a3016905860638b92816b155c0b980e3016a0eac3f7903525261d348c440b5804a038c89183ab0fde48440b0883f0e0e)) (q (ReplayFast.packedGroup 6 0x21d40a1834329d20454063855b107e243245fc5070a86211c3a4886c91731d2447c48b382862c9a3ecd3e104fa4bc20ced3cf03391d0681f828f25290cee0b5833a899705542a0433b89961d1c463884f10da23a4236833b18f9132e28f8747118e0b7442784a906e21d0447488b302424c649dd935f270221b437984cb016a237a3a0c51f0e8e0b74427858109520dc400d857b002a1f643a088b926324eec3a980cf040619b448c84a1117e11b497f491980fa17cc78a48bf9afe33c469b93d904962e3a45cc323109e003400f801b002a22e42368c7d10c91d06427874705ba22fc45c846d001a007c00d80150e8122fe2c2801f02421b44a1b47d98ea622fa265c54507da11b42a58143018e1f642ad84cb0eb922fe28f8747109e12a41b888bf125e22e42379319123624cc43d8323087522fe16e884f001a007c00d80151232246c360846f0e83219463e83430e8222fa48dc5810b0a15ec2b981210da24dc415b4919909e161400f857b002a0c8c48c800d003e006c00a86c110ca11bc63e491982421b440d693fc922f0dbc89a8874907f1e2441d87850fba193c1a1883f0879231e3a388c70596214c16e8917057622e248bc51f06ba1614254801f06e24c6448f48c7909e0dbc463913510ea40d43f791430e8a21f448b88fd86562382463c329109e246c47e88c727d6044c89980d5186523f6194884f1766494423588fd0a862462463c1430652155c1ae82dd06de161400f9135118e247e36882730bfd246e165883d0652246c5d9873510b924761b792f89237213c23588fd10a924661b7913512451f3e3e794f8921b0dbc89a81851222243447e9272922f1cd444048e18de6193c39048c7926624ac4b488be916f0dbc89a8920914b0dbc1b9842890e715440a488b0909f21cc42788c70596238224ac49524e121ce439816d123121ce452891d01c621ca452c8730a3e0dbc97c891729562c843f780d5116e247c46388e122821d1448d8651114922de46388e109520dc42aa93190dee22c443988b7027a40e2463c749123a231ca5294a3123152962a893c8918f231ca5b89170e76247c1b794a50e922474361937b10e552dea5b88c6a7c34bc413d93e0a96f1cec48f88730e9e4db448c4ca983b232a2a55c8fd0906246aa52d2f9109d528e3d38872a15314dc29884f68c4f180c2ca862721524cf2a50c3291855525636886d90ea9524e10d8260a9071cd450a50b5a16a437c03f513b8a82106489d547fa90651fa4c8d047132151fea3f816d0e8e25c2a3fc2cd28fd520e165947f82de0f22a3ac5651f7151be36a826b056545065ee9140a8cf1a1c22b519f8bca467aa30c46f28c12bd61d58af4a8c30cdc21dc64f0876031c26c5457822a031c19b843b02cd45be8b78720a2f7142c8bd5453a5ca4a92a26ca111426172c503481ba196206a3e5c4fd06ee11741cc87caa88b10b40468caa9823472c04c8a048ffb031c3fe9249182150de13982b29107151444146d38da609ba3ffc02b0ffd50ce7ab8ea5048a3dd2a17c48d239518a62028628a85b0254a14ccab01a5509e21191cea84b04ac013806ea81b0e3c8ef94cf2a26128c24d84df0d1e11629f7c5af0baa20043ca82470e3d439e02090e722754bee10292faa69b14548b350f1837e16c41d9802b0b2643c438f862526994f7601f93b7840a42b22e9c8050ba54ece102906aa5f7168492252f5840a4bd295ec5510aaa1d52916c59f240f01041c886a12199478601c93dca2d300ec58c514b8bae4af403750978b4e4094a1c5043875202025f5c64b0df6023a354c6a904e52fa653a874b01c632820b1ca7517d2058c0b68ca097d30b644e74be3861e50ca5eec33717712f5ea05838e88771e2441d87850fba031c327843a979f2644823855893bb20cc3c194448fb31f643c189dc947328e44934bc587561dcc8a64bbf8216145409d4baf873211a421e4b578642097258dd2fb24592af62a1916894731f8c3eb90429323031445ec34b02c922ee8a5855e8fbf275484a944e8d832af436086cd17d2425c0b68be301c628e2360cbeb14722d5c5df8337178a2af43608bcf17d22c6c5ee90350fde450ca148991177219341c580bd0a8649445d780a502920c6c36586cf0aae13c427384e1117622f49038bd7103e115c3ef91290b0e128c82885e723c2169489c807307c92c6e58d9097a81a26425e7c0e3178b4fbc5f14abd957a28e258dd49f212d2af69f78be3157a2fac39a9096957b4fbc5f18b570e361d54a068991293e2f742a19251175e478455e8025179d2af65ab8bbf27de2f8ca068991293e2f7427d80fb16361ab458f8bc521ea0b2455e51e196ae2efc5f1871b0eaa527c5ee854324a22ebc18d90350ff61de43f887d1066e13ec28f88bb117a20d401280a1179e11e48f0861f20a21ab4374947720c22f14929807900e6019c9db51e1882247849d9540d96ae0b2c5df53ef96ae2efc0b689910e8e0b645f453d58c2a0fea5abcb570e762faa5abca3902d626440b78be317aa2f3c81487ef07562d5a9e8c51b23394f168369252a12f038c5f4504f8c92413a5f0c18102fa0aba3ffc58f17c100062d98609048e00022b4c7950f3e425c2b487fe9f2f3af46d0cda107663aea6e1cf970766370a9e1c3b31e8d4ee607180e4a6e70dfc214536ba08a408c3548540a6bf) (q (ReplayFast.packedGroup 6 0x462c32787ef092e354222fc0d1030a21a221ec4930bd90cee06588bc82d305a42a8833a82d305a443f433b81a24f2446b4169909e034446b89310e4a05a40b8c1490aaa1c0c45841699272195445640d1867610f443f833b087a03440b4816f126105a619d843d02e224d4427846b02d224e41a1843a82e310f419d884f01a2173c0b8885909fe24c422f87371271117e283836f06e60d0c59280d50fde117c48a92712aaa116c3fe890682e30dbc0b889310e7624e497c89250a8613ec42345cf887a0cec43f44958d8614143799450887b13fc24a843d01a2038c429850d822a471439d893289ff05bc068443d81a2213c286816f10f610f4440846d09fd10f639b843c89ff0dbc97c887502de21ec2a184ff0de61b0c417834110c5143621e873701a2213c440883d0a1a05bc43d846d0ac21fbc8a185fb10c510f6068816f0879125e0648862887b125421e883c892b05ac068443d909e21ec43e816911021bcc32792170fee20e20b4c73b01a3173c21e80d102d2213c24a8497018e23143c4883b27ae1c740b991f112651c760b6871c8f9315941f0471d818e23143c4883b27ae0b6439c885c892f125c21e816902da0b6441e44978b9e21ea24ac5cf092e10f40b4884f0e3a125416086c0892b031c46280d50f6a050c19480e508de5454a5882c50142125238ec00d003e006c00a886502d20b1421e45cf887a05a4427800d003e006c00a85050b9e11b42b087ef0e3a0b14432471d865249222e7c43d01a205a4427871d0a3a4f2c2368f870b9e220238ec1690f92213a24bc43d01a205a442784a906e21c7424b87cb0a3a4c649e6846d1f0e0b5c44547cb909e05a424b87c98f9211b42e7883c8f9305a416c843c892f03443e4849702e51f2621e80d102d205b49e682d711111c7621e80d102d21c743e4816d279a239a3e4c49706de0dccaaa84668e3b10f40b4884f001a007c00d80150a0a1c74162884108da15843f780d522ba219238ec43d01a205a49e682c505ae221a24bc36f001a0dc400a8517116e125c38e45098a3a4c6224ac36f06e622d4960888e887b0cec0b48495109e10f4492893109f652cc43f4495867612540b68858892b05a419d874b109e24d423787391272515c43f44658de60cac327916e887b0dbc21cd2f905962162068c1690676213c068843d0872119424a8931120e140c48e885908fa1fbc06a915d10fd1256166816888cf21ec072890e88cb240c49a892f0a12119448e88550ac21fbc06a915d10f910e621e80d1087205a42338495120624bc49194471221125621e80d108724c0424c816908ce0cec9ef884f092a194c450836f0b9640544518377114d125619d930109324f7c24a85cb25c6407a24ad301120223fc47d8b210fde1f5c42788a1283e21ba21cc169087a034423384391242038c43a443982d2034421e8467087212542a1816901a210f4233884f092a25bc1b78373094210a430f94b309f221f224ac43d067603449ef93070eaa155437b887b11624bfc4278015261a12840638ebc88cf0cec4278931126a24942358b210fde035423343b788d62c843f987cd0fe21f442a1850307320fb41bb83b72319119e43f88c5019622b221ec73901a205a419d884f087a21f449a893727ae20e489394e8887b1ce40b4833b109e1254483893910fe0e6423388fd0c9e20dc3ee80c70879125639c8169109e1254437888127ae193c41b8817117d12560b4858101a215ec39c866306764f7c42787c9092a172c427801b002a033c0b693db10b91f2648493d71072449c592816d109112568ae87850eee11a4035912a81a305a406887c9092a0cec3e5816d0aae213442c80e510791f2e19d884f05b20e6448a887f08ba21423e4c0d10676241c2ab886f01ca125447d40d18676034448384399202038c43740d181a210e442781690676140c22f87ef0fae4fb43e480c911591f26281845f0fde450c9eb87d727da032439b88ae8873213c068846502d20cec21c89151f0e1cdc5f4443981a2213c232850302d222e421c85610ff61eec9ae95150b0b0ca44314439909e140c446934110c10ee634e86951149034606883b8877b0c9c5f143b9921e05a44278469115221ec0a185850fbd034619d8931109e0ff422e849b077a0ee41d9883f06de006c00a80d11d750ee6427833b12620ff424d845d077a0dbc006801b002a0ee404088a901a203246d043b988ba0e6421c850906de1f6c3e683b906ee4be4490443988ba0fb41cc8438877b11741f6850907321f2c1de87c90fae10e621c883f819222a23e5c36f00d6214c97c89210a8e1abc3e5471d80fe0f822fdc6f30d86195438e44d781c621b20b4c5fb02d21ce42fd88ed109e135c329889e89af213c474872510d905a6476884f067623c447c864f0de6485c41b87dd1072449c237883f09ae21b40a18343018e05a241fc83f087922fe2e588ea8bf70cec478884f0e6e23e42fd886c91730dbc1b980b925f922de1b783710a2e125c4ca485182860454a0c433b8e6a0cea41fc0c9113d161605093c08ab713ec830433b803e0b742c282730e8e0cec006855b116e12bc088833b0e8e214c07f88c711d2213c00d8015063e033c43d80c71cfa09dc73f455b918e22e4427833b06de44d42ad885109f6150c423883c8ab7141c1b79135109e11b437988c7117e) (ReplayFast.packedGroup 6 0x14d41fb83f5089a0334550873900b6230427b48af829e154c9b5473189e6208c0ab836304c60984a0e80d30442025c066805f115e178446384a70a6a3cfc3988450918f016c069855306c64a5c45a88c1826e05ca457c097019a016c02f836304c207dc17a82210e06547406985531046053c45884f302ae098c4578535116a05cc09b94f1117f075c2ce8740916b016c02f8563116922be2a98703116211448c3859f0bd61cc62178565094513ce411814f02ae0d8c13181d704c2034c2a99181089e16d43e584f3115e1cc432f951d230e166c2ce823f012e2eec3a048af8cca446c88444f3a3021f2c069844f1046053c0ab836304c6075c130855306a20d5c450935109e61cc411f94010a82166c8f6482386c6098c0ed80d31046136c27484e50a6a04ec0b988bf115e0d5a45fc8230a720d8c130815f09b6098c0ed84e9027605cc11987470956129c82888b78b3a1afa411c363116e22fc4118754917f0d8c13181db02e646448c780cd117e4b7a411c363116e05cc13181db1046419496f805b019a22fe046883490470d8c130882302921c0c45f8309043e20d245fc8230e060d8c13091e9029222dc069855327e60d8c13091e9094605cc1a7826303b61a1c069845107ee3c0c0668233002243b482848bd98de326423f88c0914f310464f82c51799208e45e941d06c6098c45b817303b64b7c5df8f3f01a60c8c05e8019104614f40a8942d114e2b0c251482384c24c6c0af84a3014208cc655853b0e321ab441188bf181629bc64e8c6b02861204a5848bf917e29c453684831183150c45d48bf81c62e246378c0d188a050c23f87de90471c944118c85173a2a2462e8c25198211cc0a187de90474ee45318a7f10462a1a45ec36304c2034c2a985b526a21cc482580b902a24fca45bc563116d22e699f828b051e3b5a45bd41d0032033402d805f002a004c1b1826303ae0984069855309ee4a5c45081491e06087c45a8359055641bc2ce8e1a916b154c39684f68033003c00c801b011a1dc2457c72f115b159422845f58db2154c98c919d252e017c2fa80cd011a025c11f44f389e61cbc22848ab8a8222a637e86f706ad229e1b1826101a6154c985942d0292016c1a883570db20f1c2b28649094522961d48b18914709e47ed48a1a09a0d423d0c609048e1e82366c6d10d9a0d623d0d3550f4207ba431cbbf02e50be617d82f890531d5437487188cbb1b548724585a80e392a06bc8a5115a228445480810b0a1f2c24488a30a8a154c1b983710036005443180cd08b21974457882901ad22963a2858491431d2c2c2c8710e721612438c01500360334438489d876637ca2c2c01b002a03342c2873b10e116162c2888f113916162c288ad113f225439a8870912b006c00a80cc8b0b22ac4548483113e354c3fd87bb061a227c2c28360911f4f8c040437b87660dea446c08d08924d0a3f6c58b0b5e202c3f685d490630cdc418488b864a4ba2444c0e312c1221e1948bb28b2b00cc2ca4873812e28122adc5450ab51ff625687fc8fb7006c3ed465987ea19623e5c3730f9521c6988808090bb14d45794855845a4efa428c2352605213e04e94da909b4694040484992160202423c6172939210e25488c089a7242c2694841869e52ea41fc0052495065e23d8196906f0324a10482f829a50fa3fec4e927fd1fde2a391e68fb700648ed47cb959a020223ec50308f91f1e19095468f4f0b344ac4753866e4dfa392c47922e91c763b9877701aa1fd46a446639636204a126d14906c2134412645fb8e0a26022f6c12b00dd16562cc87c702e913fe0208395084e4b5458c446b88d606d40de8f2288d73c1c0e18f5c8773386413e8e12876f165499e41719c5a394c1288e0282d33d7c7ea82511d5d03462b891aa8103034437e8873076e03440b4808102e200342b993c90636039448788b9077218f444a90bf1aad0ede1db80d101021b7c95e93c8876f16042bd80d10e76198c0b48081109e006c00a874f27921e9c499892f019e33da068c16901a2213c27f85ed11b61d3c3a688cd11a211ac1db45ed8e7613fe06888c302d2020442784ff119a11b463e8333113913fe461816d05b2210a0b8c08101c605a60408169059a21b20b4c74d02d20204068886909fe05c436f85cf82d61d5227fc08105a620f20b4c0d1294a21a2040c0810e8e05a221dc46f0875035e9e4889c8103020406888cd01ae05c449940d78e36020443d80d1119a213c2c0801b0af600549e488a901ae19b49d14497815239ca22fcd5122b510de0e18dac876f10dc44e4081810205a43a2884f08da155c1b78371093e117c063887110fa245c39a83b71642220443787f50c9e146c1ef881720fd117e2ab849f002a006c067884f08da03442c0857b19e2117c39a86631d82193c9e488da88bf4f24468443d8a360f9221bc0cb0caa0d2c5ed84d8810305a422f8081004a117c0b8884f110210f443e864f109e11b42ab887d086e0dbc1b992f90cfe19f443a85c90c3e2c84452842f0ff612840508779274e3c5221ec43d10de11b424b88630caa2ebc3eb87ef1642245a24bc0c7092d0206040845f004a20f2040c16909fe003400a808108be05c4427846d0aae00940b9886f00d61d4c440884f0b0215ec33184a110fa193c6fa44ff88be05c4283884f08da10f4012888110fa)))) (q (q (ReplayFast.packedGroup 6 0x239a00cc363115201b400c85570cc60d8c069855302e6105c366851f09a614b4a0e805f09ca14e431c835706b20bec34690f904c20c5c0c1939f1085060e1b184170d9a13cc03680190aae05cc28f80d309a6154c296805f09ca18e4377866305f61a34388835704c20c5c32686ad05ae50745eb940b06463c0c07d813510e620940c185f5236640cc9088c688beb326c64084790bea35da331c69d094518e6397873d2875017e27b854100be4c2a296c4e902424b7c1ac8149263d134e2a9844d8a6a440a16bc36300da00642ab8173082e147c366941d17ae502c27980d30aa60c8c05e835706b205244ab81210dde1ab422684d314da29845118a850a5a15148c484792066283433187f513ee205c12c82d709462a0446086510cfa13dc2e8c4091aed134e81a88250ff603ec3dd929b116111365288a550ab6293a20bd41d00da0d8c00c855702e6502c06980bd082e0d5c3aa81490d3a1a5434686fd06360bec38c83f70d5a1134071850509a6028405d82590a5a40d43f987eb059a53ec47585d113e114b63928a6c89a7038c18d814902be03ec41282cd14a911362ab844d0142057c07d8825193232fc5418c7f172e11e447c444d8e4a22f220bc7370e521cbc396836300da00642ab817309e6034c2a9826104c6128c190890705f614d429e83f7089a281406681e300b608b427b813702bd0bee228942d118101b6a0e80d30aa60d8c1f7806d05f605cc20b872d0e52134c13080b90f561924216842f088e16a4a8c839323d2129c28a92df09ed134e394872f07de1a74a169412882f0d5c3aa81490636134a17dc0d307de0d8c24382f70d2a1a34a2242f78c720982036c0d307de13cc1b186cd00da121c2b1873f0ea20d5c13091e9017210aca8c86ee80db0d8c036873506ad01b61b181730a3e1b34279806d12ae1bbc37e814906c605cc06983ef283a154c47e82f7230243e4421841685ef0d8c0a480d307de14b413080b90c92546c8f4406d82920d8c0b9851f0d9a034c1f784f306b21ca439e8261062e47a405c88af0dde0c24a8c933915850066069855306c600641ac83510e5a1cbc3948149118201b40b982f705f61cf428f84a308a214d41fb910085f72f9415d8c5c85ef0d8c00c835906a2052403686df114e4ee451b82c514ad01b6069872911821cbc2b284510a6a1cc200cc01900da50740b6923509e642cc1b182f705f6098413188c71e0622d40888b1912131c449f248c7811a22fea7181e2916b0d8c130831710e50bee3a5806c85ef0064036816d0ac642cca0e836301a61d2c0a4855304c2524c18b822d0dfa3c0c46083090222129c15542ef8ada15bc33242d7862e225406982fb05ee42a417782b50742055c0e488c707d101b6a0e836302e62f5ca05801902920a7c27980d30dfa0c6c46088b50d3a1a54346874520a2241c22883f7140a22fc41a9479017608b4184820504b209ac35f858900da327c62082d715b922fe22883f70a6a0d8c0b9812102920a7c2a9813709ee22fc36a83090d7e20ac10d8589040a09640368c9f12030b4456e406d920211d4036837715ca32e42e88df080db37b480a90191ede3d1c03685af21d524064808c84916b034c00c81490dfa230418d836302e60484a0e8bd7069e13cc2a9949509461d5428f86ef116213dc3888157026a21cc0c188b5121235dc66e890d880a35e2484c5f5190611ec6be840919bd17d623a85f51b6122d62518c6b193a12046d887439aee17d61d98d7a8033225427990b3283a0d8c069835711421cbc39485f5003205cc090873704c2098c2518321120e500415a90b10e3208bc11981e300a622d22fac729283a034c2a98363094e502c0b993f5029e1cc447e401986c60d5c394872f09e642cca0e80d30e8615940b685f504c2098c483923503c608b4088801902be14f465545f586c60d5c3a185f4920f0174a71930b013223042284903811a538a480d3b914c523fe23f848318d923f6253854091f713f489e48f9978a0eac03687730fde039c90880a915da09645a3487386c6098411f91c110e523ae61a8c3901c6293a473d1cb226e0fdc50248df8a3a01f489b487386c6098c13084f3047e21cc0f14843811a055c0a888430a81234623d848318d5231e2d1823e85df507417b82ef056a0064a7148c18aa613942268540917f154c15588b98a6a114245ac1350ee1058e0b18ca49163507409d8019140913ce34c84f2915b055c411c8b9267e3b3c1498efc8e6322d41fb80cc89e70d8c130832109e517d61b190d889e70d8c13181d704c24414069882302ae13cc398835106ae22c411f88ad0a6a0fdc06687390e6a016c0b981370be922b62cd88a106ae0d440a78553117e05cc46384e5115922fe0a78137025e1ff49e594010a824a5c37f48b1829e154c04b820311e618643fe85408e63208c0a7836304c6098488280d30aa61cc41ac88c102fe025c17d82f503ee0334458805b056a22fc32e48c186c61cc42798823029e055c13181d704c250740698553047e166c46088d1115613942288649094617cc3aa48d1829e05b48be8363118f154c45548c186c60d640a7941d01a6154c29a83730a760fdc1fa844d2a3a0c24844865d01e20aac09b817320ee0442398c823029e055c1b1826303ae09840698553069e1c0c458951d0e6208fc184859b115e) (ReplayFast.packedGroup 6 0xd8267ec6551d6133de1288a9299e32c0c6114ce786ba0cc49a58a1699af0fd4a204cc98da2497a24ed1d7093932ae33480d30caa3ae2653c4f70b8a496264dd28909ed28f651e8335142d210e328833522dd0e661cc845d234d121e24391ac8e071b64381834f1085326637b8732992f08e45c7823c992b08e4a48823c8ccf15e43334c7d8b8a431a636c0c9265d199e2bf866698d311dc33f499186962642230c46125751d961cc8764987f0fd430e4b61a0661fbc1d58b60986730fc6198ca70ca22e2a61fd2b9197930ce32a864f17292fa6a20849e93df14ec29e8304932326449364787890627ba268c5e50fde462c26884cf0f0d2f8e193836097bb4ccc93c48c78632231a5e5c5a10b561bba5d9c4590101000e00187a31c4d2e16211824095b7482c8154a6d869619445dc45598ab230fc56d8c9514da038c3a48c9895b72ecc0b78c3e8ab3156453649c78ca23f722accbe9192e0aec5e58bb3192a2f8c64d8559138e2e143288bdd0fde11f4634851d05920b3456d8c9900fa211487b85f3278915665f48c97176632545f18c9b066e3d5489088390ab22e125f4cbe91766038c64a4bf38c7e537a5f4c74519312f8e5d98c9501c61cd464c4bdb861a2eee0a187f897671d1c64c82d902da271a5d7d395161923861a188e0971f00fc0c9495f8f4e0b2c164895e966f1c4c3ec4b278f4e40c2592ce571f6d2c8e765829b1e512c6e7bd8f21040e3eba36ec6a30db92bce14e8fa895d333ec68782891a3d24be4978ed895cb37241038dbc959b38440958d8895873df4727820d1f612ade7d68e4b041a3de2555c37106e611440404a05a53a2814792820f1e15281694e82151fc127de37e852093db024410048fb8a8e23ea4cac00728c5152e2a593f693032604146827b1f45260677082771dbd25be6a28cdb041a34aa4b4c5151241256e37981eb0682453c9324921a0d624824accb0f0686283249bcedf04fa3ba249ac9351dba09ec7c54935852a09f476d492f9c220844773492ba04a15c4a3841fd83fa07ec2b790c0924724645f990be9243514c8b346838c161a0c87e47c38f86248410b92ea924338741058e34923f1be48de9048923b247414882791dbd24769968eca923709f468749198ade15c448bd1bd040124562d592448caf245432b8eec922b09e413d8ed09223073485b490f84de09b42bf8017040124361058ee68fef0fb43fb433f82920c1a0b2c33f02c9241e2419227205523e61e6951891cf120c34048dfa28a4562129c14304a5231e37e91b08e031e2441d915884a71bcc5e741e983d2094a269cf3509a60a4c1488fef10223bd20b2c0c5028605943808d5289a73cd413c8fd8868f0d1c2698aaa917b047c8e448b58c922b0a0e0c1c11e4522c639b835691571fbc819488ba05204548f747c39e4a3dfc1048e50868b164c45587c30c550ce60ff925d03fa05342a042f385e64102192c325111622c419c8345147d22c688e8a2e915f22bc4588f110422388a458c217041638ea457ce6b1e8608247ca482f83fa20bc0ff48ab8b2600bc1bc48a98ce2486a439c873114f0cd419b8a1c90e72e041998a6890871a34399481b8b22071481048058c12091c0f747b38ada4e12398cc8306ee32da396c6b10d551ca628984f68e4b208ca3887408a5b14b42fe470783460ada331c12110360ae232bc2911e5918e600480828bdb292c1938a288ba31bbc65488228b1b010c0c9440b895a102a227c44f0ba235f2279cb3f166e193c5a144d3956e0d244f6446b879e47e20efc1df08d6063a227c40312190afe0e593468457129c256803909e5067e0ab813a831b34a42698d09095612b40c6822b1a5e067c13982771a59067e31c8cc909a634240c6822d19ae08ac29c8537089e0c1a0c6c4d31a120afc86286391992134c68482bf254e33f401381b30392075c6918d39009e16c42c68d33076617b43b38795033e0a7c151818d1a591636269906b1a110afe31c84d31a1234fc32b8663036607240eb8d231a721634370948b1a7216c4664804f1a6600ac1d985d7100220143ca876b033e0afc037466389a6543468446578c72332467e802709a6342425384e909b604ac09d8657036607240eb8d231a72013c2d8858d0dc24a0469990b90752452a32bc639199204ac2698d09094e42ac69984b112b606ec0e38d23164634e231cc4d31a12075431c950d09a634240ea863929fa34fc115828f1a5d18e62698d090a7218e467e84d31a12075425384e709b647849c390ab0ada16ac69c8d331a7e1bbc25886e115d206f49a38d228c7308b4115815e8beb00eca90408587520212296c59f07c1134e145829109a634ba279c1350221134e0ac8cfc889f036467380191a51110e2218d1d041e3422221c215040e34ea20bc4db28e50bee2d9935705ef1ecc32b42d785ae0bdc71a820f1c8d0bde10c82111ee90b5e7288f7f041a3eca0c1c5af005207141da92cb2041017e0b18c468033034c1b1801900be0fbc24295390d1a0bda02fc0d300320e6c279941d0aa60d8c02f81730916506c2b183df11ce014c843947d03aa113c346872f261609841ab8f03062e21cca2184a71155017e0698019073613cca0e855306c605b428e805f08861a7457e90790a5a01f41f2806d21b642a486695210b521c1a036c6cd20d1017e28e88df21f2)) (q (ReplayFast.packedGroup 6 0x10a469e842a8c7320448588639027546965b283ab1859467e5849261169d46268c489548c73004431c519daa0a15728c6c943127e25544b28950a31325444a09159127d117e064845ea02b1ab407d85d102753a6e2368c4c9c4719c47e5445f88da195422f4d3ba176388a63ac67520292d6e0d98e9a93170d745ad4849909234ea235d45f08d51dee3bd898a88e711cc63a4eeb85163baa7c3c58b1f0d45be0929516a09b072c8264f5d884e3d72396c6f90e5934b60bf8d2c9a77216c69d4beb815e2faa1a2c4090689456e8359414a2ab120c8a5514f8c9249fa8a5c67f0cfa172430f81e704ca0902895c33710611f5619b87d4901b2034175509596062f9283bca5d01c631925a6c46d18790d06195834090630d843eac7b5106203548a185250a464f4a3d6c3330f790ef629285230f5a0ef2312c47f08f230ba280c50122a9103e2b692aa81cf02a431280e70faa103a3a9cb4d0ea522ce459909522550bae37982ea9e3f085c78f4d1d866e347202ac05500b241da895c46f2255152e0a1854aa0d70c7c8ad874b02da45bc0ad816d0aca0c7c8ad874b0aae1c543a3873906360c84a3f8497229651fc2168431214e41ac8a7516f93621d1c8b7517da2de26c2818c95501ca273a4c5c98b206145d61698a5aa2df0b4c6305145a28a31928a5cefd188a29448a58c46a2c315bc9684bcb979649123a9c33d26ce2f0a1a0c34306810cf63a9833d145d45761938a2aa2b705b416582cd0e8e1ce44f4831b13460c2c6918952a29f09843e1449788f6189424b4435870a10d28a5c6c301ca4dec5f843418682286a8a4c0df1c05451652e80e5188d3bf677e89449b6f0eac3da8d0884a3092c1288db6a243448470680df1d81448606e80d91ce938068908e3d01ba3802890c0d901be3a726edcddb224144f6056906302ae4b4a89bc42509450dee015837aa24f118c23c8c4a98eb31d46418c9d08ba32b2892c0f504d9448ea65934ea2433fe46ee83b31fe11aae8cd86ab207911ce9938472a1f3391c75280db1f5d407e308901e9553024455450c3846a023486150b389d204ea0d5c1cd0b42018e03181aa93fb42cc6e440638b7627f403190f89c7300e402b904d1c72020a40dc20503fd181e2c5881b0c0e4862859d0b31f5d44767c6930f1cbd444e7f480df1cb944261db92c91035440e1d484a2a20300647f5508d80aa423287ec03928c543e60309112a1d73d947c682471ff93ffe1498ffe91a3120446850e58b5a011c8678259217d3fce00281ac9bb743947f983b51bb543961d783b11bbd438623a847915b143666d78de1041636fa767ceeb1e5609ec7674eeb84f20a4477550c1a1823fea74dc7a7123e0b3c4d94e879d0e082c74d4729894e1ca286acffb1e6e085c72f50c19f1a082c79b50b582a2184c8304e2d9c5a391a859c0dd1d49422e09c813309ed41fe3ed91e904054186a729024a09b00e49ce504ba1120ad2820c0b9272540fe01f8047085d00063cf8000a07316bc2d98f66a0570ea41c842f78b660bdc9aa502582a215027f0c2091fc1407e40386fd067140667f092b1266d40561da8d7c9fc300b48704fdd812220aa7cac3cd21753e2e01a938291ff11e447f41ad8ada06b27c3c67126b13dfe0ea87989edf086c04b882a9ebf0814a354f5d8b4a490a699c2a52385339e1668d3296b70b34845432d99ce2d6c1964f43859a2f9279fcb8701ca2e72792c4491a953c8e10280ba9963186460c4473a65231cc2398c8e994f32c43288ca6996332c43298b9e9e2b3c5406293769e2b294c0648a1a9e2354445764f0b994203946624f07979a03945f24efd935203944d943d781fe14041eb4ef58c223bb6479911504053b6e88c85409493292477694a118c5303e76d8c470652303a524ca59151e0cac5244eed866e0d0c5fc4edb866e0d0c5f84ed7828652ba768c8f321a924360728cc091c327244a780e513c120ce765890d1db1152e379854b1066238275dc20520a21c648248a04999708141304ca78c9e2e32494cccb194d1f961a5833b0caa1f92451c8a31e750d261a489289cff0eac5b94161818a0582230c64f08c139f673e86510c9e2db273ed529189937b61f7937287d30fa46f64435891a10d4a2d47078db61c1a72bd08928b538ee0c582409c6b18f493a9539264645cc38c4e2d9b9203647524e278dc23ec2711cb190481384e319903d247e47726f9cc15224a34223b2c46f0b961d926f8c56520192136287836f109a1c448b34deda4fa0c1a3f6c6710fd936860db90ea92bf2aac96b491f86ba257a17fc2ff123d0dee2c7837a903706fc89140298052206a396c6cb0e591f6e00787da90b7145442d4d7f8082509a32cc48d0cb12176297885c97d702b45f54ac782922b1a6bec1bf27dd35ee27792ac915316bc4544d798db610d26bbd0e307cd35464d2832912a910d627886d5243d0bee21a825105f529ee50f80c914d515362a68a29019229ea6a4c105029534ee31e84931a764dca69fc5530db6549a69dc3f315460dfc2498105244528f61f68a3c97670dc41b98bb2947b11748fd432d947a0cc41968a2a90b7043442d4d39894e42d269bc3e923e534ce16589529a5f0ddc5964d2d83ee07d42c380210db64dba695c32b066e292a694c51d22c1348e19b919e9a3b0cd41958a1899cf0cd46734d09866a) (q (ReplayFast.packedGroup 6 0x18e411f84f7011e07ca118c6fd0db615ec8d981a7074a13dc31c8262843b04140b581df04b903e60b581df16ae041204fc16b03be041428a84a7024234fc36d857d0af619e42e78663057214bc29981a701a603e412e80210d8a08c410e809e8d8b077c082816b02421b6c2e782b904ba069c33c877e8c7313ac34686990b8d173e0b581df020a1b6c2bd85790ada19e40908515094e0ad42e2853326c2097407c82db863234b494141df820a048438383630cf2077c16d807106421dfa16dc121177d077e08282610bb61b6c09081a30e0e145433c810b2a26077c275868d0b8d077e130873705b60d5a082c5bf0db615e42bb867902421454253863912d21b1415b82b50b9e33e494b84f703be0e9408282f5122d04162be857b0a2a129c9578a051eba4d34262870f020a45fa2e7c6db0242129c28a86c5056a0adc2a885551a4a1ea40c781df0bbe176c2e747a9a71a355c9d882f5222d1b1636d85c5034624a4942818e8c731b6c2bc81210a2a129c362863920a22a5c38c94710a62171415a46398f521554362811b0db615ec2bc856d0cf2048431c82b3056a068c1ab8c951a9234b231cc7a90a621b142bd85770ada19e431c81a3054e22dc8e294c68c731ea435c811b0d8a4af436d857d0af615e42bb81210a2a0adc44585db1b76325c17a863891171b6c09082b70f52046c362867926ea32540f2807d00e21dfa3d4c679094e14540908cf90db613dc1d2877f8afa15ec085940b20c64c6a364c6c91f8e3f3c3398fd08d931b2433b86751fa91b267118fc88d8b1b1411a87110efd1b16324863f02361b6c33c81210a2a129c36282290e224d3436491cc8d8b192411b86c50eff192431f811b0db6048428a84a7152e4d3469d86c999f246ac95e46c58cf21c3c36285330216057a362c515094e048469f884f0db615f42bd8cf909ee1504a8983a50136461233cc121021912c652880e318890c761078e82860f083476c84b11ef10b3e1068f76821b145408642c7975e2812086c10d289105360a681f52505095e775828d04ee3b32129c0c5274907a629b8531252e466a08dc74902de095c1638b9d04ae0b1c544816b02361cec66281e904a61d3466041e98e7633144f0811522a21e143d4831d0dfa0d340a4874d060e07a466042c786d60d9c0b58257058e254c283887f02361cec5488a29063a1d34546918b09062b6c32887fb0fea292c3bc88170dfa05248e282cf060a0c1c4fd81f70d8a452a163c36702361cec12b82c70a0e05ac18e835d0e9a2f8443886790d9202d440c918b09a21fbc8d286fd02924714182830704d209ac0fb86c51106128c08a85072316120c3f787f314da1dfc5bf806b22f644fc8b54883a47e079c41f88988d932f842838ba5198e031405a918b120e32943f7806700d6428444591a5191a04f437e91c5060a0c1c13581f7247e1b140f3467997aa19e43648819974222ac65146c98a0e462c3f78a6d059e2ad233cc2cf15e10b1e1ae80b523d9095e33c816b0e76095c3a682c70d861b24169894e8d9333c40628819133e320c61142c785a6278a12bc679058e095c0b5811b063a1bf41a68149060a09ac36482d311c11b2644780b90c9238ea33cc74d06ce05ac071873b0cf250ac282918b0fde450c169918c8cf3046c39d887102d6038c1638257063a0d7437e8149238a0c1418381f70cf21b143648a710172453a364c50523161fec3fa8779102e1b24169893e8d9319448aa46c583160624a6346798e7605ac1698954858f05aca3d816b01c60b44169893a856314543cc92e528c64d3208dc2b1023628ec158811b02d60b4c4a042b182de1cec08d82b10e9a0b1c5468a89152228a42838678858f0b1c158467991be462a158c73b023605ac4a9894f0a0a1d344a886792311046e362811b056205ac39d874d0d8205bc5aa8be7212a263c9458c828d8b046c158816b0d8a05bc5f246c582de1cec4c7928b022a220a08dc6c5056205ac0b7873b023627845ce8cc50d9248543a6852b24de3302362c2b10e761b143a6816f23de23fc4b1878910764564a4746c58d8a046c0b78883829203943a68883194232745c389912429220e37e831d23d21eac9439434856305ac07182b113262f545e890330fde03545ac811522a21cec5f642b18e76038c1ae80b523da141c1588882a3df2e7c5818b628693148c1a44ded890a37b2129c253184933c64c1937b16c523fe6788cc28e031c044b148d191fe2342641d465132314ac4c849aba9de26aa468c8d1190611d464e51e1816652d272bd2771cad1c7606284830e3a47828f6c16b12aa261c45589cc88c3031c2305095a12a3092320c0b90c824c6a441c883194919063209182a12b42545444ed19da2080a76bc54f1dae4e228f3c6771f61457e3a0915f104546f603a92e681f3041407c4e3b9c7646f28f0c48301d11df63be917aa3bb187c4734f0b9e162a2a8edc5450a861562538d43114e1425684a8cc4932b268c0718942916f32541018995262d034606888b6a063114c22a83a1223534ee0228d3a93d340c44f44b8588422e12788cf1113f125564aa80e313d1472605c931b10ae010c11b48ab875622aa8e2c01b001e001c00b91b29107220c5d251bda9fe08f412081f503ee06242c390890e0d46cea7f928ca2ef141c08a9177259946ae2ee86eea34f) (ReplayFast.packedGroup 6 0xc8699886c0836306c43a481730ea2227a18cc0bd17650b5e32482d685b70ebc6f442d78172454a153c7cb112a1164342868f0236024c0068573217e1f0a12dc25b10e106c60b5888f0102154c9dd83730b020dc400d857b002a03343e5835108b21cd4332868f03610a26190809283ff160400d81ff033908f616b823d012508fe78d8f2905123b2a0f9d1db0abd06c62bd80150362035c2c0801b04060c947bb8f59048a3a9a0efc081121621c20cec23f033a024a0d3cf01051a3fba0c7c18f14322d9c19b8b5c831f063c1999378831f293419a8a3e81c30ca48ae4093831e0c6404981f3034e0384194948281c3063c0d3833101c2527c0ef84fb0a860c2c3de41a7831e07cc18582cd1426050c3fc81a683e7063c049831b162e07cc39a8b1483e703840718a02831f0f2415381f305b626b432686d90ca615541cb80e10e6e18e449e835b142204843fa8483102e19fc33e85cd289a187c0c7807d29be21145df86ad01f620940ef46398cc60f260f982a705b60d3ca4489ad241e194c2aa8a130e760f2457f943d158d0b6e362865301c20b6c58481f3004a2ccc81987ef01aa18e2362c66305b70b6c500463992c6069a1adc63901c107ce32982a70aaa03840f98a0314260b6c50086d90e760f24186835b0f72459431cd035206648446a981df08b618e21adcbe313fd0b6e32982da83e7194c15381f3162a1cec1ad41f3854e03840a186c50e760f2419481f28d8b194c153873b07921cdc1668b4a8663194c1cb80e1066224f2329c735054d18e642f8861141247f450342a7872e024c0708973142a194c3f8905f0c722cd42a280e302d62d3c1e4949f03be1b141bb8b2f0e1e209407d82bb16162114153470f8d5a024c38782bb16151c3e87b82a68d8b038427d84b5052a12ca31cc093072e25cc32987ef01aa024c07080250c71198e07180e08ca7024c0709035206648440ef8b3529c22cba31ccb1724ae2c021cbc0e10aae0e5c094c12902e515761868be2872f1cec1cb809314290e5e39d809301c2038c3a48b4e8127024c1cb893d0aba0b4c5094397812605ac1e4855d059a284a049c09303be129c070855701c6157444b8397079205cc6a092f902162cec2a98639162a494426888870a8a2d2c23f8b3310922cb231cc1490dfa439c41a439781c2038c2ae871b06ba02d41cb455d8126077c0708557293e465a1cbcb331156069a198c0e312e10c6618f83c881270c641e480e109f6150c2ae87ef0fe21f4482f83970662024c32980e3066e4504928838b0c9a02f43318b150c72009418d84b5166603ec23c84f28cc7038436889570a3e1bbc3a286630b9e2c4a331c0bd176603842ab80250bf6537c3d9859b0b0e335c57c40938126194e07084fb0a8615743fd87bb06320f2423e89fe8127038427d85430aba1fc482f86ad159603ec2598397066204843f7831907920cdc8a092510716193405e863912ae147c09d8af5017a2ecc0708025029620d49d780350042024c57c8a0b205a4f1a31cc0e101c613ec2a1855d0fde2c542e79249004a2d2c59d8b3313d634ba279c83510424142198c31907920cc407084fb0a861c6c279863901c6467a31cc2db14010cc619b8331140113ce070831907921d1427985cf8a864ed45ee44f381c213ec2a186c124c2284223ed3b51a110e5e070855702e60c66257835d26110b6e1608a1281c351fc16d83c901c22c44507830d01c22c4416d83c902861fe44b042db81c22c440b5896d141e1cec5a4945d05b62d1a070c31912da05ac1e480e105762c1a070c47d072e2cc418c896d12c2038408581df0a8e03ec1ad8b470a3e0f245078735169236dc1d582c9051e1f8c0c788fb09762cac1ba874509b317cc929447d863225b44b0813501c3283c062831912da0d6c5a381210a3e04ec03388350e6a02845a480e107561dca1cbc961141e03141cb835b168e0f240a4831b0dfa1d145a2826108fa25d459c80d328c2194c7538eb10e5e2d2223ecd43051a0a2c67f83891a150e5e50783c9066625821adc2cd07910c66094924f05b725b4165920c85730b741ad4231976a087682384d883bf077ca3f8b3c83bf28340ef8b43043a2c145819221161e1fbc01290330ab1087610e896b05960e5a10ec21d01c62d043a28231054f0b240c74231967e038c5a0851f04621b440ef8b430aae2bec53687ef08fa2ca487a807d108a17cc01293c48463038c5a086d103be2d0c587823102d60f2418687b104ce17fa118c1df16862c3c379895901c62d044b592511eaa17948ed88390fde1c843268745167e13cc23e9539165108760b583c883e70c3412641df81c61cd45a041a791122bfa082c0b911c503e60bf927c813f05ac04f810501f225a412e81a300fa17840f140f981f219e4082809f094e14540908cf90a6235240b581a70a660e7436d857b0af215b416d82a70c724d6c2e385e104c5069e36d857b02421c1c15b81a704ba0c648d940f982d615e4082809f094e14540908cf9073a03e42bd85770afa36ec54d85550e261a741ef90e509820d5c47b8d651a2e0a5c68340f981f2129c28a8121013e4af467c40f9813e1b6c28a86b92355027e2bc8679013e03e410e81df04e600443bf41df843a03e404f816b03be0ac408286db0afa15ec33c81210a2a129c37e8d4904620a9c17a82630c7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81c685486587c6124c901913a9093046c049886904262124685831f01422192434c11b01260c7c05088491a8621969578b0d2716407a424c11b218a2122430c995133d217e42c8acd041a04ac76c48599b1208346de48538dc24002426c20f1eed0b861708fce90930c7c08d92ef25ee21249cb836b0479212608d90ad0012001c85785710ade0c7c977912f0dfa1614138834d27d1161637e811b27410c1e95493fb060e161206bc0d71092083c7138fb690933e0c3708f7c85c3083c7be40018f2a000216bc2e105ad00360068e56907b00348f041e9801a07a241cc00d110503e600680f8816300340584821801a542a3fcc00d236510d600684348f97003489e46ab801a1aaa3dcc00d20950fa600683e88f67003470947a9801a34da3d3c00d1af11dfe00691708cbb003432e4771801a54023a8c00d1af51c5e0068dba8e1f00348c34705801a25da37fc00d298d1b16006948c8d0b00349334663801a42222f4c00d0bd1194e006922e8c97003486b463f801a48fa31cc00d163917e6006919a8b9b003489c4587801a44a22c1c00d1541160600686fe8afb00343b8457b801a418a2b9c00d20dd157e006903c8a1b00342c34021801a008206bc0d71f9d0dc686a8371042a086471245078236498a27ac72f05dd135e1078f7886630cc479444d394fe039465c44cb96463c72254c11b058e024a15ec2bd05a22f0220dc41b1ffe3cda20dc28b051e3d32093c12729be457a093c7411046457c25480f10222408c38284ef029213a427191670836132c093873902e5132e2bf857102361d3432544a9825e208a098c3a90bf1049e411813103fe457c3a080f120461c142719167008a132c828857f09de13a4254810b02924f1c093841b001e2c641fd84d30eaa1a4496e44d3a8361a0c82b44cb801a13bc274805b21ae420401044a990461d0481184e309ea1bbc8af9167008a4144382857f09de13a40858149278e049c20d800f239e2c641fd868320a9123e1a094ad14b9119e147828b1e8910e63d3891f15a50f261e4891b1a3d0f2613c82931ac10e5e28f86ee87170a5449b437388163b6a12dc7c30e2e096c14982951d950dc67a582131ce50dbe1b7829504f63f921b7cf0504fa3bc21b2c29528110d6e95f8e108663395410b8fd68633343426543179dba082470c430f861e3b22180c3011e310c3e76a82111c1d0c067a982111c550b9e68c8d1b0a810b8610b8fd7050e3e9a16bce55050e391213bc2a704ee118c2368c9c854f11bc23d8483191d09de65684791921096e9598f2884af18fc04941ff83fe05640bd8181166d07fe0bf817b03021d040ff81570e2206720c8c31b032105960b2886a84870c346914239863654720ffc17b0302077e12b8ece836308e4502809282cb0c7c0b283650236024c0bf817b140a05ec0c081b083231bf4a8e41658e9a1cec0bf81810602046c0498165032207fc107820704ee233c08d809302fe05ec0c08e1f1e625214212816f03be3cba0ffc8cf11b2160c0bf817b0afa0604332889b0ca23c5c13f8f88832305fc0c08301119e1cec46c85830afa199444d81910ca23e420efc483119506460bf81810602233c46c858302fa15f4332889b0ca23fb41218f6a82cb046c049817f02f60604188816503223cac10582e103631c443a0419182ca046c049831102fe0604180817b05ce134a0b2c11b01260c440bf817b03023e1413c8f0e8177231c04940818ada4b8200fc00d02fe49a200dc8111bae51c200ac31701250036006801f00360054447808102360c7c9cd80bb0e760206040819109ae0592040c19101020dbc97c888f02ca06c442988cd10f6143447441b183220594040884d02de4c720c8c2cd02cb02040d8836f02ca24c40b7843911e1059604081b106de4be442c8165059623c20b2c1b102ca1cec49c4165836202041b792f910b2141c44788d70de621fc1a185e51eaa1fbc41c85610e42116c3268aaa81af1b847eb40818102059406b848f0f95035e06b887082cb064444780d70362059443f886d10ea21a44408abd10f5059644780d70362077c49c893311b607fc0b241df8322223c0ef88e511864db447441df911e07fc0ef82d70126096c4668261861e348a12dc88f0362221c16688d683bf077c19841ff88b61f2a0efd1db0322223c92888c3119207cc8a087ef0c9a0c641c54191911e035c006801f0036005408d831f273602ee0ef811b001a160400d857301760644153864a8323046c0068573047a07fc12d819081af1cdc37b80810aa612a41b98541027a223c39c873b04c2035c16b833081af0d6c06b87cb08b60dc43f780d524ae275446143718362354c590892486b721b443e8875206a1fd440b801f002a006c00681b110fe0b14432808106e612a41b8889508b2193416c91a1107a142443742618e761ce437b80810aa612a41b985410e6e04f44478093072e09841ad439791d2233443d830f0ff2035a1adc73b0126005400f888f003600349cd86f70102154c25483730a820dbc1ad886d10ea21a41878153204a053c9fd871104790d6e39b873b0126005400f888f003600349cd86f706b602042a984a906e6150444781b106de054c812814f01c608f449288d70e220c3c9fd435b836223c447688c3090605960b280d6866306c42338930854f02041b98371054d) (ReplayFast.packedGroup 6 0xd0c0a181eb101a495a2eac6fd0b630c6c19f41bf8b1616c40df85d4909b3aac06c8e4c9063168446d88d904791ca67d5884d1f7515863408f0d0ac11b3e7c18fd704223952329c57707e2194a2efc77f0e5111f62e3850c88570dd41a6d1311539097e4a8834d13ce1ce439a830504be27921a6c71b0bbe26c44a886cf10620d34215847c8d9f26844a885e50fde1b3c1a690350e8e0c122efc749069a254223ec74708fa0c121a6c5df0699206605c8363090d0d364f289b101c60d32367c71b06422764215c42b0e360d34182832113621d1c2efc2cd13c910ae38d832112a2129c38d832103fe177c4d092510bca0d0c2a287ef1a6a272c90889d1137e154c24283ef073614442618aa31bda0dfc82c842b07c22fac02986848bbf129c38d832102921bf44c2834b115634d44e5897513a111f6190847d13ce276481a87ef0756261223ec2cb0bbe11f463182d30e92331a2efc0ff18aa038c3a48cba88fb21ec2a182d3104a45dc356806b00d211f43a48025103111f66308c3721ee2b42190c16b08fa318c0b6830514b202d4367895718862fe42ef854506411b3e92885430a8a179462a8c430fde53849088c3688fb05b423e46cb8d961b3c2fc855f0e3111f6182875508fa2564a4f830d276a30724acc75512b20c1223ec755060a11f44acc5df10630aec360447d8eaa527c23e8305149220c465e8c2b0a86050c4168be3174520c623e8305149220c2190c4790641255e621943118c125561fa858690cb0d5c6644205840a21924a7c20513d925061028fdc924708144fb414d840a248a049c14d01250b1e10282c6927b529c049483d907a024a07cc0f9012519063208092927741f404940b18162024a49cd1c9012524ce5c280929263471404947f98ff2024a08dc11b012524b61029240925708145e547cb8f96024a355c6ab012524a610293ae924b081480f4921840a2aa248fc2052721246e83f809287d30fa404947b38f66024a48ccbf30125245e1028aa6922b081448c42ff840a0bfa488c2051fa5243e1028914921b081449541fd840a07f219cc2050671242e1028910916b22d40494907840a248247fc205121d0bce10282f2905f081441748f7840a4d3a478c205272923b610290b691d308145c948e5840a425a471c205249923868c9809291bf413c04948db840a4a4a46cc2052489235e1028afc919f08148244521840a1482466d12d0125232e8d1809290af215c04948c9840a49721c4c2050711231e10292a48f571eac04948c39e06024a3e3c7c70125191e3238092916f0814841489f840a4bca403c205100d226e10292b691330814a3446c58d8a024a44bc205281d22561029386911f08149c9488ba636024a444c2052135221e10292ee830f08140c3487d840a4a9a415c205215506560ca8092904308148534731840a4292324c2052131191610290728abf157c04946358c6a024a319c633012508d611a8092845f08bc04941898312024a31dc205217d08961128092845b08b404942338466024a114c229012502de05b8092817302e404940b38166024a113c2270125088e11180928437086c04942218442024a10fc21f012507de0fb809283f307e404940ad815a024a2c2c205215d0976102825c83f708140fd425984b2024a100c205040109061208092847708ec04945078c8a024a0c5c18b0125136631d8092846f08dc04944bb840a20aa0fac1f5012512be8d8809286c71924049434d82de0c165438305193a12bc3a4890c860b12bc08d8093060a308c188873b150e330c0a1874919821b0c4ad8b9a860b12bc1828363095e2a1c1828b9b018a0d3439d8cc30dfa052418f892d09764a0c8228975195a19a40698cfc89771bf40a4831f0236024c8df925d097615dc2bf861110421d244c092c30712355c47e44bb823649748df86fd02920c7c04985850a0e1f6c04b83891d4a3354674912316190c16257873b069a1bf40a4831f060a41144ba84ba869b12bc18f86fd069a0cfc39d8cc3150e05245cd834b018a12ec4ba84e909ce4e3c67744bb950e2e6c0628cc3069632ac65644af895e330c25d8735198112ee1668c5a895f12bc4ef82cb18b512be543871b18b60cdc3aa949f173632dc6db83ab051a0a3c3f184b9095e0d74166830d06260b2c1648cc11846024c4ef8aeb0a3e12ec64e84d900fa1cc225dc0b902da316c66183370dfa0c6c28f81ff106a04d407d810902062e6c6db83ab06260b2414787e301262bac26c8649105212e41ba887d116912e625d9255097121f6217948107e6008226cc4af193a151c25d837509b21cc22efc735293e1d1c3a4886f10ea221c2ef887b804a21f22efc51f0242255ca4f8887066e1f542ef80a1206a1fec3bc8157004a04ec033887b108a234407545df863620d401280fb104a1ab488785fb20a221ec87b85df0bd22344251855f0c22409c7208092910f32f463188811745220e1998c4891030ccc43fc4fb0a8621b243ecb951156156243dc36105924ed45734105820a024a43ac7470e9221bc62d949f0e6a315463190351cfe1fba438ce491e3e3eea437c86f02d62962437c47d0e6a0b34546447d88fa2a3a436d3b50f7921ae3bf86ee88fb05b4543871b06ba1d54a4f8a8110d61fec3dd847d144d21ae38d835d02da2a1c3aa9035293e2a02434c18d1a86)) (q (ReplayFast.packedGroup 6 0x108c8de8020867f01949d984a7082614dc25742b599b2350c10c8d5484570734447409d815a0082032c09d0456019401c833f118e10da032c4db09ca0f9411580650a72139c274815f067e23b448585f320ca0c7c3bd82b50ff910de67f82951ab90cfe032853904560a240af422b82f614dc25584a709ca136c021822b07ca46642d085f30c761afc0ac87b30e31027625384ad013a010c0888135013a010c27284db07ca075c8cc409d89ca136c04e83e507c21a6c18ac8db03ae046c131409d80ca14e493d815e80cb139426d806510aa08b497a83e480cb0274032831502350196948803f02f614dc29a84ab09ca136c19f83e507c246642d0863f039a2364112861d230202b4032433f813a139426d8ca907be0c540bd803f095a02b40108073246d0c56448815b0cb102760bd84ad09b6027418a803f27ba23642d0948113410c5604e817b0a6a12ac27284db085e3d7c443803907ca18c431f420d831a33641068d42813b05ec29c8535017210bc14482270c6a08bc44580430a72222c25584a7095a139426d8939022218fc81d401786d60cfc08d8017062a201a00bc33f2676046c19f86110e9a3ccc21b859b0b462c9444d938d0e62053c0b5817f0e160d9c00b8201251e03c404e81e7107e20e4909409d90920a3c1498e20802f001c00b809d11fa0442398d497106a057c29c88f6867f0c7c21b811b06d6256449b887d292e0d9c19f8731130124de08d836b086e0c7c49f843706d60c7c08d92a912b2239420983070ab202a449b494d93ae253407189da926f0a3c14a8e1487170e2c49b827b1f5126c67d782131e411d0641180f10e8110de9488711063e22b20e3c1c7086d0da61b487111361274633a8f81137e3ed24e5cdf71e661c2c20f49bf840e3c9a4d8c36b063e22b44ac436986d60da40d849a1815e0082129c253144a032453c49959d463a7c33a8e9c93270f840ed83de932337e46ef820f1b89203646487231019263e2b788d89313423403f41bd837a3da24c3cf49042a4072032c4e909ca12b4032431d9d1a3a1c10a831c930b43044c2820f042a3c4a4c2cf9d040e3d2a4c1cdab041e36ca18ec31d1d1925de80081c71bc125ce739820d1f3905860b08a7d019228aa4b8c8c905f225b64648521222a07ea391c917000e2eda254c80709511c5e1af8fb88dab1aec54d465990d24a4439144358cb2129c288945b1a7e1b5421a871721f525ae2a2925a85db082417646538ade194a4b4c209203121ae0ff886a92c343444ac495ba62e06c23b6c0dd0ed91fde0de8d3288bb11743fb410585120412457c1ff0bf1088e0be88ae829b41ac38c4093829a088a00ac01501251f0e01f90c284771f0c11d4959a55e08da0c0c1810d4a1432465c57b0a811f9e0ff90668fa73aec46540e788f6039a3e5c0b30f951aae28386aa8f9f068c71c43e9a9fe0fa232dc7e70f9e1f9c3e987e30fae0ddc2a394d901b228f2118c0cb0caa08c22edc65b0bb50906586824092a30eac5bf494b95ca36b2391c18d1a86083c6aa421d8696195410e8722927f08f444f92ae8c47252c311893e80cb0194010491d9a16350c10a8d548887110c0c68d6b0416344a47fc56711fe008a0b1c163174923fe3b68d9a8b7f02cc0c4824082c728ac07281628acf16fc2b345db8742176c91e443186c610c2457c08d00ba0082440c8210a81219e26d90b2909b2fec5fb80e3147d0c5e1488316905b1b441cb47d588824f5221ccb5b08711ebe464842c84f31ebc14982791ac51ebe690827d1a2107ae0f587408edf4a7c43385f520c91db606d8d888b7f03744264567a2923aaa1dec18f091e0d041938197145508fe11f83bd1dbe0a1c77443bd850a2bca1aec3a30af50d0e20583c885db00b40448fe10ede1db43c7879f2042159c0f742eb9d360afe241846f18950ade17888fe84b70aec1668a3a83d705643ec4197832e07ac12d854306160ca427d87bc84b7065c16582b703d60b34144825b057e1cd45cb42bf8b7e1cd44c342b783d60c2c8958289032e07ac194830b05960adc12d8361028620b42a185bf1731096e0a1832904b64d7215bc14306522624457825b8f6a0ef441641eb851241ac15b83050596096c176819702860ca4185898303d60bac39a89e2856f0b2c14482ed04b6065c835830b13061cf41a189e284b70a2415d906b04b60bb40cb830b0e6a2f9c1a18b5484b7096c0cb82dd06ba0d5c39a82ec84b70bb43a2819705ba0bb4194835d0512332420581210da20adc28f8ccb1a8e17141448cc90816048436882b702b605640a9918f057e096a176c2cd05d90bae17587af12c9096e12d891d10420bfc2a08d0d05223402176d06b173a065c0a19486856b0bb415a47ad8072231a0cbc31b032e1cd43d64197832e038c3ea8b65110216fc60f47ad832e0c2c89582cd032e1f541858c2d293e308427d85430f5a2d9a432c7450641065e83581970f6f0b3461241978e8a0aec8358bad0faa147c368835d12a25264613828902a60c2c182946106c2304c3db870d0e26205c37785c9032e2194605840b12e9254683582cd0e6a3092269c4d30ab11f5618d87d4915f53541b047d5a0d61f54165899e8fab0c2c4a882cb06c21f544d28735115d25464a887350666038c5b24951866e0b2c6a848af81c6268a43dc15b115d20369d9842e8687) (q (ReplayFast.packedGroup 6 0x24c9f39093114511ce243918320e10b9e0498fb68503024c424427f9e4209fc7d241dd83fe14320c6c18d0c62005c31986110c5a05449828df70502024c0ee428189ca182c3e18065093906360ab929101260b9c0c6860d0c16183c24c855102a20a0441542e7812606342a88631002e18cc308862d0afe423c6fb81dd999621a20c6c6310c1e18cc305862d0ade06348e588d902a209dc049860f0c22183417381dd275237da0eec09303b9063694884af0c6218b4306860f0ade18cc308847311a205444e582e7040e0632257c0930c6218b4306860f0ade18cc308847311a2359c812449988aa11440a888c088e7024c2a88553093211cc46c93aa88cf4384403847f15b9113e0498ea487931a3c13143bd812200fc44b837d921e537a1b7c0930d52386a1b2c093115a0d92163c093058d0d96049819d29be14841a4435ba9be07ea1a4c0930e310d0e04988ac866314e40a4896c863f024c0d88091119d0c6e28a92cf0ea10c661d49194862f00d4046844e861f026c419430b88321f52180c821276640fc2178091112d0bfe2bc85710bf212ba179c4e123ed0bc600c8ec08527119c79a82931fdd0bae049882285b744744b98219041e38f216bd3c31b610b3e1678de720120ecc80642cf859e37941da900a859f0ec416d42bf8d6a1af428642b78ade247a144c20f1db1035e11e81b1007e231c41880d684f709ec170820f0cee3dea13dd1e71f5d099e7db8fd7041e3e0a0d6c1ad123d08ee11d9291042108ee08d8211113e024c133823b02bd099e10887490e9e046c44f871106d6024c0b5815f27663d7c2648307000a00e44a6885f261638b211fcfab059e3922108c36902360bfc08d82110c220dac0498d3d271a084c19c423b8a7e14cc29c82fd11ed08461b580930362090404888cf0235065e01c8f5e82b7449c62041599ce639c43388e7482a70bac15f830481270a2438a87130126054c0ac815b125e0a54367415382b20b5c04987150e1a1c4c0a982f1047d054e410815b02a62684198854106b6102c5744093863e1c4c18d819701261cdc0fe83430475024e18d819703fa054c386831b032e208420b8159063e1c4c04983430fb2099c15b910f2579065e389871502b2056c0cb831b0422192493d831f20d605cc12e898303920df44588cca842309ec49a821106dd08263a28cca832f065c10442d7863607f213cca290d5e288a133c2f110420bca105d3310a4a0d220aac4a72a9d024e144815b0126055446d871312220e2a0aac71502a905760a487a882ab1c4c0ae815501261f620aec0931cb21c4c13e820882ab024c0ae820b0dd20f2413c81550e1a0c6c440420b8d32055418f92bd0e261c3418d834311010576049871305ae1c3418d88210631024e18f82890126057439b8cca84130c041058209042e3e82049c30b05120574389815b061e0c6c133871501261b3a187c15302b2056c0ae82890dee155438988db0e2a0c6c205854110420c5c18041978526065a185c15902b60a240ae87130636099c38a8093052a24ba133c55508161c544b68364832f0a54187415d8e260574144831b11b6102c0cb823b8fc225b20cbc15d0512236c18d871506ae0ef443d415d863621c438a8713032e057411d890d0511065e1de835710e21c5447881970dda1b9c144836512561b3c14a8ee2832f21c438a826703fe41ac185828906ca1684324890b0cba41740cb884d0c7e1ec48ba8944832f065c67348f190e21c542b7857f04e60024144863b06c921c6144871501260d5c1de88f110e126861988d0d06b70a741ad4365847605741b24833a232080a3f0c357077a1b4e68b82931ae90ee639987e10da50d961b2883284f709ec1dc4983827646a489248cf9aae247425d46bb81222084467902484f70a5413d8e5a8417390c1058e7a8d671c4c487823c87f3051c1fc88fc8633342c18c409f8d7a1ad404f850c8bbf0d64943909c868307fc35986bb0bbe0e94286432786461f841924237846e3bd41204163831e123c193834102c524fe49f8f4505063cb249fc29904fe3f8a49cc28f04fa3e8a49bd051003523b60bd817f0361226e7368e690ce239aa424c9b11c9908c61a58230907f00fc496483986220c4c426482b9bee107c830480795b211e456b47dda1b2260c10a82071b8d0dc634e869506e112c62588c408f67537c43e8834857b0af416482cd05762afa15ec2bd15a60b0455c465988f203ac3bb87f52065189631293ac85e70dcc179463fa0ee317a2c2c1c90b0a3fcc9db428586d6235a140c2850502340c14b8d0e85030a0413f8cfa842733646a182131a1510fe3ee843e8c6b185c30581b089d302e421742859abe344c1428d0489cf506c6089054889f014c0104435824210d4a0544378da2048428f854309f640d43f8905f153a405425a440183aa098a19fc1c904c502c62278cdd19c2100466f406580ca02c49d9828881630cfc0588065094e16b425586e90d7d02c619f8065094e104c0bd8535095a136c273843706c610b405891bd292110de0328047094e104c0bd887d086d139e19f84a700ca104c2488493090a0f3c21186ad008e16b425584ad0d7e1cd427380fb02220c8433480d30c6a13a46714635994e209461944e999a6036467a44e780ca4ecc25384130a72222a21bc82b0a7212b426d815f0fb6) (ReplayFast.packedGroup 6 0x18a60498d048c23024c77045d78126350a2e0c0931a89165e0498d688b1f024c7f4458581263f62264c0931ded12be0498ccc8953024c667415f8126057a243c0931ff1107e0498dde8807024c7d8440181263d5a1edc0931e390f460498fae8793024c7b243a58126397a1c5c0931b150da60498f36867f024c77c4331812636e2185c0931c8d0c260498dc8856f024c67642b581263812151c09306110a7e0498f8c8477024c7ba4201812636fa0e2c0931b39005e0b5811b02921ecc049811b002e227c54c8f5e82d7024c08d836b02d612a41b4416b86d6046c100816b0e9a1d241b5811b038a08ec44f871107150716049823d038a0c04188886105a630347de8c288403024c948815711b2243c2b7894f04ce0a5413941c5812608f40e28201122a18ea139c09304e63b82144cdd3041e36f2139c2891dcd098e5d880e31459086613b8fc901263ebc10c8e4c841308242998330849f0adc4a7424981260ad2104c093069221f40af4201838a231c049893905cd07160498007001200fc021823d040215fc13989808373329c18241a987e6526a082c093020a06e438581a92762256443481c4835306e431e81a88373024c1b48105036206e40ff82090e8a1a341b287090eb60924069831d1e2a0b342a6424981260fbc99282bf1c69082604981b103530da40d441b9841215940dc4209812618f434e81b08373024c1b481b9020a1d541248425041206c2124c09306d206e43aa8105041225620dcc73b012604140dc81b112b221a42aa86f7038b054420f41bd869e51ba0dcc7370353332c0824061874a13dc03085c68307024c148828d1e6d02ae0499545111502960498f3d1ffa400c8848de28107024c6f18ddd1b16180c31440518b9a5012016c0931f660dac049802d00a23782016c093010640140168eb50372398c06f91811ff50146049802d1d6a0f440498083200a0754919402d812606a40dc8e63014a3da4041900501b6014406c8ffb1bc21a3c2008093010640143478e631e76067401680ab04c6076c80081830f161e543fb91c31fd60a7c1518fdb05ea1cbc1a941b98352024c116869a8353332c04980830d1a40120cdc16d04bd02ae0498083200a06cc0dc82630d124002052c093010640149b18de106d60294055868f067e066c75a80d91cc6024c041900526c63784347833f03363ad40268f3b2642400401487910ed60f240d980ad017202cc0ab830b1df650941d483b3281a3fd20cdc0930b822234792819c8157024c041900526c637847fd80df01ba398c4818eb4814b024c1b58083200a1a346654083814a020c05585850e1902ae0498f690e1a024c0cd8de103523fec05580a51ad635b406f80dd1cc63ad40ab8f6f1df63e3c013812b0e25066e04192f50149020e04981a91ff602ac0528d6b1ada06f473181c501be3ecc6f0821b090e075401c805300323e3ca3e80831fd61824044851d026609240f78c7d0f463da43af819a838b024c0de8e6303523fec06d8eb4837b024c052822d1f6506a60498fb3014a06a4142821a8353024c05580a51f1e18b40ea81d7039237848008f692072013c12381a926aa1e6c3ce876b0fd206f47fa858f0766175ca1288531df621f480341bda76602920d4c0930156029411687a10112398a055c09301563ad40d9870d014a06a473180db0c923fea055c0931f66024c0558de1037a44140dd8f68837b024c4bb80ab812606cc05280ab1f6606a61b5825d045902ae04981b3014a35ac6b681a90126398c05281c50e1a06cc1b5825d04363e3c0448ffb0072014c0418f69100a1e943ac81bd20020f547fa802f080602aa0e2c093036602946b58d6d038a06a686387cf0351071604980a50366014c01c808307b606f480040a581263cec25780a5049e06cc0e28de100a6132431682408993024c0d98f8b038640020e2c093038a06dc264424f81263ecc0528285049d121e04985b30b5e121a127c093014a12bc79d824f200244147b485970f2e1e340ba93e705223fd447c8efa8b2f024c25787191e75093e04985971bc23cec014878b0f2a024c308819d0b2e378425791c11ed21c7c12791008c23024c2cb8de1014a12bc79d82850dda087c3c58f8f0002240c7b4459787a212ba2c4c36b0d32098a264cfb3090f40048828f68814b024c25780a51bc20f4604980531e76228c14881ff1df600dc078801f062e06720c1c0931e7605d48ea8ff520024f9c14883d50991029604984af1e7635ac6b68fb30c22060c8828f690b661c542c485990b2e3fd480388a305221a9477d881120da546481180f1008a13041e883c30556121c08880a520b91c6687991008e2b024c6d082a52201060e0498ffb0c9a400481b859103051c4e12393550f361dac304804f00de11a424082f68c23024c79d84af0c9a1c4c308819c8e27025c46494288e1b024c7d946ed812600a40ba90011afe3fd2257c093095e1a6e79d86118522055c77d457985ba42c2257c0931d6a398c257857901260904308869b0d9f076c354c36b04c5184604982410c2219260d9862c8c23024c73185790126090430881cf0c5b0dac83c461181263cec8008e63005a09047b493570f2e1e3414291d48c1b0dac12e457981b23782290c3a92a311326a8c8efa895f024c75a8e6301b63fea24ec59d03011266165825e890f)))) (q (q (ReplayFast.packedGroup 6 0x4a41d384cf0aba22d44d889c3293e320443985ce8abb1d1c267c3a70252090c1668c8c86bb1bf44a6826b0e0e161c26741858ff61eec2ae4129802e1ce40948739116a1c141d381850e6a0b345334185916a038c2aa8735120a1ef463f84a70a2a042c54d809f0cf2544c98c865306ba06123dec3a7116a2dfc19985ce8e0b251c07187351381148e1d3874b0e090d4e00b8352899f157ca6f4243899e090c29187bd12f5148e1d3816d114d133e12183a70f7a133c0cd88a70e0a097a267c5230e8e0e9c3de82430a461b7c45a88a7099e0c4c4c5903512d623ac05d89b69317090c1d388a70f7a194419a87ef1772251a4a7c61f0691210e1b180b92359090e2918243293e090c421816d116a148c38d87450642253c2688c00929f148c38d874506420e9c0b688b526da45043288b5e9087090c0b688b51482253c530903510861fbc532914312ca28724a7d49f0a45210e3a285228487090c4a387bd85960e9a121c843048630144cc894f0f7a22d24a7c7470a45090e12183a690870e9c3a588b522560c341d382cb13311ef67b88b5e8a471ef41d38523180e0c346918a668f7b0b341d34523874e148c45a816d1315148e1d38557129d066e3a5819a899f0cd46f98843099e148c3de421189ca14d46b982111a9d23ae4e086b913750e9e00b89a7074e1cd447543a7802e0e9c52789a7116a009400b8c3b134e293c45a8c2f11562da21d3c017149e269c45a8bef074e30ec9288545016a30ba1d3c01716d2005c5f78a4f134e22d492b80d50fde1cdc1d387351aa630e24d3c017149e05b44d3874b186e1d1c61c873918761b0c6418b68914f22d4453894f293e29845bd88ab004a15624a7c705129d229e45a871b0e0a0c8445385ce92a3038c45a494f802e1c6c3aa486d8a860cd427d886c8e0b253c39b87450e09253e36f8737059a1c1210ec0cb04391c1645a8c8d14ce35044a7870512a21fba382c149120a40d48198c7f0e0a31ba45ac017186a271c00b89bd180630d439a88b514c526f65be801714c6050ca0b8c34937314ec1a448b5916a26c44de48b5916a0b346428c871372028405c8745060a23445be8a6d297d26e618989b8813b02cc04e48b5916a271e1668c84916b321c19b88350e8a527c07d830518f62df44ee83ab0ca2271c82f8773102a0a3c18984b906ea22d463588d12402513a4dccdb716f926c600b81289343005c665494f929e31cc4d0874718ed268600b894f18e605b44dc82d91861253e52f89b1129e005c61889a117fe0b2c4dc936d059a31c4a4f8c769343268463c87351363038c63b49a1804a319c4558b78929f1cd463c494b916221241da894a84eb052413a48c78482253c0d84573830215ca265c8c70532132a0b9c01702e5069e14781a6932305242b9415b802e056c23c8b4c88571ab421542bd802e0af24c7c121023a09c2095c12b02ae184207ec0fd0c21261616d869d0479260e3a292c29303047c865480d86660cdc5d280e32951046e08d880d0e2208f24bbc12f02bd0f760ff800f000e4a842be436b8a7a057a1a8c01706a1084600c845282d70fb46364017802e08441b5816a86cf34f4082416f87ba26220b5c1df03d6055c08dc7110481005e1b3816f002e05ac08d85d512e702444c7881a82d705bc0b545c58bd21dfc1cb42ff826e190c09785c48433127c10c409381260bfa4b7c0931bb509ee049827a919f024c467429381260a4a06bc09301ad099e0498266841b024c106496d81262b0a476c09311d9258604989d0846f024c11b474181261d024a5c0931295084e0498212923b024c48e437181260dc216dc09305b510de049843692b7024c55b4937812624da398c0930e612566049896e8c6b024c31a45df8126177a4a6c093213916fe04985be8887024c221493d812626423eec0930fb924ee04989fc9273024c4c2438981260e22445c093111521a60498868860f024c183423f812608fa365c0930d951ca6049872891bf024c46f401b8126006a093c093024d132e04984ca89e7024c27941a78126069a20dc093083524d6049893c8e4b024c392493381265222320c0930c8124c6049893a925f024c499492b812643aa48fc09312611fe604987f89237024c87c49158126444a488c0931c59243604990909217024c81c48f98126246a47bc093225d0fa604983e891e3024c4f748e181263f9a46dc0932505231e0498b24905f024c41748c18126258211ec0930479174604985d09053024c41448b181262c6a456c0932865228e04988e0912f024c81b47d381261f4a120c0930481215e04988569103024ca4b46478126191a0efc09303bd21f604991fe863b024c18e487b81264e32438c09327612186049902e90bf024c69848538126355a424c0931c6d20ce049895a9063024c954482381262562410c09324511f6e04987da8afb024c2be4573812615ca403c0931c5d20160498f088fc3024c68a47d58126349a3e7c0931cc11f0e0498f668f53024c79c47a1812635c23cec0931fdd1e6e0498e5c8f2f024c7d6479181263d8a3b5c0931fe11d660498eb28e9f024c7fb474d81263ff23a4c0931f691cee0498de28e33024c801471581263992389c0931ed51c360498d6e8ddb024c689469b81263c3a347c0931c411a260498f34833b024c0ce463b812636ba0d8c0930361) (ReplayFast.packedGroup 6 0x2340f08a3b0d3e06c419f888901710cfe0f08331147606c449d9351005a25bc020892d10ba0cfc25784a9278d0cfe201840107a244241ed433186120f4406f830a854b34a40b942018826548486685a906c902964b8882e80031a6434e896f000218349d981e280031a643a5869d0d2a00b4346896f0cde096400083a9014a1d34243890b0b16080402080b9045a477c1a14201879236a41d280d90eb2006448a82a51b421e641b440a58752119c23f846901724c8c5704001814a0cc420f873b1b523e1c4548801080a00041c5821f04010296052871307921f0c7c380df1006201c3c6822d076e2012052c0a5090e037c3e78a2f02ae1ea4148833e814b013c0df880110061e543c6871f0fee0edc052892b0a560da2052c0dd01be0f1c0528019056902962c5822d043e029463a869a878f1e6c116868882df372c72480d91d4d03461a888a10f7101960b781570c52019437487a10bae215414e86ec80cb129c2fe80650dda0a7406887a082df055c0b78b8f0dd20baa0b7ca3b02de1674529816d087105be4f885fd2532055c44780b9016628ec2fb85b702de0f1c91693f920ea20f43a8816d14111d460b9870906350f1e2dc89f10f92294c3848a550b6e1d441e34a5594920f823e4c5630f91294e3aa8a518dee0d220b7c5b70b72422c0b7488f9476183444785c1128206c23a8c75102e5293e2138a4d8e22481a43ec15702a2109c43e85f49313422c4c44a498a3a05ca51dc85114760f6c0ab82910c2121f6388887c948304a45eb8a3c947f06347994a3d87661e5a51dc60d046528e633884028e331cec3a783b30e311e46198879107661f0a26bc79709ae3f0a4b7c3e312de04a2517c60d045a1f3c51787cf29fa0a3470b4a2f851e39e219cc6fd067128ae1d98128916f214c0d8891d116d084e1098822944f1bf41c49178842721ec1098924943b40d43f887d1163e03ec23844f392321d52238c4710ab60ddc35684f292ef047c2bd875112ed286e28f89ef09ed2866654858d0275285605c83630481284ea0d8128942301d4094484581f621140944a0f82ae0902506c0b9047925ee1cd812891374f4409445178a2e04a237fc1f703ea1bfa16fc89b01b23ae2150cdd91bd61cec15082df06be25ea0dcc1b923ca30ca00bc01726c1189600b8624864f005c1934163802e058a2efc0170bbd12c600b84b09073005c41c463f802e18fa505c01716a1213600b884c9413005c5934439802e10e2102c0170409255e00b895682a7005c0a9448f802e123a0c7c017031d0cf600b833c8ea7005c3a94a07802e45d2502c01722f91dee00b877a9407005c8a24a01802e3bf24ffc017181d27f600b8e7c864b005c19249fb802e4da2450c017114101b600b806c80bf005c02f46cd802e1b32414c017105127de00b949493e3005c95e49ef802e4b7a2ffc0170bfd27b600b906893d7005c56748ef802e23ba4f3c0171785279600b8c4693c7005c61e49e1802e29424efc0171889277600b8c4293b7005c62048dd802e23724ecc017189d275e00b8c4c93a3005c62849c7802e2db24e1c01714a5270600b8c4a937b005c62c49bb802e2fd24dbc01718a526d600b8c569367005c4f849af802e2b4a4d4c0171351269e00b89b29333005c4d74997802e26d24c5c01717f525ee00b8ba692f3005c5f84975802e265a4b5c01717ed1d5600b875491eb005c47a4357802e0d5a4adc01716b9254600b8b6a9297005c5b74947802e2dc24a2c01716e5241600b8b5291d7005c4bc48d7802e296a45ac01714ad229e00b8a5890e7005c5174863802e295242fc017147d216600b8a1a9037005c52e47e5802e25121acc01706b11f8600b8c648fab005c5e047bd802e31823c0c01718b91d0600b8b768e1b005c6314707802e317a382c01717f918be00b8bbc8c03005c1518aad04d60d6229fc02100ba257a221c8590766256a15bc8e91045097612e85390a6614fc20e82b7084e18bc9d9833910450ade20e82b72766090220ec25d02a2005c34a825d11ae460a15bc15104bb18f49d9825d033a2324216801704ba235c120425da766097429b85311282041212ec017084e10742118041082e0adc27284ad094e0bec48e844302fe02441b2825d004245cc03a92d885f7129c03290b8856f109c20e84230e9625d42a080172766034c15b83131e2a33cc10a8ce4856f005c9d9885304ba06cc1b284ef0cde1f8442f868d0122206c3008983056e073c43142b78b2e1f5415b82fb0e1915763a2815488bb05140a490b08733117451c8671073114ae00b825d0435149e4a584d587c604a21aac0170ea60d54394443f8dca1dfc2d68740867701f40944231924e0a5447d40cb846214ac065823106761f94293878509aa10fa291caa302510e9e8e581288487079c09a82ea8337005c5ba412983361cdc121812914c9090e0948243074e148c0b684988a4704a4121819b12a21c1a121c7370337090c0cd8c09074e0c34121855d074e066c6048bbb1701066e291819b116a04a412187811915066e0cd812904860e9c2918c8b0e7e0b64644419b8252066c09488b50e0a148c3c0ca6501c61c1e39a8c888e0b04a412185231915133e9438936825304a415d83a6825304a426783a70e6a0b345e3465386661e022aec24314d1133e12183a702520aec5e441298486)) (q (ReplayFast.packedGroup 6 0x806014863d067e000434986910e2218dc265802b050201141008390867f1a4434993b3005200aa16dc895042500ae1f1812905b60cfc0158dce867f0ebc1da8dcc85b70f8c16d8128863b000409490bb2626110a16dcfc71ba20ec47e042a590521d542ee85f8853b00a40fec241047a1ecc0fe42858a22241a0c7c87110d21c2c04741878b4e4c4c799916112d900a60c78029030e268434a898484131084a90420581b20c220dfc9cd181a29cc65188b31925063e491818f0e4600a40c381be831f00a40c3818f037f0dc44d041ad8dd2078a0c7c20900530a140c780291342107446491a68053063c04881ad124200040c38f23112201041428029040906b60c78091122d063e3068285030e0a741528939031e06b40ea833f025242ec0df42a58d2a268214ec60d050a04140eb81d5063a4a440948105030e06b49d981bf837e0002107c423219906b67cd901d041e121a0c7c2db10aa24e20c3c1ad053a061c094848108fe183422d83050c7a107421488c9031e041214ec187025211d423f81ad11a2189439b8ca1170e0a746db8a6e853b061c14e81ad8e9626820c7c1d703aa00040c7893d035a0ec41078f9883f71ecc0fd4187854a116c3068343063a04140c3835b06ca0dec1ef84dd12810dee152845b06860c74082860d030e0d6c275894086cb18342f889a086b7136c2728992830f061c1524343854a116c1a1831d830e0c721a1c2a508b60d0c31e89a086871ebc082433f90aa4ecc1f1433199321d52100c74b08b600041f1804504024b74189815a854b26843a5860d054a18344d0874b02b605cc03e8313000109de13b855702da0c9c50582d904bd0c9e23d846f1926271416c89e2863b18340ea81d707c50c267378d8f1ce20f8c5154307891604a2143c93f0f3a1a24143858485cf142c3be84b485af0c9c05742cf9e2227cc0718ade856b1c8c113429d8626189211fc925015e0d5c11f423b8a3a04a2115c8d7104e269a0e3c7d1114507060e381c11ba1088e2dc85b508ad085e1d984d6842b052415141bf9b86083c0df420587c604a44c381bf042a0b5a0dfc89d202d06b66fc83b12035063e1da83af1bde083c6e040e1859e1352057c0af091e063a057cd1d01c2063a041c43d025100fe2a191ea80573efc1d98fc680531a644d04001807e00a434e802900021a644b74001815e00ac00093b30339000605780290c1a06cc015802d007e19bc46480010d3a1a341b881bf042e06b404141bf8d1e037c31d4001836607240eb8000835b1a6434e868d00021f3c1d283b5031a04a4a179344831b037406f82b480df36a40378758815f00a40578187883a2682095c0910c8903f607e85e10bf103f62b190e90bf102be9d98041125a226401587dd063a037449c8285005102368c1905302bd00ae015803e80df037406c83a4807f2684014402b8d2a00a60c380290056109c2d28a3f1eba0e5428884a703fe1a4451d86930e161c4427f91bd09d6023c3b8403d87ca04a2015c02b12de00a42cd803d0052061c2e085d702a2272a01ec691005100ae014802b0d26061c01483db084a063479985a305ce00fc791803d053a184201fc029030e175c00381be805700a494881868053061c04683070b82175c014802b11221aec20c93c68053061c18385c10bae0cc41158343067e04a43cb802d0806162c184803f011a20fc111888d07fa12440a2874900521ffc10285af0f8a1b7c2e9402b847605e418483430f2e00ac1b68187060e17042eb833104560cfc0948403007e0234476844f009a022c03783fd09221ffc3df875701da0544057820521c610f2037c23b089e022c184804d02f20d0c0c383070b82175c198822b1252055c07e806f036606b2037c187061201341a1879700560c1c2e085d7066208ac19f812b00dd03f6184879700560db420187670ed21d5c3e080fd06f50d0e9d9830686630d0c18383312766100c200802d06120c1c04681870f2e0cfc8788129115a20fc24280d286630cc418343439282061a183c31f030d02360c3893b011a0c1c48e885306850c1e0c392fb060d0d0e25d81b086634bec0c3430b91020d22183d3b312dd0ade1928351047d061e1988187056e175c488811b11d22564418870b228e053c14a861085ef4f1c513887a856f061c488823d012e046c1ad418792220adc11e81870f66090215bc911056e175c2d382f712b20d0c79987111bee0c2c05488e5029e104c183855886871a4c19842f786621a4c989425d892604a20dfc425260a1c2ca11402994721d22000c25d00021a4c34e82f702ae0544014888b0832214c163891d0dfa4092014c0010d3a0bdc12e86930362024446780010d3a1a2c34982f704ba19bc1848403005a00a43898627100900a60d88091005a0f6c01487930ec61fa40df87d307520ecc40591d90e9d0bde000856504ba000434e82f70846124c094833f861228f420142f784ba0004349802d0d161a74337889105ee0ea41848401080608ec3a4858b1af90bde09490bb09361e4438c84330c060c2417b824704750976000869d08b62444184840322b6034c0b9848d0912507452041e18f320902000c00112de24ec1988041011a07840bd825d2176104c96e8511238e35da12ec96f06624a44016866f07fa09741128309080610041e8860704750786000893b0662) (q (ReplayFast.packedGroup 6 0x49c12b870b13e2056c095c5650255056e00082350a2205ec87483e70d560e7c0788021028e23f404c88fe825700ec0b9412782f60d242fc851121d2046e2b2817281af000435c86cb0ddd015620990bb0a2216b40bd8001045e01543a286b90e6a1d1c36582a50ddd015602385ad219e0004117803b082642ec02385ad02f6003412c80d720da0d2437b80550ea9035e000825903ae08b40bd80d701fb1ce40b940d78a221d542be8565237900ee85d804702f6000401d80d7045a22f42be40d7801a011c17d8413217600ec06b94390a2205ec000813b117a13bc08e802101fa027411e40fd8e12421206bc711287102562aa86d709ed01f62d682fb02f6000412b90e5069214c417f85f880ab0d242b280fc8077042c209400d801a00ec20990bb00fa0ac201dc00d026a003401d8bd700e607fc2be805528ee0baa02ac001001a00ec5eb807303fe15f404e84ad0af604cc3e583c507a60f3c03e816d293e2a6c26186b500aa15dc04a875513e24c644c4826f13da0fa204ac16d243a01d40ad82c9059a046a03ac1831da60a2c2644055801a2a6c01d8bd7293e07fc03e809f0579003604a803b00aa43342d4800d29be15c43924055812a003498a803b031e061c83685a923be12f423583c500ea46dc0b980110d6a129c000855100aa05440ef90b121da1b6c15583e880eb000405684a703fe019c03a80210af6035c0b987091196077c384874b0e720ea435c86b5094e03d427b81272a5e1b74904857709ce4ad2093c70903661ae435a84a703fe09bc36d82ab057e18541fa82d70256049a0c3c095001a0d24a6f81970d42061c91d419782ae063e04a800d031e0d24a6f86f90e49063e00681ff0076019c000906d0d6a477c35c815f02e615f4461908f079e0f1429e874b00a6114c0958eee830f00441b7412b84ee0c9c0df84631965049e000900f1be21fb48084095a2d20f1401d85f5001a4c54388851122c6129c04a80d7014b07ac0938c9a812b07fc00086c50a0e144431980a5094e095c06b8d39211a436c33181730aae1ce42bd80ad012a1c2c88f90851046073c33485c70d56157c154860102c60a4a006d315007600040bd85ad05f6104c85d93350a220f140068633045e095c11a822710ae01d406b80a50ef61b1486d86630e161c44465809507ee04ac13b832709321ef2095c91b051e3f32052c6b910d502562be868501321c2c465400d9efe025485d803b0b5a4cd420982fb262a02943cc80750e12035c35c86b502f6023c2bd81730aae1d2c0958613216a14342de800d0ef504ae364825f0596282a06bc55102e502967bf80950826055ca1c4095847a42ec2098511007616b40bd9315000241343cc80750afa41b434289370692537c0fc86f710d61dec014c357055d0006014809503fa00a404a831f014a025439a8029000222540c3834929be04ac06b882d06a9061e3d6800081af02943a38172814b02940488029012a035c467411b95da11b457140d792e602960528095005206c41be8737015e0d5c39440a5812a00a40d880a50dee1acc1a440a58eaa025401481b106fa000444a80a501ae055c2b2827304f60a3401640d7998e1ef461482611519029604a802901ad0256000819700520254109409b8052025416d8000812b34f40008095032e041204ac001006a3c8c014818f032e000601482010002025404d80a5023628fc2cd85a50aca0a0208dc0a5012a00041b340a5812a000401481b10122247404d85510975026e04a8001040200a405283671a7a28fc2d2859b013502960528001005224740d888530606000401481b110a6247419c80a5800200a405286fb0e16231a052c0950002080401482c7222e0294082859b147d029604a8001040200a488b8871020a21a4a1180410137149c89b8a4924090256000802904260902000c029042e0254052809b0aa6085c385800107121cc2000c09501360fbc2a98001042e00a410682f7047d026e0008095042e05ec10080290136159408d87550942061c2d386310efe43d444341878052029611e87b30601026e0008095042e00a404d85390a6602948c1409b842e025404d838902bd026e38590d280031bdc10b8029012a046c1a48001113e057a000c73900021cd40a48838812b085c10080290136169c9898f3311c62564106860f1bee07ec39a8739030e086447f91cb012a05cc067851d27664b6a10cc09b042e00a4100931312b208342d38f331bee07ec39c88e30c1e2fa424f84470e6a061c0a481730a120ada0fdc09b042e00a4100931312b208342d38f331bee02960a4823e8137085c014823d0136025c0fd409b842e080401488ff0aca026c2d085ad0b561464529409b842e00a410088ff0aca08f4052853d013622245f440a5842e00a447f82010aca128c10c839b0aa6092411e881f014a085c01488ff04021594251817b0eaa0a949d98518842f25cc948890f0052099c000829b02ae09ca0c3c31d030d080614e820100520c7c100829d067e0df4014800105121d2c3a283430b4216b417082170b56099c2d685a1000204a41f1828508b60c44189829b12d6262c8e989ba8687236414e433f853a08041de429d84020a720fdc029048207ec11e42819a7a149a100c74b00020c4c19f863d00521a443498201050234f445842818c4a056c1f192dd0729) (ReplayFast.packedGroup 6 0xac60008a9b02164be428a90df0d6a003405c888b0afa423c03882b103bd00fe03390350ff61de41598a4b007e11e48a68b64856707fc81a87fb0ef2019c54a803f08f2511c14ac07300f246d42be426387260acc14a80b50576098a14ac0b5076240d43fd87bb052a03ec4428a4b11062d9214ac3b5076200fc8d4823b052a2c7a1dac3b1007e04842ad823b027500fe000803f076a0b6c180842b01550ed660680e3148500fe07d803f110a303201fc001017200fa1d8c121177e0e721d7c62d061d0e7660f80e314890ace1c9839d05660e7c0908391177e03ec368812103fe1cd41d48b6118410ea63a2802520661fd440b851f163e209435683970b9207ec0f4894f11cd0e7e05a82bb293e1d1439a8bab004a1d4c2e742b3a0661fd440b80b5057628b405a812107221b445df80fb0e8a291441280250b9e1ab41918397056617248ee8936873b0e4c05a82bb073a28b40908391177e055c07d8a45007e290a1cec3930e6a02d4a4f8745004a0e7409083910da20e7c4ff85cf0ab10e7e16d801b13f50e763a28025293e02d415d87530b9e2eaa05ac55710be21341ce89790e6a02d21cec557109a217c39a87051156256a1c9c393004a0e743a289a2873b0b344ba439b8e9600921c9c17312ea1ce44d2839313360c744ce946112850e4e1c9874713450e4e2ab80e512850e4628f91a8871f061c27b438d8a72057a1c4c745004900fe412803f0d5a0dd41824387817240aa1c2c73d00490e0e39b8024846308c439a87b712d50e0613b897b05110d8612c8024846308c44cf82cb12d508c65238c2712d651641c08c250a3e527c4328c1b28c2304c2a982bb175a048436889fb081613dc4bd823107562d8a118c00112d61ed43f1823106c2302c147828d01720b6c1f7896709710e06166896a86ff25ec22b437d82a625ec094437b82524fe4142437192f6114a00bc01714350dbe17a86fe86cf245c467436582a220aa1b1c4fd0cb50d6e00084f286ab3e5c26a427f84fe0f42028c14500a1007600e843e868705f429f433f83fe171219cc5a50edd0c862f688d6811b0b6c046403f89f600fa18fc6fb07f1083e020820e861f000450a42fd85fa0c3a127c24f0449024e0008092863b000440c4313800210c2188c00112310c1600088de86070b6c216430180021f1a17fc0010abd02ee00080ba85ef00043d5401580020052179c00112690b86000863285b700041b142578002095a163c0010a0d0ade1d484a0855f0ea41c642a987520e4a152c3a9071d0a761d485fc82530f9c094428987be04a2142c3e102510a061c3812884f712140944277891a04a2139c3cd0251099e1e7812884c30dfc094425f870604a2124c3c3025108fe1e08128844f17c4094407b80f604a210ec5e1025108662ec8128842f0e140944213870204a2106c5e3025108062f5812883fb177409441fb8bce04a20e6c3d5025106fe1e58128832f0f64094407380e604a203cc0790251063e2888128830f0e7c0944163873a04a20a9c51b025103f600086ca804b009407e8163030e097c0c787ef02a6155c38687470f7a1b0c4a28a0b0002206410e89d6831f1c3412f811501aa063a012c16d0049054e00083052052478c4ee845b1086054a0c7d1511289061e0c383210931061e39c802502e5060e2ab817282c7058c39a886f151a0b4c12f41638642097c16588a6825724cc10a834f2045049e09a857c8247048ca9740f38be604a2077c46328d9032e32a80ca81af00041b18a50811f12440944025804a21d404787bc804b0c8439a886f060a0b3406b802517422f6c61440d7864221bc4ab8305059a328c81987ef01aa035c61492571741035e65190330ff61eec3f780d517420ccc4b183610d822b249da8cba811f0c14071886e810f021c6c680db1b3d021e06e80df1c0d015675b8e6701b2379a01dc0010bf2157c1a440298076104c85d85110b5a0bec0bd800101ae0f0c04387990d6a1ae42f885e1039a157c28688af13e203bc112808f09ee03cc02a853d22321874395802880ab05ec85d80d7010e1e642f881cd0bc2000420986b50abe16b428686b9115e03bc112803b00aa0f0c047851105f627c427b80f30c2630fc093812b04de0ee44fb81830aae058c193947482570abc3bd4127882642ec28883c305f627c445084f681e7052446d910b1559023e2d688af05f627c4047804702f6198c3bd40ef8826021c35c90bb01ae1e642f885ad02f600042f089f1115e1ad42af8f9500aa011c17d800d047a23fc84280f91da203bc02d80f3004103be20980870d7242ec06b87990be216b40bd80010bc227c445786b500aa157c11e80f90a1a186c1b982fb039a0f0c01d851109ee00a436c877a805300a4976408781ae3e5402a803b008e16b485d817b001a00043cc92390bc217e41a48633046a23fc043865d0ef5021e0238799247242ec2f885ad082605ec2f089f10bf250e428882fb20ea021c07780210132232a06bc17b0b5a104c02390bb0a22035c02a803b05f6003409387990e2204ac87482bf0a220f9c27591bd030e15ec30941878d3e1b240c1c4991409049e0bd85ad0826011c85d851101ae0154006812705e6060c1a485f90b860794867418382f6000431982570b06056e2b28754824f104c02385ad287205ec85d851101ae015401d800d0002))))) (q (q (q (ReplayFast.packedGroup 6 0x102a00dc0010d4a0414886853300360dbc0fb928711f1006e16d8001003501660ae817105b607fc11881cd00c240fc21781a128c6098411f82670a6603dc8dd90b121da01643254061846207340b885ab02ba097413d86a50aca07fc297841507e20fcc2868163012a1cd437286e90cd213dc01e85c700c2263c01c81cb00fd02563aa91bb012a4b942628663250d06860e681710b561c240ae825d0d4a159416d800103fe40fc217854128c608fc139826709da06840e4821b26b61d6c23e41a18d4a0b6c00081ff047a07940ca8173111617340d09286839b0b6c29a82fb085d05760ae845d02e105760b8800102ba1484445415d8aca0b6c000815d09d2070e1f782b682bb05c4000869d02ba14d4323855c82bb1a2c34e86970e8a05c435282db000207fc05c80ab09d20c3c4048811250e14bc8dd85ab29fa1a14449815c836b12f425f80aa8037006c445417185b605c20bec15304ba1d520b8c937060105a697292cf0339037e343803c811701e404540dd92f653da06dc21f045a041204dc51712f60dea048c0372085022e0398020810f19bc354406381e60e5a019c11f071d00be22d8025090211bc23d837f005e018c35489a105da087c11681710066021c0e8808b1d1e0a440ab8e80811719cc75082471d2d00ce012846f08f6116c240837f005e018c4d08171045a087c17686a901ba00cc04580910ce619d41258f9e812337f433b8dfa81170744128873b051636d2031c02508de116c240837f005e11ec03180dd0066375433986751ba6374469e808b049636f2031c02508de116c240837f005e11ec0438eb1089e33ac67486731d5e34f42cd8e99011619441238a9302fa16ec0d580631d0a06cc07982070b2a3aa4213805f0b020d92045cb83013602e2043c02f004a021c33986751d5a0bb47614087805e009476286771d620bb47634033805e116c012848106fe11ec0438033011602147e88d3d10fa3f1404888511e4e25840e1859481233f140d98001046a1654793408b804a116c55282ed112e022c33b828b1e9d022e1458f5080671b3c012848108de11ec01981cd08b6022c04880db112a0d9a06dc1cd1f8a0894793859503662b040da8f60811735646ad8f81036206ac0ec8f61048a037a019c1cd1a7a0bb43a48fc51f02022c06d82351e4e16542cc803303660de456087bf1ec21e7c12281ed061a271a06dc749112a26fa043c02f08b60094240837f08f611bc3398675010e34f40b4833b05da0b540e980f319ee036a176c9a104650b5669e8f7d04960b6c5c141699a7a0dfc354885102d221247be824b02e302e45c141699a7a0dfc5608cf704622e0a043c37f010e1aa404281cd01be2b040b440df9706055c0a892c5208222dc055408786fe0cec043808503a603cc0b480db9722271c16c897e810f06cc4d081cf03b6087c7b983c11f3d00be22d8025090211bc23d848301be021c01780db05da19cc33a81711cee1b3c728417186fe0e2c3548e4f19b2336c2cd806302e2271c5c68aaf02da0b54311438b83660f1472781cd03b2392c1c58e1c878b06cc4d081cf0442076c7198e3f078316cc88342ed81b61c5472986a903aa0a2c714402f88b6009406f808708f600bc7068eb10d5226840ea81b303b63a3c76286770b223b1c4b48221132900be01280df010e19cc33a802f1d863abc044c1db0b1100be012867508b6120406f808708f60bb43548ead19d233ac2cd80631d22000470181cd1d5200bc1e08e85056a3a643048089048e42f21e0c1b50b290bb60d982ed1d5a07340ec8ea91d0a0e2e000859485db06cc01289a1039e075411081db132a3a2c70482ed1d29037e012845b031a037c06e8567224226843398e0b045e0a2c6ff4087804a07141c58673010e036c3b68d91134208bc1458d84810f009433a867308f6366c6c18da51b461aa44d08221045e07440d980871b2a365c176c24705d90e2e6c980db1b4d07161c580db0389021e6c380db1b3101560438054823b047c08e42c5800209640128481043a03cc100847b090608b410f823302a2222c1e0817313b6327c11d82c523522f321e0c88b004a05b41e043c391fa0fd415f43c18aa2077c175849d02aa22bc3098c3f064d0ef68c8918f023b047404e43b982c604a21dbc2dd12610ed6008805b12ba09b21d8c5d5002d0e7e49980168727061c8468128866b089c012431d842a098e1718016816b26b400b40858d921a7c01240598da243fc8b7403f810a25eca3e807f08a614d48464017802e1d1c01f8059016908c600080b8802f26c400b40b58e7208c201fc03f13160b4c00b403f80b202d413188d311aa08c400b874b004a292c695843b182e0c74606847b16ca0eac32980c50ee620543c48af7107600fa131c2d9002d049e144800d025102d600b82d91859016600b85571361015e31c8450807f194419a872105aa1bc416c8c150cfe19f4363858b0ad6455a00bc393002e05b4118403584c244d200bc39304c6005c1cf803e802f0e4c131803f0da200d402b805920ba1ff400b40358726098c0ff8127076204d401a857b0142019c000888b016a19641648ac4876304d4093803f0da207fc28f85d121fa077c85880090af90e7609a838c824f0cec908847f0ff61de40ff806701d6028403bc07700e2049a159c10b02bd00fe0ff803f073a) (ReplayFast.packedGroup 6 0x20ca088c10500c200a43498240820b1a7403040d78052034406b819c81fb0acc0b940f780c200a434e892e80c3159403040db80820e1a06bc2a5055e001c9b240d1808202e415240bb815e0d5c14340b78b5202ae007902a812b08741dc40938aaa213c0a482f91219023e00881070af902363bf8062810b09dc012407f877613341df407d869e005a014c00f005101ee9e3801680ef43fc0664061801e440a028d10301e61d52023cf7b07a23e944c88262806b003c0f9401b8e5a45b43aa400f801e08c400d8745006a0b6c18189b9011a103a01ac00f05b607fc023809301760bdc01d86fb21a64b142d680351065011e00d800f0002011c11883130a421902023c01b0002014411386990172011a028c01b0e8a003c16d800100c2096401a83130606098412f82130a6a14bc1f883f303020774351864100a21f9c088823b072501460ff801100a210e2030c01b0e6e003c16d8001010a0184466866c80c3006c00782db130609849124047801e0b6c0f08312806b000406d401b801e000405c82db2306222c21689b90626148400d823b0a2e05ca00dc2db001e000405c8313085a26e48c1888b0a4214d400d808d0b521afc35189f1008a48c427b8249081e00d439c847307e646b40c380cf03fe17349f88025005e056402380599d823af43388ebe808f03640b086230a9a37d416c89fc806b000416d800f0172460c44581ff085a0fcc4dc83130a4214d400d808d0b521afc35189f1008a48c427b818700c1006e00782db000207fc05c842d0626460c04685350a5e0fc44dc888b0b0e1bac37280450a42058c91884f6801f046c007801b0b560164023803504761454154403583fe000405c801b00b21e6403b8047006a01b64408977027500d60ff80010172006c02c879900ee10541ba800f0b5600d410d84c10a4209ec12e823f04e6190c0a7934500f5016600080b90036073400785ab006a086c16d81ff09d202ac404852f07de53f42b2811b25f204dc09a85cd00b21a8c37286be80b3260401981e50d2e0ada00dc001017200d400d82db03fe0c3c02c84e90156202434e856507de0adc297853511e623c40b9806d026e00cc2e64059801e0164290808f02e6003c02c852104f60c3c000862d01a6099c2d484c104e608fc12c841506ea078c0a7807b806a09ec8dc808f01f6009400080b9001e006c22d82db03fe1c2403d87350e5a1b940dc807f0b9a07d416b85ff06ae01f203fc1a522de03e41a9875300fb0b7c150407b82aa27c484293c71da10166000830f0c5a096405c800f006a07fc3ed888111f215940b9807700b215f44bb9191177e4b0a02cc415000a216c12f80cd25860adc0d6839128a9003e01a800f075e02ec12787990609003e2b282db05ee14c429b80bb11ee26e406b81ff012600d400080b9060213a4022803900b21d5434e86970482191c03e803b1da2003c821877b0346079202cc059153605ca02cc1ff01260bdc37d85e90e8a00e418082db137200042748045017214c429b88f701ae02ec01a82a90ada446c15b8ed1183211641ee84f1072d00e618082db13720004274804505ee035c0ff825d02fa098411f821314a648c407e90a8806b0b6c0008105006a00e402c89b9207e01ec0c582a909d101ee16d810500b226e4000807e80b3041416d800100b253f43cc80aa80b3159408285ab007200d40008189055202e416d8001047a09640e1842e80730b6c0008039036a00e4289850f05b6000406b87550d3a283201cc10505b6000401c80d705ee459c37d84230b5a1e6411e825903ae21ac0ad403985b605a408d810528c600040ff80b900ee1c244bb8bbe806b097401c818f04c2459c082852329fa0b6c01a84a7000207fc38489f1017206a4342823d030e28440eb803c80730974047803902a6016406b875480b300e40df81530476023c0be81ff020a16ac20785f905b6000405591af012900e600d80390dfa085201cc08f04ba041401c804300f616ac38480590aaa1cd435f81550d4648c427b8187012b04142d5873502aa15540ff81a900c317340b94059811e09ec12e807b0e120b6c0ff875500c200e4082808f04f6097403d94fd0e121d5437282db105200040b1805880f7041416d800103fe024c06b82f713721d5403d807f8f3213a203dc6fb000207fc0c585e910d500e6180825d020a0b6c0008039016e0624354823c807307fc01c92c3020a16ac12e808f0eaa160c0aa86bf13e21c2413d801b28c601ec0e486670e6606a4068407b85b6000450640398e12097413d82db03fe1cd401c80618b0e19a43ad40398dd204140b18061008e00e401e406182c61ba4372873504f6041416d800128c6016650681c926a6171a00dc15d04ba09ec0b886a50aca0b6c000801b09b61374270817d02a6063c0df86bf237604140ca8059085e14f4768808105ea48aa02cc17102ba006c0a9818f2376041426e84db0e120bf4aa4401b800202e400d800102e21a9402c8105032a057412e82db048210bc1f8807f01ea018487682ad0d5201ec0f1821d093901fe16d801b085e0fc429e852f0a6a01642b2810502e2057412e827b000207fc03f84f102c6161c3aa88f30a7a14bc29a82f5075a48aa03fc4f713ee4a1c445406183fe03d433190ec8037016408281710e120574000825f0b52105400d904506de)) (q (ReplayFast.packedGroup 6 0x32a06bc00f07363c1a065c39b05763d0a012c08501ae09745ed8025042601f410780d3213d009600780d704ba0e6c10a84d3010a04840ff8f0b101a032c1d58db70fc60b3414684b9193e32bc1ba88fb0476009212ec00f07363cfa0a5c00106c209442df81ff073612dc2be809d02962f6c1514215824207fc1588bbe81af02141cd82cd151102161cd808507120ada04bc00f0672035a042c097010a0e240cd41c387364be4085800901df00a403a4085812e021407781c3206622ac3f780d512c61f541c289e68387003c1c489de81df003c04b808503fe048407781c313be0e144f2810d019609744f141c3801e021404b80ef25f20dd428a81ff0736151481988ab0fde1fc406a87d124ae052407e80a1259e536412e89d9070a2742077c38301de22ac1c487e081df003c2ac89df206a0e143f783ab13c9025e0718085801e0e6c0b289e110b20b7c2a284790fde1fc43f987d720be1fac1c183891036235c07784950d8614144e1814904da06a435686e30b92021443192f90216145407e831b001a04ea042d44b0ab60b52012c55304ee02144bd8025012e070c10a82d685bf003c81989e085bb0e6c0b942db8196066a07fc37701fe0b9a16bd2470a190b561ba823b04ed0b3e00788a4856f0aa445a42b39386038c4ec42ad818e500a154c00f13b603943c042a3801e0e0c1c48f3f038b003c0718b8927322e920c6c8d70f02003c25893990c7d01be037818d03890a8628b8288823719bc08d40f78cde03da06bc2dd01ad01463378050853b19bc18a42918cde0cc200dc66f00350a1e337910284f719bc24f412b85ba0ed2017c66f005d005e0958016841b19bc14e4025841a009213bc38100490196337806484e711c400b40af85ba02ba137ca1d002d09b61ad801684d719bc52942698ae6005a133c35d002d06f60de801684c70b741b9423785ba08da040c66f010109862ef801684bf253400b425d886a009212cc5db0049048e091801684af2a7c00b42558b62005a128c2570049093e33784f4849719bc12a41918322005a00ac015002d091616e872481f303e400b42438cde40c211fc91f002d08f63fc801684730b7419e423185ba44920d5c66f0355089e16e8cb084330b744ff42158f4e0092109c02505d2005a107c0170e060092104c2dd0641081e33790c8840719bc17741f985ba0c920fbc2dd13f507d616e840a83e719bc29641ed85ba4d420f3c5fb002d0796337882883c719bc4fb41e185ba27ba0ebc239002d074ea6f8016839b2b2400b41cb9186005a0a5c14b002d072638780168387487401241c19082005a0dfc835002d06e616e8846836b208400b41ad8cde352a0d4c6fd002d069634c8024834717bc01241a18cde19920cac6910049062615180168293052400b418185ea005a0bfc26b002d05f616e826e82e309a400b41698cde1d520adc2dd06ad055616e8350826307640ed824082374a5c098404983120122088c1f7002d041628b828481ef1dfc2db85f6818f07d400b40bb81b603f205cce9301b238c204bc2190049016e253805b068243fc94b85830cba1b72049c50f0a2a05ca031d0b5033a024c42340618aca002201cca7b018a031c5c1401d82162efc08e806c801301840048029037e099c0b98a9b021646a400e82b3118605141a8832521da195a00ec1ff023a2efa004c06104e6099c014800900c609640f34009803a00e405c80a102b60024088806108b60dd478891db03e61fc43fd87d10ef20b3c82d809713ea09dc529409781c6513c55a401d82b600e404b80ad001200a400e86a90fa500760b98039041e15d408e8061012e09cc0ad882d0ae215bc088823f037e00a40aa873d208a09c41a383590da6007427b409782e6056c03082730052018c12c824280c700e4107857502b60024030826702e6055c1de8a5280730024030823f00520674031809704f6433408d8005000e033422c86170071025e004815b012e14c41a4409780c6041424f84150012056c0148169033a23dc2a086190071018e014800904821a7403082130ade00a4004819d093e154c0318881071a230c77640638052002412086a9033a0184139826700c6025c45f40638ae200a400482410d5206740bf815b00c208fc133806303ea05cc08185cd017645bc138406380c2084c24f802900120904354815b00c500e60148009033a00e494f90cd000e03da01cc06102b600e20b4c5370691056e0ad8029001216a4107819d020a018411f861703f2003c24f90cd21de475a0adc029001216a4107819d02b616a4101800702bb003c866415b906a0566007906c81770024014834929be1bdc05d406384f608fc0ce88f308b219ac00390cd05de294c395806302e505560048029020a16a43ec869d141d04160048029041e1a741204009801216942108157149900260048173084202340af81470e222a5c0668005041102360859442801305cc2d2806102aa09dc210823f02b21c2c38881050aa6099c0df802915360824a21811b0016002441a8459046e1aa404691a90eaa09b400d863882b3182c8eb41558842095c24f411b8a7a4a7c107815e82231924014806104ce09cc0e04105894e4a7c1c640f79186080a030c06101ee0414088811b01b616a4188411b8052090446185a50631044608280610052044406d856f09b2) (q (ReplayFast.packedGroup 6 0x3e2ab8349024a187c28f910f0b920d9a004c0150dee1cd40048a9b069209c401a803f0c3e13ec3f7836701aa1b8412e9257005d002600a86f70aaa07fc2ab80010d5a1c4401f84a7013e4be41798679097a4c6418f80ab001200a44bd8187019a092401c800f00b100fe39a812103fe0054138835b006a129427d8825069a1fbc3f887fb0fea03ec06a8779102e035c326803f047604ec0338294807f155c00a8287049a02841b5803f01d202f422a8038807f019c06c8687118a114412e803f0632070a126c015117603ac05e803900ce519a06bc031000200540d1834f0b26035c1bc87ff032a03a412e80c5005d035e2a487c5101e18ac37a86050eba050c06b411b90fe09c207bc1430652093200ec11b0039018e07b801c801f003c0314039801e00e2046c00f0119014600e800f00a10e160078ef2853b0a7400e42918522007200dc01b00390a1e0078287003909ee00e800f04f505ae0b5801c854b003c15242af801e0aba02cc0590039049e0078126841b083400e437b801e0dea006c00f0019026e007809a8707003c9fc406580ca0072135c26b00390e061cc801c8103020400e4373801e12c21b7c70100390d9e2b0801c849f093c00e43618e3a00721aecc8300390d6e00791da86af118400e4353801e3c2a121c24300390d4600789e8869f467400e434791ce0072073c0e700390d06232801c867b125c00e4339801e280a19ac00f14010cc600790b4835706ac00e4087810e0072193cca7003908660078218864b152c00e4321801e418218dd1a100390c663b2801c862b31a400e43138f0e0072188c4d10039080e101801c849b093400e430fa8c200720f2c1e50039078e0f1801c860b003ca21430388760072180d2a300390bf65e7801c85f72ea400e41cd801e073217cd52d00390bde007952085eb13e400e42ef906e0072176d1f500390bae935801c85d3003c94f42e792ca007216fd27900390b76007885c835b06b400e42d9a692007216bc65100390b56327801c858b003c5e942c38c42007215ec00f07f50ac60078a74854f003c4f242a3801e2722140c00f193d09f60078ca084ef003c5184271801e1562136c00f13c109760078a7284b3003c5374251801e2732125c00f1319088e0078bd0842b003c4ef4213801e276a107c4770039081e23d801c83e7120c00e41c5801e323a0e1c00f14d5069633d801c834719f400e41a1890200720cac5cb0039062e00789a882d3003c4e7414b801e2522098c67f003904960b4801c820b1a0400e40f5801e25f2065c00f170d017e0078950807f003c50f402f801e2e2200ac001003a003c23d8483002a05b40178bcd003a003c23d848302da0aec4ed401582e60074007803f005e005423d873f17a2277c16189cc807f0074007848308f600fc06589da807f1ce400a402f802a1ce4007801d002a120c23d8735193e240400e800f09020a9c4bd845b02e608ec98c833b23520424253837a802b003c00e848108f6052c0b68747005e25ec00a88dd10960b64489401580be03d4843800f003a116c240814b0a2e049c01f805f02621c4400a40f5801e0074240845b0296145c093803f043a05b43a3802f06e20fd403b837e80bf0074007845b0902052c28b8127007e08740b68747005e017c1b8837f07ea068202fc01d001e120422d814b020a00a428b8127007e080410e816d0e8e00bc02f83a700ee15fc17086350c2e00ec0ce906d058901de0d0801c80bf0074007848108b6052c28b8127007e080410e816d0e8e00bc2a8853507ea0fdc28680cd21fe1a8c00a403f801e007422d84810a2e049c0b68747005e1544125803f03e6437410380f7044611341d3403f803a120422d803f016600dc1b583a70b6a068201fc01d0902116c01f947d01ee0dc42ce859b137100be007832700390056007801d02961d1c23d805f02da0054017800f13522784a2e89de805f003c16682cb13990056007801d08b6120428b81270e8e05b42a881d3058e062c01d85b5002a14d41d38326802b00742da85b703524a5c00a80f5265609c411f8125019a00ba00ac01d002a01dc017418b8e8e05b40f3877a829700740078483090211ec22d82a713b625ec0a5812702d203cc1648adc82970074007847b0906276c24081530476327c065c2d9139102160c784c4804b03341b8401d85ba00941c480cb010a0e0c00e82cd15222a0c4368a2881af003c1668a72803b00040ff92f90a2a070c158847f05020072065c08503fe0e0c1c480cb0562035c5ed81c481af0004085851503fe072c967801c8197003c1cd8389010a0e0c4068d3523b6032c356814b001e0b3415d82bd17a22f6406b8bde8297003c8ed80cb0d5a0e240c59251059a0b240a5855911562e5a0a5c00f071240d4412886d0fe203ec5c48ab50fa2052c139823a8317003c8ed80cb0d5a0e6c1c48383101a34d4007805f059a0b2465a8cbf15e2035e2ad834d04760cd41ba827681970e6c1c48383101a34d4128800103fe09b41a492510df20b3415d82c9048a32d45f68af1031609642fc4025801e0b74042839b004a1ab454d80cb01ae06541c1826d1e160c3413e87b0832b048428f882d034606940ca8a19141e0baa06bc6ad1536032c007839b07060e241368f0b1606035a065c39b14fe1abc1c48a88804b0b740428389004a) (ReplayFast.packedGroup 6 0x27c4778107039a01f405a89b5036a0e7c11f865f0cc22c840bf817101f21fc417f905f04d61ab424e85a911f6140408784d4821b002400d87e101ba1bdc00080390552083c2a2809f11de041c030810d0292073403e80b5136a06d411f865f0cc211042228b2102fe05c420b87f105fe417c13586ad093a23ec280803d021f022c4d3410d801203740008061033600e4154820f01064be44da84fb2141027e00487d5007203741548545013d037600d87390fc1027e189819a8073235c01c8a070fc900e608680010036206c0b28107058221cc01c88631536042c97c86790d6a1af404f8085016e18e406e40398012043415b82c110e6083c17c8039108a474a083c107021b155c00d87390671041e15b8009056640cc3f787d702d621649dc819a810700242a281688073235c16889b2806b0a1c01a401b800200e4041810f04721c6c15c816d024a527c083811500c2006c37386e500b204d40d388e08037045438d803902da0494087810d010604a40fd801a8253045401c871b02da0494000810f021a020c1cb80590d6204d419d90fd02fa077a00dc1ff02da1ba40fe803b003612ac118809a822b002401c871b02da0494a4f81070a8e0434094897b0aa6020c0878239057208ec00a8d73024e1b9c0fe80f3211606bc08a911103763db2094c00900721c6c0b68125293e041c2a381630295043e0048039021a043ca4f81070a8e058c0a5897b0251058e004803902da020c19280ff1169052e01c816d0106270492889c282531c6c0418039021a043c09486d1024207fc11d816d002a42a4077814b09ee026c2cb81270dd20a3c6c0414b8da2048425684ab007615e40fb41298da204840ff823b02da058c0fe8001024e016404d813500e607d43e5838c821f002401c816d002a020c38d810e821b002401c816d002a020c38d810d021f063415b86c30a0a151405792c6821b00e4087812102524be408686d5015504a600480390e3605b400a82870002020c083807706ee04a4057900882531c6c0ad8082822b00e40b6808313d649444d9410f80121c6c01c816d002a0a1c0008083057208e4a4f810706ee402403bc0d100ed041e0b68083136e0c4443140ff801215141f682ec81df0b1c35b834881370a1c44d827a812b060c0344083801200e40c8809500021c6c103809b128e2164819820b27721fbc482819b0fae048401786d106ae252c4e3826f1136020c25680fb07220e34056808a8137002401c8207012a000404d82b7116a527c5e2836f06960eac18189b700ce18bc3f1881513820e4417580fb0b92249c02c837c8137002401c82d7040e0254000871b0a8a40cc17d88ab08be1fd443989c3102e00bc17581a310c61724161826f047625ec0928069086e019c1a286588073002404a803911d6266481987ef07561f9204ac16d0aae00e43a3833481070644482894b033647440a986ad03a6079c88781fd05fd01de157814d0b4a16a4185406b8012081c13d82d91f9501a60948061007900e64d887470072281a02fce2502ea39ba01cc0090e8e4ee401c89af00d2017a01cc0090e8e4ee40e180950106145c01c897b00d600a40ec828480d700243a3871b00d64ee44778001012a020c0e18039043a08042fc80ef001225ec28b82070aa2026c14280b305d206fc1b58eef08a2098c03b40ef80ce017a041c0092772020a04ac0090e8e01ac0c58547021e4ee408a81c301fe0c1a041c14b033501ae2b28009038a01ac034806703fe143c3a382070aa2043c9dc89af012a03bc0ab814f0106085c0ac85f9069200ec47e861f05c2041c50985c903aa205408241d58bca48840f387d4820f1c6c08389d881df0024287820701de1312087c747140d041e83d82bd05aa02648904083820e043c1428083030e0c7c01041c58e8e281c00493b900bf017c0cd41c391ae0b6c4ec418b85a626d202fc015018a0d2c4d54009801207143a382150386062c1368739054e1b0c1ae805e838b05cc0e1c00902da070c138949f06e5070e004816d04da070c15380090e6a0dca0e1c009042607cc59087ef0756017a0d0c23b06f5060e2e482ea82d308ac0cd414d808a0a920a5c06b03422f1208dc97b060e0a82042c28700c2021202cc28700b103d60ea808681d70b7403d40d78e863342065c2991f99026e183809a8073145c18380388107063c15f916681031c5c1e8405984f601844bd8082807325ec093403592f609ea004c2bb0596002401a82a3029600e439c8168807300e4379814305fa03d201cc337002a06a407a82d707562f143b9881500ce513c17581a30142172430f81bf029a1d1c2b2815904a20c0426a4035802a05b412c803504fa00bc19b830f04e207140658db707562f143f1881500ce0b34147828d05d60a0425c85c90766147c1ba897b007900d60b68735059a0a02004c2cb0012092c13b8039058a0cdc01a949f023500e613b8735006b038c11140098aae00540c18009035200e40178271006a13ec3fd8779007e003c356882501f606fc1328390807f155c0924039829207fc00080150e6a02d403e81cd04ae1934138835b006a05fc0b884fb0ff61fd41a78779102e17240d1861f03a61ab435f8825069a02042d480fb037e028404e80eb0746019c1d9823b007900260048557005e09c443f832b04320ac2017d49f0249)))) (q (q (ReplayFast.packedGroup 6 0x29c20383ff02f2000c772836b037e0ca40a182e500421d7476b80bd01861e0c1b8913306ee045c08040218036153c0a188c505ca52ba001c0090036081c0058001045e000c0a7803100421bdc0d4832902b63ee2010c009008600041178207046a393405182b51ef6353c2d3817b0aa615041fb82dd1f9618240f787a30ebe00dc07880210686433c7ad81b300a64d5488840378012081c7bd83d1063a3e92018c009040e0004117802907a208d447f813502e61c447e693e5050604b47d2400b806200dc00080390466002c022808d060a0b3c0b9809312f6049c39c81ff0e160104341805a801700c401c85a5006e0004119888106d6010422a837108a6182c05582af09be0e8400582bf22c501060048207006e000401c82210062154c00c80fd00ca3e4c2c78255019a0b8c02e8fde807300241038037000200c401c819d02ae0194020853b010600640444041801200e40328207033a055c0508037000200c40208057017a0064a58814304a9015e1bf805f08ad010600482070aa600e40ce8065042240940a881570062112c04781d703120954020809322c60aac2d486a50c720d62020c04100ae0572047c009040e00e4032819d02ae0224397815a8113163c7a082971dfd020e1b8845300bf036c06884df0b52458a01cc03900be089c0d4405f8a7611543938242807300e401881590691016e022895f06fe023c0a64039803600dc000821f0062154c1c6888106d6057c0a481b90652020c22a4037801200c410383d11e4200dc004820700023c846a783d10aa600e4114805b02b2032a02dc881046e06fa01cc5a51046055c5274031806200e400482071e420f4438880ca8073002410380311e420f4401bc24102ae0a5c7724031800200c401c8233010e00dc0e7805e806f000401880390442021c0d9823300b60224004820700ea04d401b81730236410c48491ae80cb006c19183290761017e004820703a20d5418480d92221016e0048207222200241038e010172018c004820701b215a43c5805e8073002410380010006016c3b583690eb200b405f82c301e6087c14f81ef0f461e3c01c817480b70024103805b05163d1a02dc009040e016c1458f4a80b7002400082070812016c10f828b1c49016e0048207033a013e0ab807480970c3400d40318012006c1038019000600c43b583690b1e0cbc025896f1b5244141e481b7009e06640ba404b8012081c05e806700a603a43bc881d009601d409a81730122046a025c009040e17240ed806501e60412018c0090036081c1af801905163d02001c0090036081c2a983330422016c08380a9000600c400c8f410516163a018c00900360ccc1038fb90062012c0508823030209fa025c01b0012081c0008e4d0fbe513c11485250a52071c3ba40318012006c10383331f7209040d8815703023bba001c01b066600c400080028063006414e80f501c1000e004801b0152081c7df836d01d639343ef80ad02ae08d44818225028204fc0668ee51f923d6c7bd804b006205dc00140eb8012006c1038fbf06da02a406283330146029c04f82b51ef605e4086878513aa059c09f81190ec21e940f8860901d63f2a086c009040e027c15a8f7b1f7e10243bb881701d2019c01585c9035606941238f5a8153006c00480c50666081c0a192570fbe1e1405080a90eee205c0748067021a00ac1db8fbf013e17240d582b5081206947ad82471ef5043600482070032038480485c908120412083c05b018a039c031c009040e018a073c009040e3aac14e80f506a9016e00480c5040e00a402d80638eb20a2c744405b80360dd403180a10666016c385808280c7006c00482070fbe513c29285290819016e00d8009018a0dd40738207066608442a980130106028481287df289e0faca6640138052154c2d280fd019a001400983a300a60bdc167818f00d243fc1708063043a016c0ee86a703d503f60038147013223f417b405d80ba04aa041c0090052081c12080191e82163c14c82972026056477f4057849e0e7c10140398366021a00dc083001200e40b6805700361c1c40d90330fde035492b8740807300e40b940f9895a02741ce40f380120e94204876a81bf0a1c079805881bb40cc00440398e8e00e202bc05700721cd401c801b0e8e1c1a02bc05701071cd401c4057801203f42ab820f0036037401c80f9277a26f459087f10fa2037c0a988f50106000430f854502920b1c17081bf0142104413d803507d6154c0e481fd00ae01a207ec00901ba020c000820f037e08d403a40f981ba020c07c8395037d03e6263803881bf037404180010292037c16780b302bd037e004854510261fc43e880dd0072006c9de8273137903760a4801b0106187c00080fb0e8200242ab801b20661fd440b87fb0ef21fc482f881b041e00e4177914d289e0d1c4e880670142172402c80fd06fa249c4de409f801250447e440838012083c0a480390036074c39a86ad0d721ba437589bd1642156c3f8905f15962a741eb80fb06ea265c0af80df0142015e03386588073002401c93b9001200e406e82a9033603e402b85032141015e004809f00361f8408380dd00720aa410780f90106048408686d911de154c4bd823b09ee2aec093853503ea015c2ce85a103d503e6004810d00361f8406e86f7000200e4154820f0a8a) (ReplayFast.packedGroup 6 0x6c0d4819102da0d6401f83b104be147c0778111208a014c3bf81cb025e0ba404d8020805f000401882df0fde1f5c0078009003606443fa881703e605b4090802b005e00fc28f86d100a6072c07d8135011e29dc542800305d6172402c402f800200ac0a481a9032200c416f87f5102e07cc0b6873500fa06d41cf80b5047e05c432680650346172430f81d3081e06b4001844508820a1c20b806a805705b4017400f803605b4015800f005f0734017402b803a285a007c0010036288c044823b0322003c41280fb00a6072a007ca2309f6006c0d481f30d5a09e402e8735001d006e00d80fb0216010c511882500f209e439a80ae803705b40ff803105be1fec3bc87f30f9a1fbc8a181f30036019c09c809101d2014c0af8147028a022c14380030056153439a816101fe0b9c510402b806207cc0ca82f5008201fa00dc00102da07fc00d803105be1fd440b8bbf0276219c34384dd09c2147c11d8287012e000c069803d009e056c0aa86f700aa00ac8b780490af900ae043820d005501560b6828700060d9419092c304d5013e143800300aa049414886f7066100f619180af04121bdc399864d0635006e00084e30242047c099812f03c207e40ff805300da001c066816f00aa021c03080488017027c027800b014e006c00080dd0fea205c0f981910352052402b806300e601f405a81cd036a0e7c11f864d02e205fc09881a30b92187c0e9840f0d7e06b42d48003088a11041438417011600f2039c03f00c7000402b81210322147ca4f87350da2014c0e580fb011e2e640398b8b004a000c0518ab080af015c02ec05d0e6a01d202ec0010a3e06a40c8873500a60d640e583b104be098426782b50525015e00e80e316b1014e00080a1023a0244033819e8037012c00d400b809e027c0b980630002037400587f5102e1fbc06a800301c6014c39a836124ae019c0d480590b92079430f834680a70004001806125f203743fd800b0fea205c3bc87ef01aa07cc143823b12f60074062836100ba495ca27816700ce04f4050811300d2057c2e480fb068e187c02081d323ca04942ce86bf037a2f7a027c09f014e0254001828700a6013c04a8735173a024c11d80030e6a014c00e8be5016a070403e844900ad0256027805300c61cd45ce406b811601a2031c0c504f6034c02fc0630052039a027c04f012a0b64193805f002a031413d806b01a60bc475b405f812a2e7c02f8b8c812b014c0018095173a028c0128ab2812b02541a980030146009457740958002000c22d8035050e0eac5e2823b102a019c04a40a7813e05ca051c001050e0cec06f409f8e721d1c2ab816d013e1594001409f80a60d4402f89d2803703dc00d409397b6006a004c16b0011024632c8008811f0ea4004408d86c60022044c26f0011020e1c080088103096c00d407990fe006a03bc341003501d6196801a80e7350400d4065862a002202fc30f003501764ea801a80b72f8c00d4057a87a006a029c0e50011013ea54801a808f218400440418812002201cc377001100de2a380088063151400440258592006a011c2cb0035007615d801a80270b3400d400b8666006a001c01b001605cc00180228017002c4bd823b00260a1409a800b12f608ec0098285051201e4039801d03fe15f200ecca90012081c0274013801608ec4bd8013003a0e14093401d8026002c11d897b024e002c2cf838305d20014003836b0049004e00584a702160004014801d06d622040e583a706e207b4009819c803b002c10b8a9b094e08ec4bd8553024e07fc08e8151252e07a41e1400b808e055c004801b000601040b681ff003a1cd402280470062081c0298001006e02c4005819d061a031c2e6813707464c6412d40378e2200240b680450062081c20d40318036002410380530dee000402b8039056a08bc01b83d11f7e46ec1868377002e079c018403980361bdc00081ff0692002c01c92c30b56103c186821b029209a202bc001045a08d4112826b237600da023c009040e01040ff804500a6007437b87350002015c02d83490b56103c8dd805d045a0894023405d803606fc186800a80b7006c000822f046a0f4418681be80af0024103807480a700040688029055e05340af8eef0ae2423a022c009000205b4103810b15364be435e86b5005202dc05d8eef0cf209d2018c01b057628d200ec009003607fc0208001040e0114a4f8077003a0084057830d0b1d0086004801b0002081c1d88021065a3ee4110821f00610086004801b00020ec408882070242099c0438080803b00240008207008205b4a4f80770a3e0d640ad86cd024206a400e81e503a6008427284ad0a6a02c406b831708a500862a98d3f12aa01ea00ec1a901de0104090851f0aa60b84388839703ce428c19f8021003901160b681248083000c02040438012006c2a2818505bd01060b9801b00471d1c673402189ca22e2005c0f30059000e00482070016000c01081570052008c01cc09f1c99008e004800b0006081c0108157067a00a410d802300ca00c2011c15700450086004801b0006002c1038021000200a411681bf065200c4011c0190012081c14e80f501ce081401140318012402480784091ccd0086004820707a20a3477240038036002400582070a9e00041178235056a00a41e88d4d1f7e39347bd836d0146)) (q (ReplayFast.packedGroup 4 0x1a408f800503fe00240b6827b0aa6005c0098a89014607f437481fb0032163405284ab007500662a981a903fe05b455d873505fe079200bc23b15a9001e00081ff001205b400b80070292072c04e81230035001e00b816d001207fc006804b000e0a1c00c40078002001c43c8877002a000c88883d1099229e4067802700de1d6404e821f0466013406080c901da0a7c01687610f4a4df200cc001047605b40068009002e018400c80b30092008200cc00103fe15f408e813a800f000400380ad0af9005e0b6800903fe040c2e68017003200bc512401980020274156827b04a6017a00bc00102da00240ff80fb021629fc00e85cd026e04242bd8103013a003404c801f004a09ec01a855300d2289401781a900f608f42558019002e0144460402f801205b4025805b0f6a450c173801315161cd4544402580060dec53c84e509d601ec2a0804b0dee01dc545401d850e020c0018a78801b0034004816d00e20082006c001001205b400692f914fe07fc07c801d14f209ec007833b004300944fc401d803a04840b68553000600d4143819703c613da00ec16d0012006e00e8a36801f00dc27e80390106011c046829b09650026000803105be1fbc3eb800f001205b4017801b0216021400e80031465006e017801b0e6a020200dc001005e) (q (ReplayFast.packedGroup 2 0x4400780030476061c034801704f6154c0098a8901461ba43738193048a12ac019401784760dec1428a9b021600a42bc8eee801f005c001c16d050e000c0038005001229e40228a7f054a003a00bc0070022001400680150476061c00b81a1050a2a6c085802b005243b477740178002001c0c3800d0476) (ReplayFast.packedGroup 1 0x2300160004001801312a5000e3a381730003002c000800902da00540068007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33966 : (runProg 6 (evenMask 217) (s33966,get4 s33966 0) p33966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h28 h64 h78 h79 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33966 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,Z7787,(R u1 Z8 1)⟩,⟨Z1093,(R Z5210 u79 79),Z1093,Z1093⟩,⟨Z1955,Z5719,Z1955,Z1955⟩,⟨Z2681,Z6888,Z2681,Z2681⟩⟩,⟨⟨(R Z189 u72 72),(R Z4252 u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1313 26),(R Z5299 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2068 8),Z5806,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7050,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z481 u14 14),Z4604,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1513,(R Z5430 u87 87),Z1513,Z1513⟩,⟨(R u43 Z2246 43),(R Z6188 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),Z7270,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4973 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1769,(R Z5558 u87 87),Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,(R Z7575 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R (R Z5228 u79 79) u87 87),Z1125,Z1125⟩,⟨Z1981,Z5742,Z1981,Z1981⟩,⟨Z2737,Z6937,Z2737,Z2737⟩⟩,⟨⟨Z247,(R Z4388 u87 87),Z247,Z247⟩,⟨(R u28 Z1361 28),Z5321,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R Z2100 u72 72),Z5831,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2893,Z7103,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z548 107),Z4676,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5468,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u45 Z2299 45),Z6344,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3235 u64 64),(R Z7428 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z970,Z5008,Z970,Z970⟩,⟨(R u107 Z1827 107),(R Z5581 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z6742,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,Z7628,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z5259 u79 79),Z1147,Z1147⟩,⟨Z2025,Z5763,Z2025,Z2025⟩,⟨Z2776,Z6967,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z304 8),Z4514,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5362,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨Z2201,Z5863,Z2201,Z2201⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z633 45),(R Z4925 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1587,Z5496,Z1587,Z1587⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6450 u24 24),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u128 Z3297 128),Z7462,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u28 Z1003 28),Z5026,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1864,Z5669,Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6811,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3633,(R Z7668 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4196 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5279 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2052,Z5783,Z2052,Z2052⟩,⟨Z2830,Z7004,Z2830,Z2830⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4564,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1468,Z5398,Z1468,Z1468⟩,⟨(R u107 Z2229 107),Z6086,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u28 Z3067 28),(R Z7229 u24 24),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4952 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5536 u87 87),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6526,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R Z7509 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z1038,Z5048,Z1038,Z1038⟩,⟨Z1885,Z5697,Z1885,Z1885⟩,⟨Z2664,Z6852,Z2664,Z2664⟩,⟨Z3688,Z7708,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,Z7797,(R u65 Z21 65)⟩,⟨Z1101,(R Z5214 u79 79),Z1101,Z1101⟩,⟨Z1962,Z5724,Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6896,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4296,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1317 26),(R Z5304 u79 79),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2078,Z5811,Z2078,Z2078⟩,⟨Z2873,Z7076,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z496 78),Z4620,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1517,Z5451,Z1517,Z1517⟩,⟨(R u43 Z2250 43),Z6298,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7402,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨Z921,(R Z4978 u87 87),Z921,Z921⟩,⟨Z1774,(R Z5563 u87 87),Z1774,Z1774⟩,⟨Z2522,(R Z6719 u24 24),Z2522,Z2522⟩,⟨Z3467,Z7585,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,(R (R Z5232 u79 79) u87 87),Z1131,Z1131⟩,⟨(R Z1990 u110 110),Z5747,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2757,Z6943,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z263 8),(R Z4404 u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1398,Z5326,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5840,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7111 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z565,Z4691,Z565,Z565⟩,⟨Z1575,Z5475,Z1575,Z1575⟩,⟨(R u45 Z2310 45),(R Z6402 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3241 128),(R Z7432 u24 24),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R Z983 u87 87),Z5013,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,Z5656,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z6758,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3540,(R Z7641 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,⟨Z1163,(R Z5264 u79 79),Z1163,Z1163⟩,⟨Z2032,Z5768,Z2032,Z2032⟩,⟨(R u126 Z2780 126),(R Z6974 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u8 Z310 8),Z4532,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5374,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R Z2206 u110 110),Z5978,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3018 43),Z7189,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4929 u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1591,Z5502,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6466 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7474,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨Z1016,Z5031,Z1016,Z1016⟩,⟨Z1873,Z5679,Z1873,Z1873⟩,⟨Z2628,(R Z6820 u24 24),Z2628,Z2628⟩,⟨Z3652,(R Z7674 u24 24),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4212 u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1292,(R Z5284 u79 79),Z1292,Z1292⟩,⟨(R u8 Z2056 8),Z5790,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2837 u87 87),Z7011,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4572,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1489,Z5405,Z1489,Z1489⟩,⟨(R u107 Z2234 107),(R Z6122 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3089 128),(R Z7236 u24 24),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z750,Z4957,Z750,Z750⟩,⟨(R u128 (R u80 Z1667 80) 128),(R Z5542 u87 87),(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u49 Z2495 49),Z6580,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z7535,Z3352,Z3352⟩⟩,⟨⟨Z1042,Z5055,Z1042,Z1042⟩,⟨Z1889,Z5702,Z1889,Z1889⟩,⟨Z2669,Z6858,Z2669,Z2669⟩,⟨Z3733,Z7770,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,Z7805,(R u65 Z25 65)⟩,⟨Z1105,(R Z5218 u79 79),Z1105,Z1105⟩,⟨Z1967,Z5732,Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6905 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4330,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z5311 u79 79),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2086,Z5819,Z2086,Z2086⟩,⟨(R u128 Z2877 128),(R Z7083 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z509 u90 90),Z4636,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1524 26),Z5459,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2270 107),Z6308,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7415,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z932,Z4998,Z932,Z932⟩,⟨Z1780,(R Z5569 u87 87),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z6727,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z7602,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,(R Z5250 u79 79),Z1135,Z1135⟩,⟨(R Z1995 u110 110),Z5754,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u126 Z2768 126),Z6953,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z283,Z4474,Z283,Z283⟩,⟨(R Z1408 u92 92),(R Z5334 u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2175,Z5846,Z2175,Z2175⟩,⟨(R u126 Z2973 126),(R Z7115 u24 24),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z593,Z4700,Z593,Z593⟩,⟨Z1579,Z5483,Z1579,Z1579⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3252,Z7440,Z3252,Z3252⟩⟩,⟨⟨(R Z988 u87 87),Z5017,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,Z5660,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6787,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,(R Z7655 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5269 u79 79),Z1167,Z1167⟩,⟨Z2043,Z5773,Z2043,Z2043⟩,⟨Z2796,(R Z6978 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4540,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5378,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u43 Z2214 43),Z6006,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z7194,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4933 u79 79),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5521 u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6472 u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 Z3307 128),Z7483,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z1022,Z5038,Z1022,Z1022⟩,⟨Z1877,Z5684,Z1877,Z1877⟩,⟨Z2648,(R Z6824 u24 24),Z2648,Z2648⟩,⟨Z3672,(R Z7679 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z175,(R Z4224 u79 79),Z175,Z175⟩,⟨(R Z1304 u90 90),(R Z5288 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2060,Z5796,Z2060,Z2060⟩,⟨Z2841,Z7022,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4580,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,Z5416,Z1497,Z1497⟩,⟨(R u107 Z2238 107),Z6148,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3117 45),Z7244,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u80 Z822 80),Z4963,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5546 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3378,Z7552,Z3378,Z3378⟩⟩,⟨⟨Z1067,(R Z5198 u79 79),Z1067,Z1067⟩,⟨(R u109 Z1924 109),Z5709,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2673,Z6869,Z2673,Z2673⟩,⟨Z3759,Z7776,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,Z7820,(R u65 Z29 65)⟩,⟨Z1115,(R (R Z5224 u79 79) u87 87),Z1115,Z1115⟩,⟨Z1973,Z5737,Z1973,Z1973⟩,⟨(R u113 Z2725 113),Z6915,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4360,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1325 26),Z5317,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2096,Z5825,Z2096,Z2096⟩,⟨(R u128 Z2884 128),(R Z7095 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u43 Z530 43),Z4656,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u126 Z1554 126),Z5464,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u107 Z2274 107),Z6326,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z7421,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z957,Z5003,Z957,Z957⟩,⟨(R u43 Z1789 43),(R Z5576 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z6735,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R Z5254 u79 79),Z1143,Z1143⟩,⟨Z2018,Z5758,Z2018,Z2018⟩,⟨Z2772,Z6962,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z293 78),Z4496,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1412,Z5353,Z1412,Z1412⟩,⟨Z2179,Z5854,Z2179,Z2179⟩,⟨(R u126 Z2984 126),Z7149,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u80 Z609 80),Z4728,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1583,Z5489,Z1583,Z1583⟩,⟨(R u109 Z2324 109),Z6430,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7456,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z993,Z5022,Z993,Z993⟩,⟨Z1859,Z5665,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3618,(R Z7661 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1240,(R Z5273 u79 79),Z1240,Z1240⟩,⟨Z2048,Z5778,Z2048,Z2048⟩,⟨Z2816,Z6988,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z354 8),Z4550,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 Z1432 28),Z5385,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2224 43),(R Z6054 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),(R Z7215 u24 24),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4942,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1623 u79 79) u87 87),(R Z5529 u87 87),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R Z2456 u64 64),(R Z6482 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3318,(R Z7504 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z1031,Z5043,Z1031,Z1031⟩,⟨Z1881,Z5690,Z1881,Z1881⟩,⟨Z2660,Z6836,Z2660,Z2660⟩,⟨Z3682,Z7697,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z182,(R Z4235 u79 79),Z182,Z182⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5293 u79 79),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u8 Z2064 8),Z5801,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2861 u64 64),Z7029,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z455,Z4588,Z455,Z455⟩,⟨Z1506,(R Z5424 u87 87),Z1506,Z1506⟩,⟨Z2242,Z6162,Z2242,Z2242⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7260,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4969 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R Z5552 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6638,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R Z7571 u24 24),Z3399,Z3399⟩⟩,⟨⟨Z1078,(R Z5203 u79 79),Z1078,Z1078⟩,⟨(R u109 Z1936 109),Z5713,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2677,Z6874,Z2677,Z2677⟩,⟨Z3763,Z7782,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7788,(R u1 Z18 1)⟩,⟨(R Z1094 u87 87),(R Z5211 u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,Z5720,Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R Z6889 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4254,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1314 26),(R Z5300 u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2069 8),Z5807,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2867,Z7069,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z486 78),Z4608,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1514,Z5444,Z1514,Z1514⟩,⟨(R u43 Z2247 43),Z6190,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),Z7279,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z883,(R Z4974 u87 87),Z883,Z883⟩,⟨Z1770,(R Z5559 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6713,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,(R Z7576 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1126,(R (R Z5229 u79 79) u87 87),Z1126,Z1126⟩,⟨Z1982,Z5743,Z1982,Z1982⟩,⟨Z2746,Z6938,Z2746,Z2746⟩⟩,⟨⟨(R u8 Z251 8),(R Z4392 u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u28 Z1362 28),Z5322,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R Z2101 u72 72),Z5832,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u113 Z2921 113),Z7104,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4680,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,Z5469,Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z6350,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3236 u64 64),(R Z7429 u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z971,Z5009,Z971,Z971⟩,⟨(R u107 Z1828 107),(R Z5583 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6743,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,(R Z7634 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1159,(R Z5260 u79 79),Z1159,Z1159⟩,⟨Z2026,Z5764,Z2026,Z2026⟩,⟨(R u126 Z2777 126),Z6969,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u8 Z305 8),Z4516,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u28 Z1419 28),Z5363,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R Z2202 u110 110),Z5865,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3005 43),Z7163,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4926 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z5498,Z1588,Z1588⟩,⟨(R u45 Z2330 45),(R Z6458 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3298 128),Z7464,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u28 Z1004 28),Z5028,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1866,Z5671,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,(R Z7669 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4200 u79 79) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5280 u79 79),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2053 8),Z5785,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2834,Z7005,Z2834,Z2834⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4566,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1471,Z5400,Z1471,Z1471⟩,⟨(R u107 Z2230 107),Z6090,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3073 u64 64),(R Z7230 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4954,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1659 80),(R Z5537 u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6528,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩,⟨⟨(R Z1039 u92 92),Z5050,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1886,Z5698,Z1886,Z1886⟩,⟨Z2666,Z6853,Z2666,Z2666⟩,⟨Z3707,Z7710,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,Z7798,(R u65 Z22 65)⟩,⟨Z1102,(R Z5215 u79 79),Z1102,Z1102⟩,⟨Z1964,Z5727,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z6897,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4312,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5306 u79 79),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2080,Z5813,Z2080,Z2080⟩,⟨(R u128 Z2874 128),Z7077,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u78 Z498 78),Z4624,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1519,Z5453,Z1519,Z1519⟩,⟨(R u43 Z2251 43),(R Z6302 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u126 Z3186 126) 128),(R Z7411 u24 24),(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨Z922,Z4992,Z922,Z922⟩,⟨Z1775,(R Z5566 u87 87),Z1775,Z1775⟩,⟨(R u49 Z2523 49),Z6722,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z7586,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1132,(R (R Z5234 u79 79) u87 87),Z1132,Z1132⟩,⟨(R Z1991 u110 110),Z5749,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2759 u62 62),Z6944,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4408 u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1399,(R Z5328 u87 87),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5842,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R Z7112 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u28 Z579 28),Z4692,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1576,Z5476,Z1576,Z1576⟩,⟨(R u45 Z2311 45),(R Z6404 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3242 128),Z7435,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z984 u87 87),Z5014,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1840,Z5657,Z1840,Z1840⟩,⟨(R u113 Z2557 113),Z6780,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,(R Z7652 u24 24),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨Z1164,(R Z5265 u79 79),Z1164,Z1164⟩,⟨Z2034,Z5769,Z2034,Z2034⟩,⟨Z2783,(R Z6975 u24 24),Z2783,Z2783⟩⟩,⟨⟨Z320,Z4534,Z320,Z320⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5375,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2210 43),(R Z5984 u24 24),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3028 107),(R Z7190 u24 24),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4930 u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1592,Z5503,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6468 u24 24),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7475,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z1018,Z5032,Z1018,Z1018⟩,⟨Z1874,Z5681,Z1874,Z1874⟩,⟨Z2645,(R Z6821 u24 24),Z2645,Z2645⟩,⟨Z3653,(R Z7675 u24 24),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4214 u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1293,(R Z5285 u79 79),Z1293,Z1293⟩,⟨Z2057,Z5791,Z2057,Z2057⟩,⟨(R Z2838 u87 87),Z7012,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4574,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1490,Z5408,Z1490,Z1490⟩,⟨(R u107 Z2235 107),(R Z6124 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3090 128),Z7239,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4960,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5543 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2505 49),Z6586,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7536,Z3357,Z3357⟩⟩,⟨⟨Z1044,(R Z5193 u79 79),Z1044,Z1044⟩,⟨Z1890,Z5704,Z1890,Z1890⟩,⟨Z2670,Z6860,Z2670,Z2670⟩,⟨Z3735,Z7772,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,Z7806,(R u65 Z26 65)⟩,⟨Z1112,(R Z5219 u79 79),Z1112,Z1112⟩,⟨Z1969,Z5733,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z6906,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4332,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z5313 u87 87),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2087,Z5820,Z2087,Z2087⟩,⟨(R u128 Z2880 128),Z7089,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z512,Z4638,Z512,Z512⟩,⟨(R u26 Z1530 26),Z5460,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2271 107),Z6314,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 (R u126 Z3197 126) 128),Z7417,(R u128 (R u126 Z3197 126) 128),(R u128 (R u126 Z3197 126) 128)⟩⟩,⟨⟨(R Z933 u90 90),Z4999,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1781,(R Z5571 u87 87),Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z6728,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,Z7606,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,(R Z5251 u79 79),Z1137,Z1137⟩,⟨Z1996,Z5755,Z1996,Z1996⟩,⟨(R u126 Z2769 126),Z6954,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4476,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1409 u92 92),(R Z5335 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2176,Z5847,Z2176,Z2176⟩,⟨Z2975,Z7139,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z596 80),Z4708,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1580,Z5485,Z1580,Z1580⟩,⟨(R u109 Z2321 109),Z6422,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z7442,Z3263,Z3263⟩⟩,⟨⟨Z989,Z5018,Z989,Z989⟩,⟨Z1853,Z5662,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6789,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R Z7656 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),(R Z5270 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z2797,(R Z6979 u24 24),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4541,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5379,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u43 Z2221 43),Z6018,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),Z7196,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4934 u79 79),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R Z1620 u87 87),(R Z5522 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6476 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 Z3308 128),Z7484,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z1025,Z5039,Z1025,Z1025⟩,⟨Z1878,Z5686,Z1878,Z1878⟩,⟨Z2649,(R Z6825 u24 24),Z2649,Z2649⟩,⟨Z3675,(R Z7680 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z176,(R Z4228 u79 79),Z176,Z176⟩,⟨(R Z1305 u90 90),(R Z5289 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2061,Z5797,Z2061,Z2061⟩,⟨Z2843,Z7023,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z443 65),Z4585,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1500,(R Z5419 u87 87),Z1500,Z1500⟩,⟨(R u107 Z2239 107),Z6156,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),Z7246,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z4965,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5547 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z6606,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3392,Z7557,Z3392,Z3392⟩⟩,⟨⟨Z1068,(R Z5200 u79 79),Z1068,Z1068⟩,⟨(R u109 Z1925 109),Z5710,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2674,Z6870,Z2674,Z2674⟩,⟨Z3760,Z7777,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,Z7823,(R u65 Z30 65)⟩,⟨Z1122,(R (R Z5225 u79 79) u87 87),Z1122,Z1122⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6933,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4378 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1326 26),Z5318,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2097 u72 72),Z5827,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2885,Z7098,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z531 43),Z4660,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5465,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2276 107),Z6328,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3211,(R Z7423 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z958,Z5004,Z958,Z958⟩,⟨(R u107 Z1815 107),(R Z5577 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6736 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,Z7618,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R Z5255 u79 79),Z1144,Z1144⟩,⟨Z2020,Z5760,Z2020,Z2020⟩,⟨Z2773,Z6963,Z2773,Z2773⟩⟩,⟨⟨(R Z296 u72 72),Z4498,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z5358,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨Z2180,Z5857,Z2180,Z2180⟩,⟨Z2986,Z7152,Z2986,Z2986⟩⟩,⟨⟨(R Z615 u92 92),(R Z4921 u79 79),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1584,Z5491,Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6434,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7457,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨(R u28 Z997 28),Z5023,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1860,Z5666,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3619,(R Z7663 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1245,(R Z5274 u79 79),Z1245,Z1245⟩,⟨Z2049,Z5779,Z2049,Z2049⟩,⟨Z2819,Z6990,Z2819,Z2819⟩⟩,⟨⟨(R u8 Z357 8),Z4552,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u28 Z1438 28),Z5391,(R u28 Z1438 28),(R u28 Z1438 28)⟩,⟨(R u107 Z2226 107),(R Z6056 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),Z7216,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4946,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z5531 u87 87),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R Z2457 u16 16),(R Z6484 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,(R Z7506 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z1034,Z5044,Z1034,Z1034⟩,⟨Z1882,Z5692,Z1882,Z1882⟩,⟨Z2661,Z6849,Z2661,Z2661⟩,⟨Z3683,Z7701,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z183,(R Z4236 u79 79),Z183,Z183⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5295 u79 79),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u8 Z2065 8),Z5802,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2863 u24 24),Z7032,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z459,Z4592,Z459,Z459⟩,⟨Z1507,(R Z5425 u87 87),Z1507,Z1507⟩,⟨(R u43 Z2243 43),Z6174,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7261,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4970 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z5553 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3412,(R Z7572 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R Z1089 u87 87),(R Z5205 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1939,Z5714,Z1939,Z1939⟩,⟨Z2678,Z6875,Z2678,Z2678⟩,⟨Z3764,Z7783,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3799,Z7791,(R u65 Z19 65)⟩,⟨Z1095,(R Z5212 u79 79),Z1095,Z1095⟩,⟨Z1959,Z5721,Z1959,Z1959⟩,⟨(R u49 Z2687 49),Z6892,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z192 u72 72),Z4256,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1315 26),(R Z5302 u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2076,Z5808,Z2076,Z2076⟩,⟨Z2869,(R Z7070 u24 24),Z2869,Z2869⟩⟩,⟨⟨Z489,Z4610,Z489,Z489⟩,⟨Z1515,Z5448,Z1515,Z1515⟩,⟨(R u43 Z2248 43),Z6198,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3150 109),Z7288,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4975 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1771,(R Z5560 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2518 113),Z6716,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,Z7579,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5230 u79 79) u87 87),Z1127,Z1127⟩,⟨Z1985,Z5744,Z1985,Z1985⟩,⟨Z2750,Z6940,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z259 8),(R Z4396 u87 87),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u28 Z1365 28),Z5323,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5836,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7109 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4684,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1573,Z5470,Z1573,Z1573⟩,⟨(R u45 Z2301 45),(R Z6356 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,(R Z7430 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z972,Z5011,Z972,Z972⟩,⟨(R u107 Z1830 107),(R Z5585 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z6744,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3524,(R Z7637 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1160,(R Z5262 u79 79),Z1160,Z1160⟩,⟨Z2028,Z5765,Z2028,Z2028⟩,⟨(R u126 Z2778 126),(R Z6971 u24 24),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u8 Z308 8),Z4526,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u28 Z1420 28),Z5365,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R Z2203 u110 110),Z5867,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3009 43),Z7164,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4927 u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1589,Z5499,Z1589,Z1589⟩,⟨(R u45 Z2331 45),(R Z6460 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7466,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z1005,Z5029,Z1005,Z1005⟩,⟨Z1867,Z5676,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R Z7670 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R Z4206 u79 79),Z139,Z139⟩,⟨(R Z1253 u72 72),(R Z5281 u79 79),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2054,Z5787,Z2054,Z2054⟩,⟨(R Z2835 u87 87),Z7006,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4568,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1475,Z5403,Z1475,Z1475⟩,⟨(R u107 Z2232 107),Z6112,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3079 128),(R Z7232 u24 24),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4955,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1660 128),(R Z5539 u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6572,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3337,Z7533,Z3337,Z3337⟩⟩,⟨⟨(R Z1040 u92 92),Z5051,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1887,Z5699,Z1887,Z1887⟩,⟨Z2667,Z6856,Z2667,Z2667⟩,⟨Z3708,Z7728,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7803,(R u65 Z23 65)⟩,⟨Z1103,(R Z5216 u79 79),Z1103,Z1103⟩,⟨Z1965,Z5729,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z6898,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4316 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5307 u79 79),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2081,Z5815,Z2081,Z2081⟩,⟨(R u128 Z2875 128),Z7078,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z500,Z4628,Z500,Z500⟩,⟨(R u26 Z1520 26),Z5454,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2252 43),(R Z6304 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u128 (R u126 Z3188 126) 128),Z7412,(R u128 (R u126 Z3188 126) 128),(R u128 (R u126 Z3188 126) 128)⟩⟩,⟨⟨(R Z930 u90 90),Z4994,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1778,(R Z5567 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z6723,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7599,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,(R Z5247 u79 79),Z1133,Z1133⟩,⟨(R Z1993 u110 110),Z5751,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u126 Z2762 126),(R Z6947 u24 24),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4412 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1400,(R Z5330 u87 87),Z1400,Z1400⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5843,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z7113 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),Z4694,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,Z5478,Z1577,Z1577⟩,⟨(R u45 Z2312 45),Z6406,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3244 128),Z7436,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z985 u87 87),Z5015,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,Z5658,Z1841,Z1841⟩,⟨(R u113 Z2558 113),(R Z6781 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,(R Z7653 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,(R Z5267 u79 79),Z1165,Z1165⟩,⟨Z2035,Z5770,Z2035,Z2035⟩,⟨Z2787,(R Z6976 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4536,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5376,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u43 Z2212 43),Z5994,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3031 107),Z7191,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4931 u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1599,Z5505,Z1599,Z1599⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6469 u24 24),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R u126 Z3305 126) 128),Z7477,(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z1019,Z5033,Z1019,Z1019⟩,⟨Z1875,Z5682,Z1875,Z1875⟩,⟨Z2646,(R Z6822 u24 24),Z2646,Z2646⟩,⟨Z3654,(R Z7676 u24 24),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4216 u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1301 u90 90),(R Z5286 u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2058 8),Z5792,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2839 u87 87),Z7013,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z406,Z4576,Z406,Z406⟩,⟨Z1493,Z5409,Z1493,Z1493⟩,⟨(R u107 Z2236 107),Z6136,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3095 128),Z7240,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4961,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5544 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,Z7540,Z3372,Z3372⟩⟩,⟨⟨Z1063,(R (R Z5194 u79 79) u87 87),Z1063,Z1063⟩,⟨(R u45 Z1892 45),Z5706,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z6863,Z2671,Z2671⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7818,(R u65 Z27 65)⟩,⟨Z1113,(R Z5221 u79 79),Z1113,Z1113⟩,⟨Z1970,Z5734,Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6908,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4352,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5315,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2089,Z5823,Z2089,Z2089⟩,⟨(R u128 Z2881 128),Z7090,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4640,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u78 Z1548 78),Z5461,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2272 107),Z6316,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u126 Z3199 126) 128),Z7419,(R u128 (R u126 Z3199 126) 128),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨(R Z934 u90 90),Z5001,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1782,(R Z5573 u87 87),Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6733,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,Z7608,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5252 u79 79),Z1140,Z1140⟩,⟨Z2006,Z5756,Z2006,Z2006⟩,⟨Z2770,(R Z6959 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z291 78),Z4484,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1410 u92 92),(R Z5337 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2177,Z5851,Z2177,Z2177⟩,⟨(R u126 Z2978 126),Z7141,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 Z602 80),Z4712,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1581,Z5487,Z1581,Z1581⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7453,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u28 Z991 28),Z5020,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1856,Z5663,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6790,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,(R Z7657 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1173 u24 24),(R Z5271 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,Z5775,Z2046,Z2046⟩,⟨Z2807,(R Z6980 u24 24),Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4543,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u28 Z1430 28),Z5381,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2222 43),Z6032,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),Z7198,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4936 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1621 u79 79),(R Z5527 u87 87),(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6478 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u128 Z3315 128),(R Z7489 u24 24),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z1027,Z5041,Z1027,Z1027⟩,⟨Z1879,Z5687,Z1879,Z1879⟩,⟨Z2651,(R Z6826 u24 24),Z2651,Z2651⟩,⟨Z3679,(R Z7682 u24 24),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z177,(R Z4232 u79 79),Z177,Z177⟩,⟨Z1306,(R Z5291 u79 79),Z1306,Z1306⟩,⟨(R u8 Z2062 8),Z5798,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,Z7024,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4586,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,(R Z5420 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z6158,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3125 45),Z7257,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4967 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R Z5548 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6624,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3393,(R Z7569 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z1076,(R Z5201 u79 79),Z1076,Z1076⟩,⟨(R u109 Z1930 109),Z5711,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,Z6871,Z2675,Z2675⟩,⟨Z3761,Z7778,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,Z7833,(R u65 Z31 65)⟩,⟨Z1123,(R (R Z5226 u79 79) u87 87),Z1123,Z1123⟩,⟨Z1976,Z5739,Z1976,Z1976⟩,⟨Z2731,(R Z6934 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),(R Z4380 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1327 26),Z5319,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2098 u72 72),Z5828,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2886 128),Z7101,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4664,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u126 Z1560 126),Z5466,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u107 Z2277 107),Z6334,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3232 u64 64),(R Z7425 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z959,Z5005,Z959,Z959⟩,⟨(R u107 Z1818 107),(R Z5578 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6739,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z7619,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R Z5257 u79 79),Z1145,Z1145⟩,⟨Z2021,Z5761,Z2021,Z2021⟩,⟨(R u126 Z2774 126),Z6965,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z300,Z4500,Z300,Z300⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5359,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨Z2195,Z5859,Z2195,Z2195⟩,⟨(R u126 Z2989 126),Z7158,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z618,(R Z4922 u79 79),Z618,Z618⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6436,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3295 128),Z7458,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u28 Z998 28),Z5024,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1862,Z5667,Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z6806 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,(R Z7665 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5276 u79 79),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2050,Z5780,Z2050,Z2050⟩,⟨Z2821,Z7001,Z2821,Z2821⟩⟩,⟨⟨(R u8 Z360 8),Z4558,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1466,Z5392,Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z6074,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3047,Z7225,Z3047,Z3047⟩⟩,⟨⟨(R u78 Z714 78),Z4947,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1625,(R Z5532 u87 87),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6486 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3321,(R Z7507 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R Z1036 u92 92),Z5046,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1883,Z5694,Z1883,Z1883⟩,⟨Z2662,Z6850,Z2662,Z2662⟩,⟨Z3684,Z7703,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z187,(R Z4240 u79 79),Z187,Z187⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5297 u79 79),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2066,Z5803,Z2066,Z2066⟩,⟨(R (R Z2864 u24 24) u64 64),Z7042,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u26 Z469 26),Z4596,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1509,(R Z5426 u87 87),Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z6182,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7263,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4971 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z5554 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3433,(R Z7573 u24 24),Z3433,Z3433⟩⟩,⟨⟨(R Z1090 u87 87),(R Z5207 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1943,Z5716,Z1943,Z1943⟩,⟨Z2679,Z6878,Z2679,Z2679⟩,⟨Z3765,Z7784,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3800,Z7792,(R u65 Z20 65)⟩,⟨Z1100,(R Z5213 u79 79),Z1100,Z1100⟩,⟨Z1961,Z5722,Z1961,Z1961⟩,⟨(R u49 Z2688 49),Z6893,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z193 u72 72),Z4268,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u26 Z1316 26),(R Z5303 u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2077,Z5810,Z2077,Z2077⟩,⟨(R u128 Z2871 128),Z7073,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u78 Z492 78),Z4612,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1516,Z5449,Z1516,Z1516⟩,⟨(R u43 Z2249 43),Z6204,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z7399 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z906,(R Z4976 u87 87),Z906,Z906⟩,⟨Z1772,(R Z5561 u87 87),Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z6718,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7584,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R (R Z5231 u79 79) u87 87),Z1128,Z1128⟩,⟨Z1988,Z5746,Z1988,Z1988⟩,⟨(R Z2756 u62 62),Z6942,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4400 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1397,Z5324,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5839,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7110 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4689,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1574,Z5472,Z1574,Z1574⟩,⟨(R u45 Z2309 45),Z6368,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3239 128),(R Z7431 u24 24),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z982,Z5012,Z982,Z982⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6745,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3536,(R Z7639 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1161,(R Z5263 u79 79),Z1161,Z1161⟩,⟨Z2029,Z5767,Z2029,Z2029⟩,⟨Z2779,(R Z6973 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z309 8),Z4528,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u28 Z1423 28),Z5366,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R Z2204 u110 110),Z5870,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3016 43),Z7167,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4928 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1590,Z5500,Z1590,Z1590⟩,⟨(R u45 Z2334 45),(R Z6464 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7468,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u28 Z1009 28),Z5030,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1869,Z5677,Z1869,Z1869⟩,⟨Z2626,Z6814,Z2626,Z2626⟩,⟨Z3641,(R Z7673 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,(R Z4208 u79 79),Z141,Z141⟩,⟨Z1254,(R Z5282 u79 79),Z1254,Z1254⟩,⟨Z2055,Z5789,Z2055,Z2055⟩,⟨(R Z2836 u87 87),Z7010,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4570,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1477,Z5404,Z1477,Z1477⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3083 128),(R Z7234 u24 24),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4956,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5541 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2491 49),Z6578,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,Z7534,Z3351,Z3351⟩⟩,⟨⟨(R Z1041 u92 92),Z5053,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1888,Z5701,Z1888,Z1888⟩,⟨Z2668,Z6857,Z2668,Z2668⟩,⟨Z3712,Z7769,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,Z7804,(R u65 Z24 65)⟩,⟨Z1104,(R Z5217 u79 79),Z1104,Z1104⟩,⟨Z1966,Z5731,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z6902,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4324,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5309 u79 79),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨Z2876,Z7079,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z503 78),Z4632,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1521,Z5458,Z1521,Z1521⟩,⟨(R u107 Z2269 107),Z6306,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3189 126),Z7414,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4997,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1779,(R Z5568 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z6725,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7601,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,(R Z5248 u79 79),Z1134,Z1134⟩,⟨(R Z1994 u110 110),Z5753,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2763,Z6950,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z282 78),(R Z4420 u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1407 u92 92),(R Z5333 u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2155,Z5844,Z2155,Z2155⟩,⟨(R u26 Z2962 26),(R Z7114 u24 24),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u80 Z592 80),Z4696,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1578,Z5480,Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z6414,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3246 128),Z7438,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z986,Z5016,Z986,Z986⟩,⟨Z1849,Z5659,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6784,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R Z7654 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1166,(R Z5268 u79 79),Z1166,Z1166⟩,⟨Z2038,Z5771,Z2038,Z2038⟩,⟨Z2795,(R Z6977 u24 24),Z2795,Z2795⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4538,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5377,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2213 43),Z5996,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),Z7193,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4932 u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1611,Z5507,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6470 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7480,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z1021,Z5035,Z1021,Z1021⟩,⟨Z1876,Z5683,Z1876,Z1876⟩,⟨Z2647,(R Z6823 u24 24),Z2647,Z2647⟩,⟨Z3656,(R Z7678 u24 24),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z165,(R Z4220 u79 79),Z165,Z165⟩,⟨(R Z1302 u90 90),(R Z5287 u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2059 8),Z5793,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2840,Z7016,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),Z4578,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,Z5411,Z1496,Z1496⟩,⟨(R u107 Z2237 107),Z6138,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3102 u92 92),Z7242,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4962,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5545 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,Z7546,Z3375,Z3375⟩⟩,⟨⟨Z1065,(R Z5196 u79 79),Z1065,Z1065⟩,⟨(R u109 Z1918 109),Z5708,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2672,Z6865,Z2672,Z2672⟩,⟨Z3758,Z7774,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,Z7819,(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5223 u79 79) u87 87),Z1114,Z1114⟩,⟨Z1972,Z5735,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z6912,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1324 26),Z5316,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2092,Z5824,Z2092,Z2092⟩,⟨(R u128 Z2883 128),Z7091,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u43 Z525 43),Z4652,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u78 Z1553 78),Z5463,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2273 107),Z6320,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3202 126),Z7420,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z936,Z5002,Z936,Z936⟩,⟨Z1784,(R Z5574 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z6734,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z7612,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R Z5253 u79 79),Z1142,Z1142⟩,⟨Z2017,Z5757,Z2017,Z2017⟩,⟨(R u126 Z2771 126),Z6960,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z292,Z4488,Z292,Z292⟩,⟨(R Z1411 u92 92),(R Z5339 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2178,Z5853,Z2178,Z2178⟩,⟨(R u126 Z2983 126),Z7146,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u80 Z604 80),Z4720,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1582,Z5488,Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7455,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z992,Z5021,Z992,Z992⟩,⟨Z1858,Z5664,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6793,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,(R Z7658 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R Z5272 u79 79),Z1238,Z1238⟩,⟨Z2047,Z5776,Z2047,Z2047⟩,⟨Z2810,Z6983,Z2810,Z2810⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4544,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u28 Z1431 28),Z5382,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2223 43),Z6050,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),Z7200,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4937,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R Z1622 u79 79) u87 87),(R Z5528 u87 87),(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨Z2435,(R Z6480 u24 24),Z2435,Z2435⟩,⟨Z3317,(R Z7503 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z1028,Z5042,Z1028,Z1028⟩,⟨Z1880,Z5689,Z1880,Z1880⟩,⟨Z2652,Z6833,Z2652,Z2652⟩,⟨Z3680,(R Z7683 u24 24),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z181,(R Z4233 u79 79),Z181,Z181⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z5292 u79 79),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2063,Z5799,Z2063,Z2063⟩,⟨Z2852,Z7027,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z449 65),Z4587,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1505,(R Z5421 u87 87),Z1505,Z1505⟩,⟨(R u107 Z2241 107),Z6160,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7259,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4968 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R Z5550 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6630,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,(R Z7570 u24 24),Z3395,Z3395⟩⟩,⟨⟨Z1077,(R Z5202 u79 79),Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z5712,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z6872,Z2676,Z2676⟩,⟨Z3762,Z7779,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,Z7834,(R u65 Z32 65)⟩,⟨Z1124,(R (R Z5227 u79 79) u87 87),Z1124,Z1124⟩,⟨Z1979,Z5740,Z1979,Z1979⟩,⟨Z2734,Z6935,Z2734,Z2734⟩⟩,⟨⟨Z244,(R Z4384 u87 87),Z244,Z244⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨(R Z2099 u72 72),Z5829,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2889,Z7102,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z547 107),Z4672,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5467,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2278 107),Z6342,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3234 u64 64),(R Z7426 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z960,Z5007,Z960,Z960⟩,⟨(R u107 Z1819 107),(R Z5580 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6740,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,Z7623,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4068 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5258 u79 79),Z1146,Z1146⟩,⟨Z2022,Z5762,Z2022,Z2022⟩,⟨(R u126 Z2775 126),Z6966,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u8 Z302 8),Z4512,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5360,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨Z2197,Z5861,Z2197,Z2197⟩,⟨(R Z2996 u90 90),Z7159,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4923 u79 79) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1586,Z5495,Z1586,Z1586⟩,⟨(R u109 Z2327 109),Z6442,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3296 128),Z7459,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z999,Z5025,Z999,Z999⟩,⟨Z1863,Z5668,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6809,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R Z7667 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4194 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1249 u87 87),(R Z5278 u79 79),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2051,Z5782,Z2051,Z2051⟩,⟨Z2827,Z7003,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z366 8),Z4560,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1467,Z5394,Z1467,Z1467⟩,⟨(R u107 Z2228 107),Z6078,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R Z7227 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4949,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u28 Z1626 28),(R Z5533 u87 87),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6498,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3322,(R Z7508 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R Z1037 u92 92),Z5047,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1884,Z5695,Z1884,Z1884⟩,⟨Z2663,Z6851,Z2663,Z2663⟩,⟨Z3686,Z7706,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4244 u79 79),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u26 Z1312 26),(R Z5298 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u8 Z2067 8),Z5804,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7044,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u26 Z475 26),Z4600,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1510,(R Z5428 u87 87),Z1510,Z1510⟩,⟨(R u43 Z2245 43),(R Z6186 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3143 109),Z7266,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4972 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1768,(R Z5556 u87 87),Z1768,Z1768⟩,⟨(R u113 Z2515 113),Z6664,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3434,(R Z7574 u24 24),Z3434,Z3434⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5208 u79 79) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,Z5718,Z1950,Z1950⟩,⟨Z2680,Z6886,Z2680,Z2680⟩,⟨Z3767,Z7785,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33966 ok33966)
