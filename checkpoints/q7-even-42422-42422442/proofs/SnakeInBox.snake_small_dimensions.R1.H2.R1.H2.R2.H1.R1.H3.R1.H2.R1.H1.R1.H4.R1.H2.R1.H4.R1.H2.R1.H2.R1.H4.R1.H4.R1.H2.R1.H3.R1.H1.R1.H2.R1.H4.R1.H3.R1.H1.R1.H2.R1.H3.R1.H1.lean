import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 950363984912433172) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 101166211137574) (lf 13893214411) (lf 13893214411)) (lf 16175194347)) (node (node (lf 9195012228) (lf 819741997224230942) (lf 9195012228) (lf 9195012228)) (node (lf 12416606357) (lf 1044951123972915250) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 6936723459416915230756) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 1220755) (lf 16643981352) (lf 1220755) (lf 1220755)) (node (lf 138001260109995) (lf 8560027915313891016712) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072797) (lf 114361558761520) (lf 2072797) (lf 2072797)) (lf 3252619)) (node (node (lf 12953329823) (lf 113262583201856) (lf 12953329823) (lf 12953329823)) (node (lf 12953559225) (lf 6936768482219049484300) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642313) (lf 8781695117560772362300) (lf 66528037642313) (lf 66528037642313)) (lf 3277117))) (node (node (node (lf 1335435) (lf 10939121704) (lf 1335435) (lf 1335435)) (node (lf 61026184060971) (lf 950352990869733412) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 101166882226224) (lf 130305886871749) (lf 130305886871749)) (lf 1657386792662138928)) (node (node (lf 11476885643) (lf 9150404802561591132190) (lf 11476885643) (lf 11476885643)) (node (lf 846777896962130068) (lf 1044951124644003900) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 581655) (lf 1098979475154960420) (lf 581655) (lf 581655)) (lf 16712016089)) (node (node (lf 12282159239) (lf 1135039059036438640) (lf 12282159239) (lf 12282159239)) (node (lf 1548475) (lf 8781415865796572561416) (lf 1548475) (lf 1548475)) (node (lf 1876131) (lf 936856486444302384) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 15369347237) (lf 131955220676686) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943859833552900) (lf 101165808336910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1080992019110461640) (lf 3424585))) (node (node (node (lf 13221568645) (lf 112163272884270) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 950363986120392742) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 104465953980478) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175145137)) (node (node (lf 3154370575) (lf 105557411610664) (lf 3154370575) (lf 3154370575)) (node (lf 135802505339063) (lf 720652915320127496) (lf 135802505339063) (lf 135802505339063)) (node (lf 729173) (lf 8560090982201348735014) (lf 729173) (lf 729173)) (lf 16846250171)) (node (node (lf 12550627475) (lf 16107044910) (lf 12550627475) (lf 12550627475)) (node (lf 35738356146207) (lf 1044936277747367944) (lf 35738356146207) (lf 35738356146207)) (node (lf 7047258149) (lf 855787295641944124) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 22542605918217) (lf 950367282642059272) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 882806691564388366) (lf 13490512007) (lf 13490512007)) (lf 16040943787) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1080973874818842696) (lf 13355786375) (lf 13355786375)) (node (lf 16107700401) (lf 1071972721200316458) (lf 16107700401) (lf 16107700401)) (node (lf 114912858317001) (lf 114362363936836) (lf 114912858317001) (lf 114912858317001)) (lf 16712114419)) (node (node (lf 149534520999944) (lf 1135009369000722472) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953526455) (lf 101165808287752) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 846777896424407082) (lf 1810587) (lf 1810587)) (lf 1958079)) (node (node (lf 990895282853150860) (lf 138550679928886) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356260913) (lf 1062963870396416008) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369543845) (lf 1062977067757174888) (lf 15369543845) (lf 15369543845)) (lf 3309867)) (node (node (lf 102815948431499) (lf 950357387439915022) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 6936768486617095995412) (lf 119310502109321) (lf 119310502109321)) (lf 139104396091565) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 1071972719723921428) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 1044926383753330726) (lf 13893197963) (lf 13893197963)) (lf 16175194319)) (node (node (lf 13422895236) (lf 1080950779504033822) (lf 13422895236) (lf 13422895236)) (node (lf 12013838485) (lf 116011094704188) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726248130400632852) (lf 6936768495413189017636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2023607)) (node (node (lf 1745045) (lf 12215222326) (lf 1745045) (lf 1745045)) (node (lf 9224227824150619963546) (lf 828753600028393480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1098979475960266800) (lf 876645) (lf 876645)) (lf 3326211)) (node (node (lf 352291) (lf 136352327729216) (lf 352291) (lf 352291)) (node (lf 12953526433) (lf 846777894411141132) (lf 12953526433) (lf 12953526433)) (node (lf 108807751488355205487820840) (lf 1044949475913433156) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440961))) (node (node (node (lf 1089541) (lf 1335336) (lf 1089541) (lf 1089541)) (node (lf 34637904994319) (lf 950362886474530852) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323589) (lf 114361021759536) (lf 130306155323589) (lf 130306155323589)) (lf 132507192107217)) (node (node (lf 5167489035) (lf 7600923336363444011038) (lf 5167489035) (lf 5167489035)) (node (lf 1098981675118133396) (lf 116012436930622) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1777863) (lf 8781496945983028166692) (lf 1777863) (lf 1777863)) (lf 9187586568371679461560)) (node (node (lf 1261056275651919880) (lf 1116992771199516718) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581245) (lf 7010555456314998652936) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 1044949474571255856) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 1062937482520002574) (lf 117111478853765) (lf 117111478853765)) (lf 1925227) (lf 3440973))) (node (node (node (lf 11074183301) (lf 918841538581725238) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688745) (lf 1062965521677123622) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920488879339913230) (lf 129754721419372) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7852679219)) (node (node (lf 43433863667727) (lf 131948911902760) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841239) (lf 720654014831771656) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 1044936279760633894) (lf 14564368585) (lf 14564368585)) (lf 14020088513050675216444)) (node (node (lf 10403094669) (lf 102266795671606) (lf 10403094669) (lf 10403094669)) (node (lf 34638307647519) (lf 7010609499510527197192) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852564549) (lf 1062952878501363772) (lf 7852564549) (lf 7852564549)) (lf 3260709)) (node (node (lf 57727112241161) (lf 1071972718918615048) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101460469257547055112) (lf 8707709957593427836942) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1941613) (lf 3342691))) (node (node (node (lf 11208417415) (lf 14228676692) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 950362887279837232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080978823360118984) (lf 130855843659886) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712114389)) (node (node (lf 1204243) (lf 1080969471201902632) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 114359947821064) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 7010609518202224869418) (lf 2056395) (lf 2056395)) (lf 137455464202430)) (node (node (lf 10551960982613777399822) (lf 112162668904506) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 720654015100207116) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 1099008063799459948) (lf 7449927719) (lf 7449927719)) (lf 3195187)) (node (node (lf 1053944578930204834) (lf 950367283044712462) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128107132035209) (lf 936852086518677524) (lf 128107132035209) (lf 128107132035209)) (lf 139104127393965) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 116009886548010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 801734202898137130) (lf 59928551661581) (lf 59928551661581)) (lf 1974385)) (node (node (lf 2885804043) (lf 837756396002197534) (lf 2885804043) (lf 2885804043)) (node (lf 12685090965) (lf 127557510299752) (lf 12685090965) (lf 12685090965)) (node (lf 9003002018649834406084) (lf 8560081973902582349860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693419988264583272)) (node (node (lf 253975) (lf 954875282731991116) (lf 253975) (lf 253975)) (node (lf 68723839311931) (lf 8560036922513145774088) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 8560136023695180660784) (lf 942187) (lf 942187)) (lf 3178765)) (node (node (lf 1400995) (lf 131954818023496) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 8707709956493916209164) (lf 614467) (lf 614467)) (lf 108807751488355205353373736) (lf 3547567))) (node (node (node (lf 2483134469) (lf 136352529055784) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 1062965521542905892) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 1098975076840013872) (lf 130306960629957) (lf 130306960629957)) (lf 16175194289)) (node (node (lf 13758472331) (lf 116558836432926) (lf 13758472331) (lf 13758472331)) (node (lf 11437260579116744491030) (lf 116012436979780) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635)) (lf 2072827)) (node (node (lf 3959676955) (lf 927847081589604398) (lf 3959676955) (lf 3959676955)) (node (lf 2072765) (lf 8781442887394336833544) (lf 2072765) (lf 2072765)) (node (lf 1990851) (lf 8707908134668730171440) (lf 1990851) (lf 1990851)) (lf 3473689)) (node (node (lf 88859811120682653817520134) (lf 950337595827666952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 6936741461720796839950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8255266859) (lf 3490127))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (node (lf 4362477609) (lf 950357389318963242) (lf 4362477609) (lf 4362477609)) (node (lf 114912858267791) (lf 114361827065916) (lf 114912858267791) (lf 114912858267791)) (lf 16846315699)) (node (node (lf 927828394254614662) (lf 12214255656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642742935) (lf 828743704423596040) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 8560136018197622521894) (lf 778315) (lf 778315)) (lf 16980599021)) (node (node (lf 12684894349) (lf 9298023804341949300790) (lf 12684894349) (lf 12684894349)) (node (lf 12953575607) (lf 8707709954294892953608) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 114361961480254) (lf 16443580645) (lf 16443580645)) (lf 3211559)) (node (node (lf 57727649128457) (lf 116010825908236) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 1044949472289554446) (lf 110514274869385) (lf 110514274869385)) (lf 13429788193594314408036) (lf 3178861))) (node (node (node (lf 73735) (lf 16107724912) (lf 73735) (lf 73735)) (node (lf 16308953267) (lf 1044951123838697520) (lf 16308953267) (lf 16308953267)) (node (lf 131955422773448) (lf 1099005863165591656) (lf 131955422773448) (lf 131955422773448)) (lf 9298276040563618513108)) (node (node (lf 10134659219) (lf 13690830888) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 1098966279136378888) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 8707718980185845383210) (lf 6241820749) (lf 6241820749)) (lf 2040049)) (node (node (lf 105014166282391) (lf 131953878499386) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691421857) (lf 792721504743063564) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638257831) (lf 936856487249608764) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 97318390292645) (lf 1098994317085540366) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 101166076919844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9298240007367613317292) (lf 3228021)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 14161674400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601103884) (lf 114360619106346) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129722695729)) (node (node (lf 13624254603) (lf 7084369466302363254814) (lf 13624254603) (lf 13624254603)) (node (lf 16443187349) (lf 134154580066420) (lf 16443187349) (lf 16443187349)) (node (lf 974937) (lf 846777896021753892) (lf 974937) (lf 974937)) (lf 16712130793)) (node (node (lf 10671546515) (lf 1080980470345105492) (lf 10671546515) (lf 10671546515)) (node (lf 173731159212093) (lf 6936741458422261956616) (lf 173731159212093) (lf 173731159212093)) (node (lf 1892581) (lf 7231979457584931782704) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 1315106069458231330) (lf 131955086458956) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1613893) (lf 738678309348737038) (lf 1613893) (lf 1613893)) (lf 136904835899593) (lf 3260741))) (node (node (node (lf 4630814725) (lf 1409187) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 950356289538883622) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 114361155977266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057856689)) (node (node (lf 13758734477) (lf 9298239963929923944478) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091763) (lf 1062977069569114216) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 936845490656772134) (lf 2023575) (lf 2023575)) (lf 2056435)) (node (node (lf 1532059) (lf 13422362670) (lf 1532059) (lf 1532059)) (node (lf 35738356244527) (lf 846777894142705672) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 114361558777906) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 126455045701766) (lf 950352988990685192) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302198343) (lf 936845489046159374) (lf 5302198343) (lf 5302198343)) (lf 15906726091) (lf 3359067))) (node (node (node (lf 2617368583) (lf 12886237248) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607917) (lf 950367284923760682) (lf 132504104607917) (lf 132504104607917)) (node (lf 936862535504150670) (lf 1098981673909780540) (lf 936862535504150670) (lf 936862535504150670)) (lf 68727597867093)) (node (node (lf 1006739465) (lf 954865381221548072) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 747685508200841224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 936845490925207594) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056439)) (node (node (lf 990879889287708812) (lf 116560447045686) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819325087) (lf 8781505937789120135176) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 1098986073566904388) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 10994736881380318601250) (lf 950340894765252622) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311039013061) (lf 1044923084413141012) (lf 119311039013061) (lf 119311039013061)) (lf 139104127639725) (lf 3342701))) (node (node (node (lf 335881) (lf 16913031292) (lf 335881) (lf 335881)) (node (lf 133603213631667) (lf 116010826219570) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745107) (lf 6272640672762163413028) (lf 1745107) (lf 1745107)) (lf 8121147447)) (node (node (lf 1220629) (lf 1135020364117164072) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 6567779555349635563528) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353237) (lf 936846590839504944) (lf 16980353237) (lf 16980353237)) (lf 138555110064320)) (node (node (lf 855771900802187414) (lf 109964048269376) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115691323553) (lf 1044923083876270092) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266164902) (lf 1062963873886076988) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 95119232770189) (lf 950356288330924052) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1098968479770247204) (lf 1663051) (lf 1663051)) (lf 62129856700463) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 116012436586516) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772262603) (lf 846768000148668454) (lf 15772262603) (lf 15772262603)) (lf 132507192090831)) (node (node (lf 109960357789828) (lf 918821190502776862) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443187379) (lf 1062965522482430002) (lf 16443187379) (lf 16443187379)) (node (lf 64327672045637) (lf 8560036937906308562980) (lf 64327672045637) (lf 64327672045637)) (lf 2023667)) (node (node (lf 14295408787) (lf 16912449576) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 6272640657369000624136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1044936280431722544) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 12886220958) (lf 116561118134336) (lf 12886220958) (lf 12886220958)) (node (lf 12953559201) (lf 7010555458514021908492) (lf 12953559201) (lf 12953559201)) (node (lf 66528037642281) (lf 8781713131959281877052) (lf 66528037642281) (lf 66528037642281)) (lf 3350935))) (node (node (node (lf 1597579) (lf 102265520603176) (lf 1597579) (lf 1597579)) (node (lf 34637904994343) (lf 950356289404665892) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 846773497706807344) (lf 112713566560397) (lf 112713566560397)) (lf 1657386792527921200)) (node (node (lf 13624500363) (lf 9297978755151535980574) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520901284) (lf 1062965523153518652) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 974871) (lf 936852087592419364) (lf 974871) (lf 974871)) (lf 16712016057)) (node (node (lf 819742003734659206) (lf 837769590141796398) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107373) (lf 9002776794681489833992) (lf 12685107373) (lf 12685107373)) (node (lf 1925351) (lf 8560172052492199690288) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 1026915284114751620) (lf 138552290541646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 846764700405825550) (lf 117111747322053) (lf 117111747322053)) (lf 1117020816129425608) (lf 3457353))) (node (node (node (lf 10000375941) (lf 116561319460910) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 950367284655325222) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 107764488863812) (lf 1695823) (lf 1695823)) (lf 132506789224625)) (node (node (lf 5301854223) (lf 109955994992680) (lf 5301854223) (lf 5301854223)) (node (lf 101717107859607) (lf 828739306377019400) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 846777896155971622) (lf 8120901705) (lf 8120901705)) (lf 2072701)) (node (node (lf 12550627467) (lf 16643981358) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148527) (lf 1062950676256882696) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852630117) (lf 882808893406216252) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 57727112241189) (lf 116012436488200) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 1098979473678565390) (lf 15503843527) (lf 15503843527)) (lf 16846250155) (lf 3162467))) (node (node (node (lf 10134610055) (lf 13691805772) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 1098994318964588586) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 1098986071956291652) (lf 132505178595533) (lf 132505178595533)) (lf 16980549875)) (node (node (lf 149536802717708) (lf 918839882200645672) (lf 149536802717708) (lf 149536802717708)) (node (lf 16711622839) (lf 846764700003172360) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 855785095679164458) (lf 1728715) (lf 1728715)) (lf 16846348479)) (node (node (lf 1302559) (lf 105565599039546) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 1071971069651173384) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 1071984267011932264) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 129205167038635) (lf 116010825924622) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 936845489448812564) (lf 128106595131529) (lf 128106595131529)) (lf 132507057627309) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 1098994317488193556) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 1062940782262845478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943823)) (node (node (lf 1138699) (lf 1134993975837786142) (lf 1138699) (lf 1138699)) (node (lf 16443138213) (lf 116011228921918) (lf 16443138213) (lf 16443138213)) (node (lf 134704738771141) (lf 7010555471708161441828) (lf 134704738771141) (lf 134704738771141)) (lf 16577781943)) (node (node (lf 14295408773) (lf 12483657786) (lf 14295408773) (lf 14295408773)) (node (lf 9224218816401005428890) (lf 6936723444023752441864) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942181) (lf 7010609521500759752752) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 417827) (lf 138551351017536) (lf 417827) (lf 417827)) (node (lf 12953460897) (lf 114361558466572) (lf 12953460897) (lf 12953460897)) (node (lf 108807456308923179341512744) (lf 1062977069367787624) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729))) (node (node (node (lf 872488965) (lf 1597480) (lf 872488965) (lf 872488965)) (node (lf 61027123601455) (lf 950363985986175012) (lf 61027123601455) (lf 61027123601455)) (node (lf 114912724033677) (lf 1044931881311469616) (lf 114912724033677) (lf 114912724033677)) (lf 16175194345)) (node (node (lf 5167489029) (lf 105563719991326) (lf 5167489029) (lf 5167489029)) (node (lf 1098981675520786580) (lf 1062965523287736382) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2023641) (lf 6494019617145101828134) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 153937533648904) (lf 864793387331960878) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953559213) (lf 936845488643506184) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1062963873080770608) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571875973) (lf 1098966279539032078) (lf 125907571875973) (lf 125907571875973)) (lf 7449976939) (lf 3359055))) (node (node (node (lf 13221666949) (lf 12214255651) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 1071972720931880998) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300615) (lf 134152767930484) (lf 114912858300615) (lf 114912858300615)) (lf 16846332147)) (node (node (lf 113810124955787) (lf 136347495284776) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322675) (lf 828740405888663560) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885013) (lf 7010609516003201613862) (lf 16711885013) (lf 16711885013)) (lf 14020088513050138345532)) (node (node (lf 10805747853) (lf 9150422830154240180278) (lf 10805747853) (lf 10805747853)) (node (lf 106115691405471) (lf 7231970428395444469768) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564517) (lf 1071960077756121148) (lf 7852564517) (lf 7852564517)) (lf 3309861)) (node (node (lf 26940786647049) (lf 1098994316682887176) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098123534344) (lf 8781496933888400261134) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 62129722712141) (lf 3178857))) (node (node (node (lf 13356032135) (lf 1080980471888609364) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 950363986791481392) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912791199944) (lf 134154378543220) (lf 114912791199944) (lf 114912791199944)) (lf 16980549861)) (node (node (lf 3422724115) (lf 1135012667535654952) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 1044923083607834632) (lf 34638710399027) (lf 34638710399027)) (node (lf 1663131) (lf 936852087995072554) (lf 1663131) (lf 1663131)) (lf 2072825)) (node (node (lf 10551960982613777367054) (lf 113262180548666) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 6936615359831718608908) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 936853188714676284) (lf 16040927463) (lf 16040927463)) (lf 3227955)) (node (node (lf 1053936882281627786) (lf 1044951121556996110) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668906121) (lf 8707709960891962720276) (lf 128107668906121) (lf 128107668906121)) (lf 9298240007368016167116) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 116010289201200) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153092) (lf 101166479573034) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129856946281)) (node (node (lf 9597722763) (lf 864777994169073694) (lf 9597722763) (lf 9597722763)) (node (lf 16443220153) (lf 129754720993363) (lf 16443220153) (lf 16443220153)) (node (lf 8117540287063797563540) (lf 8707655926492527198244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693419988264583256)) (node (node (lf 450583) (lf 13691617356) (lf 450583) (lf 450583)) (node (lf 173727132655674) (lf 9002758780282980319240) (lf 173727132655674) (lf 173727132655674)) (node (lf 876611) (lf 8707709976285125509168) (lf 876611) (lf 876611)) (lf 3244301)) (node (node (lf 1466531) (lf 136352864600136) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 8781496932788888633356) (lf 1614019) (lf 1614019)) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 4630618117) (lf 138549404860456) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 1071972720797663268) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 101167016443954) (lf 130305886822541) (lf 130305886822541)) (lf 132507191877809)) (node (node (lf 11610988677) (lf 131951999451166) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 1062965523690389572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 6936768496512700645414) (lf 1728663) (lf 1728663)) (lf 16980599027)) (node (node (lf 1302683) (lf 12885426222) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 828760197098258440) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 9003056039848619868208) (lf 1990819) (lf 1990819)) (lf 3490073)) (node (node (lf 127005875298439) (lf 950340894362599432) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 936842190511226894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7181262891) (lf 3391829))) (node (node (node (lf 1006706695) (lf 1135014320695902262) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446953) (lf 116010826154026) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 1044938478381236284) (lf 131405666967695) (lf 131405666967695)) (lf 9224480056519836713138)) (node (node (lf 113259295359110) (lf 1116992771199516712) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322663) (lf 6936642379230459625480) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 8707709970787567370278) (lf 680011) (lf 680011)) (lf 16980549869)) (node (node (lf 14832377997) (lf 109963377180726) (lf 14832377997) (lf 14832377997)) (node (lf 12953575583) (lf 8781496930589865377800) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1062953978012991550) (lf 15638241477) (lf 15638241477)) (lf 3227943)) (node (node (lf 1400875) (lf 1044951121422778380) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 747685509006147604) (lf 128107132035271) (lf 128107132035271)) (lf 13429734148749317144652) (lf 3244397))) (node (node (node (lf 2751537159) (lf 16644333688) (lf 2751537159) (lf 2751537159)) (node (lf 12550824083) (lf 1062965522348212272) (lf 12550824083) (lf 12550824083)) (node (lf 131955422757064) (lf 1071986464424575084) (lf 131955422757064) (lf 131955422757064)) (lf 2023543)) (node (node (lf 12013707411) (lf 1080976068271767592) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 6125057697579801018376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 936856486041649194) (lf 8389369941) (lf 8389369941)) (lf 2040001)) (node (node (lf 105014166282383) (lf 136351925076026) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389105) (lf 101165808320524) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 8707746011679214305340) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 97318390292621) (lf 950349691261059092) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262138234951729288) (lf 846766900637040676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 26941189349415) (lf 130856044986478) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 1044928582776586282) (lf 114912724082885) (lf 114912724082885)) (lf 1657386792662171752)) (node (node (lf 10403045515) (lf 7527091324072197799966) (lf 10403045515) (lf 10403045515)) (node (lf 12684927125) (lf 950363987596787772) (lf 12684927125) (lf 12684927125)) (node (lf 729111) (lf 855785095276511268) (lf 729111) (lf 729111)) (lf 16712130745)) (node (node (lf 12282159251) (lf 16107536496) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187757) (lf 7010528434717234380808) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925349) (lf 936853187909369904) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 10773348921001831055364) (lf 136353133035596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 765699907113009166) (lf 46734412161093) (lf 46734412161093)) (lf 136905372803273) (lf 3293509))) (node (node (node (lf 9463472261) (lf 1597612) (lf 9463472261) (lf 9463472261)) (node (lf 34637770711055) (lf 950357389050527782) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1044932980823097394) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177937)) (node (node (lf 918828891447050372) (lf 9298275992726942973982) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 1071984268823871592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004269683425430) (lf 8560081975002093977638) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2056427)) (node (node (lf 10671579283) (lf 13690830894) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 855785093397463048) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 1062950679075455026) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 1035927981061849222) (lf 950356287525617672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 8707655914397899292686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726059) (lf 3391835))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 12886352044) (lf 116012436766762) (lf 12886352044) (lf 12886352044)) (node (lf 1071971074416656526) (lf 114361961283646) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13724936103172250681444)) (node (node (lf 3288457229) (lf 12482723880) (lf 3288457229) (lf 3288457229)) (node (lf 9076626847213796245654) (lf 765699906710355976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 8707655929791062081578) (lf 1810643) (lf 1810643)) (lf 2056431)) (node (node (lf 990895282853200020) (lf 9150539923744552026166) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819292319) (lf 9002866866674037407752) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 127557308973160) (lf 15906676901) (lf 15906676901)) (lf 3195179)) (node (node (lf 10994736874783047434250) (lf 950349690858405902) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035269) (lf 1098966279941685268) (lf 128107132035269) (lf 128107132035269)) (lf 130307900154029) (lf 3162479))) (node (node (node (lf 598025) (lf 1135039055815114787) (lf 598025) (lf 598025)) (node (lf 8929061901273685835922) (lf 950362887414054962) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 6494001601647080685604) (lf 1728707) (lf 1728707)) (lf 16712130803)) (node (node (lf 5704425491) (lf 14227767336) (lf 5704425491) (lf 5704425491)) (node (lf 103916399648939) (lf 828752500516749320) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810645) (lf 8707664940288851722288) (lf 1810645) (lf 1810645)) (lf 3162371)) (node (node (lf 855771900802187406) (lf 7822338327135587500096) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953575601) (lf 6936723446222775697420) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 1071971073140834364) (lf 1908841) (lf 1908841)) (lf 3178813)) (node (node (lf 130303739125925) (lf 950357387842568212) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231115) (lf 765703206855852070) (lf 5302231115) (lf 5302231115)) (lf 13503521126143666995278) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 130304007577765) (lf 1044951121959649300) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 882796797167697958) (lf 13758980235) (lf 13758980235)) (lf 16175194343)) (node (node (lf 109960357789828) (lf 954849988058611742) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685041829) (lf 1071972721737187378) (lf 12685041829) (lf 12685041829)) (node (lf 64327135043605) (lf 8560054952304818077732) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 1220741) (lf 1135039055815114792) (lf 1220741) (lf 1220741)) (node (lf 9224227824150620029098) (lf 6494001586253917896712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 1062950678941237296) (lf 778271) (lf 778271)) (lf 3293443)) (node (node (lf 303139) (lf 8855392024062220468288) (lf 303139) (lf 303139)) (node (lf 106115288670369) (lf 936845488911941644) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129453998121) (lf 936856487383826494) (lf 62129453998121) (lf 62129453998121)) (lf 3375425))) (node (node (node (lf 1597587) (lf 105564055535656) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 950357388916310052) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 855780696961564720) (lf 130305886871693) (lf 130305886871693)) (lf 132507192107241)) (node (node (lf 7453250302387237781643) (lf 7084387480700872769566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675520901268) (lf 1071972722408276028) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 103367511432038938879508502) (lf 8560136017098110894116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16711884985)) (node (node (lf 153933104447496) (lf 864791188308672558) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091067) (lf 828759097586614280) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 8707746005082144538672) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 855771899660582926) (lf 125907840344261) (lf 125907840344261)) (lf 1117024664621465800) (lf 3293515))) (node (node (node (lf 11074117765) (lf 1597486) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 116012436733990) (lf 35737416622121) (lf 35737416622121)) (node (lf 12322848423038629232654) (lf 13960151200) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16174948529)) (node (node (lf 5301985295) (lf 116553870065704) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 6936606350433440595976) (lf 135802102669479) (lf 135802102669479)) (node (lf 729161) (lf 855785095410728998) (lf 729161) (lf 729161)) (lf 68727329366077)) (node (node (lf 10805797013) (lf 16912449582) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148511) (lf 1071957875511640072) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315693637) (lf 114361827262524) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 26940786663433) (lf 1044951121154342920) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 936852086116024334) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 3228003))) (node (node (node (lf 11208351879) (lf 1080976073842098252) (lf 11208351879) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 950357389721616432) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 132505178595529) (lf 127557308776552) (lf 132505178595529) (lf 132505178595529)) (lf 16443662549)) (node (node (lf 149536802717704) (lf 954868679756480552) (lf 149536802717704) (lf 149536802717704)) (node (lf 16711688377) (lf 855771899257929736) (lf 16711688377) (lf 16711688377)) (node (lf 2056403) (lf 114361558712362) (lf 2056403) (lf 2056403)) (lf 16846282943)) (node (node (lf 10551960965571011592206) (lf 9298023806540972556346) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702576) (lf 1098992667415445512) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 1099005864776204392) (lf 7449944167) (lf 7449944167)) (lf 3457327)) (node (node (lf 129204227498123) (lf 950362884998135822) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668971721) (lf 8560081965106489327636) (lf 128107668971721) (lf 128107668971721)) (lf 139104127590573) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 116009483894820) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1098969579281874982) (lf 1679437) (lf 1679437)) (lf 16040911055)) (node (node (lf 1006739467) (lf 11544018974) (lf 1006739467) (lf 1006739467)) (node (lf 16443138197) (lf 116011631575108) (lf 16443138197) (lf 16443138197)) (node (lf 134705007206597) (lf 7231916400593078714404) (lf 134705007206597) (lf 134705007206597)) (lf 2039929)) (node (node (lf 1237015) (lf 12886310976) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 7010510420318724866056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 7231970450385677025328) (lf 827459) (lf 827459)) (lf 3514795)) (node (node (lf 1351843) (lf 112163608428616) (lf 1351843) (lf 1351843)) (node (lf 7121298999747529801888) (lf 1062950676525318156) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108807751456828358694338600) (lf 1071984268622545000) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 131954482479144) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 950367284521107492) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960662733) (lf 1062946279820984368) (lf 130306960662733) (lf 130306960662733)) (lf 132507192074449)) (node (node (lf 1207006482449645572) (lf 109961766567966) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 1071972722542493758) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 6936741474914936373286) (lf 1777815) (lf 1777815)) (lf 8389615675)) (node (node (lf 153937533632520) (lf 12482723886) (lf 153937533632520) (lf 153937533632520)) (node (lf 16980123837) (lf 8560081958509419560968) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1071971072335527984) (lf 1925315) (lf 1925315)) (lf 3408153)) (node (node (lf 88859811120685952419553314) (lf 138555109113976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377247941) (lf 6936714440123032567822) (lf 125908377247941) (lf 125908377247941)) (lf 7315742763) (lf 3440975))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 1098994318696153126) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967755) (lf 855787294031331388) (lf 131405666967755) (lf 131405666967755)) (lf 16443662515)) (node (node (lf 113810124955783) (lf 138546786975784) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617327796375) (lf 6936615357632695353352) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 7231970444888118886438) (lf 16711885001) (lf 16711885001)) (lf 14020088509751603462204)) (node (node (lf 12684894357) (lf 7527136373262611120182) (lf 12684894357) (lf 12684894357)) (node (lf 12953575611) (lf 936852085713371144) (lf 12953575611) (lf 12953575611)) (node (lf 6778560549) (lf 1098981675520393276) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 57727649128485) (lf 950352989259120652) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 936853185627668494) (lf 114912455614661) (lf 114912455614661)) (lf 62129722662989) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 1135023667417153620) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 950367285326413872) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360118984) (lf 1062977066146562152) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980549845)) (node (node (lf 3422740499) (lf 13422362664) (lf 3422740499) (lf 3422740499)) (node (lf 34638710399019) (lf 1062937482117349384) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056347) (lf 8707709972986590625834) (lf 2056347) (lf 2056347)) (lf 2072817)) (node (node (lf 86441664369572064459407374) (lf 116560715481146) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223011888) (lf 936826797213990924) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577798375) (lf 8707718990081450033212) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 8633913990596238000266) (lf 1062965520066510862) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 747687708834709540) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8855504637150434525356) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 14161477792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249052438445024641036) (lf 846770199171924010) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 62129856946225)) (node (node (lf 10403029131) (lf 10603577374) (lf 10403029131) (lf 10403029131)) (node (lf 12416491669) (lf 129756533555308) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406036) (lf 9002803831672416895012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693419988264484952)) (node (node (lf 2080563219) (lf 13825835086) (lf 2080563219) (lf 2080563219)) (node (lf 1423205656265465914) (lf 6494019600652427411464) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942147) (lf 8781496952580097933360) (lf 942147) (lf 942147)) (lf 3293453)) (node (node (lf 1351717) (lf 138551887888456) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 936853185493450764) (lf 1630403) (lf 1630403)) (lf 136904835915977) (lf 3195205))) (node (node (node (lf 2483200005) (lf 138551552344104) (lf 2483200005) (lf 2483200005)) (node (lf 34637770743823) (lf 1098994318561935396) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629901) (lf 846774597218435122) (lf 130306960629901) (lf 130306960629901)) (lf 16175177961)) (node (node (lf 13758472325) (lf 136350046027806) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 1098994320709419076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023623) (lf 7010555472807673069606) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 1269907) (lf 1080969471201902638) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 936846588155150344) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 846777896961278002) (lf 1597603) (lf 1597603)) (lf 3522841)) (node (node (lf 100066766635142) (lf 950349690455752712) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670170696942895236) (lf 6936768483318561112078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040960235) (lf 3490133))) (node (node (node (lf 2617319431) (lf 12483584058) (lf 2617319431) (lf 2617319431)) (node (lf 7583703081) (lf 950362886877184042) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 1062952876890751036) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 113260302033034) (lf 1135007169977434152) (lf 113260302033034) (lf 113260302033034)) (node (lf 7010591510958326464662) (lf 936830095480487944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 8781496947082539794470) (lf 1007691) (lf 1007691)) (lf 16980549821)) (node (node (lf 14832279693) (lf 112162400469046) (lf 14832279693) (lf 14832279693)) (node (lf 105015911309471) (lf 9002857859474782650376) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241445) (lf 1098982775032021054) (lf 15638241445) (lf 15638241445)) (lf 3260711)) (node (node (lf 58827831894059) (lf 1062965519932293132) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912455614601) (lf 792721505279934484) (lf 114912455614601) (lf 114912455614601)) (lf 13429788191944845590604) (lf 3260781))) (node (node (node (lf 4899020807) (lf 16644595832) (lf 4899020807) (lf 4899020807)) (node (lf 16308986035) (lf 1071972721602969648) (lf 16308986035) (lf 16308986035)) (node (lf 1728595) (lf 1099008062188847212) (lf 1728595) (lf 1728595)) (lf 8121147507)) (node (node (lf 12013723795) (lf 1135019264605519912) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 6272631650169745866760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 1044949474168602666) (lf 8389369933) (lf 8389369933)) (lf 1974465)) (node (node (lf 105014031999119) (lf 138550948364346) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691389089) (lf 855771899526365196) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577781927) (lf 8781532987974186729532) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 130304007577771) (lf 950350790772703252) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443769480) (lf 114360216453156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856929839) (lf 3309941)))) (node (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 34637904994347) (lf 134154579869812) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323595) (lf 1098971778305130538) (lf 130306155323595) (lf 130306155323595)) (lf 13577312605488510992432)) (node (node (lf 11476787339) (lf 7822239229252087496734) (lf 11476787339) (lf 11476787339)) (node (lf 16443220133) (lf 950367286131720252) (lf 16443220133) (lf 16443220133)) (node (lf 679959) (lf 1044936279626416164) (lf 679959) (lf 679959)) (lf 16712114409)) (node (node (lf 10671546503) (lf 16644407416) (lf 10671546503) (lf 10671546503)) (node (lf 12953559227) (lf 936842190108573704) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 8560145030894435418160) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 1315106069256880132) (lf 138552156323916) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 97926681079912863791333380) (lf 792721504877281294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9150666052579048063176) (lf 3342661))) (node (node (node (lf 10000343173) (lf 102259078152238) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 116010826121254) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132620) (lf 1062947379332612146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175177905)) (node (node (lf 1171471) (lf 1409064) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 1099005866588143720) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8707655927592038826022) (lf 1777753) (lf 1777753)) (lf 2056379)) (node (node (lf 10671579275) (lf 13825065006) (lf 10671579275) (lf 10671579275)) (node (lf 35738356211759) (lf 882806691161735176) (lf 35738356211759) (lf 35738356211759)) (node (lf 7852597349) (lf 8707709977384637136946) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 1035927981061849222) (lf 116010825875464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 828760197500911630) (lf 13893181639) (lf 13893181639)) (lf 16846282987) (lf 3440987))) (node (node (node (lf 10134560903) (lf 954873085252239432) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685164) (lf 1044951123436044330) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071971074416623758) (lf 1062953976402378814) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13724936101522781798484)) (node (node (lf 3288457225) (lf 1080966172666970152) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651826838) (lf 792721504474628104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 8560090984400371990570) (lf 1810635) (lf 1810635)) (lf 2056383)) (node (node (lf 990895282853200012) (lf 131953610063926) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 864796144299327646) (lf 936856483759947784) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443547845) (lf 129756332228716) (lf 16443547845) (lf 16443547845)) (lf 3244331)) (node (node (lf 10994736881380117200906) (lf 950350790370050062) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912455598217) (lf 6493992585651732906004) (lf 114912455598217) (lf 114912455598217)) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 4899282953) (lf 1135039055815114819) (lf 4899282953) (lf 4899282953)) (node (lf 12685090995) (lf 950367285460631602) (lf 12685090995) (lf 12685090995)) (node (lf 1990867) (lf 6567788577942053109796) (lf 1990867) (lf 1990867)) (lf 2040055)) (node (node (lf 5704425477) (lf 1080980466318344232) (lf 5704425477) (lf 5704425477)) (node (lf 105015911276715) (lf 6936714436824497684488) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353229) (lf 846777896827060272) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 855771900802154638) (lf 112163071557696) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953575585) (lf 936842190377009164) (lf 12953575585) (lf 12953575585)) (node (lf 66528037642343) (lf 1098992670905106492) (lf 66528037642343) (lf 66528037642343)) (lf 3195197)) (node (node (lf 130304812884139) (lf 116010825973780) (lf 130304812884139) (lf 130304812884139)) (node (lf 7181279307) (lf 792724804620124198) (lf 7181279307) (lf 7181279307)) (lf 13503521126143666995246) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 1062965520469164052) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772278987) (lf 114360350670886) (lf 15772278987) (lf 15772278987)) (lf 132507192058063)) (node (node (lf 13422895238) (lf 10603528222) (lf 13422895238) (lf 13422895238)) (node (lf 16443220147) (lf 1098994319501459506) (lf 16443220147) (lf 16443220147)) (node (lf 102762974726248130400632900) (lf 828759099465662500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023655)) (node (node (lf 14295408773) (lf 1409070) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029082) (lf 6567788562548890320904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1071957878195994672) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 319523) (lf 131954281152576) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 828760197366693900) (lf 12953526449) (lf 12953526449)) (node (lf 66527500509225) (lf 1044949475510779966) (lf 66527500509225) (lf 66527500509225)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 109964249595944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 116010826104868) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 882802294725836848) (lf 121510062301381) (lf 121510062301381)) (lf 16175194349)) (node (node (lf 1155085) (lf 102265185058846) (lf 1155085) (lf 1155085)) (node (lf 1098979476094877844) (lf 1098994320172548156) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1777875) (lf 8707709969688055742500) (lf 1777875) (lf 1777875)) (lf 136904835801273)) (node (node (lf 153937533648916) (lf 12214255662) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953559213) (lf 6936768480020026228744) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 9002893910262034235440) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 30239724216359) (lf 136353669906516) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 114359947870222) (lf 112713432342661) (lf 112713432342661)) (lf 1117024664621449416) (lf 3391821))) (node (node (node (lf 13221601413) (lf 138546787147822) (lf 13221601413) (lf 13221601413)) (node (lf 3288719401) (lf 1044951123167608870) (lf 3288719401) (lf 3288719401)) (node (lf 12322920488879339945998) (lf 127555698163816) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8892402629997261095088)) (node (node (lf 25840603750411) (lf 376872) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642841255) (lf 936825697433911304) (lf 105015642841255) (lf 105015642841255)) (node (lf 991321) (lf 114361558679590) (lf 991321) (lf 991321)) (lf 14020088513050675347548)) (node (node (lf 10805797005) (lf 7084387493895012302902) (lf 10805797005) (lf 10805797005)) (node (lf 34638576082975) (lf 1098979473275912200) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315693605) (lf 1044938479991849020) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 57727649128487) (lf 1062965519663857672) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8560136005003482988558) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 3309923))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 116010826203184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178579145) (lf 129756332032108) (lf 132505178579145) (lf 132505178579145)) (lf 16712114405)) (node (node (lf 149536802701320) (lf 12885426216) (lf 149536802701320) (lf 149536802701320)) (node (lf 136352328261814) (lf 882793497022201864) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728667) (lf 1062950678538584106) (lf 1728667) (lf 1728667)) (lf 16577847487)) (node (node (lf 10551960982613777399830) (lf 109963645616186) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 9003083039456151584776) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 1071986466035187820) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 837764100167843978) (lf 950363984509779982) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311039013001) (lf 1062950677062189076) (lf 119311039013001) (lf 119311039013001)) (lf 130307497500845) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 116009618112550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 792727003643379754) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913796814)) (node (node (lf 2885787659) (lf 819741997224280094) (lf 2885787659) (lf 2885787659)) (node (lf 12685090981) (lf 14161674424) (lf 12685090981) (lf 12685090981)) (node (lf 134704470204565) (lf 936845490522554404) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164312)) (node (node (lf 188435) (lf 13423181896) (lf 188435) (lf 188435)) (node (lf 1548349) (lf 936839991085285384) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 936852088397725744) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 1368227) (lf 116561655005256) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 936852085981806604) (lf 565315) (lf 565315)) (node (lf 108807751488355205487591464) (lf 1071986467645800556) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 136350381572136) (lf 1409392645) (lf 1409392645)) (node (lf 34637770743847) (lf 1044951123033391140) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 1071953479075741744) (lf 130306155323533) (lf 130306155323533)) (lf 16175194321)) (node (node (lf 11610988683) (lf 112160789856286) (lf 11610988683) (lf 11610988683)) (node (lf 34638307680295) (lf 1098994320306765886) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 8560054953404329705510) (lf 1728711) (lf 1728711)) (lf 8255266875)) (node (node (lf 2080595987) (lf 1135009369000722478) (lf 2080595987) (lf 2080595987)) (node (lf 1548461) (lf 8707655911099364409352) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 1098992670099800112) (lf 1925283) (lf 1925283)) (lf 3424537)) (node (node (lf 88859811084653856798556166) (lf 14161477727) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 6936723447322287325198) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7449960491) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703087) (lf 950356289807319082) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 882808891795603516) (lf 114912858300559) (lf 114912858300559)) (lf 16577880243)) (node (node (lf 86871016292486) (lf 918834384642424872) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418983) (lf 936826796945555464) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006204616) (lf 936852087726637094) (lf 136354006204616) (lf 136354006204616)) (lf 16980599029)) (node (node (lf 14832378005) (lf 105565330604086) (lf 14832378005) (lf 14832378005)) (node (lf 106115691372703) (lf 8560136001704948105224) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906709733) (lf 882809992917844030) (lf 15906709733) (lf 15906709733)) (lf 3162407)) (node (node (lf 57727112224777) (lf 950356287794053132) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 9002866869972572291086) (lf 128106595147973) (lf 128106595147973)) (lf 68727060930637) (lf 3342697))) (node (node (node (lf 1122313) (lf 16107462768) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 116012436815920) (lf 12282388627) (lf 12282388627)) (node (lf 131955422773452) (lf 1071984265401319528) (lf 131955422773452) (lf 131955422773452)) (lf 16443547861)) (node (node (lf 3422773267) (lf 954875276826345512) (lf 3422773267) (lf 3422773267)) (node (lf 33539064487979) (lf 1071944681372106760) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126020867216195738) (lf 8781496949281563050026) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 2072769)) (node (node (lf 88521357582479) (lf 8855392020763685584954) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691421881) (lf 747685508469276684) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638257863) (lf 8781505966376422457404) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 1053944578863022218) (lf 1071972719321268238) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 792723705108496420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298240007368015970476) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 116011094507580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 855777398426681386) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129856913457)) (node (node (lf 11476770955) (lf 6863008537417445982238) (lf 11476770955) (lf 11476770955)) (node (lf 16443187365) (lf 130856045183086) (lf 16443187365) (lf 16443187365)) (node (lf 9003002017000365523092) (lf 8560090981101837107236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693419988130267224)) (node (node (lf 3691241495) (lf 14228488276) (lf 3691241495) (lf 3691241495)) (node (lf 173731159187514) (lf 828755799051681800) (lf 173731159187514) (lf 173731159187514)) (node (lf 106994141370981130044981282) (lf 9002857881465015205936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 1315073083908046852) (lf 116561923440716) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1663171) (lf 1044949472155336716) (lf 1663171) (lf 1663171)) (lf 132506789388489) (lf 3227973))) (node (node (node (lf 4630683653) (lf 107214598930486) (lf 4630683653) (lf 4630683653)) (node (lf 61027123585067) (lf 950352991003951142) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132676) (lf 855781796473192498) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057856721)) (node (node (lf 112711552835717) (lf 138549069316126) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503480342) (lf 134154580263028) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1630359) (lf 7231916401692590342182) (lf 1630359) (lf 1630359)) (lf 16980598971)) (node (node (lf 1269899) (lf 1135012667535654958) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 8560090965708674318344) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 855785096216035378) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 126456052375714) (lf 950350789967396872) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172895966150788) (lf 7231916388498450808846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846266603) (lf 3359063))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 7583834161) (lf 950363986388828202) (lf 7583834161) (lf 7583834161)) (node (lf 1071971074416656582) (lf 1071960076145508412) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 66528306159701)) (node (node (lf 113260302033030) (lf 864793387331960872) (lf 113260302033030) (lf 113260302033030)) (node (lf 9076653869361651925158) (lf 738678308946083848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 6936768498711723900970) (lf 614427) (lf 614427)) (lf 9335178535360133824700)) (node (node (lf 846764701211852940) (lf 113261912113206) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325111) (lf 936853185225015304) (lf 12819325111) (lf 12819325111)) (node (lf 16443613413) (lf 1062957276547874884) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 10994520702000933650442) (lf 1071972719187050508) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147913) (lf 846764700808478740) (lf 128106595147913) (lf 128106595147913)) (lf 13429788193594314358860) (lf 3309933))) (node (node (node (lf 73733) (lf 16912769148) (lf 73733) (lf 73733)) (node (lf 102816619585683) (lf 1098994319367241776) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 1099009161700474990) (lf 696403) (lf 696403)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 13825065000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 6493992579054663139336) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832804045) (lf 7010564485504485965872) (lf 14832804045) (lf 14832804045)) (lf 16712081601)) (node (node (lf 720663361889681550) (lf 9298239979323086733370) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953575609) (lf 114359947853836) (lf 12953575609) (lf 12953575609)) (node (lf 15503777959) (lf 1044949475376562236) (lf 15503777959) (lf 15503777959)) (lf 3473719)) (node (node (lf 103915460059301) (lf 950352989795991572) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443753096) (lf 1044925284241702948) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129856897071) (lf 3342709)))) (node (node (node (node (lf 1204363) (lf 1135014319085289502) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 950350791846445092) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 801737501433020464) (lf 114912724082829) (lf 114912724082829)) (lf 1657386792662171696)) (node (node (lf 13624270987) (lf 100066161770526) (lf 13624270987) (lf 13624270987)) (node (lf 16443023509) (lf 116012436914236) (lf 16443023509) (lf 16443023509)) (node (lf 974919) (lf 1062950678135930916) (lf 974919) (lf 974919)) (lf 16712114393)) (node (node (lf 12282224791) (lf 16912842876) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 8560054936911655288840) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 8707718983484380266544) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 11611185285) (lf 9298239989218691383372) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115941660810297348) (lf 801728704132038670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117024664621465828) (lf 3293511))) (node (node (node (lf 11074084997) (lf 109964249595950) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 950362886608748582) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 103366442352700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175145169)) (node (node (lf 3154239499) (lf 102258474074152) (lf 3154239499) (lf 3154239499)) (node (lf 105015777091735) (lf 1099008065611399276) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901717) (lf 9002803832771928522790) (lf 8120901717) (lf 8120901717)) (lf 16846315707)) (node (node (lf 12550660251) (lf 14227767342) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 114361558433800) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 8707718984583891894322) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 26940786663461) (lf 950362884595482632) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 846777894545358862) (lf 15503794375) (lf 15503794375)) (lf 16040943819) (lf 3318163))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 131954281685164) (lf 1062965521945559082) (lf 131954281685164) (lf 131954281685164)) (node (lf 1071970524325265550) (lf 1098982773421408318) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13724936103172250566740)) (node (node (lf 3288440841) (lf 1116994970222805032) (lf 3288440841) (lf 3288440841)) (node (lf 9076653868811560468630) (lf 801728703729385480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 8707664936990316838954) (lf 2056413) (lf 2056413)) (lf 2023615)) (node (node (lf 990895282450497676) (lf 136351656640566) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1581121) (lf 1044949471886901256) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 134154378739828) (lf 16443547813) (lf 16443547813)) (lf 3260715)) (node (node (lf 90068884532267569981440010) (lf 950352989393338382) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906181) (lf 6494001592850987663380) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091597) (lf 3244399))) (node (node (node (lf 4899282953) (lf 1135039060579942512) (lf 4899282953) (lf 4899282953)) (node (lf 12416606373) (lf 116012436832306) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 828753601907441700) (lf 1728659) (lf 1728659)) (lf 16712130791)) (node (node (lf 1243039678052057092) (lf 16107044904) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 102816351084699) (lf 936838891573641224) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 855785096081817648) (lf 1810637) (lf 1810637)) (lf 3227907)) (node (node (lf 855771350710796430) (lf 9298077853035035983936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557171377) (lf 828759097855049740) (lf 106115557171377) (lf 106115557171377)) (node (lf 66528037642341) (lf 8707908141265799938108) (lf 66528037642341) (lf 66528037642341)) (lf 3244349)) (node (node (lf 130303739125901) (lf 950362885400789012) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291179273090748661770) (lf 801732003874881574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 110620845065368920025317422) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p25896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9656780db158d1bf60a083068b131fe43bf44318aca185c2c444218b8613ba1dbc7f90fa50c561c98433076d079e1c78549090a0e820d1c431084213ba014ce1716ca2cfc18a81a300922b5470b8b65009a2d742428e1d169a00a40078b3f033e09fc59a818b01d603fc39286fd0ece09ac17781e716391fbe40487668e6b0d8417683128e1f1c3c39a41a39c2e2d9459f81a3062b192418a41a3967e068c18ac27f1669068e43d83151c2e2d9470e8b4d16c21b142a18de515aa373c595818b04c603ac3f786fd0ece09ac1758b57034615542b08b5f16ba18641c787c31be9068e70e8b4d1bca2b54075818b04c61fbc37e876704d60bbc58e8e1716ca21ec5b086c50a8606340d181f9158e00bc3fa8481090a2d741c983b709fa1b5c43ec4e908791fd632e80ff0e0e1fd23f7ce1716ca38745a6887b16c21b142a18de515aa1f443f7865d090212145ae83930ac20edc20689c290f7379456a8b3f1c3a2d3470b8b65031a156c0d181fb04fe2c7470a8b3503120bbc32480eb04d638242ebc76b0ff21d7218acde515aa2cfc70e8b4d1c2e2d946e78b2b16c2150c36283151c3e2d7c30c887d124221ec482887f04fe06840e38b35161e192407587c316c637743b386fd0fa21fbc2eb865d081a38926eec573031a37723e1c5ab0aca1f0a70fc3151c2e2d9470e8b4d16c21b142a18b3f1b9e1554351859f04fe158c2b58b3516c6364c0c586490b5621f43e1c5d10a2e1f4440487c2862b385c5b28e1d169a2d8436285431bca2b5459f8611062a2d7c351862b16c609fc2d58b350ba2062c32480eb0fa21bf43b3826b04d20bac1568b5706ee0b9a18ace1716ca38745a68b610d8a2b5459f8dcf165615ec323827f166a062c32480eb0dc22d5c175836104d60c5470f87669bbb37741344e25890212141db8b5c9c470e4c1db49c38726385c5b28e1d169a2d8436285431b9e2cac0c689c30baa175c2d486110c32364c5af856b0a6e167c33d8e218d72194a3f9c56b0b3d1e663cc87e10fe5387e404877a9c3b0a3c59f45f18b5a062404784110be1386e0da81b7002e148c0f74e19836e15c45af41e7831a0ba40f34e17852e2cfa2f8c5f103b5385658e8dcf165636fc10f8e1500ca2b3a70acb1d1b9e2cac0c68dbf044206e42b98b628fb31c2c3ec4e1390121d3a708c56b0d3a167a3a9c40d01591c0638087529c1f1d8c3e4c5170e161f22706c5ad03b1382e2f5868b8b6e16e427741b38a6e009c0d98537004e1a2c09082dc9c1338240ec8ac70b5a08345b04e09811e075a703c7511c0b202c3ad4ded831a38140d185190a3637b2702c00d001e06e429181ea9c071d9c40487ee9c0316ec0f5476d81d60992381c7030ed937fe09c83069bfb023c18981d71bf737c43bd4df9831a068a6fbc393009a15841d94df58dc22d8a6f9c393009a15841da472985fa36a2383c7070e5137c640487588ed31d4440587689bbb0ab40db40078316001c0288269055a06ea6e7cdcf1bba2cfa6f6c1b90883005c0f5443b8882137421d4de79b62057a6e7cdcf16ba15841028b6104022d341018ac703e22c740cf85ad1bca2b546f38b3505162d942a18b650d8a2b54017808f0b5a270c6f68def8baa02b43eb87158f7e1c526f6c393081a0ecc1db8deb899237a627d84949bcf00bc1c9808f03120bbc07581dd0eb21bf43888725015a03fc2068481076d379614a8b3e9b9f080c56381f1163a023c1028b610b5a06241008b4d0a8a10440198de5166a0bbc0ee8dcf0eb13796019838f05120a2c56a8b65090a02b41d08de38e2637863fc87969b9f1bf46e74ddd831a376c5ae8ddd001e00a40248ad504fe0a5c1478b3516ca2d340c580eb0c92121407f87250dfa1d9c13582e905de079c58e4ddf811e02b26eecddb16ba06340d1829504fe0a5c147851b0a72156c56a8b3516ca2d345b080eb090a062c32486c50cba1fbc37e876704d60ba417781e91639376e0c6804d0ac2068a6ecc7d31baf1fe43a34dd580ca06e26e9c4430bf537462a380350339373e38880ac8f8b1c043e2851696b317040f545f18ba61d6440487d08bdf17bc28d85f09663062402c8231035d2c8638c80d790361cda06ac0d5002e035a58dc0550ace06ba58acb1516362ca411b8b309637088410e8b58962b2c54590822b16352c365868b03162a088c58d4b0d9b9e2c3410e8b049b9f08bc10d8b289b9b0cbc0cf81050555372e09b8dc9814613ba6e3c64d0aa219c26e2c09d0b7607ba6e1c36b1b831ffc40087888f471fa43d14dbf961e2cac10d8b1c8b4f18fc2d2c5a70a3216926dec64504c12c060e381bf160136ee099817687bf0f7c1e784ba9b73170430746c18d821afc29b43f79b3e05fc09ec13d004d0fc61fb84a907e136de1c9848f0aba0eda6dac5bf0b7a13ba6d9c40709de16f422f4db1826a04dc013459190221eca2c7c5910a0e163a6d7c13d014910561fd84148f63102422f46d989761b6427746e389761b8c277470d8e1a1ec26d6c3bd0802118422c4dab877a11726d4c5c103dd369e0958da58e6e206c395430583ce07ac09c85c30b8a13ba181c30509da0c0a6d1c5ad0ba136862b285af0bfd367e08c813b02fd36762ec85e50a6d366e09f81789b33131c3494d97826605e26cac11702cd364e5b18b610c2a2caa04ac095013213ba6c8c1850335) (q (ReplayFast.packedGroup 6 0x11f432940f788fe03da0dec18f037906e60c781b8836f063c0db41b5831e06d224bc479092d124e23c849288170e5c20543b187260ec21d9c393076507be0c881ee83d306440f441ed832207b20f5c19103d52cd63948b3484f7064c13d4e9b86aa3a6a1a7c181069d38863418e209b7f063c6df4ded83e237b2766c00f01a13b2e099835b023e05fa24ac4cb09f611e408484948cd301e445e44d782ca135c22244958cd21252764c03b01013b1e2a886710a4a167a746c4fb08f204247464ec5877a12ea3cbc2550c410ede1db87969d731e4440b407f898e01fc2c38eb89d8704ac71386949c87141472146b581f23942359c6b50d6614da760c4ed0dad1e8640087a08e5f1cbc400878906cd3ae675c812a8ed71fe43b54ebf88fe12ea645c07d19153af6344835c9d7719e434a4e878a0a3a1a75cc4a30d29322e64580e50f42200438e4eb78f561c6275ac6230ffe20043f24eb384a60daa758c73b1d5f1dd415b470580161efc3824b5983222d62756c54f0a6d3aae0df8c209d5301e40954d958a0a0d246ca47b5877a39723c8c7c10f691c8e3c887229d4f19fc38e47ab90361eaa700c03d010104b60c88e00824b04b424d81249d4b0adc751c7730f093a8633f87889d3f126c24c82b6892311e42484e3188f238c2645c587098601f41dc83ca8fcf1fa43f3480f965232d40e08c8a8ecb1fa43b242d785ae203a39bc33b02220d9c39b87b28f1b141412580c10f1a0da274ece3b0f0d3a062638e8082173a0c34941038216040a74dc11f1d3304fc0bf4e9789f21b5a74ac40109dd3a4e275843e9ccf0aac15d82a89c8b1af409c8e4485af20443fe42d585aa12e416b468f8b02399c3474e9189be13841834e8f88ee19642444e8d8cda1252745c31106cd3a2608f835b1b2d3a1e0b38e858e6e0daa741c5910ff937ae23c8dea9d03049c7138d989cff19646cc4e7d807602ea3b9c81b0ee539ee3fe869290ff1a4c43f87728f6f04e473944a590361edc2524e798d061a1c29b4e7784c60ad273ac325060d37a623c8de88f1f1e443c74e738a020cc40ad47af8fd21eba738c07b025539be20084569cdb0d646cd4e6b8986160434a434f82660d3a734c07b15d1399e24f83ca9ccb12e4731c34b1b351d063c887409cc31cec15a877590021dd233fc8010e5d19ee33f867b0a6d040e08180269cbf196c3bf87f18ff21fc272ec60908ad396e0c083531b2d3966229860e9c831aec35c85369c4311f4710473f8e7e39041b44e578472345272ac6bd06b21ba2729c32102bd394623c849489230e8c2484e378d8a30b23c6c78d1c6e05a2727c479092139366d281269c9704443d94e49826605fa044c3c10975021e043800d0111198633086670a6d391e35683110d91391613683069c8704440b3434f869e047c0bc472d898211dc3964e418f821e3271fc355023e366a71ec3bd07e938ee408880e8f67141419d813102cd1cb624481270f6620443964e398186039271bc7c10e7d38d603780e48e6f1cdc40d8784833700e40cd4e33899213ec2494e3189ee0e8c2494e2f898e04aa716c09716b138ae2bb8575097506ee0c78577037538a6297852300be06e2713c8050e671f043994e258fde1d0a70fc54f0b3d38762a8859e8e8f010c01340a1814213ba2c4c5890e8d386626684ba888315cc2e084410379385e33e86a89c2b16bc11c809103b536fe2b88dd48eb701940c982c703691d3e2b98dbe8a0f016411881850e9e06bc283850f03322bfc6fa474f830a1d3c3a8880910161d0c3ad81990a1237d2704c0cf1bfb018c25d47818fc21e026fac0910462076a6eec63106f609826dfc193058e06da5b2c2c71b252d8e0b9835c8e531ca459f4b61813a07aa587c38f08220e8257fcdf10e851e6e3df879a886b384c3a1419d830a0672212c425086a13ba211c42309dd16362b3858c86e70dcc1304ad583e607b2563c6131c291ca6394828115aa09f45a6828316ca00a457f81850a9600d40ce87470ff21f4c58786110c6218f45634b0f8e520e1c13047c38c261f0a567c3c1004d2b1e5b18b610d8a38523acc38f090a0e7a394cb2b00522bfc39481bf161e0aec0c981cd1c311ca659587291b7e0aec0c981b505d200a457f8065159e09f45a68ac70e861d1c40487f90eb21dfc6fa8b1d043e02446ee4dbf8e520aec0c98dbf0a4a06da6dfc193057609ec00c81b49b27064c291852b037a006413d47678326005c00f81bd0a4a09ea394cb2b03262c3c3b382251b7e089c1118acf16c62d5c04e87288ecf1d9c4048743158f00a457f892105062d92490c1850a9606623b3cb0f032600a457f8185050209f41418ad5169a2d947048767163a37f41768b570dc22d8c2b485af12411d9e0148aff030a2d3401a81970e8e1fe43e9854b158e17042dd87671b252b1e5958e17158e036c567809d03dd385e04b81ee9b272d845b18d931c2b16ac2e84e0980522bfc0c28b2b15aa00d40cb87470ff21dfc58782e91bfa37d458e4dfd8eb21d3c0ec81d70a1e00140d74df585d20bf45ab8de586c20c4a6eec18503ad373e30885ea9b6f132425d4b5d830a15040ce41bb80d606ea3fbc04b1b6d1c2e38587f68283050c0a080269387062417683611bf924860c4874f0eb206bc00281da90ff206c3fd487b8eba1c0459847678d8a2d8237dc6fb0015) (ReplayFast.packedGroup 6 0x20ac4228583034e332257bcc9d168207046644af395ee07340e381d115e52bde57b81cf03862c1257bcfad15ed2c1e59b81cf03862c1a59bccc103822cda7dfc1c303313ef60e181c719113eee3128e1e9f7321d42c0885e9f6f006c00e8e789f6b00fc7d9c55b1bf13ec63bf8dd703393ebe2e081e89f5b072463d4fab868e24a278dc5731e3505860c081609f53033406580269f4f149c296860e9f4b06f434385730dd138c627d8e4e8d6b1eec33f86b496d313242488e310caa03e45b44f6789923d9a7d1c4fb1ef9049e26381269e93131c7a44fa18272057235ac4c71d9e1ad40934b698cf22da27cfc4df09c20c227cece2b03793e6e2648e309f3316e420544d389920fd2252c0f7004d0ff6021804709250586099815c827b3e2c0be817b023a04f20acc4fb1b2e3e2c09984ad023a05ec0ac84930126011c013415782ae13840b043bb8126034a02bc4d307f60ff4252851700ae0eea7cbc58b0f721d327cac13309fe056a7c9cc1f18460bbc6074f91827e05ea7c7c4ad096e0fca7c6c18106593836306839c827704ec70646cd8d260b5c366432d8a020cb27c5c1191b2d0cb6196813302b53e262f4843e9f0f114c2374f8587f6111a7c1c6551d013e0635b83069dab047476a410b8cb2042a7bfc5cf0d5a1b2a085c10b090d3df609c831d02b52eae06e8baa9ef719e47864f798d761ba2389cdd70e2537161078dc5043139360888e4d1c853dde0258e229eeb0f941e984ba9ee715bc2b684ba9ee3118421c458983320c662c483189edf044c0934f6d898e1eec33f86950946049a7b5c091043e075a096c1ff02593da60f185369e1b12fc32c84f31e192da60898e8095932da456480df17393d9e1de846507e93d9609c8f389ec70ea40838e329ec31f642e94f5f9b4a3b42207c40f0f3d3d7604e802680171f24038800a9eb7114c2384f598caa1eec7674f57812e07aa7aac05f1d913d4e1cb84ee9e5f243479786f512353d461a389069e9f19647744f4d849e03040724f4b897205fa7a4c07b0b023bc27a3c3491e8b03040b54f2f9e5e1bbc4864f438aae3cd62da85369e5f245c48f8f2f1e693cee0078f3a9e8309b479cc6bd060d3cd64868181111a044479c8f35123a22f479fc0791e6e201479ec73302553cee27f80b11bcd3ce632c86f312393cde2c186969e6b1bcc4864f3381860592798c4ff09dd3cbe26089168f3b0674306c79d0e99182e306860b0a6d3cb62ac83b29e57101421f47418e82201a794c6bd0dd13c9e785815e9e4b12d41fa4f23877a115a26ac5cf09aa104a790c04707613c7e275843c9e3b0ed42ac843c9e33140478c4f1b80ca06f278cce7306623b0278bcf010dad3b6635b8ed89e2b15847114f1398ca301c0e18bf49b8f0a846e382aa9da30d140988ed09e230ef42374f0f8ad6183a786c10b09113c2e02383b29d733ae436344d78cfe135a784c0cd1b753c1e04980ba9dc711947714e75823e39d2782c41709ab13543634f03823e1a241ad82d89dcf131432a849707320f2677383c89e0313a421f4eff8d120d6c3744efd80b6020a044c06301113bee22986e88833172405384189df3128c3494ef78d0a09c43294ef5812a02ea779c30109dd3bc676d8e271d753bbe01e80829ddb1494338426f823609ba76ec0b11db93bae04e8b5889af1cec3d684d69dd33b6c7138ece9dcf128409546b58caa1ad222acdb508aa102a772c11f06b61a2416e4ee3877a1162770c4c91d193b7e19886d69dbb101421c4edb822604aa3ffc1210ffd3b6619286d68e1b1c343f54ed7821219c276ac119004d39ee2e7861e84df09bc07b4e7586b605e2396c4c10cb213cc244872d0b22128c73d444587f6111270dc5411b21383608c80f69beb15cc0de4dd19b6a183a58dc4971bee0aaa394c72900520a8a587ce2504d12c062a983b295ab1adc73a4ac784da0b524e1c04b0765206e20e84ee90230ef41f6480b807a010424948098242200603084ba8fff046c01344d78a06135a003c18f000d0c160c883048ff308744e147b588ca1ed20cdc54d03351fa60c88e1a8fc714ec56347e183222b523edc1871be91f3e2a28b0e8883064422047c7838a2c023b6c18b0ed91f060e48b1a8f7f062470647bd830a37420b4c50502d106ae0c381aa84d3062c13442678316099a135c18b04d509960c58264835f061c0d741ad830e06b20edc18903b5075e0c481d683bb06240ee41d9831207620efc18903bd0e761c7839c873f0e3c1cf43a1871e0e820ccc185033111162818444891311dc244448788ee121a0b6c50502d90596282816482d714140b544498a061122223c503088d065e0c281968e431f0439046ff8ff21bfa3cac80b0f291df6405877c8e8b202c3a2471f8fd21c7a3ddc8010ffd1c2640887088f4f20443d3479f90361e7a3bcc81b0ef11e0e3c187e28f731e0c3e7479d8f061e721ffc7bf07fd0eee3df83ba8e4f1f8439346fb90121bea3d2c8090fb5145e3e3851689b31ef426c479f8f721362384c7bb09b10ffe3d283fe87771e7c1dd400b8e12002a37fc6ff00153b4e2b381b1830e06c2768c11702cf14140b34491899213dc2484ecf8cf23662719c4791c65079e01b81e69c2b062470a4b6183222d826eac18f1ba938b60c88e2c9b8b06446e24da9832236a21d7c393075d0ed61c983b48ca7))) (q (q (ReplayFast.packedGroup 6 0x7e416c8ce710ae1ffa6aec0b3015e103423c82a103263574239846f1c66132476283930ffd3ae627d84791d72173c6a98f511215428e3618fc50bd61aec2dc86e909de19cc09c9057898e044482b86ad1e7e236a83bc5570ab2125a28ec51d0a5617aa75cc1390d7a41d483b830881770ca41af89910b9e13ec85086c3081a3e8c0ad8b1b0cca02ec0ab81351892081c106838d1d720a8205dc4fb02b604dc0ab85ef01763d8c2398c66a1430d7c3088990a13f03147c2416d81ae05b284ecda5024d426e39580d71e8e24fa82bd0570d25426604b80baa12f0784184509586862252849c4fb20e337ac8385091a08623ea847c7fb01ae3d1a846c5570ce1422633c87bb0eea3b3c15a865504c60a9283cc07911b53d7e7af9042a08f13ec2774f4589f6125a730c7751ced26961a3901493231bd4085426f826a09ba196c1111e89042e730898702162644263832d069e257433c9078865b0d3c4ae8679030204cc19689ab208e269427d81598652056a085c10b134a0424437887103020d4c0ac410b869e257433c810b20f341e437789aa82170d3c4ae8679065213c4263886f10e20604099840d065a056c0ab89ab09be042c1cc818102660d4c72d8f8b02f612b425b84b9023a024c37480271f0e4222845c1331b2e05ec0499044a11300ec1f74f1187e63c441f84e619cc2261a843c1830f6d421636186f8a10715647bb5081877a414283dc05f010939864598e61033625c408888ff20861cac06b907b202941fe2ab907d9f8a3de42f5507b868e250283cc0f902123c344d24e6192ba19e40888e6112e23b441a2873b0f7619fc3ba8fc71db60adc0e488fe9cc30ca44ae8139069a1af418382630cf204444a08f470692398283bc47909f60c1283ac6bd1b920c2258dce5109922c6a839c60b1e5141c66fb8496a0df0634150506d8b92195436b42d785ae1a42835c7e70f1534fe7908d3f07611cde18887368e1b17e4834870d0c3d41a62fc8f84a0cf3a741b44e8581820d04742816a9d6b094445e46959d6a1a52832c2531179418e1b58ea30569418674e836ca0bf0cfc0888ee91d9e1fec40380d70f1e05ac06e836a9d0f04c419d8e86a0bb131c34a505b88223482761c4c71d8541666208c3f05da304a82bc2d70d8d339e6a48ce705de34ea82ac0b3065e34fe082815699e304dc057815c99bf337c6788d3f05de35b266fd05519da0bac66f505585e20bb469e5053872a11ec25d4d178326063c16d4be19a1a345c2428be0a0a30fd41f7904f8aa6388a826c05b0076021278cc135032609ec2988db08d2f278c25d46918d22126434b4c83897e320a739c2ab0542193413d441986623c6420c81568e8f0cc473981010e8e0572825c4fb02720c84824c10902b5411e27a839b0215411608e80f1004d3e5e0e68f969eff13d47bf5043898e3aa2774c4c71dd13cde2638f369de3131c778478d86821e32708c5511c213efe2a08fbea083131c4d34f47822e3d1a7a0c3571e813f1e2638eba9db7131c76d43ff87220ffa7ddc56b1f753f0e2048fc29dbb14047e34e4589fe3b720cdc3571c8906160c2819a8f9f00cc3e74db78e7e05a23d9c7e70c451e7e23c8db6893b035c28286ad0f6604c424e879e9c8b0c84722503f88f213ec22ac4ef013e1152249c39309f60424249503d8cfa12ea81dc3111efd40e6620836118412e266a48b890822350a81bc50102b93ee618e8139069a3ce2648c83b10c613fc05c843e990719642444b119b1634a430a8d8c95e73ee443847c795e632443e38c8303962c4281ac1e9042140ce280839708f640c609c86b709dd40be358839708f6140409984ee99770e5c1ca8e5c99232bcc5968c91038232ea816c4fb09253ae61a8827a8fc3025c3f0448989e63ae4244481188ca20422dec56b0b7a14da18ac0470ab20c52766c00d1d9940ae1448306a053064c0c8830a825b025c09650278b8e14da3e0c1870f811fd632487f49c4b38941354fb3808a3eca812c51b1bf1408e2aa9021808a37e257fcaff1a11407e2d781d8a03b15c40db501b8c9209aa80cc1cd11791c2e385874ca02f15c415e81b6a02b04c472150138aaa00fc6fc50118f4a1f2a7ffc54b1ffd403e2b8900d8c6a387a805c3e9010906f62b881bca0132bfc0ce45f18a8a17c2803c57100be06f2802c5ad03b5400e32480eb161e0672800c05f01013b0e0888ec29fff00c40ce4ffd8e9a1f642e84ffb8ae606da7fcc065036924c606189309fef017c0dc4ff580be06d27f9c05f1fe315c40dc4fef8d3a19c27f6c0551fbd3fae02f8fe98ae606e211ac2350122076a0d8c05503613f9e2d781da9f2f150430b85651f2e06627f2c6171fc715942c54fe180b208fc7efc569035d3f762ed85369fb702746d44fd98f721d5a6b2c5731ba934260188196856732846b281cd1a110ac615984a305613f5e0e681cf1649123e151848f05413f560168d909fa716ec0fa8b609fa3151c7e68fcf9bb2174a72cc5b50ae618a472c4fcd806236427e5c3dd1bed3f26047821b03b53f1e1928fa09f8b16d42f546078c0e0f0c22b4fc3819636ba7e0c3e30aa601041da47c38a761f0a7d6c0651f49330627f80b902bd07a60f481ef012e0862639c0410aa60f8c1d945ed8b76156c0fd85ec98df160c2c088ec966f31cc617861918dd2c16438887510a2) (ReplayFast.packedGroup 6 0x7e484c509d865e2432847c68906ae3ca2846c559075d394e2808e52a10f38b41844e5382720c940af4dc38272394a331c66b0cc614da349cdc30d25417e35e907520af0c24810c5c508153cce12580e29d0b092c08b8e849e4f03e40af4e35817a38d2782ccfd03e63382741c36b1d42049a567c395159d39863d38e3b1e091c36127870c920b095c4824e438f120daa717c71f01c9372605787fe9ab32c8407144c380f6130a3bac5cf0d8d0c166e483048e1f19e4349412f8f7619fc3ba8fc71d9e049c71782b5056e19240758f268177408473086c31ab2044405d81631d1e3ccc174908701f2049c395867f0e1e035c3b98789100e390c1b3812f062e1dfc3b58e830cf20ad480d8ece9e671a340b1835d1d1e3cca741ce83124d408e832891aa043066c7308d5902223c5437681111d0e3e8e7d1894104a6231a7d1c245049a23fa793c26b0ed21f02761c1091d85357626f8d5c9cc3356408880bb02c63c9c730818320963e8c7d88927127e403632c905e9f6304447414fa39d0625127a8c6590d913cce0c182e718813c9e0cd8e619ab204447308f159d0624b2778c7371215398608887371d0e251412289029ab3356473081110176058c499819b129e060c3db8f4701f24272763c6870dd1398605d898b1d8e253c730896302c624cc77889830cb2423c7674ef18306412a761c66f1bd1398605d890d068a19e408880bb081a0cbc768852b0e7639847614ec783363562761c6550cb2260c08490930551356605d89630222356480a873b0cfe410c4734eb9867e1cac33f80d70ee61e240b582b7044a0daa747c341067e249a741c24b1d0937363cd839e9b1703248344d699b521d046b3c13709dd3576276815e9ab335641a0833b125935664b18d57868e24ca6a9cdb10e631ffc3984d3b89c6117a650c51f0a4e167a5cbc519172d167628f85270b3914a629085290b3d327e10190229907117c317845898df024c62f4c6383ea17ba62fc05b019d31760268f1497cf146c291859e932301e4761416d87d2169205dc6ef01760d7c4c8816d12ea240c0cd858300f23bc44b0416d822204c44818945208603041a3816d0e552c0627d84971bd641dc7934a9389f60ca40848b1a8fc306d40db80691c551ece08481568e83028c0f7473187821e7a355c18d0322083a2dcc19304ee06ca295cecf0e823b42207c0790b063bc205dcc5f0176196454985cf11f6160c08890910e6209543d9437d87b62c021bac313007215347d842b3897e3a3a05dcc5f01762a4c2e780f909ea103c0a681450fc21aac3568be705660dd41408306856713d407c85cf0fc21ab45f386ab028a05340a786110d8610341be834d061235a454c838b0bde07ec2dd84ef0bd616e42a78c5d1942356415983c50a550df6146837d060d14ae3968c1c881f2a4c2e7840f18ea13d405d80f91526317c2e787e10d5a2f9c29586110d8610342f7832b069a0a047b24be7898e25b446d8e8f1d063cda3f0cc830d8e23ec40987bb1e6d14ae2078c4a8a0b04e435e8308881f317c05d8a930b9e1844361840d0d1a2f9c763852b06520a3414f8299081e0d346318ce706f607a2207c4f501762a4c2e7868d081a1b0c62f861117ce3b1c1948299051a14ac3fb8505071a3d9463181310d5a337c36387e1081e2032631c8db0b0635822dcc5590b7217aa62fc10901753176308840d08e6357a261c4c30d1d307601c854d073e1e6c3a58d9097b716ec2f54b978a4617aa5c6c5bb03dd2a4e1af8990881f355c549840f17191fe602d80808e6b063415445ed841a17ba295c51b0a5619c21c1c55f040640821c0c2c704f502ee1c083890e6a0e041c190a101760d7c4c8837d071610342f685cf1ad2341432c825511f517b63fc81390d7a0c242f682aa8ff31b0c28e85ef0d1a0aac1528dcd041a07ec2ad8e230bd63f1429185b7201a1ba4255868904f600640408f1108e631bc67a8d77172e361c3fc8d288e6b0e041c4835f214202ec4c883810d1a1b0c1c5840d17ce173c7638d051ac2160c12788c68ce734146b086171acd0e061af89910b9e02ec850840d18ba2f6c3398c750702055c1bb838717b619cc36185ef062a07fc106873497b7196447d82e10b0601e477889588e6b316462f8bf917b6318c6188c1d006a15347d887348ce71b0c3468be705060b8419483771eca19ca62ec40d21420d7c4c885cf18ba312436185ef0656055c10682aa98bb42841af89910176103434686c317ce173c6244c3d8aba011c7114be78a3a4232165c1111e650b2616582c9097503a627d829720e102ee194835f1322173c27d90a109ea103434680bb07120ddc7d1815702b613b409a82e101d219cc6f584730b4a31bc6c546738caa0a0c62a8c5d187a0bac4a488db00f23ba2074c6c30bde147483b8fc5041a09ec37482a90ce6195482b40bb86be264419490a101760df41c5840d09ea11e427d85cf1636195433790a3081a13ec58d86650cde11e475c80e902721af47b29075061213bc0c981e3072e102c73c907281d3103427d8b1b0b9e341475c8d531a9203a410c828b1a760bac12a88da81d3103427d8b1b0caa19942e78d051d72120427a8d5d01d20a2c0fc905719ce19e44a440e997ce0a8464f827b006a03a407f87270e9209540cb4d5d816602bc20684fb16361a246ae818d0516)) (q (ReplayFast.packedGroup 6 0x1be28b3c7a50bf545963dc858a8eb300dc3ac516380ba020280dc0eb2035458602383b31bd6388a8afc3c50105457624280370feb03ac3fa412f8cf204ba8adc07b0b020dac3c487a10cfe0f2e1e58e708d6b044c35a460d8c1a06128acc4c9010d455e03280d2801701dc0054e759cea13b477f4ef39daa12ea17fc2ff1de5049e77c81269d433a84092515584a20392773cee701f204921b1c24506c5454e7b985a0a2a304246f4514f8aae17aa2dfc5bf0815390e33f8e429b4f04446d34ec5899a3b120b0c4ff02c13c5e27e85e91e2d3e2627e8f889bc713fc6f1514d89fe434c21f514b9f3e3e828a4c193031e0b52679c13f0d7a0d6418440058ad216bc1198004963b33cc1e38b1c9d8f06dc7fd8ec6a19b153c2f550b189fe42c283bc31120ed1e5e2c18796a1830ce448350a98042034a730c5670b5a1f6a366c6cd014e13c42e78e7f0cb239843fe46cd89e212fc2e786591e1a1b3407c90c09bc704e4854489196e2036456e488fa19a224444b8339111d224619b833d1121025636d8095229213ba495cde30159026e04d813301a124964958893068a2492491c2f1045e0abc49151499b6a113420551478c8a097a4c8c583132145162628f6e87bf15b47b983df076a132c2d24e198b42167c3408e189b4f01e42608da720291e7601c879d0739425e0138141212d180e3018f22a28705cc06a41b1805a06c421a8d90a28300f43fc508b8a8e3f32822c2270bfd05e609f817922260414845904502ba02747cf513f820a422a89ec31106720d9a89dc2150536084a89cc06b037141de126833906d129ae3708a6a9e973d2c37450398e0a1d8243dd039187d1f6e43d87da9c4b075c0ec80030012142628485111c4a0672728d077092e394421984c91e15409e23d847d09c6139481347998a921e6211ac5ad046944de6f887be9b9b151c01a8dcd0f791e6624287590f32197a89ac2bb036d44ce60b8c4d05d60bc460a50c38eba375c3b590c2982f0bac1778c16a263023c2d681dc9b9b1d2c2428dcc9c3f18e470f4dd99bb20672897c017001e0202353c6a707ca1692896c64904d11d5e3ab8763000b06bc00281daa257047c88784ed02fd39c62628e7082c30cac05c8160a253016c1dd4d3f881a12041cd8d3f15cd449e08280b302bd44968918f1108e5448e2668472a243101c22f493584a2095449a48898032007c0694883911622242e78882a22344445f850a7849232d2231c4ff0802118c853508b8296422a88fc7451b21447604e81eea237003c069505f86b204fc24dc6bd20bd0f2e24d84a1079540ae09f86bd1caa3bac1844fad853640aa7d2cfa51f5a04740bf4159830204cc27d810902b144660998f52a22f016411281aea22b321c64e81c718fd444e099817aa22330840e68c46a21f1a24374510d857a06d2885c3371d1544262dd8b609e33048416c416982620cec0b44e1189fe17a419986d69b2704e478c47678c5638423a0c5c50e81134616382fd0ece364c0f7405789a2015a582cca116093cfe2638f3e9e9f12fc7a7503b89ea40ea883c09d216d42862f1843e9773178c233843c864704e41918cc08b730e5c1c9843e84f309e42dc4b6d96da037c5dc40c98192441a836c11102d5104e850906d08253cce0608f32a20b165c8825099808a4262883c34102d5251e1a389469c5b1af409c8309060a38b42588f289e830c847a051058b2614da881c33f06d5029620280a4a20317a410b4f5388f63d4a87fc43f0876100423845df8bbe119c21b5087a1ee057a0a8c13902a202e484350fd8c121be2837c19320dd1cd60c9873488b7100422d50fb8bd21b5a760c32f0cda3b02866c33b219943e623f847d04f542c620090b108bd3e0e187815e89233e6c24880f91f0543de27f90f69d8313fc2f48ec1198143de2758147087d43be27d90ee84df04041374a9385c22a4a347c07b0d1d43d627f80b90bce08642b0843ea1e7042424b50f185da3362877c1091b8509de13b80f69d77160c75d50ed8ab2388a814c139205143ae01690e98a8e3642873c54703311f5618b87810fa943963c18756a1c702ec47850e1822e0cfc0b550cd867e4332726c0f91c99437e0cf820ea1bb07147f650db8d121cc286cc6e118b5435e0c9819106053ac61998cf09d2f19b474b4e4f8ab2155c7274d95822e0d246ca81a71d6143567cd82990921434e275815c82cb04446d381649bfb019c6fe50d18cca3bda867c6410df1432e2f78c48a193016c01344d589ea135278ecf1d087140960888e869e4310ac79041eb808a025c0fc902503d542f659080e49ab335640b4500d89e6391e32c8e469d73432c8648111209602ec85e8679201a03e439681271d7224fa806c0bb209642ec27f900d132d42f6825895912aa1cb427f90bca19b0d0449150cb8336432639b8f1582223c521d6c66f075a125a863c0b9065e055a862ce2b0371430e135850b033943061878156a17f15340ce50bd81f242ee190813902b542e604a840aa16f0194067473f8e7e059a85ac341019209346db42b389e60aca859c25106d942a619190a8a16312bc27750af89e6391a364c3110d5a419c36450ad84ae030c6db47319ec61cc408150ab89fe42a605c815ca14f178c05c843c9df3126c77c50a581822e92851c2511209428625f84f1090d417e82f84eea133) (ReplayFast.packedGroup 6 0x37c4ef8a1106f2293a6c5c14b1421362601d847b08fe024c8644d69894e13ba2ffd0e50bfd356632284729993024c85b4cbb8342085a658c479208d320e00e8023019d31fe04e80ce989b1eec33f807e86f305cc1bc8182986f13fc21e4021802e008401180931bcd06c62b481b097a300146754bcf805a065a0edc5af04663fb470381da974304fc79c4b61804600740678c8286330c640ce4b378126114c8ab4799806e1e62492c88f12492bce1ac902a907f00e441f486d898e3dba435c54922b921260118848874315341d04603880e180a3acc5490eb108361068fb28147028c8104867997601f2432c24b1219104e6ea852316c10e46278841280af0e4402b4861822642220d9d1490365214e2e08d688e8f14043a3470d818a1c320a1c14320e921260108f3a9087042476040e9821203a21d0c0390741210627f84fb1c4520fe2a68e0d0309134e02383150866134c7964837843e024480247fb993a072463f47af8f5e2c2465881d119911ebe3d781c5038e2d023d7cb250392340a2cec7af0b3a44523d7d17518fd16760df81c31a0504f60c8800f0046027409e452798ce104463043fb966e0fec30a861718d90fee61686131855076645888b70cb222d2064c2210b5e0bbc0ec40c39cda12e472a409b813621e203ec07d0186032405d850310c501f603e8856818701f442b881d0b3a207481988790192216c06188510cf2044c1fd88691cfe1fec3b9832106b23d9413182b5067a21121fdc4fb07f5030e061881c822f0a241458496819320dc43a807d10ce215c2938357108a207442881170de6216c281886301921cf43d78d8b0de221c2293c07d10ae21d433e852d0a4e3ca4378860e906f01f442b918f10e920b626683f28e1f092c347c33d06d51676011801d069606040698f908a071af41cb847b02723cc227cc07922a90fee35e918881a304fc35e83591e95030e011801d01a63a6a03ec07d1e39026e32c886880fb026c03e80bb10d901f6438809b0176218c27f816300fa0fec4338023003a1bbc43c84f90af62bcc06182cb01a21cf438f850310a214ac25ec6550979140e43c84ff072614c41ca851f06a2140c03783f3099221143388347097a2f3a281cf4d108913e604d84f9134a211227cc07d0dde21e4263809b07f60e4c298851f0e761eec3d084f90caa19c476b8e330d1e217a27cc73b0f7602ec43184ff0d2212f61c9865921e621a204dc81d0a0601f642d807d0136058c19d870e813701f48c5881c80fb167478e885b10ce01f443880c302d2035c3c28131067642b405d82570622356488180a7013501f6428859d10e2216c03e8f1d066e19e42ef87890f762074817887909f239fc25e8c368bbf095c1b5459d90b6463403e859d0bbe1324434885b1e3a1bb443c831109e60d9c74e8e468e1f01f42ef84c910d220746d3882a8bbf216c4338023003a1a248c29053103a060c068833b01862e8415f8ba48b3b3c7403e885b10a2131c1c9839709f221e428085df10c6131c27c8879017640bc40e44f98cf20e4c88587890f761c3c73f865510d21324718409b87260e5c42988491f1220da03ecc4d013601f2234c81d0176218a04dc10909f20e4c336849680fb01f404d84691e3a0fec2ce8393107e21844358865073636242c3882c907f01f404d84691e3a0fec2ce886717a217e441f83930b023624420839b10852f461fd84690b3a217c2c08fa71b19026e62684fd07f601f42ce8af3205e1ac440e8f5310ce007404d847101862f4278ec3fb10e932462388f1c989b0fec37c807d80fa217a5afc1091e8901f603e886d90c6168e436883a80fb0fec206846b10ea0054293851f003a168c41580850b0e01f45af4c37892621a20b2c4c702c9305e1ad912a90db13fc1c9839701724282413c07b00f2209a281c353003a008c28143fb87f61bcc42d481f869e2572384cc4d182e30da165c1310595140e0c080d3222511de129836487f7219c2818393072e207c356831110da392c09887391c761254434847709e61c2436583fb0b923242436cf7f1039207e3758f7f103e0cec24a886d1b4e20d28c6c33910893dfe7bf918ca3170d6c011801d023e462a8c6c023003a46344284f7fa322464c09983110982442c3c387891c7619fc7b780f910760cbc66088630de23dfc4385193a05e21e28c8c8690996124a8c7c67d1caa1bc47d3518d823e0d6c8c5c0d31c9142be73f86590ffa38ec8575189827e3d4a8c3c681230b047c82951838da617aa8c0c4e5097545fe2d68fc8a2fb13fc0ae517b81b62b0288dcadb15be0bbc571506b801a446a461c07900f6230a3e4c1870ad21f22721cafd038a3202404c1131011202e835861e825f04bc3c4480980f61314401ce4302551e8e404880b01010f2e03d85811cd6200c40287a30e660f2a8bcc4cb1bd10c3684783570d7a04fc74d8eeb04da0c328bbc4551e51135e19e89068773030c1dc811109ae39c275bc3e908e5009600e80250246414a224c07b077203140728eb7089145d666481cd196145ce6598bb50462335a5f6cbed039a30228b8c1cb17d945be15e8ffaa2db044c754516b836e3fe40da8527001a04f20b2c079026205927ecc42b06f93e7625d82c51f392cc62b38b309deb15942c587cb1c2608cc3e04b318b163f645984423808e108c77a51698c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a924fbca971aca144a4edc7550a120bc40478a2714560af44fb8221043e28cc78d89da93ef405c517876d0dc228ca3b6c5af0be2185c2b287630f0617f23aac50905e20ba43b68a1f144e28a44f98a2b052603ac1b78a350eaa28341ae817313bf036c4ed47558436023c15682e3225a1c0c3aa875f200a17c47e48a311466143c7dd81ad1373071c517476d8a120bc43b6828f147e023c48885f10eba1c047a289cd007e1fe406d89e492232a943708a9a8edb023c51e8a8b0eda17c43708a968edb086c544875d0ec61c043c186e1152e16bc2b48f450bfa273430b861515222a5410590128a27036c4f14509811e144c284876d122227f45448a3d053a086c2eb8a9892230a3c14b89ff147e2a9c10d85d7a036175c0eb476d943e289c51489f304360a4c0eb8a350a2b1d743b5901a8a13023c0ca80310a1203ac28a89fc8a27023c289876d13fa289c01780eb0a111db6289808f0a2a00bc07585090eda28a43ae82930ed6406c51a476d9ed6276c6b285f11465142628490c303b9145604789ff13e60a4c0188a0b0a9606743a18df1122217c450445138a2627f414789fe8a27023c0c4802f01d614543b787030ebe07740eb8513043a1c1402881b50eda0a3c15e8a9a8edb1c0c3af85f113722a5a28ac0eb005e023c0c4826b0eda145428881dd0eba1bfc1568051036927364de828f137d26e60c4876f0e061d7c0ee81d70a26086c10e870500a23fa43708a4092f7036c4ec49119be21fbc0ee81d71ed6144410d826704d60ab407589d91e3627d2477ca3f149a0a7450f46d588fa11e42a886d51fdd168605384db0732138c21f8479090a2734488429b814e136c1cc84e3087e11e44e38f351365080610080df1379080605384e709b60804793818d05363c748098205040215241c7823b011e06244778a7514d227e453785af05120fa453285a105de19242b18e0f03b923be477897b051227f24bdc23b011e3fcc2f8875d0ec616bc0c4897b0c9229e24bdc7c50f92158c52283e90b4123be0c68f1d152d17c61108fe68537080411d8a95151216b420885490066023c3628dee8403404c100829b04160c9c2f8848513f917c605384db0732138c21f823b011e11e44e688ef12f626e44fc8a07048a094c2f849cd88222a524dcc47911de079c4bd87931be2299c54a8245200908ee4dc823b14420a3c52949b9939a362c4dc45ed8c2217b24e6c9f714a626e411d8a2109ca136c13f829714a2298c10686d714aa26e411d8a21041a297c362891f08f221ac52c80b918b926e611d8a21137200fc4e68ec1149e1fe406d89de93733b047064811814e2c3a1b9c28f02bd08ee52983731372297411d89f7007a0a0452891412002277c51b81c300b23efc3a18e131fc23b4c53082af0dc2295a148c63b0bd508ee5088811006a26e452e854106e6294c11d8385010e0f141488a370386159c0cb874d0f723a742c5429186e6294c1c284e709663fd40c182bd02fd08ee52983731022277c11d8a63006a26e452e8291032a293c6c681cd0076065c3a18e131bba400451b4ddd8ace445a408c23b14c60dcc1488a53032a016c7238a1110223b246c6481194a60dcc02d89b9094e0e14897808701a620441304d8d8526083a52dc04121d908ee01a89b914ba15040ce87431c26296c52c8d8d146e26e452e85670386391c4ef80591fc2445c0d78a61149e08ec6ee8a569c8f0dcc02087f89b1b0dcc020900094b700d44dc8a5d0a8206743a5879b06e618cc3ac49b986e6296c321c3e9010d18ce1e2808686ff0f146e6437394b63ce45278a531e420dcc79c8a4f0c8609821b9cf39149e26e452e8373078a391c52d89cd01b236344ef84e50962191477d847086e729744dc802d039e065c3a687b90a823ce4527829109ca12c452d837314c215942c5861314be081c4e68d8d0dd10dce79c8a4f14a6139c259863306fe28441c2818306e605fa1bfcf39149e18cc52e89b9039e0a445298195095e129c2298f8708e23d2c1f98429042e0dfc1304f3994b626e479c80dd13bd3ce64dc82431efe3ce452e8f3b0c5a3d6e1e28f5a9e7726e41218f7f1e72037479d89de9eff26e47bf80df13993dfe4dc81cb01ba277c7bf8a5d1e963cec3168f869e7729744dc802d0396065c3a18e1314c23d1479d4f7f839600b40cb80dd13be1d343dc87431c2615047f28a61166e28dc2b387c1049e162a79cc291032a391c79c82129e971034215883f14b116862a786370b413d1611390dc9e7736fc51b4f3988f20f141e38a590852423278ec56b1e39391e23c8e469e6b121420889109cdb0af47fa429194b639b48a382909e631a8c8674e6d9cda0a42790c38514212c3e27384db02bd0a465298a4f1e420a441498a628523293c1488f210662247a148c54b1e42294c7988f3504fa0a440e681bf039629444fb8a5d146e26e4324803501d6401c0ce82ad161d3cd62a58a5303321d24393829113ee00d479a827d14a13cd6529829113ee03ac07f865912393cc652986a31e613c867908f31a0322972790cf21146e06fc45e4f2194aa294c45e81cb1372401c15e8a5706c20b844864f1d88fa11ec2a78f349daf00ec02f900a8c1f16d43074ec19cda36f452d4e9d8c220982736c38b1421391e1e283c714b23c8452d4e0d949e273406f89b89c0f0cbc80c4d8d81b2) (ReplayFast.packedGroup 6 0xbec0e5831f200e3f04156844108262832220ca95156609f4149854d1506400c55f441388f23f042a387bd0c2a16ac3a687d90ba610443218ab0863f036c4d842fb9b7e277a100c19108fa11ec10042f7811a2044142800704760cbc17b841313bd0bde01781cd152209f41498a8105ee2af407587430fde44b406d82ad1ff227aa14dc29b039a072c4e2429b936a0744517408d85f63fdc1b7800704760bec18f829d011a26fc4e581f71bb60a6c4e0408d86de0a74003823b05f60c7c14281d1011a07dc1478ddb15321684546408d805e029c5518aa715122a8413f8dbf06e629ec4f28a9d031603ac0468053071e121437d87930f9d0a7614e829715110e063628abc86e7138c23c84db18ba37cc1ed843c863f064423e847b0b76156c29b42fb814e139c26d857105f607441b98a9085f7029c27384db05f63e0c4e642fb8a32001c11d80a709ce136c01f8df903ee057a142c197000e08ec0c884e508f611fc26d8a09050a065417d85190ae228140e889fd0a1226cc14b828f13f600fc02f8a0b13fe062c3248df9004e07ec04e8a070dae2764362822d108e1f0a17dc00704760a140ca819714120644272847d08f6136c7fb89b303a227f42848a05052e0a3c4fd8dbf0aaa282c4ff89d90a6e08b42dd8a070dae1b1448f81e3202e24bc1758a00850b27cc0e68a051b7e25ea100c5bb1d59065e100897b050a08044f9800704763bac7ed831f13fe0ba41c08d6513ea06fc0cb87490f02379410086e114010806003823b014e136c1008dc31fb50be60df89b884030dbc10042a7838e3772100c2850702080428989df037e065c3a187ef01b6279413e829313c227c4075912d055e1b844f3420184020a14003823b0486029c153831f05f2036c4ee42f98ae60bec6d442a783222a2451f82190ae6219489a82a884030a141c08007047608041538441147d0a9e153827d052611045268a3b143e152c17c819c888315cc5ac82fb802e06e2153ca3d05f61102100c285000e08ec12181a50a162a2417d82010daa0a9a285c191014e138c23c84db117a06fc0e281c7145228bc4da82931e3a3f0451a8a31087e3cd451642f98e861fbc80d82e91f5d0a16142828f10210a16003823b0322170428589fd15220be4545836f151207dc142829d1dd6110453c8a9913c628f407582af038e37743b4912c85f3001c11d80a709ce136c0af81f705f1142e23e847b0ad6155429b4441896212cc22082d905f30be47d742fb85f63eba100c59d1179001e00380a709ce136c100815f050a09f4513450993e609fc4fe42f796ba06742a58abc8403001c0c9820105ee204413e8a951e3a381c54842f78062001c04780a709ce136c2a3819d0e8637c48bf9005043a057c13e82f6870300c401789f286e311e425784a706e10bde51e82f715150dc6876908d00820fd2003c201000e029c27384db13f6057c017808f06e21d2c38a80db015a27842068a7f050f18bc7c342698c523f12100c00704022044142828f14f108061008007014e139c26d828704d2057a143c08f150a28ec51285f1037e2bfa134c27d144e00c41348743032e06fc51e4269811e37c42f88a96840309a41b78007011e00bc284820104fe0a0c13e8aa514522a9c2f8854b20110806003836f005e14241008a89050e2a62100c00706de00bc284818f03a611f423d84790a160e041428aa10ae2155410090270a6e2a7462e85db1bb50e06003836f0caa00bc28484e509620aac37482f788fa11fc17b83808a1700bc284808f15120a1454b853d0be21d746eb819d144d14260478a8514f617c43ae8dd706e329e41478293144a06b4543436f814e139c26d8f8284d3001c04789fb141227f42f8827f05061d744f98a0b1bae3ffa0d6c54b0339001e05384e709b63e0c047850905e2001c01881ad13fe280413482931416152c0ce87431be217c43708a0884d327f40d6c0070062023c0c480eb035a17c43ae87611bae1dac0cb819d039a06fc285850d0a9609a438282ad00a20dc41b78a3d037a2a421b7c29306dd0dc651f81bd15410dbe55e81bd149906b6003850905e20dc40d68a97154a2ab4525836f037e141c4f78a1b0a1f05cc0c141ad85e20ba413184b10966036c0d68a89151628544f182db0ea906b63b689111a121d0c6f88e1305261d4c5268aaf143a27c410d8fc906de05cc287835d055a06b23a9c0311a121d2c38a87430fde37c4075912d055a276c8bf86e113ce2aac047862715521d4c7c3476d81d600c40df8a3d147e29044ee8293149a152c0ce87430fde44b4156876c86e303ac00380310a120bc41b88a8b15360a4c557854b033a1d0c3f7912d055a036c4fb4371831e001c0ca850904c6283c2b98a111a121d0c6f8916f011e2a241538a1510ca2a541b89004942315cc0e5916f1fee26f2507c2e9152e2a9415e8a1b0eaa283606d89ee90cb11f423d8f4286e30dc4197886493ef279c78d8aac93b729044ee876d941e1d561b88b62841708843b64007811e06243aa89db13ee16bc2f8875d0ec21d8c3ec8a0d13fa2a2401780eb053a2a6423c8007151a31746ed840d04162a542a186150ba5283604781d30312090c0538479051e0a5c4ff8aa7005e03ac0038a9d18ba376c10a8429153d001e324876b071e152438287c50ac6001a4fbc50905e227dc1478a9b22de)) (q (ReplayFast.packedGroup 6 0x12ea556c94f1266069c4734aab878a11aa545c03b02bd29fe49d80bb128529ee2298db894eb3e8c4c38a5f849e24ca498c07914bd22a601d87f89127224c0608930912722a4062889294c7438c4804a6192aa02ec4af4a5f80f623b239fc1310e7d02862dd8741014207ba405c5f310150b5e32c82d688431d042104a5d923e246c2e7891294b3231c12788fe94af08bc66b4a4f8d82293a52ac6790226295213ec11f06b61a2413e4a55867a0ad2529cb2701b22ed23bbc5af00aa15a411981af835e43942fe46af866e0cf449642f59e5a08620eac6af03aa0bd23b2c7650eed232612588c894a319e4349427d84fa3b92527cf690611292e1b38dc11b3129162b4904494830cbc8934021801e008235fc3871e61142e016850a8ca71afc329419d8aa2067251bc0652219212600b8848945b011c7ec460388ca180a300c6050c02182403e853687bf14641ef4179a1ae05e2515c3c51a7d289e0e48ef4944b095c8ad48919592224406e917a94432b3c1fa4a1f827e1af474d8455211d2876139813a88a3114425d4925872a0e5c4924a1b9d2a374239fc33b0e7d08e66a58ce104722efa50ac07915c11e8e23c87a294231a0417186a8941f11e47278e0a941b3a8c74f4a0992ba25040d388fe940f27dc16e4a0189ce05fa4fec1a7198927ee16d89f7897638ac89c4477866e11da4f9ce2f0f1527b62f38fdc93cf047c1ad86891dca0a0416f492986720cdc494427d84fa0b7a4f1cbd7189e121462c49e18d120d6c4e349df8d7644724e3c9c70dd127765da8e5719ad276e5fe8c2b03922b72157cd3519860abc6a049cd867a25023b8c33912811cbe3978f6e850b09342e782848353092c263833d022619e4404836b0ed21a4c3c287890ee61eec33f82b720ba3dbc8b681a90a7a406c8b28770938f1ac437c49bf8e4220124dcc5832086128c82e4685880e171a16cc68505b126de33f916c936b13a42758306936319fc848497b89be13a421c494781be3082497c29f0d51249622f807c816f02dc86f49198cfa1ba2479c42b043123be1ac86bd027e12dc25a84af22ee3a62306c1c316110e8630683a0846333841188bbe911f13841854883895212ac2bc47d399de08b45d841238d6e0c2a07ac0f502451db61ca839708ae01f237ec2730df91c2e1128cac8cbf1c2c32f44918d020b721d2c24301ba2db21bdc5191dd90c9e027838c84b304e4184417d83e63e7a027c259070e0c9c37788ef11e60dec3e9817d118e1bcc41488ff1056240c468916b0cf2044c7a48c0111da310461f8c49055e08bc1a185cf0d8a30cc60988db11e23ba43b68c4b04ea07c40f981e11cc6124403780f90ce23b541d2804e8fa70dec1c387d3118e0dec12c8387064e1bbc4778919221e244444784ed2156220c624488f91b60d1c447491992221a248a4870904e2246416e8121118e249406a8c831fb6033c30580931975249644380c1174a0d1c46d49199aca15cc0dc80171b52231c46d89190182221a48ccba517460bb45cd47098e120b52488cac7211e09b4384c5730e1123ce379890082fb1a2408f82dd1cea35940be48ef870e0c9c0fa820706f641648a588da8fa71f4c62048a59c563fda447c387111d226608588f2911f0dec6204865854239cc0ad80191b25211e06587b0902313f487d47d38fa6231a384c1b703721a2478c42f78e1244cc17b82ed18211f4e443834911a1194e13a86528f9f17a427e90fe8f87340c0e58c9c8edb19e4740476984961d5619e90628b4319fc43080f910d90ede2a285a1076e17523a9c88f124a1d4c1a1834911491d4e4a388988e8f11540bf46fb8a023b6236ac1331daa3c243a343c9898a1e8433f83c88d970d645d045a780b6114c2a545a18a8a00cc1ce454b813a034a293cc2915d2037c5bb45138c621ba2286c2051bb5142e2a081cf1b21142604781c103b5110626583b4882713dc74a42bf857e12ea1b7c5550b3d0c7e2938b7685f7130482042f98ace1f6a17bd13318690a4e060816483ef07dc585428f9baa0b7a142d0670d95080680885fc83ef07dc66841fd839234420fbc1cf1901079e2a38dd90ba5067623e84791fdd065e2918dd4800f001c408832f117905b65038abf090a2aca046c9ed01b2271a003c0070476029c27384db011a07140cb819d03f63e0c0b6419d832e02340e281bf000e08ec23c89f305f2289c4da8fc1145a0dbc514829303fa28d424282550c6a24620cbc08d038a06fc0cb80a709ce11e426d819d13e60be45138a33136a28c47e08a2d0a8a104410087d31bc2079c1428a34833b029c27384db1f0606720f6c3e90b4d067604681c7038a061c0cb80070476029c4e6819d13fe2a245518aa5154209fc14b85ab0ad20dcc53d8aa7153a19242a18485071e145c3cd87ce833b07dc1479013152105b67da89cc811b05b404680a709c611e426d819d03da31746f98373087a291c1ee81d1136d07b6046819d149205b40ca89f5032e292c05384e709b6290c2a2841104021f4c6f081e71f0623ba0cec16d000e08ec05384db0b7607ec2ad8df9001e370c0f6416d811a27d40178197149611e450f81cd039628f452389b71f82290c2a6819d0e9a1f641008a49148a18dc351816c850b0a4c0af42018c2a16ac20885d2811b065c003823b08f20a14017808d10220bdc6df85710402) (ReplayFast.packedGroup 6 0x19e44cb852b1e1e264447a452b8cb214aa4b7c1d5114e19e40ea896f12ee41e47a7497791c226444bb496f91b226444b74ac7868a369a45cc88b081e22e21a3cac7113e0d1c4934ac7868a4252557cb75155e2b5c0e88bf683ab1bbc0ea4a1b848e09544a048f397a6071c5ec482b84aa31f2244c5cf091112fe21488f283ab0b9425f834f069607540c08e6302b22be482a851f0a6220ac4288875108a026c33881a722c601e458944bf869a0b941708b1b09fe298c58d84ff09f6137c76386f5158e286c44a88b7113e22bc45888b3048e19e425f8c7d8b06173c34a4a1b8176298449d8a1b13312c6e1c48f7d05023ee2583c8b7133a02ec4d64a6394c6221a57cc18120aa398c25b84b3095a399418d834b21ae05e477980af1b8105f618d815702fa3df200fc023002e003c00f89dc958f24044d488b512be286c4a14aaf96ea07340e58aea850b0e241424a1b870e0d240d390a693fb2b8c57886c515d9277686b9096917710dc09684388b43146c29185a090cb22e445188bb1d76222a37ec1150df9218635187c68fa7064c0c682a28d371a6c35184bb03762c1c64b8c7d03922be23d0c34313f91de63098d2c8a67064c290818d0a6619c4151473f8e8213ba209c47908250bd617382a485b337dc17a421f8fa6087a138c27105b11ca608a851b0342177481a46c98fd227722d0ce41221e17042da82108583030c1608cf289ef045473944e1822a2c6a24ec1150e5104d623f8134891f14ec56340b7822a02da23bc1151ccd0ffe08a848e876f045474b42a9822a0aa2152c11505490aae08a82aa8547045415142a1822a0a8219dc433155d0cc608a906e865f42ec432412f822604ba194c1150b410c8608a886082f30c840bc407f80fe371a187c411076d06c60e081b085e7132435a4285870e30aa0eacff9036a047474c4115866201fa063c4e11d2501fe78487a100fe1bc403f832908ee0cbc48d8495065e0c3c12b8115055a13dc48380c709e6245a08ac909061e0cdc1b4878501ae3b4427b40c782620cec356873f1b6e1b241b48285216a045406387850ef2127417981d507fe1dbc8964477865e11dc48d49b7936e1e2223bc32f0652419403f849506be097423b835b05c6241c19c8cfe88ef0c3c4848917117a38e423b4911866e0ce4493407f80fe0cbc48e46af890a309a2cec485197d0fde7fa859c86cb06447ae83f686c70d5c488427d89fe286a03fc329061e0d94344832f120e247c45e832112160ce439b836309ee1e1c3c4813306b6047c13e8e3b0f7619fc0bf900d1baa01fc48b85770f3e243a1b2c30f065e241c4848eb5117a0c8408986af0cf20d940d38ea48f430cbc190890a89ef0cbc44643ad89ee0eb2261c07b0f761e8433f8ee709853bae0d38cbc9c731e24713c4c1136d112612785f908912c862798f0085970b2c5908e388253389c09444a3898e4034857881709463cf2194c32921390b5e16b8bb296eb2b7461581cf17dd2dce6128b7501be2b924a3cae1128e2dca160ceeb1f210afe16082be882b13c420a4f0f917202ec4cf4f0b82221cfa784c32f123d3c0627a8996976713cc7a843d58a820f542854b7d96fa03645d94efb83f6376a77ac5b508a63c3a776c1fb221112960578db10296129276cce4903050b1616182c49cfb10bc23941ff83fe39f209ac501026a13ba769cd77169a0f1c6b84ce98436088c6744ead971e3ab46874ec1889e028a75bc50120613ab606d8bc49cfb025c73e4e959d2a055a751c21b0f8123a64748d0e9b8306040ab4a5394a637046594e9582be04cc0c14e198aaa386480e49dd9ff21f4e7fd87d313b937466e88c89164e073c6884e759b22343a641c3e9190538662b88ff100d638625b5c62d1ce924d65b58934847f08fc2d581ae97472e8c6114e81878a11ca73ac56b14f5200602e8800843f087c8b94a539b82294c644487d89be21f272bc4df1e01393e2708f1e9c3301a470c4e4787820eea704cef31c1138ae7158d469c8701941dd42318462330a715ccc3038632621c2c295070a055a0fbc1f71c56070c0e48afc9c5f02241dd4e2b994a2d3c0e08cd09c1f413423291289bb3051c6da870a970310444954a5383822c9a49aca5317011bfe07586fe91d3376401448c99192091c49a48c9919223a26ddced51b752ec676a817e8e17054c85c8d8c843f087c5d8821b175d087e10f870a9bb3037c5c74d919b222d325d1cdd917453836180865104f5381e1ed83b4835f15a40d74df9896236325b5cb6b158a036c5664b6b81ba037c5b54de581be2e426efc1c7161537765538a9d090a27fa002cdf10009376606e8ae28fa71f4c110821f1795021602f803b010937466e88afd03a232926e8c1cd03962d3a6e0ce43039606fc585446d88860f142364db9844e3f7a6ccc5650ad233426c9c5471f9e43aa1d9c3c50765364606e8bc48bff15a42ff8fec9b1b054c0a384ee9b1700ec8b14c9d8b82327269fccbb0e263f32662c4ff1d2932ee0188dde993b07cc7ab4c83807e41ea62cc7d10f4a17f2624c03f2001304e2d6821b1ec21d5a608c0650a952e8631b8eb6858b0b1425d43d58e9a1ee45634085a2c602141ea83e71f392d8e01d900a95ff086c2b3858b0f721d5a564cf4521ca2912563c6131fc524ae019892b07392ac68b38742955f1564785444b8896))) (q (q (ReplayFast.packedGroup 6 0xc9e7b18acf0f3d09e6121827916210b2e1e883e109750ace05c91008527258c6ab88aa850b01ac162427d9a521de469542798c2e363a0eccd2317ca121469941d598420744570417d89ba434a0b2c6a122a5058635c90d0825315145c040b79436296200fc6ef003d013e85e906c803f1bcc00f804f069e02dc45a41178166372205bc6f3003e250c05b8973134a1cf438f86f513523d3403c8900821714b42d0401f803e013c37a89ab069e0e240b088b70252066c4ba890304aa01e40b282cb093202f44d18dad010d041e77c9042803f007c346804f069e0d7c37a810b020e22bc27a85cf03360754356817d1526195408b417d8d1a076408bc6c710261eec13c4107809e0d3c346801f06be1bd40858111022e2a4c32a8106822f013c00f834f06be1bd4085868d017604444cb8659020f3cfc53140b78336013a00fc161009e041c00f847906a21a2405c84ff065604a41378109109235741d686e921a20e2c429820f042a02dc2ed870903660e4c08b41078656013c37a80b902c21a341a782fb033605f445988a703b222c435681070ffa09e679b888682fb013c0b0819b0d1a0bec19586f5017204440be86ad022209e44d28941127e14ac46342798e721cec08389b082fb25c44b686591e7e236a083c65909e613fc2c88e3b02f9007e23c832b0dea0d4409481391f721af400f85050646423c28181e3020e09f428c827882fb0acc24386c701f20e642e4908682c305840be835f0dea042e085899882c30cac6f1817d009e0d3c1a886f502c225044b88293116505f6027834f064e0e24308832702fa11cc346804f065604a41a881610b0616946ad417d864e013c1958129069e1a241a8914902c205f407c828509f6132467884930e610a16263868d050a0d8c0ea42858d1a1ab414281d911621224457417d8252013c1a8832b071a05848a48689064e0d3c0ab817d016602bc1018207069213ec719815b0726354a1a4c5830d1a075414288af00fe173c6b04327865602e40ab80f9215613b42738de309fe013c094868906a20e340b086e90486160c2f9870910a60a2410b85c90c3a3db43f2432190ae21547d4896a82c304a4193404f8de6013c0ac816082d702e44188cc082c3058402784fb0252257c4d688b5064225cc76886ad0e721cec71d867f021205ac4cd84e109ea195436385cf0dea26a20b5c10912be3e6c4c984c502d50c860848129066213ec23c832b02723ee435e834d0a0a0c8c520827504e63d4c0f184e1093627743378fb720e505860278159009e058444f8129017625540848f9b12a601ec1dc895711a2021c231858706ed05860278161116e0c8437a88b28643042433c84fb079622b42648e331f3637ac35a8399115e19543d4881309a905860278129017604241a4832102c224b2190c323127505861a28ed106421cea027c32b0252058443a895f0a6606041a98e5b15f20e3425684b312e6250c02787e10f4114ce17d88b512be250c7a3873b0cfe05ae8b6890082c304a4299832b02d606040b083530dea396c82a9113071a3e2c25684b3096e047402787e101022c147d4846f20a216946638d5b03922cfa0b5c16b12c2256444f81110cb21bd44ae8f3f11a105ae094816b116e0d244a2416b9056044c09486910d9a0ca439d816a90570764774831b80f2221a0b5d015063605aa348c1290dea1a4405d883501f20c8c49d8349869220ac7a348358cf23c3484d886c9063178c7274421884207ba417c9b511760c0a415c3290e75207e1ca839716c201f23bac3871dc91b361a388a7068e24b41a4894889330e2c5924387a11e359474d43778b4a2d0218dc92d0182229a0a0c6bd02820c2200fc31b069a1af400f41298dde1bd409441678222410c6d28166850b02ec149893a83ab25cc14288a682530b9424c812902c206041a781d520aa0ddc46f882f1062234c465834306a6316c7c5877522250dde24c89a90252060482a8499069e07541bb838722261fe44b9825500f22ca44af834312851266366812903020d3c0ea8499009e415446a88e1106620d4466834306a6396c8b18ed5015e2dca24cc6cd025205841af882b09311b36094818102b2058440f834f06be226446888f111f619e4366481f825205840ac835f1056207c085899700f23d3a415c12902c2060482a858304aa01e40c08377070e3e2c88987f9165a2cac65085290eeb3ea4237412985c204a224cc10b133d0e2645b80bb13390a1605d8968825304a44af8129116a0754094897302623b4439d867f120245b424c8d95128504a61c4889f071225740948a6111a243542c1825505090e261c486919166103c4434389822604a40ea838911fe3d7c4b84389821219e4432899114c504a6094838903aa256c4a588d311423eac6d3438983aa04a44d3890112e62b1c45a412983aa04a44ae882b1146220444b889d07121ab42c1865909e61cb434880f90ffa431c71d8775113520ae094882b01f2222c4b042858b4a0a12445c72d12b120ae4b080bb12ba20ac432c389218d20ae08888cf132e14ae32c8f3e825325bc2958113098e0e2441580f9117221944458079025122e633c8f0d116120ae86388b911662c84263867912ee2214415899692ef1ab433c86591cfe1ff471d86c70b9e22ba295c96f02620d14263852b07123934863452b8176) (ReplayFast.packedGroup 6 0x5473c4377802a39021afc0151bcd0d4e00a8db086a30054360434f802a36721a6c0150a6d009e00a8026828300540a0434b916202ec4d3434992ba25442e7894c868b005425d8ef302de36ba19fc67d0df102d605880b50657005476a8d96861b045464c42c18406376a12fc5e10285048e0c881930245084635e9028824704fc091414d829a052c03ec6ab028500961088142804733c40a1401d802a06447ae401584be21e4186801f004a01f400a852d0a6214d4011851f003a124c27d84c901060cac88c884510b612f442f807b05823ba442886010d7a0d6c0f7864516290cae40f830c864f02e40a14025804a21d218ec5e302850c3600f80250df101f6012825f003e1be42d1807c8137118c0a1407d804a097c00f886910ea026c42d85310a3e19c403e8393072e218c186884504961ed4433885f1ab20e6c693430d804a097c182c01f0df10bce09982e5822a40da12fd02f0286097c012846910e90b8659783c71a490b063b68631108a092c59540258de2009212fc5e904bd00964388143003e0e4c42d825705e60b0412f8025102e205439087e70c46187c2bd85f30eda249471a91248583007c42d82570a3e14b40a1839708f60b0442882e110ae04e475b85eb0d7a13fc7a942e1822614b428f8e87066e2074404885f05c240bc2f542c1803e216c12b82c10286461c0c1881d060a215c12d82e4860b0e5c296847b0a3e3adc6f185ea804b0bcc00f885b04ae0b040a1825f10c61bac43c903b10ae066c428867d004a211472a880b0d1d0bce0a185c904be218c2e782e58dd621e212fc0b904bd0b8603e8393072e13fc05c8f708583007c42d8871099a217c266801f0582060c00a801d010612b40a1807b05c2448c34f86a509390b8603d813304ae0e4c27f80b90f9e446443c811502be03e417080bd01ca211438e871f0cfe1e2c8a2907710a2066c42b42e180fa0e5c1ca845f0dca3922160c257002a007426680830996050c1c982c110ba01ec56e8ae715d21a942398a15081a02e412f83a1040a2b5a160c69f0286045412b8015003a133404186a5142a209c56e885f1456127423980b904be2b0410281f515ae2b6c68487131975097e27f85b884bb045410442158666050a104c215028507e60fc82090605007e00f8142842f085c0a141b3866e177a0c5c7890d1d061e0c3818b0561060662e8c3d0555059e27d81152091058608a87b282b304540ab414382c2056448681432182242a0b0c1431216056448681810dda247c18881611212044c1b387870f1238ec33f8e71121e059c378891c82cf403448b84fb05e505860b38159121a050c0b0890a8303059c0ac890d0286242c48d818102c224220c0c159121a095c0c083690f1219fc45e916d081e130412e418182b224340a1890b0622247c375891d06a60d24484416782b224340a1890b067e22320acc159030222341af8f2f09f61254084891d0176244c7cd890f0dea01ec48d84c30e3a3d3448341598de6056448e414382ce0c741a68143111a060416041438de624741af81431e5e05620a1c6f3123a02ec48984ff069a1af418e8139107220ec23c8413028624541dc890f16d23e6c86d890882cf243419381b31119056608a8167111a06cc1a781590dde242c48489170dea247c33c865909e61ab47bd8e7f01f21ff47ca8e3b14ba1b1a0b3c0bb122613fc12f890b02ce24241a882e10dea246c1728109122e0c14377891e860b044432c8f3f11790b9627f811502b62124276910f16b241620b3c131068a059c45e425fa0961bbc85d8917123e03e439641b383660c3448441b3865624743758495022a20ec0d9890d1e5e0b941a581791f2a1bdc52e90ca836706cc378891a836706cc487825709ae20220d9c4cd0c220d7c08a813906b21af4282867d15e6392412b84b3120e0c1412f833d09fe06cc67f432b83362424195891f06ee245c27d811521de0d64716432b86b220ec1c5890d0d6e0c940cd89090cf2044c09c832b060d0e2e1a5818102f23e321bbc6691e9d0cae1318769120d05861a98377123e2474356831102c2245c5d9832b103105861bb891d06be05821bbc353123e0c441af811505c61bc412f902319f90d4e37586ed064e2234860891b0a02047c099835f06b61ac44f0817f0be602f412f82570bbe29ac3c284ef0e8e1eac1fc8401088e2452193c3270336242c19fc33f123e1bb48119024867f0c9c0cd8ef0864f0cfc48f83271de10cfe484833f0dd61bb448e835320460daa1a9c33f0f0a035c7258e85025d0d261af88bd05ce3acc1948788864f066c0b1835f123e0c9c48486f1092a245c26088bd067e246c4db8eb2836729742f781b2864f24740c18eb884bb245c24a891c84b70c4478541b392360b94171890d117a4194484825d14e6241c3f08eea82c3047c486813309f611e408a810904de057c193865516be37ac6f487350726108c02384ab061a1ac40b0835b0d76247c72480211dfa3c1c01383ad00ca06cc16f827f117a096c128880f12160c4419c88c3164d0c9e084890d064e2d7c6f58133021213ec08a815f008e0c3408f835b1c923bf4783890f120e242c215807b06722d5a193c10909f60454137811f121a19b448f830d121620e4344835b1c920084193890f0692201c195c78f06550d2677c8e710cfe1e24195d13d120d)) (q (ReplayFast.packedGroup 6 0xfbc4e585e700a609fc54c405384762a9c00f84e709ca11fc1858a8705de03ac02989f10bd229340e2876591ae095c46e40538312024441b805320710e061dc816d0e6e171c11d8a77022a08341e2818d1b122adc1f48abd18920e021dcc2030e6d05b639b85c704760f140b68a6d003e27e43ac879b0fae152408a8a6909ca136c10686d714e61b142d687990ba21a3430886f882db1cdc2e3823b008a04540c684e5095e136c253816d153a007c10681a10dae2acc2a186c50eca368c3e88df1106e27a46c483b907dd1d9612b873b84aa23aa1dcc47f095e129c6c485e907e6270452185e70e7505b639b8115078a05b44ff8ddd0eb21e4c6f88115153e171c11d8115031a11e425784a7003e08340d08aa30e7220dc2f389e51b120fca0b6c5490e6e171c11d8045022a063427284db003e08340d083b90dae05b424286c50b5a1d946c489d9106e1d8c3ec85d10c32280c1f48a048ecb11fc25784a707e60fbc4d985e701ba27642f489f50e77071448288ea8b8f10dc84c43b98e6e01140c6847908fe007c10681eb03421cec39c83b907d2171c39fc05f0e7b02bc01345c7895e12c43178579204d0ee627284e308fa12bc25383ed077218ac2e3473b803e11e425784a707e60fbc2f387398e72094412a89848e73239412b88fc8e6f045458745e78c5a164c8134129811e04a221cc11502bd0e0655a8abf0a8a2afc30c89f10b5a139c26d88370ec61f642e885e70702071c5984437886e119c0c684e709c611f425884db094e007c193843f020e045421184cb052a0a7c21c87358d521be221cc5950df110de27184db086e083421c473188fa1802394c11519e504f66cd813d07951c4e40080808e13012402281568cc712cc257847f0cc51bde52b8d0a8de70e8475f80268ddf028c7cc80248107016c04146d59d420daa25ec9671bd625b21dbc115076d0ace3e984bc83d307a40124215842a0aca360c039217d17a60c785e8822f064408b464d832619341a646b782a6376235ac1c715fd0cbe08a832e892702cc2494447a1ae111a33dc67b041d1ace26f888e8d570bb41778cf68d2308f411b8b028cf718f410b466984de009a331c06d004d179e5248a4d0d8a28fa1c0c4e509c6179c1c08aa08cc328d451886c5145118766148ba701ba2ba2014c27d0051020e7778a8b0105182e0828101004d17be13782e684db09b417345118202041400e426595b22b740df8ad6801337c43f7826504ce002428881dc8bd3024c03280268bcf2ae427745e594e213ba08bc56b022d16fe13182f4889b11342df45e39bae43a22f0cd030c26341a2eecc9b039a33fa2edc6271dfd16f63e185bd039e321a2ecce21084510b6216881a85bf1a2416f45bd83a21f0a2dccc2916ee036c5d3434b8696265a19fc33f1e510e961ac86dd0e7d09f61d28b6d01b22e120bbc3cb02ed09e613e82790c322c422d1c5790699168614f828b0275057608a815c8a07045454f40b5826602d48be43b7821219b42818b01076d0c9608a8c5482870c940a141f983f2050a00ac0150285161e5dc814282d705ac0a145379b8a050a085c10b028512fe25f8142893312640a142d985b2050a29ac7290285124e2498142888f111c0a144238846050a299ca41028514c685581428a5b3c5c0a1452ba276050a28fcde302850c8e19181428a07210c0a144f3a1ea050a26bcf050285135682a8142899733040a1434f869e050a261c5db028511562ec8142840b08140a1419f833e050a101c2030285081e1038142816702cc0a141fb83f6050a0f8c1f1028507d60fa814283e707cc0a141e383c6050a0f2c1e5028502be0578142843308640a142138426050a204c5e702850cce2f28142853317740a141a18342050a107c20f028507860f08142848320440a141078bd2050a05cc01f017225c44a084cb1352261c0d484c28173132c4d484d7116609044c384c7028604cc3588333020e02e42f48e111982195414c828d053e3c0c10c895d048613545284107899626a4120898702861ac4199850112823e8c19c836b0f0a1e243d587bb0cfe102436b8655020e23fa204c987099626a426b88b304821ac42048eff12ba1b4c33c81130ed221b413180f905e910260a182410bca135c45981330a022904358886f0be613cc1ca847d0dc213bc22a840908c513ce4cc909f1341135e26b898689971bac120c9ab099609044c3895d22161e143c487730cfe23fc4ae84d50226282474f8ea8848309044c388b309af3ec44a0424192e2250435e84cb12ba135408a835919e61b2c0e9826309ae19f43748a0914ea17cc15887650481135e4a08987035226a226ac9cd130d132e4d58987033625c4188873711660d6c3b881151a820b8c37c418b9ede19fc0c542b38566050a262c11502b5130e0cd895c864b1404758430982721edc19286b71dba0c247c0812d051a1bea25ec4010d51129625484b7096a27ea002ce130009045e2e0834c802b005408b449b802a3ea224cc01513b90d9600a8364892700542524489802a382223dc0151de511a600a8dba88c700545d84447802a293a211c01513d9104e00a86d48803005433d43d1802a198a1e5c0151da905e600a81788773005488243ad802a44fa1d0c0150ffd0e5e00a85bc872b00543054393802a1aca1c6c0150cc1040e00a81028717) (ReplayFast.packedGroup 6 0x1ce08a832509262d440de80731a9216c408a838480e704542498b51064a06f45c8802b1afe35240e48cd31bda28dc13f8ced1ada34f41818cdf031216bc0478295046e077c41e8beb00e61bfc3ae41bd822a06f41018d12837b045402281d1038a35fc6698065037a143613785e889270c9421ac03f0ff10c9608a8ca70b0e1524192843516a2016c2b1811515462d8c6bf81c30b7910d608a81cf03821432192c1150b66334c2e382190b0e0c94637843516a10c9608a85b319a60c942c385c70432009414e8549154605bc19384351d822d4402d84928b67045419285870b8e0864012829d0a922a8c0328cc9182205bc22784939b1a277c1808492886b04542e382191a2615246538f45086a16ca2e3c55f0a9116c632082608b0f04545e485b11a26161c2e0c0dd16a116ce08a850b030a35fc5168d728b0f04546bc81150b62344c5e48ca70b0e334c02c81bf1b721d443a281851ae60f740434587822a161c01d85b11a26329c76b907b1afe0f141ee8541039a3f946b987cd0072447a2d8c1150b0e2f246538aa30b622d440f98ced1c2a1d743808d790b6616f666980851a9116ce08a8fe10386190c6bf45b180de04545e48587194e2d446bc81f319da38543ae8dd70a1635fc51686c11ae5161e2c385488b47007c1304587822a158e10c855f803e36f22a4c1151af114be0848c5c8a5704540e281d10a1b334c6df8d7e89b3044c1268754810704540414491822a3ab21b9c4b106e5120e08a8c5288eb04547b24245822a09121b7c5bd06dd113657b844d0c1a2bea226c1cf0ff510fe1e289c2886f068c87640378076024c01b441f883e1132212c5210a5e17ac14e415b89563c92081c0230206056a1dcc65306990e5e2a8839687432d5c6c283c71b0d0e7e6898d7f0c2e360a1c7c11518a10e0e0f78da91ef10e062d686b486e712bc23e85a286df2d047eb8afa85bf0d6c16f434f87161ba216dc68905b500ce0198545082237ba16fc11f05bd04a627f81288583443c7d24213813a024c10942a787420b7a050c20f0142086214ec18d03220092148d05709dd056e0ab815b07fa0d4a133c2e30921091628086d68483054c34584250e1508760e48c7883b7076c65781c1163d076e0e781c31605075e3228ca282f30454670416d83d217042da802482530c9c21f40ef822a33cc1ac8179027a02cc0ab4053822a0424265403780b6009a004c4e710020d4a003c009022a03bc003400980121b0c003804d08f231740c68115006e075c18a8efb0476014c1f18129053e0a240b684e708fe017c01387f90149014e00381d71df608ec23c8c5d031a11f42118429062a00dc25784a707ea3c742b8805283af001c23c8c5d064e001c00f80090d8611e462e84e30962136c25383730b0e04a414f87348253001c08a8128806f001c00f847918ba138c26d82c1006d067e273815f89b60572004c115001103b629d856718250026004800708f20a7c076412988f203b2004c007001203be23c8c5d09ce0a5426540ed98ba139c265400988f2001c62e8009063a1394120801f01da428c39d88c881db001c0768a670a1a2a52076c5c9001100de2c382608013007c27284db0dae11e40038c5d09c612c4253832706e6161c39a4007886e04540038295053e0a2401b80090252007c5448a67151a2a6453c86c501da08ec0f589d1082225fc12888f481db007c27384e503a60bbc185896511c20c5c12291370ef5002601b800705120a7c14a8115078a0634272847d08ea136c36186d7069e07ec1068563047606245448a67151a2a644d78a7913a20e3c2a4864905de023c01983170efe1dec3b58de10fe21f146f8800904d60e7c32d85b30b62075c07680ef090619e426c821d04363aba094c007052a04a40cf823a825312c42598007052a0a240af82db055a00dc0d0829f022a10dc0c681db15122a6454a8a790c920bbc09482671e3a1c0c54b875f0191076e53b8a6914ca29cc32482ef041a099c4e78703011e1d7c0ee8a6f0b520a420afc007052a076c11d815f041a2a520edc007052a067e0fd8a94825312bc253812907e5057e0c68007052a0a7c144803702be12bc253901d18920fca0afc11502be05b625884a70d52139427381d3061611e45448a6715322a4453c8a3d05de071c46c88e10cb2237a0afc1d30a563c744e88a67151a2a6453c8a3d152e023c1c785490c9216bc3e487630be1014e4e88a67147a26f454b808f038a076a01bc007040a07c411d8203052a0f1402980368253017c7004053951a04a44e84037800e0a5454a4007806e0a5c00387370706299a003c037052e0a2c08a83c5000e014c11d873702be0fa414b8a8e82bf08340af818d1b1205b40cf8a7d15022a0c51d853f0b5a186435a419f895e12c425984a70d2e0bbc7b5875d0e022a441538a3c82db063401f847f0e7d057e5508aa30c3214ec2d686b5189228fa029c11509ce136c2e3815e800f001c01b829700a6171c4e84053806e0a7401b8297000e274411d819f09ca139c01b828b022a0c2c14b84a7095e0fbc1f9855f031a11fc10685e700a617a44de801f147a29e40e282ef0ec9014e01b84a7095e0fcc1f7818d0abe08342f3819f015e198c2b8869d06dd00de1dc816d0e6e171c53b8115041a2afc0d08ab5071e282c01b8045031a12bc253838107e6))))) (q (q (q (ReplayFast.packedGroup 6 0x292104cee509ed07f60c982a883af045419a83030ea5072608a81330a6106ae2a081c30b19055e08a815721ee132a02cc01f0c1201640e48d650356075c08a81fd03a2377a0fec11503fa07143158cd083fb04543158b4e83af04546598b270c5607f20e4c11500b20004315862f0dc2075c688820919660724593803f22c63b646114209822a18147fb8e7483af088c08a81c71d5a39d47aa8cce80b31824302800100e618ac31786e100b235940eb81eb118e04541048ce9199d082608a86f71965075e08a88e90357045402d91290a96082202cc1151d5a39d40f58ff7178a333c6bb8e6119d5000608a80730356000437886ed0dea016410c81d70c563744059858683af045403981ab00021bc437686f500b218440eb854704262f2c5da8acd0b56072c7ea87430f4a08942fe8e750aca18fc5e342258496239a109c1150356000437886ed0dea01cc02c821316a6037468a4213822a01cc0d580010de21bb437a805903ae151c30885ab0426191c6e882251faa364c3a1840d0f4a03741928d11078a15946e9846a844b0454593822d118d084e08a86ed0dea016431f8e7483af04541c28c8880b3045430890cf0c6245a40eb811504462d3408a8bc5022a35ec28587430f4a16ac2b285fd018a17ea000c6ed0de2000402f82251fd2084a000c11500b2000464086f5045232cc0e6843519a108a608a9169199d016608a800100b21bb437a86f122d2333c112cff51fee1a2428c85250aee089428984df09ca08a445282c5059a0a8c3d186708453017c700915906f611da112c05f05a20af416382a105463bbc3cf867080b3045410c803b000206ac2c38213175e01646594213822a3fd4714908f03d1016608a88c7045a08a466a8d6f1fea38a41ab81e8800304540d5861100e6084c2b182190076161c2a4800100b2345411288c6800304545e58bb50b5615a404882270001161e08a86f10432009404b829d035605b409c839f064e298a2b1c1150356184403986310dda1bd437891691af6045402c8bc48a9304545d680591951084e10981150c821bc4376801f22d2088c0e181d6844704546bb4213822a077c31f8d0f022a06fc65141df822a3ef468881bf194906ae08a81df0a9206942b182230432009410981ab07a9088e08a81df0a92158c0d2801f0b0e016c3788dbd0c82088c7158217036231fc77f82e68b0f04540d2864103ed158e0d286090c6204542b14549822a077c2a486091aca18c42b1c21922520f522a4c11503be152410c8025042606ac1ea8dbf1ba1152608a81df003e36f42a48223822a1904454858703ed077e08a813d0446007c0ef8dbd0ac6333c2c3c0931ff2375485b8e430c0e13a477f4563822a152610b81b1070e3fe477f9106870f045466741df827a1914111813d0c2201cc26b81df00a204542d581af047a35ac1bc8c5083bf0454111813d0c2201cc1c383bb03e6110c26b81df0fbe1f743808e0517a1135e08a8d7a870f04541c38223027a184403982170a96110c24984d70e861e946bd81df8b56077a295c1151699135e08a854721163f545624493822a075a1c3c115027a075c09e8645022a016c111861100e635ec2d585691152085c5c7854b2116110c55842238c6204f20efc5690bf506c635e89de8357045414e8e0f2252317c82686470c06165c0ef413d822a08640128073115206ac09e81b11ff2441c1c389df1dfd06c608a801f09263354659822b1996143c60141ab822a0864454801f004a074c039852b0a8e04f437881ab1a2a2c9c0d882ad05ce135a0d5c11503562d4c11388c68357045400f861100aa02440d5850f18ad06ae08a8d6f044606aa09ec1150432007c012829d0c1205b406a83bb0d7a1b2c3788359001a09b409e832715121ada295c1150c22322457e8055012232a43178ca2812316ac04841ab822a007c02a90eb0e86384c7f687c103563604156863f05ce3512249c11507aa184466a8c81161616ac87587430f4a17f46cc84358c7e333a1eac11514a508fe2d5856918b2174a000c5fd0002178c3ef405980b208fa1cfc35908c50e165d680dd15f90c9608a8c891a220f5459341df83de0e2c72a40c38d7a39546fc80c2831304545d14091844e06ba039c11500e6360c2e38d1301222f2406d8b910a9231545518189037b051c0a98094831304542e38d1301222f2406d83271721024608a80731b06152431785c708a63e1c238840d078a06f46538025043202445b585a7085607dc0c441bd822a15242e38d1300e6360c0de85a716a207ac6f241bd822a01cc6c185490c5e3e1c2e383270411062641f8d72812304542b98b3714f6085a039c1151af204542af8d1301222d440c48cd3044e037c5c8801f00e60c9446081eb04ae1ddc6764189822a0c940488b510abe344c06f8b91008a03745e485e904de3fe2048c115037a334c048805b0abe344c0c48ced0b5e0824192803f0be63bf45b183c507ba35fc1cf8d730a7e1ad2048c1150abe06246768325007e344c0398bc90122077c669907b19060f141ee8d7f1ae614fc7f287cb1be217c20efc115179233b42d780730ad21f6a0c4c1150abe344c19281eb172210d40c441bd98920c920c4c0db179101ce2e3811500e62f2468985c1022a0c946898c49010e334c0e38d7f07d235e2039c11509262d44039852b1a25) (q (ReplayFast.packedGroup 6 0x449418248e98b8e1f2a0e6c73b039a120a2e3c6350b8d239e30a86130c111dde3b58777078e1d923c9c5b10f260f1c3db48e589be13b4262411587e2045402c48e3804a1bbc36884ee91c30f1c02c44138a0204cc29980230825237e11d8aa905da140a46ec21917b6083a46cc0f90871235e14f821691ab081421d48d3820a00ec0ac48ab88fe11ea2e2c47902661af43948cb10b8a05442558ec30715054635e8f2902a222ac35b48cf85c6345a465c3bd00b107961c181e522392326173858691873b1402c48c18b461bfa3eac5430d8a1f542e848bf831e003400b806508c522f627f847909c6001c64848bb81f2098c17a48b984e60aa2459c2e903d1075e1448302803f007c0eb48b1803e297a39cc01f0e7117be00f85ee84db007c13648ad803e45a219fc01f067d0d2600f8348906b007c41a48ab803e43f2149c01f05250bd600f82f49127007c44948a3803e2322450c01f1559143e00f850e913b007c4e3489b803e278244cc01f1d79225e00f88e6904b007c4124859803e2162447c01f11c5223600f897c9117007c4c04887803e260a440c01f131521ee00f88ea90f3007c4b14875803e24da438c01f118121be00f893290d3007c4554867803e2622326c01f129d03de32680f688831334220486588f2001c6f9410389f6040a431c8310c762ba242fc38d14211f2e1f880588f1b3c8c02c47698a562d5c1758b348b8f18ec08a45bf8aaa0d3216fcee504fe0b7a298c0d704c1136605e885c865b007c74e426186820cb20c1c5cf00e5058e00f90848263037c2e340838846395a02cc01f00b2259c04188ad0262264c09c80bb131a060c298408380b2259c0cd801f00b2259c4bc8083132a1bb405c86cb04c604c44c989530cf2136449c4083803e058c0988993010625e2098c01f127225e402c89670336254c19e8495131e092c26081131262200a02cc0590ed2265202cc01f12f20c4402c88ad02621e3449c4059803e25e43b4899504c201644c94261803e25e42df8769132a1bc405c82571272007c1ad83110672098437b45bf92a6007c08989790ed2265488585bf0f12264c33f8495131e130475488ec8ed3007c4bc86ed0172095c375899312720ce41b587890f7619fc4dc88ec8e7b02cc39e46f9803e060a041c8ad00b31da44a986f90d861a3418881331d96016426f808306b624e419c89310ca51be60cd896680b3007c77f86f90bb618c402c47698b7e259c3658263022619e43b489388b7f007c08984c70cf20ab43468311066e442c525872f0f0a195407c87730b7e0ad23e1c6b104891e8e0998eff207e3b2a3bac01f0ee9129625784a48eeb1b2c13687748d5f30c43578bd48b831e8c20885c08be300ec01f82188863077c2f381cd0f85000e2a084310f961f346f887450be2000c70d485d8266118a42dc01f117e233418888c085cf007c1734857831a064410a485189d610e21aec01f06b9212626f84ed02b921161938531100e393c2a98e0690870fac389483d8d7a0c1a08ac1151da5109608a842482070454081429d822a0a72050c115014107de08a81f682db04540b64291822a0a4241dc1151bfd198608a86608ddf04543774839822a39d2384c1150e111ace08a86b28cf7045433d44cb822a132a12cc11504b102d608a80b480470454011410b822a042a296c1150a59084608a8210828304540a04837822a3e4a41ac1151d29048e08a812280fb045403e417d822a05f2282c1150a0920be08a882e82d704540b54537822a14da25fc115097d20c608a89fc8933045424c421f822a087a16cc11505b11b2608a86c8905704546e84231822a08c2413c115126908e608a8238903f04545f0481d822a366240dc1151b21204e08a89e2902304546ee4447822a111a157c115055d14c608a8530901f04547d04021822a0082365c1150d950bde08a82f69017045488d4809822a45f2403c11522991ffe08a8b888ffb045451547fb822a417a10cc11504310e4608a83908fe304546ae44f3822a13ca3efc11510f51f7608a90d68fb7045458047d1822a339a0f4c11503d11f3e08a8f9e841f045410747c9822a3a421afc11506bd1f1608a8b7a8f87045464047c1822a2a823dbc11519a11ed608a8d7c8f67045455347a9822a350a3d1c11516951e8608a8d0c8f3f04546274793822a33323bfc1151ae11de608a8a9c8eef04546ba4771822a2a923b6c1151a291dae08a8b528ecb04546c0475d822a2e4a3aac1151a951d4e08a8c568ea3045466a473f822a28a210bc115042d1cee08a8bf2804b04540124735822a27fa381c11517ad1c0608a8c348dff045453446f7822a342a37ac1151ad51b5e08a8ad28d2f045469a4671822a2fa2331c115142d196e08a8a9a860f04541834653822a2d22306c115169d182608a8d108c0f04546a34603822a2d522fdc1151a99179e08a8cb28bc7045464445d3822a343a2e3c115171d170608a8ac48b7b045460145b3822a330a2d8c1151615169e08a8c228b2f0454571458d822a35122c3c115187d15de08a8b26861704541854303822a0c0a2b4c11519dd158e08a8cea8a93045460a4525822a32b223bc11519ad10d608a8b18870b04545df4325822a33f216ec115167108b608a8d40845312c416e90f8844b2c7467a4213880a359a09bc115041e10bc01240a5826e) (ReplayFast.packedGroup 6 0x3b62ff8ac9046611da049c01d0c7601cc31786450c220864413809301da03dc3b685a7026208f428786f6826316ac02a81ae81ef015406f80910eb903b630885770c1a1dac113853b0ace16ac076804d01ee0b641e282011fc903de29d82270c22103411f40ed8ed614ec2bb82270b8208fa049c5b10bce037c3e24089809a37dc62e884102b61324084808906bd018629d86b4803b007408a8839003e011c0498061031a03b46fb8c5d1ece13244448a2081db007c10680730c2210340f585d3070e088c0768562810f15dc2d8860d01da10d2030c01d1072007c04a813c803f14ac09885d2803b18c431e801d078a14ac0398611070e135c111853b091e289c3e685630e8a07c48758492803b016403d852a8013165c56d880b15d62bc457685ad0c321f52003c159003a00f43fc815900c2007401e801f00fa05f404385b907d20f9c0b280070c7611bc18288090cfa0022003c15902fa007c030801d010e07342dc83e907ce059401e808100be086412e8289000e06843898fb703c603da0b2cdad1dc60c1433e8164843f0e5422f41cd82b2007401e807d225e11a20b2c6a90cce0a7c46e4061803a056414a820f02ca005c030805d043216ec0f7880f09b6066c173867d0d4a12ea0b2c01d1c02056200ec947112201f40ac8101052a04141078537003a0274407813900ce136c7a082e70cfa1a9424440a18d66203a00fc07d02b23b7417282f309da0284384829f05120d4c12281fb052a0594448806500c60b6c1ae801f16e505960ac80a10e120b94276829f048a0a540fd807d06a63b7414482f300be017416d835d003e3102050c2e509da139c2808edd014103de44c87df05aa224c3668ba4802b168c04a8073002a1bfc3e088a2802b0054331814b0e6a11e404a807301660c9c827877901ee1a743d988110e721bfc64f85030e7e0dfc23940f788f2413c3bc85450b4a0f14003873f1b9a1ecc3b3819d0ee21b0c2d586c10e9a1f642e886151181005607b81650b4a00541f2838e802b059407b8095039a14a400a41cd9ee638740a44015802a23220b2c0f70d46161a07bc14b064e03dc34e86a3066245e434c86a1015e02cc0e68c9f0aaa1c4c37c83cb08f605941e98acf2102222441c41cd8d461a7415540f7812a03dc2a8814881ef2f9c2d28529015e0c9c05980950b3e1fcc07b856d0ade0c140a486cf113a1c2c10f845d06f2073210fc56d0ade0f940ffc47b0df10736287883882931f0c18240f78ada210a04ac149012a18d42a781530296051c103820d01ee10bc73e8a2d17420f14719830d039a1ce405980af03fe2044369819c83ff18d473e842f0a9e1a2c705821f0da63dd40fe83cb0df1073637f85e30f42382c60e86d3103d03de10385d30292025431a854f02a6052c0a383270a0619c470586d31ca245843da8739090a1dfa04ac0f70292054c0a58147059602540e6832703fe158a0e6c42f1cfa0f9c0ff823b07a9025616580f70292054c0a381cd06e210bc19284a7099a1be404a889b025a0b9c0bc4371825a158a165c2cb0c76081c0e688e91072056c21984d306e212a41de8e2e859705241be82cb010d0df600d8ec885970df401d863b028e22a4764912f0df20f0402e846307da10cc1b886df05950df601d86270c76051c25388a91d9244bc04386f91b56006c2a4846281ef05240a98147040e08340e9837d007603dc25388a91d9244bc04386f9003613341f3846308da189c6d585498dba0902236c3050dc208546d588e281ef0df4043837d040e05240a9814b028e03dc31d83d5016e1bfa1eac03b041a1a2c389821f843e19f4182421f8da607f4199838a81ef0df401d80f707da12d4257871281ef0df401d8207041a03dc0ef81d30292054c0a3843306e21564345871307161a24454821f10410df60a481cd06fa0f54192881b07ea38f472343d586fa07342648315067604521bec149039a081c10680f703be074c0a9814b028e1bfc1be84c90df20c5408a842f0c7611bc47586d30da2025440f8d8d1dfe2314227821e86fb0734192883902b638f4717432582a6052c0a3842f0c763c44192831481ef074c0a481530296051c10380f70dfe1a2c7aa81cd07aa0df425b8f8f07ea10cc18a85590c76460c3ed43d5839a081c18686ff099a132437c8315022a10bc31d8305012a1ca4369889b103e1b24462437d829207340a981470d16063c86283c107e612ec2ac838a81ef3d540a481cd02a6052c0a3833b031e206c08a850301260194059832709a60c542ac868b004e12dc1df80f70fb50cee31d80b6864b283c36987da839b016419d85c71cfa04520a4c207041a169c39d814903120c342cb838f005a10bc31d812d0a92073424185411c361d0c3a68e130f4a1ee475185bd1cb21d4c30b82211fca11b46d041cd840e05241c7812d0a9202cc217830d0312083439d837d0f3e06143a181cd078a0f941e98c1d064a3eec8078753000a16f2192c6630d461a7434c88130fa6022425d80f10e79073631d8e7c82930524321838e8293021c192879f041a1cec2418541040e169c0e683c5064e30740c2874d0f723f943a985b50c4e052440986d3229d0526331814902aa02541c7432586760f741c7430d841a0f54415900f0d460b7418681cb06491f063e086190dfd10c61e387a083bf077c21887b691d7))) (q (q (ReplayFast.packedGroup 6 0x240e88c6d18e230ec1898c1a843700fc017848904d60a5c24182bd052a23cc10d81c717fe302c30c831309262fea189c2ef0b5a1f5210dcc6d181230ec00381eb1836086c17785150f7d09ae14b8483057a083414a88f303f609ac0e38b79183630ec047821b05de175a135cbff17f6192407582ef04d61fbc3bd82510625122613f803e890730340e38c70857b16f40e38482805f00fc61582bd13b62ff40e18bef052e30c42498c0f091208345b8829504fe023c5ea8c1f106e03ac017901b0ede1c5438380ad01fe10342408a5b0d5d12260e18bef0926303c14b8c310a7a169c61685ad0d8a09fc60f88370c921f5418b85831cbd0af6509803f0576122415e82f709262abc02f8fe9010a12f60968006810b08640428278892707ac00344898576169c01f8ff51ff63fe45578891185e08340f58297185a0fec41b8c310b561f5215dc03f057609fc7fa8aae807f00fc61041d5841a001a01fd111188e075401f81c72002300223bc20d1892224213cc2790c8e02e217bc2f7060600420cbc477032e447223bc47700be3b240034477973e307c06e8ade87cf0f9c05c44738de202e2238c4dd10a111b646583e91cb911ae18e887c88cf13ec084843888cb0ee48a844618d121bca22cc5a304b9107e1dd871d0fca13e43cb80bd0be6305a1ddc7bb0cfe26e2190c6410b450b962d180068137026c05c416d8d120d6c887851302d90b7e1c98a1084cf132c0ac812f82661be201dc31d0171005e19383b28023236c43c807904ce25cc00885010dda02e420789490d1224b42d18fb1114e04cc1ad8ecb113614cc0f28d650ff22c32008c26700220b9c3448975025e099c00882e71d960d6c2f78855002e00ec6b2889d221e079439e87f1052a19ea01dc975025e099c00882e705be279c00b8ecb06b617bc099807910aa24b40f2803b064222a43f882e5042d0c8658685330b46137c289403b8102126c58683bb0b461fc42894017825e099c1738ecb017a0d6c2f7813312e621e403c825110aa003400b841f117e016c19082a7125a07945868c8b13e60a0c2d1836b097a144c34886590db62d9a008c975025e21e4008803b00ca24b477282ad129104be133897310f2229c37c8eb88077005c006826712e621e4128885510ba3b2c19a812f1291004622c808100220414469803b007e1fc437c84f704123b2c6b28efe88b325d4133887900f2094442a82dd164a2b84182863d0c621be45a1892d0d8a0ab45a3894904de3c0c77f873d051a1fc2133c87904ce3c54453426788b22524765835b0de2047c099885504de0b8c1338f03117e359439e8eff0fe20a242d1853688b321e4156892c885f1e243c5867f0e3e049421780e6855b0cf438781a7141a10c2097c4c70d1a0ab41b58a510f0a1e2409786550ee619fc52a88bb10d910d6465845c8863044c03c825110050fbe02c904f07dd10be05388d8883f279c1ad88be873f232c22c4241828e0902172c5db06090b6637582d8827f04fc1cf421389fe084a077c21101dd05063ee81408163011c17240a5816202921cbc64b072d0fd634088ce83fb06340fe43c5878a11c21f9c3c5099d0ebe1e283ae876b0f141da43b1878a0ec21f8c3c50b4901661fa805887db0fb402c43ef87de01621d4c3a900b10fae230805887d3119402c43db87b601621eec3dd00b10e8e1d18058874f0e9c02c43cf879e01621e6c3cd00b10f9e2cd805887cb164c02c43ab875601621f1c59500b10f5e1eb805887c30fac02c43d98b3201621eac3e500b10f4e1f18058878f0fa402c43c187b201621dfc3e700b10ef61f080588773132402c43a1878201621cac3bf00b10e4e2668058871b1f24417404f80f2013a13bc63f155d046e08d8276870f184418243818afa17dc30d437f895e34ea085c10b03d10df637680b886e32f345ca80d916ad0d8e16a8cc719ca34e44918d50864b19cc2f086150c32358a186c68709750bd614481ae81ef0fc402c80f716550b962158e2285c312cc50042db87e2238216cc30505c60d8a138ce7705e905b6302835b023e14d430083770c4e09c477b829702d90b2e1c98244847f222c2fc886e847b2fbc56b80dd173108ee5788bab1861088e7548ea709f108060d0821882af0c9c0ab41cd904a208c1888832837b0e3420083b8800730a46348c651832000c5fa41af82720c2a0b2c3a10f95056e4168058827b0b8469841318c160d7a07bcd21078e34a2076c5a70b2e074424140998132107a049c13906ae423c21c8c9d0a09024624a8304810f0fcc02c40759bee3b8462e40618d7a04e4216401d88ce016200ac001012a01cc00e801500ab095c4584015864e00540de85a6803b239c3b686190ec9000600e863b0002024c00e864500aa10ac233805900c215dc218860880c30074317809300aa10ac23380590eee1e4c31d861100c201d40f5843480eb089c03985ab00ea06ba030c093003a10ac23380590f2618bc3bb8227081a18ec03986450c22074c098808680ab024c00e863b00e618bc3228611213203b41e280f700aa179c3a887b70a4a16ac40e848f0442080202ac0550c1211dc3b6853b144d015603085ad00a901862b482270261015602a806101221d9207bc5770b62183421a853b070103b602c8df708d61e4c3bb84430b5620740768577086a089c52287830ead) (ReplayFast.packedGroup 6 0x1060f98203042900fe2a6879c80733edc4004031872a0162016c6290ab610a403a8fc4803311bc0014005895a12dc1f64003807e028460c8003000a00e43a18df100323c4c7f58f5518d2056470a9141174d006662280390e961e6c002806f000600241218031005a318401f8c19071e1a8c1f8801918d60c143ac805b0daa021200cc0a117ea00e401887431be200fc60c838f050638743b38019187215c463481cb1c4900e60508bf5005a1b0463040058006002401880a117ea00b46308039007e306457481bf0382037c6038ba7188a15c43518e1f1c3a319c63581ad0e8637c411a901718b5000e0018c290062168a001c0a117ea00b4630803f030a1d0c6f88031017230641c78243004a083c020824f01da1a34193808500b6316c86c8c6900060014064901f219a301c61c82e916c902160508bf5005a31842a68039010a0e3a076c041014200c45fa802d18c2153401c838f060a0216361831880833e8c018c0a117ea00b4630803f183218440188009185200940c287430f4a0104632862718d208842d785650bf90106050803f0062021401240318c8200b40df80a10c2218f4018863118d23d5463280a117ea00b46308039007e30646038f13000a1d0c70d402d814200fc016804106420094219820e808300b401f80a100820c840124041805a0104042c639010901060168c7315d2154c01f80a117ea30641c78085040e2ddc04780d9174e037c6df8bcf180e1d0c3a485091be21e04634804105da4362016c085014200fc07682170ab200b40b08f7702b101060ee83170b521b0c2f5402d81da028401f821718ca00b405c8041143208541d38305072619f40da81410dba068c28f81c6839708cc60341c7807e0e3c008801903260d4a0a0c03f18320e3c62d8141038b0bb400841b58742200402c40ed805a081c63380b918ca184c63490d9007e30641c7805b866a0bb42828010808302845fa8541071e16142c08041008e081c633832707660ec42ae848118d61b1432f8920808300fc0508bf51832085c5bb85590082103469f404187660104734402d807e028433d803f014218446328c19008e081c63385ad005a03b48af805b00be2e9c6038f1305f103b630880a1040e319c0168c6514320ef407681c51e2606d445282c3188907160508bf50c6231a424787cd0e8a439a076c0a117ea31942a0803f1832016c02f8ba7180e3c4c598402d807e30642d6804701422fd46328541071e2ba401681cf0a16364c076874d081a31ac3ec8c3d0fee12342ae8da3091642ec26283b30d8607341a983a100b102860428203007e0e3c0ac82890032028400841bf98ca2ba416d8c60807f00fc0fa808481bf07040e78c071b7e319201fc03f037e037c1968218837f07c4042403f81be00fc2dc81f101be00fc2dc81f50063319c05c8b7717ea00c41c7863118d216ac0768c6b03ce103418f87f702b103b62a386c51ffa06b201fc0b901be2ddc1c7803f18523f4c63381f117ea18c463485ab0c823194076908b1fa205643a6840d063e1f643fb87e30d8a31aa076cc6517ea027478981cf00ca3fe457480cf1c7e03b201fc243007d037e0f98085985200fe004803f00bb092c463403f8012225a017c1af05de004200ccc1905de30e2004c02f0032002401f81c5180d00fe00c808500ba0a5401f80de80130064042805d052a00fc00480df81be004413f86b32175037e01f805d0032021413f883680130064042802f038a00240ea8c0a801300bc0048019010a017414a8bd3007e2fec2de85c904ba0a5c13f8a2d181a2ffc60285430d8a121417786490cba380c80d405d803200bc61081c51801006602e80190c6600241e38c2880bb2b7400cca1b01be2ba401f80090c6a18ac14e80250be21554319808107c20f5c1f2801900ba0ddc81384bb0dbe1a2434182f704b209ea0cbd08f0021037e31f8008807f00bc004803f032e07ac44880df15ba07ec5768ae916d62bbc0dcc61502c718fc05c40df807e00bc0cb81eb02c62ff406f8b6e82c70714610803f001200bc0cb81eb1122149c5b58c2f16e207ec61685ab0d4618fc1f883db184e058c187419784ca021604281c1038a2fba042c02f22e22ff201fc493001200fc04286a303da30a40048493007e021435181ed037e2fd2042ceab17e100fe0178c0100121a8c0f68c06805f00247f980090ae23754004861d005e18fc50d402f801200fc01780850c3a284c31f8e18807f00fc610803f142600242b88dbf203a3fdc0dc861d050a09dc353403f801215c401f80851fee1872042cdbf001100fe004803f004a18dc50d403f807e00246df85711fee08f40e58ae0807f00242b89135005e002480b8dbf0ae2063c01f813910762b541a885510a9e08f4128824710ea072c418403f805e002480b8dbf047a06240e5819715c900be7f98009807e00bc0048aaf038e2fb40e885f100be063c0128219012e009c23f8fe90109074625e8009155e00bc0e38bed007e39b4004802f038e2fb415d82f6838f071c0df8bf6832f00441758196801300fc244821b001207ec17b8a3708ed002610d8489007e00241fd857322de359417b81eb1fee2242004c21b091200fc004800703d639b417b40ed9c5207ba004c21b091200bc01f80ed00120974448809d1ff2375485b85231c7e4472004c1eb052e)) (q (ReplayFast.packedGroup 6 0x2cfa022cff900be0114286405f8a1e001a018c089006212a4035800700be00a46b2808b020205cc04f80491d9a11c422b409f80d600a402f8089011604046ea8a3700ca001c018818f06a6027c233835f054a140434f837a811701ac014805f01120534035805f04ba156c01480070062063c2db87f10ca2012404f834c80d70224106827903d601ac7fd87cb044a0454163805b02c901ae044820d04f207ac370810080630684018820d04f202240f58ffb04f2022c035806901ee063c02a80b901e21cc425d40f185a60b3c080408b831e1cf41378df48113063c02688650ac22104044820d064e09e462e83b30ae60424838866507720d3402c8db500d60d4a044c56110ca01340c78029006201946b2808908820d4c02983f301e100c602f825d0ab600a4032818f01160134420835f02120ed40188dd48117017c014800701ee1f2c112808b0e6e1fc4082814d8eb61f2c112811502ca09640e24105820206bc51b817311323fe416889fa811704546b28065031e0a54144860b011604046ea8ff9094a15d416889f7230206bc00882ef150a082c540410186060404008409f8ae6063c28c80650c16027c13c814f028a04246b480f1076a39141f986d10de22e5a078c2790f960e4c62e831d020e0c1202fc0f10052017c7f48ff303f609e2078cd651dda36fc13c401f826604140bd814f01be064400f811d023e03c42598e0d1b96182a08bc0f30022037c0c8801f023a0784305410581be007c08e851081e7037c00f811d0a220ba4099817b029e037c05a801f096e12cc07987b1084103ce00f84b301be04cc0bd814f0db6214a06fc0df020a02d400f8fc30796063403e867b0b4502d605280f3022e19ec099814d02f6045c07980b5014a007c25c84b7096612b40c68049068a13a425c8512829b02d408b80f3003e12e40b788490a25045e2d180b481e7029406fc14b075a064c17b40b5803e047409980b502960eb4854817a816b0294025801f023a083c02480df08de02d40b78006816b02d410740df814a083c12e8049003e0474003816f0c7602d60408028814b007c08e854b00090276555863f010d001600f811d1c020274002801f009606441d684b7095a0294555863b0c7e021c2978218814b04cc0bd814f03220eb400f811d04fa041409881e10ed2004204ec005003e012c0c883ad023a11bc13e8e010e4a2caa002c5a3003e012c099817b0966028c0a784ef03e203c408f8e0d0c82191400282a301071bc41734005803e047c0788e0d03220eb43fb80050c66045435e863306e2004417586f105ce2e2c5de80d91665012e00f811d023e03c4259804b032602d40b7860b04263834052406183c20042025c01f097212dc25984ad026602740bd814b01be0534030804b08f61014109808308d613cc00e81090769020e00f84ad09720274099817b0296037c03084b3096e0534025847b014a02e40798429092207840088055010503ce00f84ad09720274099817b0296037c03084b3096e0534025847b042602942e1821901e615841e283db053e0a54159814880c304cc04e817b01be05340a584ff003e047c25c84b7096612b403082131e563914368863b060a0f1436d86b908460f8c3f0857880c304cc04e817b01be05340a584ff003e12cc1e58049041e086421080610719037e04e813302f6052c06f85a281e713fc00f84b9096e12cc2568133087621f40258213060e11ec210818d042d037e27f801f097212dc25984ad0266191431e846b0876084c183804b084211ec0c6867a813b007c0b780b503220bda041ccf905d6346a00fce49228204246cb814f0296392409981050106007c322864101e61444033809d01be0a34140811700b201ec24e41178602045a04ec133107a020c00f8e491b2e052c0a7810901e604cc04e842113be12c428940f38c8218f432281050cf603cc0c682890022040462e856108d610f420283b50262019c02c81178956144a080c7cb02ca045417682eb163a337200fcd97010604240a58133022e040433d825d01e60a2414a863b0c4e18d400f82c10022097c16a87af11a2216c18e834318ba0592080c117020a39240808d97029a126c041814f029604cc04e851100ca06b4313863505320c742dd8b8d06e60a420d6c2191f5a10846d481ac822f04147248d97010604240a581b104ba03cc31d86350022007c23590ed0f96059417682248107040408281091b2e053c0a58e490266045c27285a3029a126c0d8820f04ba1b442ad80831c1506fe3e9869d0899045e2d18116835b12c437441178172040408281091b2e053c0a58e490266053424d8117035a06fc107809d171a0c1c13a805514de0a4421b8107084603dc2b58184837f007c05c82891f5a07ec00880550d5633620d6c25d0432027414f8fad1dbe36a40c24117820239240828d97029a126c0a7814b026611bc08b825d043202747d688bd0841045e1e2846f026610b420e8429020e129c257847d117a13cc0438185022e083a0c2c9190609050635186a501ee3a0404340f383ae19ea041c4e909ca1ae41828141078a020c079414189ca25ec43e804b0ab2108c1da844107be00c2079c30507261b62041c3cd072a020a076c7290021037e04e80f306ca0a0403282290841018e03180ce819322ac01340a1803a168a042c62f1eb5) (ReplayFast.packedGroup 6 0x38c38d87a711ee23c420a88fa81071484099808d015e05dc231814b0552020c15540b7804a0bf40f440838572020a048c06b005202c4046c6450431012e099806b002e0f6c1e683dd078202e4048846f0856109c20d81c90996012c0b981710dc61b8405b808d0c26274c4f580d91389023604689d4816f27244f780d913ad024600b806b079a0f0401480910a4215741d58149015a02dc33e847a816f02bc04740ad8a4211fc271849b05c21b8422f409180d600a4058808f8b460862035c017079a00a42ac8429016e0fa4035813301220c5484180ad0fe2056421c8501011e23740c2837908bd024609983e9085215641e0847909f6036a035c55900d602c408480b70ab202c400b83e908524584369809080d710a437c806b02b1037e2da912081b73a3470540b7885218ec23740ad89d613747bb80b10871023e2ac82688117005c1ed83dd0052023c045409f83b62bd410e8c8481331fc421c85010309023e2af8029002e0f041ee83cd07b60264014801707ba0f6c1b783cd078202e412a808f01090266322836f010a0a6c047ca711446073c4dd408b8abe1f1a042c2c50fc1005e014808501162aac047809f09f6026409c80ad008e005c29082990aba009408484c51bd20aa445c86f9095a0bf424d8e48815b00a410c8dc30ab210fa04fc02900ea0ebc14c82188133023c04280290132005c28d829903d102660478085005218ec10c408f8c8a0212045c0850052191425f4089822e1be2042c0291d02168c25f4017808e005a03ac047064e0ec202fc8630d8a03745d4405387d202e2026c359002100ae3658010805300a462e8561009a0ecc1dc9151051603a4432818d005604cc2d0846703d61cf405783a108f6014c36f8475117e0d8a029c02918ba158402683b3077200ac432818d22a2168409984670e7a0e84057847b023a042442084c5051603a403a8a2d1f96014c36f8e4880a7080c0f581730bd207e416a87af00222344157885b00be0d0c671402b805231742b0804d07660ee48a8828b10ca063437c81610206412c0f5820300220bdc0018fcb005622646fe402b906e202c06e818917360bbc5cf4029864e014c003804d0ac200a42208085002221940154053809a15840148441010a0044432805300571be424a8133076a132c14a829f01e605c433e802a80a701342b0802908820c9c1028495108a056414a829f1c2d00ae35483cf097500a6193808500220224014820503e201342b08841106a15840268841052a0a7c14480531c9e057437c80df06f200b42c687d116fa00ac1778b8680a715840268109076a0282014c327011201342b080070df204cc02984cb076a0a7c08b8173005210a400e8148811318cc1ee804d010221941de88010ac206344208089087a100c1c54089831a130c1c540858112021435e804d0ac221941938841064604e44048cc51f5a13bc20d91430051022635e81f105ea0c8a042c6bd0c660f740428203040a07c4727830b05120c8a042c63307ba01340408865077a0f4c0da86bd10ca0c8c09c8fad03461b9c13c405f83a60212019c357002100ae0e9802d005600cc02f80858606004417782ed1a6d017e06c81d30b92029c12e808b011230cc1bc8bbc806700ac2e481d3014e09740168033016e027a019c69703a60c0c11682f1002100ae2e481d3014e085c12e808f005a00ac0198011226203643b08715015a103402f83850b0e1ffc1bc8c5d0f9e0a24838405f811e00b4015803322621d8438a80ad0ebe1e040e985c9014e097418b85cf0d8a02e43228d5e806717240e980a704ba00b4019805f05da1b1404c405f806617240e980a704ba023c016805f0e2237c48028085045a02dc11c874f046102de1bc8586810b03641c2822f046e16cc6b2875480bf00ac056858d0b9e0112019c5c903a6029c10b808f005a00ac2d6803300be17ec3d48543016e021405640b78b92074c053825d0e2e1f641968da2813f03641c2405f85da17240e980a704ba00b402f80999aaa022e06c8bc306f2312a02fc08f05da16b401985c903a6029c10b802d0a86022c2ea840d00be17240e980a704ba00b46a78c4306f203645e0408b85da16b4047803303a61724053825d01b2022c5e08d4f06f2310a045c08f00561f5c38a80ad081a17240e980a700be085a044c6c505de0c5c6fd9130810b103402fcc5d0512424a022c645017100b601680450c8a2cfa022c5a3005b2c94016805f168a2cfc02281b916850116592802d167e18dc05b402d967e2d045928089008a18ec05c81fb0c2e2c5c1068b45158600b406d808f167a2b2c29f8453010a11bc206892a808b0114592805d84a2091c4374045968202245928b430c3202e43178b4500ba011458b822110e101165928619017218bc5a281eb1586036c56588710456089c59d80451611017602e8b2481132d0459282dd15f60dbc0448b43004a086430c8327017218bc5a285ab112e0d845708b3b02962b4415087bd09a23e5c3a18b0915561e942218a4481130cec592406b8212420a02fcae100be2cfc0358099137a36340a58331072e0aaa035cb25167e18b405c805f041a2d0c2aa818d00d615ac12a82570ece223c2e782cb10f501ae193805f964a2b0c02f825d167e15ac3168a7b01b62b2a02fc06b00be2b2a035cb2501b62b0a02fc6251dea)))) (q (q (q (ReplayFast.packedGroup 6 0x5b413785e90fe100de19b83290f12442c38788cc804700143468195005603b402680ef01b6008c030811705ce00e439e808503d6054c059818100fe057409f8037019a0274048403981b602c402682e7022e03b4046802b00d6065404780d1069e12ac25a81a1007201fc15580450aba024431983ec812300b403d8058811f05ec04f803881172aac1dc4089815e11ec23f873c8043001427d84790d120d6c3d18ecb1bfa045c3f8802107fa19a2042c04d0956129c1be815080cf00145304041800a29fa01dc31101b5004e00988688073025c1004013800a223405d8866800b033c01c803b00260c9c048808f042e393c27f809b020e05ac61b800509c60e9201cc01300aa0c9c1968067000609f45958085098610245378041070e022413386330dba00f41c980390115033e009806880cf0cb400980cf064e0214261840900fa0354083806681ab041c06a40cf865a1b84193800701130c9c04482668193032406741c980f200b2083c1330392020c26540b98df2020e0b98116808313f40098107017201047278439087a138c047821701060e9408b40b98026041c193808480270c9c0094091812202e204cc611013107363088e8082170ba4085416d81720ba40b6409d813a02e20a0c6110281072e308846e8033184400c41bd88da02e2008c1bd002106be0d780108127024c00841c78022184416c41c585d207920e0c5c5002106fe30888dc829318440a44001800202e20a8c151002106e63ba8010827f04fc00840c3818600420dac2e9041106c61748420835b0ba41c141a38c221092077c0ef0021046e08d8010833b0044308833e833718443074199861200420cac2110021064630883488247048c008418f85d20a4a0b5c16b0171063637e80108313126400841858c2238620c1c447002105ee30080b882cb287c00841618c22226a0aec8ef0021055e28980b8829b1bec00841398c2241fa09bc2e9223904c61748fda825f184470541298c224332090c7fb0021045685d8010820b184463141038c222e5a080ce53002103de308907c81eb184428e40f1a096004206dc19b0021034e74d801081a3395400840c785d21fa2058c6bd0021028632080b8813f18c405c4097853202e2040c139002101ae13a8010804709cc008401d86aa004200dc2e906b9004e00a801b0026201c10280068027025c00e80130046006c13386f9028a045c0b88081077e0f1c00a806b060a1b7c14a892e81031b7400a806b003a0c1437086df05120204257842d08b102061c98015010e12ec058855507c6409a00dc023003501ae14f852c8047008c133809709fe005404086f9028a045c050801d0172041c20484c303f607d418286e1074a01ac5178a330c2e288a040c4ff002a0342011c4ff002a027c37c8807101e008c5c68080813f065404b801d013e168c09b409f8392099c08b850f026606540638013012e13fc06981f50dc2027a069c267022e04cc27f801502523cac27183590841031e133809707d613fc00a8107042a04a406384e301060e9405240d1900e203c0118b8c814304a41ac8740813f065400e82190812130c18283a501a20d6c03587e906e502060ca801b826e025c05040138036004c040885700fa025c00a80d3032206340c78193115a08441c98011010e12dc25783f5105206fc0fb809f05de1a6a069c85700fa1afc456869d0fa502c61f1869d0bb1028e1ec8400812f028c04b82e48147025c1e286f90266132c08b81730dba1b8485840978c8a005418e8157100e04a412e87410df20d6408b4091863a0212047c02911a902360f18010810b021421d408b80fa13fc1098130810b00a410c406b88fa067435183e30fa60d32033c45b1cde12bc03383c3019e0d3435c821280d31be4001406580d20b3407a4063a2c210e202fc3110305005e71f8010802b01ac00b83cd0782005423c83a922a21254025805f0506021417382bf00c6157c14e4063815e0a9a02fc015002e0f041ee83cd07520e8c025810909f611e4035802906620ffc02f8103065e04841648689140d017e19880af0df211ec1e58689028e1be419880af0fc2017c50e873d00da03343fd405f8842157c01240518796018a025c161025e119a00ac06500d61f0c02586f900a20c9c032806b0116005c1ed83dd0052240c418801518e231d45fc850b0e9a1ee42478c770c5e3e1c2d1823a802b005c1ee808b00d6012c03286f91206005405c83e90c8a03540c486c500be30b200ac01707820f741ed808b00d6012c032805101621be4481861102921844290851b0a32217c0db85a300aa38dc00a4051805201ac10c864500a1020e37c880880cb1574058809100a300a4035808e809701ac045801707b600a4025801d07d2024428d85210a720eac03280510d9619140f44051810606643a18e13026619143178025043207a405b80a3012e0c0437e832b08c612642f481531b1a014452385e51b722aea041ca2f0c8a009410c81e9016e025c180870b06550196025806b00520234014801707ba0f6c045806b009602442ae83ab010614e4290851b07d20074057840b01a6019406d802503d20d6417480af0c22045c19582a9055609b40a982ff0d1a163c3e680010e8a1df40cc8661062d036e0148017011601ac02580910aba0eac04183e9014e02f400e83990486) (ReplayFast.packedGroup 6 0x3be40968655029900e601c809d008a1bac023404582ce010200ec6b10a021bac08f813302c23b2c1ad816b0262074446f40178102034c00b8083019a0074080403980720112002c00500c5000602f80008133026400041d1800a0a1a0e7c381000107361dd8000839700140e68000828300140a080008393000400281ca803300040028018838f00141f741c1838e00020dfc23f000106f60008005037d05260a480008347000400281a2837300141a541b3800a1bba0d8c0051f3106760ce80008337066c0004191800200140c841a9836600020c9c005160d06160028a6283031124000417b800a1ada0bcc185000105b6196800080ab0154000416b800a1d1a0b3c40f000105860b08000827300040028138825f0004002812e82cb177c0004163944a0002094c00502520002090c0050241041600080050209040e000800502050576386800081ef000400280f681eb001407a800082af00143ed4151800200142f64147864a0002092d0690001046e34a8000821739ec0004109a0760002083ce6b000103fe2fa800081fb15fc00040eb8afa0002074c5830001038612b800081bb094c00040d58b9a0002067c5cb000102862e78000813f00146e78000813b00144ce409b800a265a04bc005115d0256002888c8123187c000408f8b0a0002046c5810001022e1c38000810b1884000407f84920002035c24d0001019e127800080a7188c000404b800a24ea022c005008a25540258005115e3ec449d404b800a00040e5816108a63b2a023c005133501160028003007200ec4cd80010df2107c020c00511e100ee002895480730014375899c806f096c06d4035800a129c25686f902661d1a011c00122a21254336838680430ee4816401d82361cf2000c00108e6004c0008867003a3a24765808300fe008200ec02100de007432a80011dd21932010c4730002007432a8867098e00843268ecf100a1ccc8b688968043000401188870096000400980b306b6001401a80010026047c0118887026621640bf8021077201ec3b48aab04de126a01ac0050002008c44384fb08f2059400940238902000400e837d06f6008c029889680470004009811f06b63b2c44b8689003a01e40168283051d0076000837d1102008c443889700f200d400e868906b63b2c06d8473022e219c03f865916b6180c17681c51645007600280350002225c03c8023110e223437c8013003a18cc3fe403588e6000444b864d00f2008c443837d11023d3c4334023804601ec23240238212001427d800110b2424c154849722f237a41cc8013077204cc3ed843900c6029c023851b07921c7407080e7017a090c05780b710b900761c983e7142100061be8005006e01e400e84950002008c02580390df200d418880b310ee26b4035826f06b63b2c03f80210ed2126c0454039800a007424a800101e2059c1888133160d00de000801d007200dc0784039803a000401a80378622240a01ac195006d000600e802300020cc42c38035006f1be40258495009a070201ac005003a012c05780b3012a01cc0008023066213ec27086650cde05ec3aa85ab0b0e051c23c81b102f200d41c282391c2a1d8c2c6878302c617f42b28606806b008c00e8495009600042c386f9006a0cc40b988a9045a00dc494403584de3b9476580b30bd10006002801d092a012c04a802301d20b9c2f780db006a1be403f8ecb0f461aec05988b30bd202840fb8000806b001400e849505ce1a2406d80e900960254039802309022394381873b006a1ef43a4872701fe03ac38081930572055c085402382120076011801d08e626b2011c01d004600e42398900807311cc156894280470074011847312bd008e01d801d08e60bec480807921661e2433f8ea9024a044407c88b5128606e41ad833900fe194a00ec039003a1a34022805300ce02140d4804100462252042c679215e23ea033c01d008a1a340338959113e008c188900d10321e3c488836680a70b9c0e4401d800a011400e868d160e008c0358079120501160028039098e011404280231206267403c8ecb06b602f427c82230ed21c6438e84a10f5631342228053134502160028389008b011404280db0df23ae418d84a2810b0014346834a808b00145908039098e0114042865901fa008c18886ad0946403485782d700f601e440688171032127c33b857b0f561e443c78487227a0db41cc853f01ba1f2c2c580530f9a1e541ce84451279021647d803900f2008c188835b127e0ce43294045803a00e439688fb00f21b5c1888022803b03e4022808d003a01e4042872d0df23ae4442408d800a0e240428045898e01140468117066a25842188902811b00141c44045800a03e4346872d069603e439684c7022e0cd401183110e5e256201cc06f008a03e4092867f0f12023404780390e5a25648858022811f0234037804501f2049433f878912c21c3c4a2408d800a01bc022868d003a2c1c042c35b022d007607c81250cfe1e2401c8117066a3a2c00e4045810a0114011806f0946131c03f88fb12b20cdc2184085808a01bc011806b00ff18cc76588a90ff211c40de906a80d71a344b081131db619e477483370e5619543b98270808b00143468b07000a1be475c806f0d1a0d2c2518f4f01b6227a01cc0050d1a1cb41a54037839200dc4688ecb1dca)) (q (ReplayFast.packedGroup 6 0xc4400086c309aa001c0578151025a01445f781af181e2e74032850717f900ae01b800500220384050816d1859004637c8001806e001400080f10d8619f405080e100220c440848817102a206439087e70f1e02441b485f3066a03cc48c813903fa137c031401182661b0c00080f5020603c433e80d1009a03b40c1805d033604e40398117020a15642a784db09f600dc00280e10be6042c3f6878f0fd61ccc00280e106d60aac01b800501c203c433e86c301de0cf406d895911a201e40ec84c1011e04ac08688c2800300dc00280f10d860284000804d00560384008803101de1a8c352827f067a036c0b680671a62324c0e188d08063001401b80e1014205b46824011800a00dc07080a102da347a002c16d0009003e3708116800b0014007886900aa225c43783350182013a007c00506b6003a002c0050dd600dc0188005001e1a04008818f1102225c02a80a11a3e01cc03582e30a9e177468e4031806e003c0088005023e015472480bd1102225c05084f50d5a01e4072871b0e4638ec3f686c700a619542bd808f05bd006e37c8006801f22840088005001e006c33e8055006232e451c81cb0082072401f86eb0dc20e4c4238171034611ec0598006806300c40088005018e06dc01286eb0205003e0188011000a003c06381b7004a1464035400f80aa001433e80310022179c65a834705da045c65581c5035a32e47248d9f001e00540209163028206d2018c0370022001401888a100b21bac03a8191014221d4025887a80eb00c445080050cfa0164375807300aa32f2039c55b01ed01660028031114219f402c80070022006c0b88055197228e401f406b8cfa1bac07b4059800a0164375806b00aa083400881eb00e6336c1778cfb04fe3412035c0370142064443a81a710f5016602a820d006200143758037197a0284440404b80fe0d0c65a4031800a40747fa805f0061004601b8005092a012c05881c11102221c050816d11420154008800700b200a40d0806b203a06dc7fa81bb020604f40ad406b997a32dc51c81fb020e06bc5ef828b0b390166008800500aa225c0e088a102da012c0de82190a32153c2ac81b703be32dc1ba8c7a802300dc0028055112e0704450816d10de012c44080a1092a221c33e80b300b20e4c033810302a206dc0088a390e262182033ca730fc232f2008c037000a1254443886f02da016402a88970382228402588810142065404080670d3a0f641f1901d0556004465e8a3902aa1a2a033c3f706dd016601b839b00ea019c0e58d2080971bac0024013806e416c695400590ce004c045850110b204cc025800500b210e405780b307961ac40358463093611fc09a816b080e19ac1a7406b8a022164099804b002e001402c8439015e02cc1e584c50da61ac419a86e102e60dfc1d28685076e0f441e1830d08ba0fcc1ea888305ce069417d8655028e080c150826300d61932005c037019e0354005406b8cf221fc158405980d6045c37086d30a0204cc179817306fe0e9446b40058a02012c0a4805d10b21154199838b0b92005c09980f1098e21bc32680670cf2044c08d8059011a03f44658343000a03e408b86e1108e021c17980b902e221b422f84350e56034c1df8773056e0694036860a810f012c035c14b0825001619985010872055c0028207041a221c40f858901d6323202ec133009a03b408b812d0871005e00e801680b3131c074805d0235015e372817a809700dc025864d1116219c43781bf02ba03147c285c90f5a3d640a4404b8116006406d8047803a1be2020c1cb00ad00fe0e588c3039100ee02e863300c100e602c8015010d00de04a8039006e025401d8041009500de06d86c30116012c01b86f9012a0c4419c803f007601061568040807f19f408f835b1d96196c37a81c903960e4c2284037812a04c401b80f902b2045418880e10b4e000c101801503961cec01f879e806f025408c80971d72011c24a809b098201ac04a8119012e010406e803680d70254025803b00d6062a098c13102da001a098c4fb0136137c04a815501c2000c00a81cb02da002461385a70d5e20fc1888bef03d60a2c0d741198262137426d80030392072c46586c301160e4c81e811d023204fc0ac81170dc205d422f413f8e7a05b40d14131812a038409984c5022e0134188812f82da169a078c6c3011503be070812f01b6249c07786f9009a067408985f302161fac39982e7092a24fc46384c11d5103be06d892701c203c4077893f112a3a3c1b587891c4e231a097c0e10622418408441239c62072c1dc4107828a053c097402183960054010405f8396017a080c557013d03ae5ee84851929034e271844b036101860b68b2a80bf072400a88cb02b5015e46581c8803f007c0308133066e00e407086b100ae017a022c1330a020bcc0a184c5014e010c02280e2813b1b8421a4063826603cc21c80a7016602bc26c80e280c3250c00f86b102660cdc01c80e100af06a433c87890f76041c3c28773030e19fc3c385910f4e140408984c710da10bc7e38ecf056a21ac03b80eb01fa19243fa80570721011605e8176803f03840228123005603b4026801f00c2250c08080a7016604b409f814d017a195407189bf1d9d0116022805f855a2402022c33d0e1e1e143c487730f7619e401580ed009a098c00f82b50202) (ReplayFast.packedGroup 5 0x7c22f837f02fa05c481e401f8266000c0b9817502be1142004c00f001a232c08b803f001a003c08b87f102660024465817f1b3e12b408e8039003e06240b685f0803f0034001801500aa004c013816d1a3e2e0c0218d18800b3a0c00240018002007c002406384c20012030c6930009017e0b2800480bb058c002405980021e6201bc391006d01460ae8036809f02ec01b404d824a00da025ce870009012620c80368087104401b4041815200da01ec0ab006d00d620b8036806313c401b402f866e0012016c00112c100ae00088f8804f0ce4002402586820012011c33d0009006e1b58004802700044a2400f801a1be40cf80030012022c02f800d0df2056401e867d07261c4a006c0090006029c007808b00be01bc006400f811602bc0b681a301660f2c004800300be0e4c465903d08fa138c6c480ad043d0036000800501c200bc07389450a621c62004c16d000a003c070800901161a8c5bf4009815e068c0048003078e232c00d800d023a033442e806d0046405c01380130049009e4658003078e0024066811d00da068c2aa817908fa138c10f40258346002442e802509a20a8200dc0b30012068c00188cb07aa003c00d80bd004604cc01383cb10ba0224234847f02763dcc0a98db30c9e04a42df80b68047010c0a584688037001400080e101c61c7c4a2878b0d1e25840598460801f002400183d51196029c0b6800f019a032c011807d00360862011c0a700fa153c0de801b81161a6401f80490191003e002803702da003c00183db01c2232c5db841100262eea007c003078e0364007401381be04a2007c08b0d4600b2004c00902da006a004c16d005e029c2bd8009000a000407085f3010a1fac3908f3312890026007800307aa232c1bf91210002068c05780b30326240c05181ff0011003e0028001014e000c07080bd03a2038c38c88b701ae43840b4819712c1000e03480050046004c46580e1000605bc0b68a6f00620014011800302e603840b68a6f001e02cc066802b09d2101c01a818d031100d60028023000605cc070816d1a36174c09b90f080571ac46c64023801e02cc0998013073e137401584c509d2138c21a800f119601040b580350046362c0e3404180260272015c02b001f01a400988cb001e10d43c6803f010605f2007c0690026232c020839f001e11c2020c00f007f04cc39b8159087205bc280803181160e4c81e402f800222da015c14b0005004e00280e10c6601ec030401180262e12003c00501c233642e9802f19f1000600280070002038437c812e800f0014078801100060384188802b02da284c33e803f032a02c4002800901c2))) (q (q (ReplayFast.packedGroup 4 0x255c07f853d0006232c22f801507f2048c4ac80310cae00dc01a8517090a0104382810f0009002e00380550a02017c027889f026610bc3c5871f0f1219fc3dd87870f4e0174263884b109e018409386770cea03e421c80a701c6031405f89570006232c22f802107f2256401880fb001600d2004c00700aa006c3c287870f12035c3d387bb0cfe003c767801100c6002400088b4802300244a1400f800e1954375800100d21be400a812305f606e47b78031090a03e4024400d82da3092004c6eb000f004c00381cb0006060403d803b0055001e0b6800700120062003c00d001201540e48a6f01161a340088b85007a007c36e802d041e001c014855b1a42041c5f1828b001d00b604583930d1a16ec0fd81290202027c6478d291c2e15645ae87cb0e9a39b43dc81ab1971007e02a80090392022c346867d01ee04e403985591a5e083c690805900d202945f1401194de174c096824119b21b7402d8d1a801b002402a81c914de022c00680af002206cc6c686db04f21a8c6804011801a052c5f1868d14de174c01481eb1a42336402d8d1b00ae09e434e800f80b234ba006c21900520042004c00f0266015400688cb0012172400f8117013200fc2f98ecb01221fb43c7801b0026008c01640098012007e007800d1196022c370867d0726) (ReplayFast.packedGroup 3 0xe003800b009e003c002850100aa213444f8133022e10e405380b3015e217405e80e30e321c7c3d5878b009a017c4ab80270006114c22780c28017001c00786eb0016257a007c0230011002e00380050dd621cc28080550d62443c005801d002e048405a8093039229ba005c0690df222d40e8802521490016003800500660d6c375800b000e00141ad86eb066a017c3c481cd0309002e02a88b50222012a002c007066a002400286eb12bd001600383350012212c427884d0a020154358805d00be013c3c3878b113e1e9c2c8871f0fce04cc022842f124e05cc370807100ee002c32a82450b9201440e7809100a6)) (q (ReplayFast.packedGroup 1 0x2c00286eb0df200340048198801b257c027889e801300bc004400b800e000c37580db003a250c02788948007001c00280550006036c01380470019) (ReplayFast.packedGroup 0 0xe1bac001800b000a00044934005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25896 : (runProg 6 (evenMask 217) (s25896,get4 s25896 0) p25896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h40 h48 h64 h76 h78 h84 h87 h90 h112 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1132,Z6202,Z1132,Z1132⟩,⟨(R u109 Z1918 109),(R (R Z7310 u16 16) u28 28),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u127 Z2815 127)⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5196 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1336 90),Z6514,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,Z7402,Z2155,Z2155⟩,(R u107 Z3035 107)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z5409 u48 48) u84 84) u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1510,Z6788,Z1510,Z1510⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7646 u28 28) u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3322⟩,⟨⟨(R u78 Z806 78),(R (R Z5769 u48 48) u112 112),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u128 Z1664 128),Z6973,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨Z2645,Z7788,Z2645,Z2645⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4258 u84 84) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1152,Z6298,Z1152,Z1152⟩,⟨Z1975,(R (R Z7333 u16 16) u28 28),Z1975,Z1975⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u65 Z237 65),Z5255,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1354 90),Z6582,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u43 Z2223 43),(R Z7451 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u107 Z558 107),(R Z5504 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z6815,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u113 Z2510 113),(R Z7667 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3397⟩,⟨⟨(R u90 Z927 90),(R (R Z5843 u48 48) u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1756,(R (R Z7058 u16 16) u28 28),Z1756,Z1756⟩,(R Z2677 u84 84),Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4392 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,Z6370,Z1170,Z1170⟩,⟨Z1995,(R (R Z7354 u16 16) u28 28),Z1995,Z1995⟩,(R u128 Z2884 128)⟩,⟨⟨(R u8 Z308 8),(R (R Z5330 u84 84) u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1393,(R Z6715 u16 16),Z1393,Z1393⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7517,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5577 u48 48) u87 87) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1580,(R Z6843 u28 28),Z1580,Z1580⟩,⟨(R u49 Z2526 49),(R Z7733 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3467⟩,⟨⟨Z992,Z6002,Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z7130 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2720 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4608,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z6438,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨Z2076,(R (R Z7377 u16 16) u40 40),Z2076,Z2076⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5371 u84 84),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 Z1440 90),(R (R Z6769 u16 16) u28 28),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2317 109),(R Z7588 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u78 Z723 78),(R (R Z5700 u48 48) u112 112),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1627,(R Z6870 u40 40),Z1627,Z1627⟩,⟨(R u113 Z2558 113),(R Z7759 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3524⟩,⟨⟨Z1076,Z6126,Z1076,Z1076⟩,⟨Z1878,Z7229,Z1878,Z1878⟩,Z2775,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1138,Z6222,Z1138,Z1138⟩,⟨(R u109 Z1931 109),(R Z7315 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u127 Z2821 127)⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z5204 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1341 90),(R Z6534 u28 28),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2178,Z7425,Z2178,Z2178⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z5449 u22 22) u48 48) u112 112),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1516,(R Z6796 u28 28),Z1516,Z1516⟩,⟨(R u49 Z2491 49),(R Z7650 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5780 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 Z1670 128),(R Z6992 u28 28),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨Z2650,(R Z7818 u40 40),Z2650,Z2650⟩,Z3616⟩⟩,⟨⟨⟨Z35,(R (R (R Z4294 u48 48) u84 84) u112 112),Z35,Z35⟩,⟨Z1156,Z6314,Z1156,Z1156⟩,⟨Z1981,(R (R Z7337 u16 16) u40 40),Z1981,Z1981⟩,Z2869⟩,⟨⟨(R u8 Z251 8),Z5270,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1358 90),(R Z6606 u40 40),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2228 107),Z7458,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3102⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z5529 u87 87),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6821,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u113 Z2514 113),(R Z7673 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3418⟩,⟨⟨Z954,(R (R Z5863 u48 48) u112 112),Z954,Z954⟩,⟨Z1772,(R Z7064 u16 16),Z1772,Z1772⟩,Z2681,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4484,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1208,Z6386,Z1208,Z1208⟩,⟨(R Z2021 u40 40),(R (R Z7358 u16 16) u28 28),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u49 Z2902 49)⟩,⟨⟨Z320,(R (R Z5336 u84 84) u87 87),Z320,Z320⟩,⟨Z1398,(R Z6732 u16 16),Z1398,Z1398⟩,⟨(R u107 Z2270 107),(R Z7526 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z702 78),(R (R Z5658 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1589,Z6848,Z1589,Z1589⟩,⟨(R u49 Z2530 49),(R Z7737 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3493⟩,⟨⟨Z999,Z6018,Z999,Z999⟩,⟨(R Z1859 u40 40),Z7141,(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2734,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4676 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1278 u26 26),Z6458,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2096 u112 112),(R (R Z7385 u16 16) u40 40),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u90 Z2988 90)⟩,⟨⟨Z406,(R Z5378 u84 84),Z406,Z406⟩,⟨Z1466,(R (R Z6773 u16 16) u40 40),Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z7597,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z748 u16 16),(R (R Z5727 u48 48) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6885 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7764 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3555⟩,⟨⟨(R Z1090 u87 87),Z6142,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1882,(R Z7259 u40 40),Z1882,Z1882⟩,Z2780,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1143,(R Z6242 u16 16),Z1143,Z1143⟩,⟨Z1962,(R Z7321 u16 16),Z1962,Z1962⟩,Z2840⟩,⟨⟨(R u1 Z206 1),(R Z5224 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1345 90),(R Z6550 u28 28),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2202,Z7429,Z2202,Z2202⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5482 u22 22),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1523,Z6801,Z1523,Z1523⟩,⟨(R u49 Z2499 49),Z7655,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5807 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7005,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2654,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4304 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z6334,Z1160,Z1160⟩,⟨Z1986,(R Z7341 u16 16),Z1986,Z1986⟩,(R u128 Z2875 128)⟩,⟨⟨(R u78 Z282 78),(R (R Z5298 u48 48) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1381 u28 28),(R Z6630 u40 40),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),(R Z7502 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u45 Z634 45),(R Z5544 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6826,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u113 Z2518 113),Z7678,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3436⟩,⟨⟨Z960,Z5958,Z960,Z960⟩,⟨Z1779,Z7098,Z1779,Z1779⟩,(R u49 Z2699 49),Z3686⟩⟩,⟨⟨⟨Z88,(R (R Z4496 u48 48) u112 112),Z88,Z88⟩,⟨(R u8 Z1218 8),Z6406,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2029,(R (R Z7364 u16 16) u40 40),Z2029,Z2029⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5358 u48 48) u84 84) u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1403,(R Z6754 u28 28),Z1403,Z1403⟩,⟨(R u45 Z2303 45),Z7534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u78 Z711 78),Z5670,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u127 Z1605 127),Z6852,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2550 113),(R (R Z7742 u28 28) u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩,⟨⟨Z1008,(R Z6062 u28 28),Z1008,Z1008⟩,⟨Z1867,(R Z7158 u40 40),Z1867,Z1867⟩,(R Z2756 u22 22),Z3810⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z4696 u48 48) u112 112),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u90 Z1284 90),Z6474,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z7390 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,Z2993⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5392 u48 48) u84 84) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1477,(R Z6777 u16 16),Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z7608,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z756,(R (R Z5743 u48 48) u112 112),Z756,Z756⟩,⟨Z1654,(R Z6920 u16 16),Z1654,Z1654⟩,⟨(R u113 Z2605 113),(R Z7776 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨Z1122,Z6162,Z1122,Z1122⟩,⟨Z1886,(R (R Z7297 u16 16) u28 28),Z1886,Z1886⟩,Z2786,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1147,(R (R Z6270 u16 16) u40 40),Z1147,Z1147⟩,⟨(R Z1969 u40 40),(R (R Z7326 u16 16) u40 40),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2853⟩,⟨⟨(R u65 Z227 65),Z5248,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1349 90),(R Z6562 u28 28),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2213 43),(R Z7444 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u107 Z551 107),(R Z5495 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6809,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2506 113),Z7660,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5828 u48 48) u112 112),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1731,(R Z7053 u16 16),Z1731,Z1731⟩,Z2668,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4350 u22 22) u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,Z6354,Z1164,Z1164⟩,⟨Z1991,(R (R Z7347 u16 16) u40 40),Z1991,Z1991⟩,Z2879⟩,⟨⟨(R u78 Z293 78),Z5308,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1387,Z6674,Z1387,Z1387⟩,⟨(R u107 Z2240 107),(R Z7506 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z5554 u48 48) u87 87) u112 112),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R Z6839 u28 28),Z1574,Z1574⟩,⟨Z2522,(R (R Z7691 u28 28) u40 40),Z2522,Z2522⟩,Z3462⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5978,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z1789 43),(R Z7112 u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2713 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4570 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1242,Z6422,Z1242,Z1242⟩,⟨(R Z2044 u111 111),(R Z7368 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2958⟩,⟨⟨(R u8 Z354 8),(R Z5367 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1409,(R Z6765 u16 16),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R Z7572 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u78 Z719 78),(R (R Z5693 u48 48) u112 112),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u127 Z1614 127),Z6860,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2554 113),(R Z7752 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3517⟩,⟨⟨(R Z1064 u22 22),Z6102,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1874,(R Z7183 u16 16),Z1874,Z1874⟩,Z2769,Z3817⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z4704 u48 48) u112 112),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1293,(R Z6494 u28 28),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7398,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z459,(R Z5401 u84 84),Z459,Z459⟩,⟨Z1494,Z6782,Z1494,Z1494⟩,⟨(R u109 Z2361 109),(R Z7637 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R Z773 u111 111),(R (R Z5756 u48 48) u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1659,(R Z6927 u16 16),Z1659,Z1659⟩,⟨Z2626,(R Z7783 u40 40),Z2626,Z2626⟩,Z3589⟩,⟨⟨Z1127,Z6186,Z1127,Z1127⟩,⟨Z1890,(R Z7305 u16 16),Z1890,Z1890⟩,Z2797,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1133,(R Z6210 u40 40),Z1133,Z1133⟩,⟨(R u109 Z1924 109),(R Z7311 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2816⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z5200 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1337 90),Z6518,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2172,Z7406,Z2172,Z2172⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5410 u48 48) u84 84) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1513,Z6793,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7647 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3324⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R (R Z5774 u48 48) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112),(R (R (R Z828 u72 72) u76 76) u112 112)⟩,⟨(R u128 Z1667 128),Z6974,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨Z2646,Z7791,Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4270 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1153,Z6302,Z1153,Z1153⟩,⟨Z1976,(R Z7334 u16 16),Z1976,Z1976⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u65 Z239 65),Z5256,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1355 90),Z6586,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u43 Z2224 43),(R Z7455 u40 40),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z559 u76 76),(R Z5521 u87 87),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u78 Z1553 78),Z6816,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2511 113),Z7668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨(R Z932 u84 84),(R (R Z5845 u48 48) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1768,(R Z7059 u16 16),Z1768,Z1768⟩,(R Z2678 u84 84),Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4400 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,Z6374,Z1201,Z1201⟩,⟨Z1996,(R (R Z7355 u16 16) u28 28),Z1996,Z1996⟩,Z2885⟩,⟨⟨(R u8 Z309 8),(R (R Z5331 u84 84) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1394,(R Z6721 u28 28),Z1394,Z1394⟩,⟨(R u43 Z2250 43),(R Z7522 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3158⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1583,(R Z6844 u28 28),Z1583,Z1583⟩,⟨(R u49 Z2527 49),(R Z7734 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩,⟨⟨Z993,(R Z6006 u40 40),Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z7135 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2725 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4632 u48 48) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z6442,Z1254,Z1254⟩,⟨Z2078,(R Z7381 u16 16),Z2078,Z2078⟩,(R u90 Z2979 90)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z5374 u84 84),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1443 90),(R Z6770 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2322 109),(R Z7589 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3250 127)⟩,⟨⟨Z724,(R (R Z5712 u48 48) u112 112),Z724,Z724⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6871 u40 40),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2575,(R Z7760 u28 28),Z2575,Z2575⟩,Z3525⟩,⟨⟨Z1077,(R Z6130 u28 28),Z1077,Z1077⟩,⟨Z1879,(R Z7232 u40 40),Z1879,Z1879⟩,Z2776,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,Z6226,Z1139,Z1139⟩,⟨Z1939,(R Z7316 u16 16),Z1939,Z1939⟩,(R u127 Z2827 127)⟩,⟨⟨Z194,(R Z5206 u84 84),Z194,Z194⟩,⟨(R u90 Z1342 90),(R Z6538 u28 28),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2195,Z7426,Z2195,Z2195⟩,(R u107 Z3045 107)⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5459 u22 22) u48 48) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1517,Z6797,Z1517,Z1517⟩,⟨(R u49 Z2492 49),Z7652,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5781 u48 48) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 Z1671 128),(R (R Z6995 u28 28) u40 40),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨Z2651,(R Z7833 u40 40),Z2651,Z2651⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4296 u48 48) u84 84) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1157,Z6318,Z1157,Z1157⟩,⟨Z1982,(R Z7338 u16 16),Z1982,Z1982⟩,(R u128 Z2871 128)⟩,⟨⟨(R u8 Z260 8),(R (R Z5272 u48 48) u112 112),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1359 90),Z6614,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2229 107),Z7489,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5532 u87 87),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u78 Z1559 78),(R Z6823 u40 40),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2515 113),(R Z7674 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3432⟩,⟨⟨Z957,(R (R Z5864 u48 48) u112 112),Z957,Z957⟩,⟨Z1773,(R Z7066 u16 16),Z1773,Z1773⟩,(R u49 Z2682 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4493 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),Z6390,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2023,(R (R Z7360 u16 16) u28 28),Z2023,Z2023⟩,(R u113 Z2924 113)⟩,⟨⟨Z341,(R (R Z5337 u84 84) u87 87),Z341,Z341⟩,⟨Z1399,(R Z6738 u28 28),Z1399,Z1399⟩,⟨(R u107 Z2271 107),Z7531,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z708 78),Z5660,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1601,Z6849,Z1601,Z1601⟩,⟨(R u49 Z2531 49),(R Z7738 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩,⟨⟨Z1001,Z6022,Z1001,Z1001⟩,⟨(R Z1862 u40 40),Z7142,(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2737,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u26 26),Z6462,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R Z7386 u16 16) u40 40),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u1 Z414 1),(R Z5380 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R Z6774 u16 16),Z1467,Z1467⟩,⟨(R u109 Z2326 109),(R Z7599 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5733 u48 48) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6892,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7770 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3557⟩,⟨⟨(R Z1091 u87 87),Z6150,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1883,Z7261,Z1883,Z1883⟩,Z2781,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1144,(R Z6246 u16 16),Z1144,Z1144⟩,⟨(R Z1964 u40 40),(R (R Z7322 u16 16) u28 28),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2841⟩,⟨⟨(R u65 Z221 65),(R Z5225 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1346 90),(R Z6553 u28 28),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2203,Z7430,Z2203,Z2203⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R (R Z5483 u22 22) u48 48) u112 112),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z6804,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2500 49),Z7656,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5808 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7006,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2660,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4306 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,Z6338,Z1161,Z1161⟩,⟨Z1988,(R (R Z7343 u16 16) u28 28),Z1988,Z1988⟩,Z2876⟩,⟨⟨(R u78 Z290 78),(R (R Z5303 u48 48) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1382 u28 28),Z6638,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),Z7503,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5546 u48 48) u87 87) u112 112),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1565 78),(R Z6829 u28 28),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u113 Z2519 113),Z7680,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3437⟩,⟨⟨Z982,Z5962,Z982,Z982⟩,⟨Z1780,(R Z7101 u40 40),Z1780,Z1780⟩,(R u49 Z2700 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4508,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1219,(R Z6410 u28 28),Z1219,Z1219⟩,⟨Z2032,(R Z7365 u16 16),Z2032,Z2032⟩,Z2942⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5360 u84 84),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1404,Z6755,Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z7535,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u78 Z712 78),(R (R Z5675 u48 48) u112 112),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u127 Z1608 127),Z6853,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2551 113),(R Z7744 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩,⟨⟨Z1042,Z6082,Z1042,Z1042⟩,⟨Z1869,(R Z7174 u16 16),Z1869,Z1869⟩,(R Z2757 u22 22),Z3813⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z4698 u48 48) u112 112),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u90 Z1286 90),Z6478,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z7392 u16 16),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,Z2999⟩,⟨⟨(R u65 Z440 65),(R Z5393 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1489,Z6779,Z1489,Z1489⟩,⟨(R u45 Z2335 45),(R Z7612 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z758,(R (R Z5744 u48 48) u112 112),Z758,Z758⟩,⟨Z1656,(R (R Z6922 u16 16) u28 28),Z1656,Z1656⟩,⟨(R u113 Z2614 113),Z7778,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3572⟩,⟨⟨Z1124,Z6174,Z1124,Z1124⟩,⟨Z1887,(R Z7298 u16 16),Z1887,Z1887⟩,Z2787,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1149,(R Z6282 u16 16),Z1149,Z1149⟩,⟨Z1970,(R Z7327 u16 16),Z1970,Z1970⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u65 Z231 65),Z5250,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1350 90),Z6570,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2214 43),(R Z7445 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5499 u22 22) u48 48) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1547,Z6810,Z1547,Z1547⟩,⟨(R u113 Z2507 113),(R Z7661 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R Z906 u22 22),(R (R Z5829 u48 48) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1742,(R Z7055 u16 16),Z1742,Z1742⟩,Z2671,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4352 u22 22) u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1165,Z6358,Z1165,Z1165⟩,⟨Z1992,(R Z7348 u16 16),Z1992,Z1992⟩,(R u128 Z2880 128)⟩,⟨⟨(R Z296 u72 72),Z5310,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,Z6678,Z1388,Z1388⟩,⟨(R (R u107 Z2241 107) u111 111),Z7507,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5561 u48 48) u87 87) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z6840 u28 28),Z1575,Z1575⟩,⟨(R u49 Z2523 49),(R Z7693 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨(R Z986 u84 84),Z5982,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1807,Z7114,Z1807,Z1807⟩,(R u113 Z2714 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4572 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z6426 u40 40),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨(R Z2046 u111 111),(R (R Z7371 u16 16) u40 40),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5368 u48 48) u84 84) u112 112),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1410,(R Z6766 u16 16),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z7574,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u78 Z720 78),Z5695,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u127 Z1617 127),Z6861,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2555 113),(R (R Z7754 u28 28) u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3519⟩,⟨⟨(R Z1065 u22 22),Z6110,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1875,(R Z7186 u16 16),Z1875,Z1875⟩,Z2770,Z3818⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4713,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1306,Z6498,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7399,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u12 Z463 12),(R (R (R Z5403 u48 48) u84 84) u112 112),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1497,(R Z6783 u28 28),Z1497,Z1497⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7639,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3317⟩,⟨⟨(R Z774 u111 111),Z5762,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u128 Z1660 128),Z6950,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨Z2628,(R Z7784 u40 40),Z2628,Z2628⟩,Z3598⟩,⟨⟨Z1128,Z6190,Z1128,Z1128⟩,⟨(R u45 Z1892 45),(R Z7307 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2808 u63 63),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1134,Z6214,Z1134,Z1134⟩,⟨(R u109 Z1925 109),(R Z7313 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u127 Z2818 127)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z5202 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1338 90),Z6522,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2175,Z7418,Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5413 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1514,Z6794,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7648 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5775,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1668,(R Z6976 u40 40),Z1668,Z1668⟩,⟨Z2647,(R Z7797 u40 40),Z2647,Z2647⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4274 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,Z6306,Z1154,Z1154⟩,⟨Z1979,(R Z7335 u16 16),Z1979,Z1979⟩,Z2867⟩,⟨⟨Z244,Z5258,Z244,Z244⟩,⟨(R u90 Z1356 90),Z6590,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u43 Z2225 43),Z7456,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 Z3097 128)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5522 u87 87),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u78 Z1555 78),(R Z6819 u28 28),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u113 Z2512 113),Z7669,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3412⟩,⟨⟨Z936,(R (R Z5853 u48 48) u112 112),Z936,Z936⟩,⟨Z1769,(R Z7060 u16 16),Z1769,Z1769⟩,(R Z2679 u84 84),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4404 u48 48) u87 87) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1206,(R Z6378 u40 40),Z1206,Z1206⟩,⟨(R Z2018 u40 40),(R (R (R Z7356 u16 16) u28 28) u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u128 Z2886 128)⟩,⟨⟨(R u8 Z310 8),(R (R Z5334 u84 84) u87 87),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1395,Z6722,Z1395,Z1395⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7523 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3176⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5579 u48 48) u87 87) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1584,(R Z6845 u28 28),Z1584,Z1584⟩,⟨(R u49 Z2528 49),(R (R Z7735 u28 28) u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨Z995,Z6010,Z995,Z995⟩,⟨Z1837,(R Z7139 u40 40),Z1837,Z1837⟩,(R u113 Z2726 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4636,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1275 u26 26),Z6450,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2081,(R (R Z7383 u16 16) u40 40),Z2081,Z2081⟩,(R u90 Z2982 90)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z5376 u84 84),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 Z1452 90),(R Z6771 u16 16),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2323 109),(R (R Z7591 u28 28) u40 40),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z746 u16 16),Z5715,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6872 u40 40),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2576 49),(R Z7761 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3540⟩,⟨⟨Z1078,Z6134,Z1078,Z1078⟩,⟨Z1880,Z7233,Z1880,Z1880⟩,Z2778,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,(R Z6234 u16 16),Z1140,Z1140⟩,⟨Z1943,(R Z7318 u16 16),Z1943,Z1943⟩,(R u127 Z2830 127)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5217 u22 22) u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1343 90),(R Z6542 u28 28),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2198,Z7427,Z2198,Z2198⟩,Z3052⟩,⟨⟨Z512,(R (R (R Z5468 u22 22) u48 48) u112 112),Z512,Z512⟩,⟨Z1518,Z6798,Z1518,Z1518⟩,⟨(R u49 Z2493 49),Z7653,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5791 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1672,(R Z6997 u28 28),Z1672,Z1672⟩,⟨Z2652,(R Z7834 u40 40),Z2652,Z2652⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4300 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,Z6322,Z1158,Z1158⟩,⟨Z1983,(R Z7339 u16 16),Z1983,Z1983⟩,Z2872⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5280 u48 48) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1360,Z6618,Z1360,Z1360⟩,⟨(R u107 Z2230 107),Z7492,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R Z5537 u48 48) u87 87) u112 112),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u78 Z1561 78),Z6824,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u113 Z2516 113),(R Z7675 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3433⟩,⟨⟨Z958,(R (R Z5866 u48 48) u112 112),Z958,Z958⟩,⟨Z1774,Z7073,Z1774,Z1774⟩,(R u49 Z2688 49),Z3683⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4494 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z6394,Z1210,Z1210⟩,⟨Z2025,(R Z7362 u16 16),Z2025,Z2025⟩,(R u113 Z2928 113)⟩,⟨⟨Z344,(R (R Z5338 u84 84) u87 87),Z344,Z344⟩,⟨Z1400,Z6739,Z1400,Z1400⟩,⟨(R u107 Z2276 107),Z7532,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u78 Z709 78),Z5664,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u127 Z1602 127),(R Z6850 u40 40),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2532 49),(R Z7739 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨Z1002,Z6050,Z1002,Z1002⟩,⟨Z1864,(R Z7146 u40 40),Z1864,Z1864⟩,Z2746,Z3794⟩⟩,⟨⟨⟨Z139,Z4688,Z139,Z139⟩,⟨(R u90 Z1281 90),Z6466,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2098 u72 72),(R Z7388 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5385 u48 48) u84 84) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1468,(R Z6775 u16 16),Z1468,Z1468⟩,⟨(R u109 Z2327 109),Z7601,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z750,(R (R Z5738 u48 48) u112 112),Z750,Z750⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z6895 u40 40),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),Z7772,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨Z1093,Z6154,Z1093,Z1093⟩,⟨Z1884,(R Z7293 u16 16),Z1884,Z1884⟩,Z2783,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1145,(R (R Z6254 u16 16) u28 28),Z1145,Z1145⟩,⟨(R Z1965 u40 40),(R Z7323 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2844⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5230 u48 48) u87 87) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1347 90),(R Z6554 u28 28),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2204,Z7432,Z2204,Z2204⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5489 u22 22) u48 48) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1541 u22 22) u26 26),Z6806,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u49 Z2502 49),Z7657,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3378⟩,⟨⟨Z883,(R (R Z5809 u48 48) u112 112),Z883,Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7010 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2662,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4308 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1162,Z6342,Z1162,Z1162⟩,⟨Z1989,(R Z7344 u16 16),Z1989,Z1989⟩,(R u128 Z2877 128)⟩,⟨⟨(R u78 Z291 78),(R (R Z5304 u48 48) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1383 u28 28),Z6646,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2238 107),Z7504,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5547 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R Z6833 u40 40),Z1572,Z1572⟩,⟨(R u113 Z2520 113),(R Z7688 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3439⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5970,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1781,Z7109,Z1781,Z1781⟩,(R u113 Z2708 113),Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4534 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1220 8),Z6414,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2038,(R Z7366 u16 16),Z2038,Z2038⟩,Z2946⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5361 u84 84),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1407,(R Z6758 u40 40),Z1407,Z1407⟩,⟨(R u45 Z2309 45),Z7536,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u78 Z715 78),(R (R Z5682 u48 48) u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1610,Z6854,Z1610,Z1610⟩,⟨(R u113 Z2552 113),(R Z7746 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3503⟩,⟨⟨Z1057,Z6086,Z1057,Z1057⟩,⟨Z1870,(R Z7176 u16 16),Z1870,Z1870⟩,(R Z2759 u22 22),Z3814⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4700 u48 48) u112 112),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u90 Z1287 90),Z6482,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2102,(R Z7393 u16 16),Z2102,Z2102⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z446 65),(R Z5395 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z6780,Z1490,Z1490⟩,⟨(R u45 Z2337 45),(R Z7618 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z767,(R (R Z5745 u48 48) u112 112),Z767,Z767⟩,⟨Z1657,(R Z6924 u16 16),Z1657,Z1657⟩,⟨(R u113 Z2616 113),Z7779,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩,⟨⟨Z1125,Z6178,Z1125,Z1125⟩,⟨Z1888,(R (R Z7301 u16 16) u40 40),Z1888,Z1888⟩,Z2791,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4236 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1150,(R Z6286 u16 16),Z1150,Z1150⟩,⟨Z1972,(R Z7330 u16 16),Z1972,Z1972⟩,(R Z2862 u64 64)⟩,⟨⟨(R u65 Z232 65),Z5252,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1351 90),Z6574,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2218 43),(R Z7448 u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5500 u22 22) u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u78 Z1548 78),(R Z6812 u40 40),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2508 113),Z7662,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3394⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5830 u48 48) u112 112),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1754,(R Z7056 u16 16),Z1754,Z1754⟩,Z2675,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4379 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,(R Z6362 u28 28),Z1166,Z1166⟩,⟨Z1993,(R Z7349 u16 16),Z1993,Z1993⟩,(R u128 Z2881 128)⟩,⟨⟨Z300,(R (R (R (R Z5322 u22 22) u48 48) u84 84) u112 112),Z300,Z300⟩,⟨Z1391,Z6682,Z1391,Z1391⟩,⟨Z2242,Z7508,Z2242,Z2242⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5567 u48 48) u87 87) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1577,(R Z6841 u28 28),Z1577,Z1577⟩,⟨(R u49 Z2524 49),Z7701,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨(R Z988 u87 87),(R Z5990 u28 28),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),(R Z7118 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2718 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4600,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1249 u84 84) u87 87),Z6430,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R Z2047 u111 111),(R Z7373 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u8 Z359 8),(R Z5369 u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1411,(R Z6767 u16 16),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z7583,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u78 Z721 78),(R (R Z5698 u48 48) u112 112),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1619 u87 87),(R Z6863 u40 40),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2556 113),(R (R Z7755 u28 28) u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3521⟩,⟨⟨(R Z1067 u22 22),Z6114,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1876,Z7190,Z1876,Z1876⟩,Z2773,Z3820⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4715,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u90 Z1334 90),Z6506,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7400,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R u12 Z474 12),(R Z5404 u84 84),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1503,Z6784,Z1503,Z1503⟩,⟨(R u109 Z2363 109),(R Z7643 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨(R Z775 u111 111),(R (R Z5763 u48 48) u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u128 Z1661 128),(R Z6965 u40 40),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨Z2633,(R Z7785 u40 40),Z2633,Z2633⟩,Z3599⟩,⟨⟨Z1130,(R Z6194 u28 28),Z1130,Z1130⟩,⟨(R u45 Z1898 45),(R Z7308 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2809 u63 63),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,Z6218,Z1137,Z1137⟩,⟨(R u109 Z1930 109),(R (R Z7314 u16 16) u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2819⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z5203 u48 48) u84 84) u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1340 90),Z6526,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2176,(R Z7424 u28 28),Z2176,Z2176⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u78 Z503 78),(R (R (R (R Z5426 u22 22) u48 48) u87 87) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1515,Z6795,Z1515,Z1515⟩,⟨(R u49 Z2490 49),(R Z7649 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5779 u48 48) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1669 128),(R Z6982 u28 28),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨Z2648,(R Z7803 u40 40),Z2648,Z2648⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4280 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,(R Z6310 u28 28),Z1155,Z1155⟩,⟨Z1980,(R Z7336 u16 16),Z1980,Z1980⟩,(R u128 Z2868 128)⟩,⟨⟨Z247,(R (R Z5263 u48 48) u112 112),Z247,Z247⟩,⟨(R u90 Z1357 90),Z6594,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2226 107),Z7457,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3098⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R Z5527 u48 48) u87 87) u112 112),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u90 Z1556 90),Z6820,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2513 113),Z7671,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨Z941,(R (R Z5854 u48 48) u112 112),Z941,Z941⟩,⟨Z1770,(R (R Z7062 u16 16) u40 40),Z1770,Z1770⟩,(R Z2680 u84 84),Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4415 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1207 8),Z6382,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2020 u40 40),(R (R Z7357 u16 16) u28 28),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2889⟩,⟨⟨Z314,(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),Z314,Z314⟩,⟨Z1397,(R Z6725 u40 40),Z1397,Z1397⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7525 u28 28) u40 40),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z699 78),Z5653,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1586,(R Z6846 u28 28),Z1586,Z1586⟩,⟨(R u49 Z2529 49),(R Z7736 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨Z996,Z6014,Z996,Z996⟩,⟨Z1853,Z7140,Z1853,Z1853⟩,Z2731,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4656 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1276 u26 26),(R Z6454 u28 28),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2087,(R (R Z7384 u16 16) u40 40),Z2087,Z2087⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R Z5377 u48 48) u84 84) u112 112),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z6772 u16 16),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),(R Z7593 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z747 u16 16),(R (R Z5720 u48 48) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6881,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7763 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3553⟩,⟨⟨(R Z1089 u87 87),Z6138,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1881,(R Z7253 u28 28),Z1881,Z1881⟩,Z2779,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1142,(R Z6238 u16 16),Z1142,Z1142⟩,⟨Z1950,(R Z7320 u16 16),Z1950,Z1950⟩,(R Z2836 u87 87)⟩,⟨⟨(R u1 Z200 1),(R Z5223 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1344 90),(R (R Z6546 u28 28) u40 40),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2201,(R Z7428 u40 40),Z2201,Z2201⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R (R Z5476 u22 22) u48 48) u112 112),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1519,(R Z6800 u40 40),Z1519,Z1519⟩,⟨(R u49 Z2495 49),(R Z7654 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5802 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7003 u40 40),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2653,(R Z7837 u40 40),Z2653,Z2653⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4302 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1159,Z6330,Z1159,Z1159⟩,⟨Z1985,(R Z7340 u16 16),Z1985,Z1985⟩,(R u128 Z2874 128)⟩,⟨⟨(R u78 Z281 78),(R (R Z5287 u48 48) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1371,Z6622,Z1371,Z1371⟩,⟨(R u107 Z2232 107),Z7496,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u45 Z631 45),(R Z5540 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6825,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u113 Z2517 113),(R Z7676 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3434⟩,⟨⟨Z959,(R Z5915 u28 28),Z959,Z959⟩,⟨Z1778,Z7086,Z1778,Z1778⟩,(R u49 Z2694 49),Z3684⟩⟩,⟨⟨⟨Z87,(R (R Z4495 u48 48) u112 112),Z87,Z87⟩,⟨(R u8 Z1211 8),Z6402,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2026,(R Z7363 u16 16),Z2026,Z2026⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5355 u84 84),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1401,(R Z6742 u40 40),Z1401,Z1401⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7533 u40 40),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u78 Z710 78),(R (R Z5667 u48 48) u112 112),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1604,Z6851,Z1604,Z1604⟩,⟨(R u113 Z2549 113),(R Z7741 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩,⟨⟨Z1005,Z6054,Z1005,Z1005⟩,⟨Z1866,Z7150,Z1866,Z1866⟩,Z2748,Z3800⟩⟩,⟨⟨⟨Z141,(R (R Z4694 u48 48) u112 112),Z141,Z141⟩,⟨(R u90 Z1283 90),(R Z6470 u40 40),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7389 u16 16),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u1 Z423 1),(R Z5391 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1471,(R Z6776 u16 16),Z1471,Z1471⟩,⟨(R (R u109 Z2328 109) u111 111),Z7602,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z755,Z5739,Z755,Z755⟩,⟨Z1652,(R Z6918 u16 16),Z1652,Z1652⟩,⟨(R u113 Z2604 113),Z7773,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨(R Z1094 u87 87),Z6158,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1885,(R Z7295 u16 16),Z1885,Z1885⟩,Z2784,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,(R Z6258 u16 16),Z1146,Z1146⟩,⟨(R Z1967 u40 40),(R Z7324 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2847⟩,⟨⟨(R u65 Z226 65),Z5247,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1348 90),(R Z6558 u28 28),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2206,Z7439,Z2206,Z2206⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5494 u22 22) u48 48) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z6808 u28 28),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2505 49),Z7658,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5823 u48 48) u112 112),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7022 u40 40),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2666,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4324 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1163,Z6350,Z1163,Z1163⟩,⟨Z1990,(R Z7345 u16 16),Z1990,Z1990⟩,Z2878⟩,⟨⟨Z292,(R (R Z5305 u48 48) u112 112),Z292,Z292⟩,⟨(R Z1385 u28 28),(R Z6666 u40 40),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2239 107),Z7505,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5549 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,Z6834,Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R Z7689 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5974,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1782,Z7111,Z1782,Z1782⟩,(R u113 Z2712 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4536 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1221 8),Z6418,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2043 u111 111),(R Z7367 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2949⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5363 u84 84),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1408,(R Z6764 u16 16),Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z7569,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3209⟩,⟨⟨(R u78 Z718 78),(R (R Z5688 u48 48) u112 112),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u127 Z1611 127),(R Z6857 u40 40),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2553 113),(R Z7750 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩,⟨⟨(R Z1063 u22 22),Z6090,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1873,(R Z7179 u16 16),Z1873,Z1873⟩,(R Z2760 u22 22),Z3816⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z4702 u48 48) u112 112),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1292,Z6486,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7395 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z455,(R (R (R Z5398 u48 48) u84 84) u112 112),Z455,Z455⟩,⟨Z1493,Z6781,Z1493,Z1493⟩,⟨(R u109 Z2360 109),Z7635,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3308 128)⟩,⟨⟨(R Z772 u111 111),Z5748,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u128 Z1658 128),(R (R Z6926 u16 16) u40 40),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2617 113),(R Z7782 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3577⟩,⟨⟨Z1126,Z6182,Z1126,Z1126⟩,⟨Z1889,(R Z7302 u16 16),Z1889,Z1889⟩,Z2794,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4248,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,Z6294,Z1151,Z1151⟩,⟨Z1973,(R Z7332 u16 16),Z1973,Z1973⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5253 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1353 90),(R Z6578 u40 40),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2222 43),(R Z7449 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5501 u22 22) u48 48) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1550 90),Z6813,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2509 113),Z7663,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨(R u90 Z926 90),Z5833,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1755,(R Z7057 u16 16),Z1755,Z1755⟩,(R Z2676 u84 84),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4388 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z6366,Z1167,Z1167⟩,⟨Z1994,(R (R Z7353 u16 16) u28 28),Z1994,Z1994⟩,(R u128 Z2883 128)⟩,⟨⟨(R u8 Z303 8),(R (R Z5329 u84 84) u87 87),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1392,Z6694,Z1392,Z1392⟩,⟨(R u43 Z2245 43),Z7510,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5572 u48 48) u87 87) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R (R Z6842 u28 28) u40 40),Z1578,Z1578⟩,⟨(R u49 Z2525 49),Z7708,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3465⟩,⟨⟨Z990,Z5994,Z990,Z990⟩,⟨(R u107 Z1818 107),(R Z7128 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2719 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4604 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z6434,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2048 u111 111),(R Z7375 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u8 Z365 8),(R Z5370 u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1412,(R Z6768 u16 16),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z7584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u78 Z722 78),(R (R Z5699 u48 48) u112 112),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1625,(R Z6869 u40 40),Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R (R Z7757 u28 28) u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3522⟩,⟨⟨Z1068,Z6118,Z1068,Z1068⟩,⟨Z1877,Z7203,Z1877,Z1877⟩,Z2774,Z3821⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4716,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u90 Z1335 90),(R Z6510 u40 40),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7401 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z5408 u48 48) u84 84) u112 112),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1509,(R Z6787 u40 40),Z1509,Z1509⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7644 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3321⟩,⟨⟨(R Z776 u111 111),Z5766,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1662,(R Z6972 u28 28),Z1662,Z1662⟩,⟨Z2639,Z7787,Z2639,Z2639⟩,Z3601⟩,⟨⟨Z1131,Z6198,Z1131,Z1131⟩,⟨Z1913,(R Z7309 u16 16),Z1913,Z1913⟩,Z2810,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25896 ok25896)
