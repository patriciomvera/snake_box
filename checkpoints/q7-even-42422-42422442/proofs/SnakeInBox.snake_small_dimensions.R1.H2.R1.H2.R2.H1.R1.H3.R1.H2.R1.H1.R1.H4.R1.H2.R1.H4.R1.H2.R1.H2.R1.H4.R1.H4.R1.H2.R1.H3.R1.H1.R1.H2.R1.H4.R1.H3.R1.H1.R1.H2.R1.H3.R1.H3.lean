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
private def s17463 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113261241401422) (lf 90119) (lf 90119)) (node (lf 12416606373) (lf 936839991085285384) (lf 12416606373) (lf 12416606373)) (lf 942187) (lf 3342691)) (node (node (lf 11476787339) (lf 900822184887844922) (lf 11476787339) (lf 11476787339)) (node (lf 1548461) (lf 1071947981517602854) (lf 1548461) (lf 1548461)) (lf 7449976939) (lf 878304194132918326)) (node (node (lf 1269787) (lf 950362884595482632) (lf 1269787) (lf 1269787)) (node (lf 119310502109321) (lf 134154378182704) (lf 119310502109321) (lf 119310502109321)) (lf 1693419988130267224) (lf 900806791724859422)) (node (node (lf 57727112241189) (lf 116011093688368) (lf 57727112241189) (lf 57727112241189)) (lf 64327672045589) (lf 3260711) (lf 11543101480))) (node (node (node (lf 2483101701) (lf 900822184887795758) (lf 2483101701) (lf 2483101701)) (node (lf 846777896962130068) (lf 9003056017858387312648) (lf 846777896962130068) (lf 846777896962130068)) (lf 1990851) (lf 3228021)) (node (node (lf 2080497671) (lf 918836586887086138) (lf 2080497671) (lf 2080497671)) (node (lf 105015844192414) (lf 130852622024752) (lf 105015844192414) (lf 105015844192414)) (lf 68727060930637) (lf 918841538850160698)) (node (node (lf 10805747853) (lf 1044951121556996110) (lf 10805747853) (lf 10805747853)) (node (lf 13758980235) (lf 936856487383826494) (lf 13758980235) (lf 13758980235)) (lf 2056431) (lf 837756396002197534)) (node (node (lf 837764100167843978) (lf 116011228921918) (lf 837764100167843978) (lf 837764100167843978)) (lf 974871) (lf 3359031) (lf 102262634922024))) (node (node (node (lf 13221798021) (lf 954875276826345518) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 855771899660582926) (lf 101717107859607) (lf 101717107859607)) (lf 15638241445) (lf 3506557)) (node (node (lf 149536802717708) (lf 954876376337989696) (lf 149536802717708) (lf 149536802717708)) (node (lf 117111747322053) (lf 1062977066146562152) (lf 117111747322053) (lf 117111747322053)) (lf 16040911055) (lf 13087211584)) (node (node (lf 720663361889681550) (lf 116009618112550) (lf 720663361889681550) (lf 720663361889681550)) (lf 130305886871749) (lf 3350935) (lf 837756396404949022)) (node (node (lf 8707709974640019669132) (lf 1062965523690389572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 991321) (lf 3293509) (lf 102266124582958))) (node (node (node (lf 73733) (lf 837769594571014198) (lf 73733) (lf 73733)) (node (lf 105016045559987) (lf 1044923084413141012) (lf 105016045559987) (lf 105016045559987)) (lf 16040911015) (lf 89620801880094)) (node (node (lf 253975) (lf 109959485259848) (lf 253975) (lf 253975)) (node (lf 15503843527) (lf 114360618188842) (lf 15503843527) (lf 15503843527)) (lf 13724936103172250681444) (lf 116559172206676)) (node (node (lf 10773348921001831055364) (lf 1062965521542905892) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 131405532717199) (lf 3473689) (lf 7822320294045380313118)) (node (node (lf 62126769446959) (lf 765699906710355976) (lf 62126769446959) (lf 62126769446959)) (lf 1663131) (lf 3539279) (lf 102266125025338)))) (node (node (node (node (lf 1138821) (lf 11543740528) (lf 1138821) (lf 1138821)) (node (lf 16443220147) (lf 114358336487432) (lf 16443220147) (lf 16443220147)) (lf 1892581) (lf 3244397)) (node (node (lf 7453250302387237781643) (lf 102262098100282) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738356244511) (lf 101166479573034) (lf 35738356244511) (lf 35738356244511)) (lf 16040960235) (lf 927848737836482614)) (node (node (lf 1302683) (lf 116007872364556) (lf 1302683) (lf 1302683)) (node (lf 128107132035209) (lf 114361827262524) (lf 128107132035209) (lf 128107132035209)) (lf 8255266875) (lf 86869740421150)) (node (node (lf 26940786647049) (lf 129756532932656) (lf 26940786647049) (lf 26940786647049)) (lf 102762974726248130400632852) (lf 3162411) (lf 11543707688))) (node (node (node (lf 2483200005) (lf 102262634922030) (lf 2483200005) (lf 2483200005)) (node (lf 1098981675118133396) (lf 87970325856268) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 7852597349) (lf 3408249)) (node (node (lf 43433863667727) (lf 102262903799866) (lf 43433863667727) (lf 43433863667727)) (node (lf 175926223028272) (lf 855781796473192498) (lf 175926223028272) (lf 175926223028272)) (lf 13429788193594314358860) (lf 107214866874426)) (node (node (lf 103364831690900) (lf 950350790772703252) (lf 103364831690900) (lf 103364831690900)) (node (lf 1679437) (lf 1071986467645800556) (lf 1679437) (lf 1679437)) (lf 1958079) (lf 954849988058660894)) (node (node (lf 1053944578863022218) (lf 129756533555308) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1777815) (lf 3244349) (lf 113254932676648))) (node (node (node (lf 2617368583) (lf 113258019799086) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651925158) (lf 1071944681774759950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443547845) (lf 878301993499017246)) (node (node (lf 10134659219) (lf 116555749425216) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853765) (lf 1099008062188847212) (lf 117111478853765) (lf 117111478853765)) (lf 62129856913457) (lf 954873083104755784)) (node (node (lf 1319071) (lf 14161477792) (lf 1319071) (lf 1319071)) (lf 130306155323533) (lf 3293453) (lf 7822257243650597011486)) (node (node (lf 26941189349391) (lf 134154580263028) (lf 26941189349391) (lf 26941189349391)) (lf 761931) (lf 3424585) (lf 11543642158))) (node (node (node (lf 9195012228) (lf 100063074844726) (lf 9195012228) (lf 9195012228)) (node (lf 7010609527555859234970) (lf 101166076919844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 62129454227497) (lf 11543273518)) (node (node (lf 10671546515) (lf 112158508449868) (lf 10671546515) (lf 10671546515)) (node (lf 57729259970569) (lf 114361155076144) (lf 57729259970569) (lf 57729259970569)) (lf 16443547861) (lf 10939727984)) (node (node (lf 1026915284114751620) (lf 116010826121254) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1071971074416623758) (lf 3440927) (lf 7822338308443889827870)) (node (node (lf 7583703081) (lf 846764700003172360) (lf 7583703081) (lf 7583703081)) (lf 8389369941) (lf 3473749) (lf 116559775957056)))) (node (node (node (node (lf 1204359) (lf 900819985864507438) (lf 1204359) (lf 1204359)) (node (lf 12685090981) (lf 1044936277747367944) (lf 12685090981) (lf 12685090981)) (lf 1876131) (lf 3285391)) (node (node (lf 1207006482449645572) (lf 7600959380553625829434) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638576148527) (lf 97867272699952) (lf 34638576148527) (lf 34638576148527)) (lf 16846282987) (lf 107214598537270)) (node (node (lf 10671579275) (lf 950349690858405902) (lf 10671579275) (lf 10671579275)) (node (lf 8560262138234951729288) (lf 8707746011679214305340) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846315707) (lf 94568603713566)) (node (node (lf 10920940892388331913224) (lf 950362887414054962) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1098997070630109332) (lf 3309867) (lf 113254932529192))) (node (node (node (lf 10000343173) (lf 116553870213166) (lf 10000343173) (lf 10000343173)) (node (lf 11437260579116744491030) (lf 114358604922892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315693637) (lf 3506553)) (node (node (lf 927828394254614662) (lf 954873077803057216) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1614019) (lf 127555698163816) (lf 1614019) (lf 1614019)) (lf 130307833233580) (lf 109962102112320)) (node (node (lf 1302559) (lf 950362885400789012) (lf 1302559) (lf 1302559)) (lf 51132458639373) (lf 3187075) (lf 6863008537417445982238)) (node (node (lf 130304812884139) (lf 950367286131720252) (lf 130304812884139) (lf 130304812884139)) (lf 1630359) (lf 3408193) (lf 8322023464))) (node (node (node (lf 13355786375) (lf 8322416686) (lf 13355786375) (lf 13355786375)) (node (lf 1515702) (lf 855761998687109134) (lf 1515702) (lf 1515702)) (lf 7047274535) (lf 107212987432990)) (node (node (lf 1243039678052057092) (lf 8322416704) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8412670170696942895236) (lf 101166076002340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1657386792527921200) (lf 109964250021960)) (node (node (lf 417827) (lf 950350791846445092) (lf 417827) (lf 417827)) (lf 1062963875027697804) (lf 3457297) (lf 900806791725056030)) (node (node (lf 61026184060967) (lf 1099008065611399276) (lf 61026184060967) (lf 61026184060967)) (lf 1007691) (lf 3440973) (lf 918834391085056054))) (node (node (node (lf 13422895236) (lf 7822320307239519846454) (lf 13422895236) (lf 13422895236)) (node (lf 9224218816401005428890) (lf 91270202916902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 66527500509225) (lf 13087637616)) (node (node (lf 12282159239) (lf 113258020143182) (lf 12282159239) (lf 12282159239)) (node (lf 12101532535098123534344) (lf 114361826246704) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 2023667) (lf 8322416707)) (node (node (lf 88859811084653856798556166) (lf 116012436733990) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027432137) (lf 3178789) (lf 7822347315643144585246)) (node (node (lf 11289920815357227327522) (lf 1062937482117349384) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1777873) (lf 3359067) (lf 918844286689706056)))) (node (node (node (node (lf 1597579) (lf 100063074762798) (lf 1597579) (lf 1597579)) (node (lf 16443187349) (lf 1044949471886901256) (lf 16443187349) (lf 16443187349)) (lf 1892515) (lf 3482023)) (node (node (lf 13758734477) (lf 900822188377571386) (lf 13758734477) (lf 13758734477)) (node (lf 105015911309471) (lf 107762877497392) (lf 105015911309471) (lf 105015911309471)) (lf 15772246187) (lf 107214866481210)) (node (node (lf 10805797013) (lf 950362884998135822) (lf 10805797013) (lf 10805797013)) (node (lf 5302231115) (lf 1071971073140834364) (lf 5302231115) (lf 5302231115)) (lf 14020088513050675347516) (lf 94568604106782)) (node (node (lf 10994736874783047434250) (lf 1062965522482430002) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 680007) (lf 3227955) (lf 102258876825640))) (node (node (node (lf 11074117765) (lf 927851479636181038) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 765699907113009166) (lf 101717107957927) (lf 101717107957927)) (lf 6778560549) (lf 3375485)) (node (node (lf 1006739465) (lf 954875276826345536) (lf 1006739465) (lf 1006739465)) (node (lf 46734412161093) (lf 1044938478381236284) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929839) (lf 113262784528448)) (node (node (lf 10551960982613777367054) (lf 1062965520469164052) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12249124496039062568972) (lf 3285391) (lf 7600878300367170224158)) (node (node (lf 846771849111306380) (lf 1071972722408276028) (lf 846771849111306380) (lf 846771849111306380)) (lf 8120901717) (lf 3522881) (lf 116555749425192))) (node (node (node (lf 13356032135) (lf 7527109351664846848054) (lf 13356032135) (lf 13356032135)) (node (lf 33539064487979) (lf 1062963870799069198) (lf 33539064487979) (lf 33539064487979)) (lf 15638257863) (lf 954870333990141982)) (node (node (lf 14295408773) (lf 927851482454802504) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 101166210220070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007157) (lf 954876383787122766)) (node (node (lf 1466531) (lf 950362886474530852) (lf 1466531) (lf 1466531)) (lf 12322848423038629232654) (lf 3293461) (lf 86868935311390)) (node (node (lf 61026049777679) (lf 936826796945555464) (lf 61026049777679) (lf 61026049777679)) (lf 1728715) (lf 3408207) (lf 900822191598796858))) (node (node (node (lf 9597722763) (lf 927841587118587958) (lf 9597722763) (lf 9597722763)) (node (lf 173731159187514) (lf 882796797167697958) (lf 173731159187514) (lf 173731159187514)) (lf 128108541542600) (lf 13087146030)) (node (node (lf 153937533648916) (lf 116009215262728) (lf 153937533648916) (lf 153937533648916)) (node (lf 114912455614601) (lf 114362363183152) (lf 114912455614601) (lf 114912455614601)) (lf 13872496543863466164312) (lf 94568603516958)) (node (node (lf 1035927981061849222) (lf 1098994318696153126) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1728707) (lf 3326245) (lf 954849990743326750)) (node (node (lf 12282388627) (lf 738665108900970504) (lf 12282388627) (lf 12282388627)) (lf 876645) (lf 3162467) (lf 954875282731991116))))) (node (node (node (node (node (lf 155655) (lf 116559776186452) (lf 155655) (lf 155655)) (node (lf 12416606357) (lf 8560036922513145774088) (lf 12416606357) (lf 12416606357)) (lf 876611) (lf 3342697)) (node (node (lf 13624270987) (lf 918836583665762362) (lf 13624270987) (lf 13624270987)) (node (lf 1564735) (lf 1098969579281874982) (lf 1564735) (lf 1564735)) (lf 7315742763) (lf 900819991971561526)) (node (node (lf 2080595987) (lf 950367282642059272) (lf 2080595987) (lf 2080595987)) (node (lf 128106595131529) (lf 1044949474705473586) (lf 128106595131529) (lf 128106595131529)) (lf 2056315) (lf 927828389891735582)) (node (node (lf 26940786663433) (lf 116011630624816) (lf 26940786663433) (lf 26940786663433)) (lf 64327135043605) (lf 3326247) (lf 102266124582952))) (node (node (node (lf 1409392645) (lf 918836583665713198) (lf 1409392645) (lf 1409392645)) (node (lf 1098981675520901284) (lf 720654015100207116) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1990819) (lf 3277173)) (node (node (lf 3154370575) (lf 7822347331036307374138) (lf 3154370575) (lf 3154370575)) (node (lf 35738356260913) (lf 134151156957232) (lf 35738356260913) (lf 35738356260913)) (lf 13429788193594314408036) (lf 927848738104918074)) (node (node (lf 12684894357) (lf 1071972719321268238) (lf 12684894357) (lf 12684894357)) (node (lf 15772278987) (lf 1044949475913433156) (lf 15772278987) (lf 15772278987)) (lf 2056383) (lf 86865713938462)) (node (node (lf 1053944578930204834) (lf 116011631575108) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 103367511432038938879508502) (lf 3424567) (lf 102262903357480))) (node (node (node (lf 1105927) (lf 112157702848558) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 114359947870222) (lf 135802102669479) (lf 135802102669479)) (lf 16443613413) (lf 3539325)) (node (node (lf 149536802717704) (lf 113257214492736) (lf 149536802717704) (lf 149536802717704)) (node (lf 125907840344261) (lf 1071984265401319528) (lf 125907840344261) (lf 125907840344261)) (lf 131407344877774) (lf 10939760704)) (node (node (lf 855771900802187414) (lf 116009886548010) (lf 855771900802187414) (lf 855771900802187414)) (lf 112713566560397) (lf 3482023) (lf 7379535385880762466334)) (node (node (lf 1062952877763625100) (lf 1098994320709419076) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1777877) (lf 3342661) (lf 109962706092078))) (node (node (node (lf 335881) (lf 900819985864589366) (lf 335881) (lf 335881)) (node (lf 105016045559979) (lf 114359141793812) (lf 105016045559979) (lf 105016045559979)) (lf 16577781927) (lf 107212987924510)) (node (node (lf 450583) (lf 7822347340931912024140) (lf 450583) (lf 450583)) (node (lf 13893165191) (lf 1098971775351783466) (lf 13893165191) (lf 13893165191)) (lf 13724936101522781798484) (lf 116561319690324)) (node (node (lf 1315106069256880132) (lf 1071972720797663268) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1071971074416656582) (lf 3490073) (lf 900806794409476126)) (node (node (lf 7583703087) (lf 87970057420808) (lf 7583703087) (lf 7583703087)) (lf 2056347) (lf 3375445) (lf 102266125090874)))) (node (node (node (node (lf 1335429) (lf 11543740536) (lf 1335429) (lf 1335429)) (node (lf 12013838485) (lf 1044909887320358920) (lf 12013838485) (lf 12013838485)) (lf 1925349) (lf 3260781)) (node (node (lf 1155085) (lf 102262634971194) (lf 1155085) (lf 1155085)) (node (lf 35738356211759) (lf 846770199171924010) (lf 35738356211759) (lf 35738356211759)) (lf 16846266603) (lf 100066497790006)) (node (node (lf 1269907) (lf 116010825908236) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769540) (lf 129756332228716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2056435) (lf 94568603566110)) (node (node (lf 57727649128485) (lf 130856044576816) (lf 57727649128485) (lf 57727649128485)) (lf 134704470204565) (lf 3195179) (lf 11543740456))) (node (node (node (lf 4630683653) (lf 102262903357486) (lf 4630683653) (lf 4630683653)) (node (lf 1098981675520786580) (lf 101165808320524) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 7047258181) (lf 3424633)) (node (node (lf 113810124955787) (lf 102262903865402) (lf 113810124955787) (lf 113810124955787)) (node (lf 175926223011888) (lf 1044932980823097394) (lf 175926223011888) (lf 175926223011888)) (lf 130307900154029) (lf 102265521111098)) (node (node (lf 103364831690892) (lf 116008409235476) (lf 103364831690892) (lf 103364831690892)) (lf 59928551710789) (lf 16577847487) (lf 86868935163934)) (node (node (lf 103915460059301) (lf 130856045183086) (lf 103915460059301) (lf 103915460059301)) (lf 1728711) (lf 3277117) (lf 116553870213160))) (node (node (node (lf 9597689991) (lf 116555749425198) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 936838891976294414) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369543845) (lf 837759151492251678)) (node (node (lf 12013723795) (lf 116556286296128) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172896167502018) (lf 747687701318516772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722695729) (lf 954873085252239432)) (node (node (lf 303139) (lf 116011228725310) (lf 303139) (lf 303139)) (lf 130305886822541) (lf 3375377) (lf 837756399626174494)) (node (node (lf 61026184060971) (lf 134154378182751) (lf 61026184060971) (lf 61026184060971)) (lf 1007709) (lf 3457353) (lf 11543707694))) (node (node (node (lf 109960357789828) (lf 100063611715638) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227824150620029098) (lf 114360216453156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 66528037642313) (lf 102266124582947)) (node (node (lf 12282159251) (lf 112158508515404) (lf 12282159251) (lf 12282159251)) (node (lf 12101532535098123534404) (lf 103366441533488) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 134706416615636) (lf 13087211632)) (node (node (lf 1368103) (lf 950362886608748582) (lf 1368103) (lf 1368103)) (lf 1071970524325265550) (lf 3473695) (lf 918821192918990878)) (node (node (lf 7583834161) (lf 855771899257929736) (lf 7583834161) (lf 7583834161)) (lf 8389369933) (lf 3490133) (lf 11543642176)))) (node (node (node (node (lf 1335431) (lf 918834384642424878) (lf 1335431) (lf 1335431)) (node (lf 16443220153) (lf 936852085713371144) (lf 16443220153) (lf 16443220153)) (lf 1925351) (lf 3342703)) (node (node (lf 11610988683) (lf 7822320309438543102010) (lf 11610988683) (lf 11610988683)) (node (lf 34638576148511) (lf 12349341744) (lf 34638576148511) (lf 34638576148511)) (lf 16040943819) (lf 102258876825635)) (node (node (lf 12550660251) (lf 950350790370050062) (lf 12550660251) (lf 12550660251)) (node (lf 8560262142083443769480) (lf 9002893916859104002108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846250171) (lf 900814494077878302)) (node (node (lf 1400875) (lf 950367285460631602) (lf 1400875) (lf 1400875)) (lf 1098995421161226388) (lf 3326251) (lf 7516569640))) (node (node (node (lf 11074084997) (lf 7516717102) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 114361558466572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 7315693605) (lf 3539321)) (node (node (lf 113259295359110) (lf 109958679560256) (lf 113259295359110) (lf 113259295359110)) (node (lf 1630403) (lf 129754721419372) (lf 1630403) (lf 1630403)) (lf 130307833036972) (lf 109964249595968)) (node (node (lf 10551960965571011592206) (lf 950363984912433172) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 59928551661581) (lf 3227907) (lf 819741997895434270)) (node (node (lf 130303739125901) (lf 116012436914236) (lf 130303739125901) (lf 130303739125901)) (lf 2023575) (lf 3440961) (lf 109959484866600))) (node (node (node (lf 10134610055) (lf 8322482222) (lf 10134610055) (lf 10134610055)) (node (lf 1531963) (lf 114358739140622) (lf 1531963) (lf 1531963)) (lf 7449927719) (lf 900827138461597726)) (node (node (lf 1220755) (lf 8322482240) (lf 1220755) (lf 1220755)) (node (lf 8412670172895966150788) (lf 114360215535652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852679219) (lf 112163273179212)) (node (node (lf 1351843) (lf 116009482977316) (lf 1351843) (lf 1351843)) (lf 1062962225558880396) (lf 3490065) (lf 918821190502973470)) (node (node (lf 61026184060943) (lf 720652915320127496) (lf 61026184060943) (lf 61026184060943)) (lf 614427) (lf 3457357) (lf 954863188104085558))) (node (node (node (lf 1006739467) (lf 900819989085880374) (lf 1006739467) (lf 1006739467)) (node (lf 1548349) (lf 801732003874881574) (lf 1548349) (lf 1548349)) (lf 108807456308923179341512744) (lf 13086752814)) (node (node (lf 819742003734659206) (lf 8322482288) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12101532535098123517960) (lf 1098981670956531760) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 16577880247) (lf 13087244400)) (node (node (lf 100066766635142) (lf 1044951123167608870) (lf 100066766635142) (lf 100066766635142)) (lf 114912791199944) (lf 3227941) (lf 927828392710619166)) (node (node (lf 11289920813158002606098) (lf 1071944681372106760) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1777825) (lf 3391835) (lf 927851485944463432)))) (node (node (node (node (lf 1597587) (lf 100063611633710) (lf 1597587) (lf 1597587)) (node (lf 12684927125) (lf 1062963870396416008) (lf 12684927125) (lf 12684927125)) (lf 1990891) (lf 3506545)) (node (node (lf 918828891447050372) (lf 7822338323837052616762) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819325111) (lf 13959954480) (lf 12819325111) (lf 12819325111)) (lf 9224444023324234301610) (lf 900822190994817082)) (node (node (lf 10805797005) (lf 950363984509779982) (lf 10805797005) (lf 10805797005)) (node (lf 7181279307) (lf 8707908141265799938108) (lf 7181279307) (lf 7181279307)) (lf 14020088513050675216444) (lf 94568604172318)) (node (node (lf 10994736881380117200906) (lf 1071972721737187378) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 679959) (lf 3277107) (lf 900822184887795752))) (node (node (node (lf 13221601413) (lf 109958679560238) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 87970460073998) (lf 105015777091751) (lf 105015777091751)) (lf 15906709733) (lf 3391869)) (node (node (lf 3288457229) (lf 112157702848576) (lf 3288457229) (lf 3288457229)) (node (lf 97926681079912863791333380) (lf 1062952876890751036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856700463) (lf 116561319460928)) (node (node (lf 86441664369572064459407374) (lf 1071972719723921428) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12249124504285601153036) (lf 3293443) (lf 819742001116659742)) (node (node (lf 1062952877763674276) (lf 1098994320172548156) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 729173) (lf 3547567) (lf 8322416680))) (node (node (node (lf 7305658333200028598407) (lf 7822257256844736544822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 67624059232307) (lf 1071971070053826574) (lf 67624059232307) (lf 67624059232307)) (lf 15638257831) (lf 89620801781790)) (node (node (lf 1745045) (lf 927851482723237960) (lf 1745045) (lf 1745045)) (node (lf 13893181639) (lf 114360349753382) (lf 13893181639) (lf 13893181639)) (lf 68727597867123) (lf 113262784872526)) (node (node (lf 1351717) (lf 950363985986175012) (lf 1351717) (lf 1351717)) (lf 12322920488879339945998) (lf 3375385) (lf 86869472182302)) (node (node (lf 35737416622121) (lf 936830095480487944) (lf 35737416622121) (lf 35737416622121)) (lf 2056403) (lf 3440975) (lf 918836590108311610))) (node (node (node (lf 10403029131) (lf 954863184077553718) (lf 10403029131) (lf 10403029131)) (node (lf 12685107373) (lf 114360350670886) (lf 12685107373) (lf 12685107373)) (lf 15638249672) (lf 10939760686)) (node (node (lf 1261056275651919880) (lf 950349690455752712) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 119311039013061) (lf 127557308317744) (lf 119311039013061) (lf 119311039013061)) (lf 1693419988264583272) (lf 86864505929758)) (node (node (lf 1035927981061849222) (lf 116012436766762) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1990867) (lf 3162407) (lf 86869472575518)) (node (node (lf 16308953267) (lf 936838891573641224) (lf 16308953267) (lf 16308953267)) (lf 942181) (lf 3228003) (lf 112161729675340))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559776284756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443187379) (lf 936842190108573704) (lf 16443187379) (lf 16443187379)) (lf 942147) (lf 3359083)) (node (node (lf 11476885643) (lf 927843783054721082) (lf 11476885643) (lf 11476885643)) (node (lf 35738356244535) (lf 93469226172458) (lf 35738356244535) (lf 35738356244535)) (lf 7449960491) (lf 900827140072210486)) (node (node (lf 2080595979) (lf 1062965519663857672) (lf 2080595979) (lf 2080595979)) (node (lf 128107668971721) (lf 1062963873214988338) (lf 128107668971721) (lf 128107668971721)) (lf 8389615675) (lf 86868935114782)) (node (node (lf 57727649128487) (lf 13959323696) (lf 57727649128487) (lf 57727649128487)) (lf 102762974726248130400632900) (lf 3457321) (lf 11543248936))) (node (node (node (lf 2483134469) (lf 954865381221548078) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675520901268) (lf 936826797213990924) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 5301854223) (lf 927843785873408058) (lf 5301854223) (lf 5301854223)) (node (lf 175926223028284) (lf 101167016443954) (lf 175926223028284) (lf 175926223028284)) (lf 13429734148749317144652) (lf 954865386523361338)) (node (node (lf 12684894349) (lf 1098994317085540366) (lf 12684894349) (lf 12684894349)) (node (lf 13893197963) (lf 1062977069367787624) (lf 13893197963) (lf 13893197963)) (lf 2023663) (lf 900806791724908574)) (node (node (lf 1053936882281627786) (lf 14161674424) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1777875) (lf 3506487) (lf 109955995140136))) (node (node (node (lf 1006706695) (lf 112158239719470) (lf 1006706695) (lf 1006706695)) (node (lf 105015642841255) (lf 1044923084010487822) (lf 105015642841255) (lf 105015642841255)) (lf 15906676933) (lf 3383707)) (node (node (lf 149536802701320) (lf 113257751363648) (lf 149536802701320) (lf 149536802701320)) (node (lf 112713432342661) (lf 1099005863165591656) (lf 112713432342661) (lf 112713432342661)) (lf 62129856946281) (lf 13087244352)) (node (node (lf 855771900802187406) (lf 14161281072) (lf 855771900802187406) (lf 855771900802187406)) (lf 130306155323589) (lf 3514795) (lf 7527109338470707314718)) (node (node (lf 26941189349415) (lf 129756331606111) (lf 26941189349415) (lf 26941189349415)) (lf 14564368585) (lf 3293511) (lf 112161729380398))) (node (node (node (lf 598025) (lf 918834384642506806) (lf 598025) (lf 598025)) (node (lf 103916399648939) (lf 747687708834709540) (lf 103916399648939) (lf 103916399648939)) (lf 15503777959) (lf 13086752808)) (node (node (lf 2080563219) (lf 954875279242330188) (lf 2080563219) (lf 2080563219)) (node (lf 1646665) (lf 936856486041649194) (lf 1646665) (lf 1646665)) (lf 13724936103172250566740) (lf 116561319755860)) (node (node (lf 11611185285) (lf 1098994318561935396) (lf 11611185285) (lf 11611185285)) (lf 936862535504150670) (lf 3359007) (lf 900806794946347038)) (node (node (lf 4362477609) (lf 801728703729385480) (lf 4362477609) (lf 4362477609)) (lf 137453047988378) (lf 3391829) (lf 102266125123642)))) (node (node (node (node (lf 1597573) (lf 837769590141796398) (lf 1597573) (lf 1597573)) (node (lf 16443138213) (lf 936846588155150344) (lf 16443138213) (lf 16443138213)) (lf 1990885) (lf 3309933)) (node (node (lf 5167489035) (lf 102262903406650) (lf 5167489035) (lf 5167489035)) (node (lf 35738356211743) (lf 855777398426681386) (lf 35738356211743) (lf 35738356211743)) (lf 15906726091) (lf 107214598438966)) (node (node (lf 1269899) (lf 116012436520972) (lf 1269899) (lf 1269899)) (node (lf 7969930299079227113608) (lf 130855843856494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2056427) (lf 819749700785061918)) (node (node (lf 57727112224777) (lf 134154579509296) (lf 57727112224777) (lf 57727112224777)) (lf 1098997070630109380) (lf 3244331) (lf 102258474074152))) (node (node (node (lf 4630814725) (lf 109955995140142) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 114359947853836) (lf 1499191) (lf 1499191)) (lf 7047258149) (lf 3449251)) (node (node (lf 113810124955783) (lf 918844280247222336) (lf 113810124955783) (lf 113810124955783)) (node (lf 565315) (lf 103366442352700) (lf 565315) (lf 565315)) (lf 130307497500845) (lf 107214866939962)) (node (node (lf 103364428988556) (lf 950357387842568212) (lf 103364428988556) (lf 103364428988556)) (lf 42336231399437) (lf 137455464202430) (lf 86869472034846)) (node (node (lf 95119232770189) (lf 134154580066420) (lf 95119232770189) (lf 95119232770189)) (lf 2023635) (lf 3350935) (lf 7516717096))) (node (node (node (lf 10134560903) (lf 116556286296110) (lf 10134560903) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 936839991487938574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892455) (lf 878304192522305566)) (node (node (lf 7748434236364146507923) (lf 116556554731584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7822338331541218279556) (lf 828753601907441700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1657386792662171696) (lf 109964249923656)) (node (node (lf 319523) (lf 130856044986478) (lf 319523) (lf 319523)) (lf 1062963875027697860) (lf 3408145) (lf 837756400163045406)) (node (node (lf 34637904994343) (lf 1062977069569114216) (lf 34637904994343) (lf 34637904994343)) (lf 761883) (lf 3490121) (lf 11543740462))) (node (node (node (lf 109960357789828) (lf 100063880151094) (lf 109960357789828) (lf 109960357789828)) (node (lf 9224227824150620029082) (lf 1044925284241702948) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66528037642281) (lf 102266124656698)) (node (node (lf 10671546503) (lf 954876378753957966) (lf 10671546503) (lf 10671546503)) (node (lf 12101460469257547055112) (lf 13960151088) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2023543) (lf 8322416675)) (node (node (lf 56628540203047) (lf 950363986120392742) (lf 56628540203047) (lf 56628540203047)) (lf 14027448525) (lf 3490079) (lf 918821193455861790)) (node (node (lf 1466419) (lf 114359947821064) (lf 1466419) (lf 1466419)) (lf 778319) (lf 3359063) (lf 11543707712)))) (node (node (node (node (lf 1597575) (lf 927841584031383598) (lf 1597575) (lf 1597575)) (node (lf 12416491669) (lf 936853185225015304) (lf 12416491669) (lf 12416491669)) (lf 1990887) (lf 3441009)) (node (node (lf 13758472331) (lf 900822187572265018) (lf 13758472331) (lf 13758472331)) (node (lf 34638576082975) (lf 103364830920752) (lf 34638576082975) (lf 34638576082975)) (lf 16040943787) (lf 102265520652346)) (node (node (lf 12550627475) (lf 950357387439915022) (lf 12550627475) (lf 12550627475)) (node (lf 8560262142083443753096) (lf 1044949475376562236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727329366077) (lf 918828892587393054)) (node (node (lf 10994520702000933650442) (lf 116012436832306) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 974937) (lf 3162419) (lf 100059853537320))) (node (node (node (lf 13221568645) (lf 8053588014) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 936853185493450764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7852564549) (lf 3187075)) (node (node (lf 113260302033034) (lf 109959216431168) (lf 113260302033034) (lf 113260302033034)) (node (lf 1663171) (lf 130854233047150) (lf 1663171) (lf 1663171)) (lf 130307430383788) (lf 112161125400640)) (node (node (lf 10551960982613777399830) (lf 116012436586516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12249124504285601153092) (lf 3252619) (lf 7379517371482252951582)) (node (node (lf 130304812884133) (lf 1044951124644003900) (lf 130304812884133) (lf 130304812884133)) (lf 1108004269683425430) (lf 3473729) (lf 954875276826345512))) (node (node (node (lf 11208351879) (lf 837769590544482358) (lf 11208351879) (lf 11208351879)) (node (lf 34638710399027) (lf 114361558482958) (lf 34638710399027) (lf 34638710399027)) (lf 6912794663) (lf 918841536971112478)) (node (node (lf 14295408787) (lf 7822338331533634011208) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 1044925280483147812) (lf 1630279) (lf 1630279)) (lf 16443662515) (lf 112163273244748)) (node (node (lf 1368227) (lf 950357388916310052) (lf 1368227) (lf 1368227)) (lf 1062963875027648652) (lf 3522833) (lf 927828389891932190)) (node (node (lf 25841409253391) (lf 936825697433911304) (lf 25841409253391) (lf 25841409253391)) (lf 1007643) (lf 3490125) (lf 100067101835318))) (node (node (node (lf 2885787659) (lf 900819989354315830) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311931) (lf 101166211137574) (lf 68723839311931) (lf 68723839311931)) (lf 128108541542600) (lf 112155286683683)) (node (node (lf 153933104447496) (lf 950337595827666952) (lf 153933104447496) (lf 153933104447496)) (node (lf 114912455614661) (lf 114361960480816) (lf 114912455614661) (lf 114912455614661)) (lf 2023655) (lf 10939760760)) (node (node (lf 126456052375714) (lf 1062965521677123622) (lf 126456052375714) (lf 126456052375714)) (lf 696403) (lf 3260709) (lf 927828392979054622)) (node (node (lf 11289920815357025861650) (lf 1098966279136378888) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1712289) (lf 3318163) (lf 109962706419784)))) (node (node (node (node (lf 7158066364012550996100) (lf 100063880069166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443220133) (lf 1071971069651173384) (lf 16443220133) (lf 16443220133)) (lf 1925315) (lf 3539313)) (node (node (lf 1171471) (lf 918836586081779770) (lf 1171471) (lf 1171471)) (node (lf 12819325087) (lf 127554087092272) (lf 12819325087) (lf 12819325087)) (lf 1941613) (lf 900827140340645946)) (node (node (lf 12684894363) (lf 950367283044712462) (lf 12684894363) (lf 12684894363)) (node (lf 13893214411) (lf 9003056046445689634876) (lf 13893214411) (lf 13893214411)) (lf 14020088513050138345532) (lf 94568604205086)) (node (node (lf 102815948431499) (lf 1098994319501459506) (lf 102815948431499) (lf 102815948431499)) (lf 974919) (lf 3309875) (lf 954865381221548072))) (node (node (node (lf 11074183301) (lf 109959216431150) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091735) (lf 801728704132038670) (lf 105015777091735) (lf 105015777091735)) (lf 16443580645) (lf 3416479)) (node (node (lf 3288457225) (lf 112158239719488) (lf 3288457225) (lf 3288457225)) (node (lf 97926681115941660810297348) (lf 1044942876427747396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13503521126143666995246) (lf 10939662400)) (node (node (lf 88521357615255) (lf 1098994317488193556) (lf 88521357615255) (lf 88521357615255)) (lf 12249124504285601103884) (lf 3318163) (lf 819742001653530654)) (node (node (lf 1062944631225090188) (lf 116012436930622) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8120901705) (lf 3178821) (lf 8322482216))) (node (node (node (lf 1122313) (lf 837769593765707830) (lf 1122313) (lf 1122313)) (node (lf 67624059232299) (lf 747685509006147604) (lf 67624059232299) (lf 67624059232299)) (lf 16577847527) (lf 107212987826206)) (node (node (lf 14295408773) (lf 109959216758856) (lf 14295408773) (lf 14295408773)) (node (lf 15503794375) (lf 1044926379994775590) (lf 15503794375) (lf 15503794375)) (lf 68727597867109) (lf 113260637421646)) (node (node (lf 1315073083908046852) (lf 950367284521107492) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 12322920488879339913230) (lf 3408153) (lf 86869740617758)) (node (node (lf 3288719401) (lf 738678308946083848) (lf 3288719401) (lf 3288719401)) (lf 1728667) (lf 3457359) (lf 927843789363068986))) (node (node (node (lf 11476770955) (lf 100063612108854) (lf 11476770955) (lf 11476770955)) (node (lf 1548475) (lf 1044926383753330726) (lf 1548475) (lf 1548475)) (lf 15638233288) (lf 8322048046)) (node (node (lf 153937533648904) (lf 950350789967396872) (lf 153937533648904) (lf 153937533648904)) (node (lf 128107132035269) (lf 129756331606064) (lf 128107132035269) (lf 128107132035269)) (lf 1693419988264583256) (lf 837756396002148382)) (node (node (lf 26940786663461) (lf 116010422517808) (lf 26940786663461) (lf 26940786663461)) (lf 1728659) (lf 3211559) (lf 86869741010974)) (node (node (lf 8929061901273685835922) (lf 8560027915313891016712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 827459) (lf 3260771) (lf 112161729740876))))) (node (node (node (node (node (lf 1106053) (lf 11543707760) (lf 1106053) (lf 1106053)) (node (lf 12685041829) (lf 101164196954120) (lf 12685041829) (lf 12685041829)) (lf 106994141370981130044981282) (lf 3178861)) (node (node (lf 13624500363) (lf 954865381221597242) (lf 13624500363) (lf 13624500363)) (node (lf 35738356244527) (lf 801734202898137130) (lf 35738356244527) (lf 35738356244527)) (lf 109412288176133265261412394) (lf 918841538581725238)) (node (node (lf 3959676955) (lf 1098994316682887176) (lf 3959676955) (lf 3959676955)) (node (lf 119311039013001) (lf 1071971072469745714) (lf 119311039013001) (lf 119311039013001)) (lf 8255332411) (lf 86869471985694)) (node (node (lf 57727112241161) (lf 14161674288) (lf 57727112241161) (lf 57727112241161)) (lf 102762089264516544363790356) (lf 3522857) (lf 11543642152))) (node (node (node (lf 4630618117) (lf 102262098051118) (lf 4630618117) (lf 4630618117)) (node (lf 1098979476094877844) (lf 747685508469276684) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 7315726437) (lf 3375481)) (node (node (lf 5301985295) (lf 954865383637680186) (lf 5301985295) (lf 5301985295)) (node (lf 1441187619047702576) (lf 846774597218435122) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 13429788191944845590604) (lf 954870335869190202)) (node (node (lf 87971266199692) (lf 950349691261059092) (lf 87971266199692) (lf 87971266199692)) (node (lf 8634004080183119200394) (lf 1071984268622545000) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023615) (lf 918821190502826014)) (node (node (lf 8633913990596238000266) (lf 127557510299752) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777863) (lf 3178813) (lf 112155286831144))) (node (node (node (lf 2617319431) (lf 112158508154926) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 1062937482520002574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906676901) (lf 819744752982736926)) (node (node (lf 3422724115) (lf 113258019799104) (lf 3422724115) (lf 3422724115)) (node (lf 125908377215173) (lf 1071986464424575084) (lf 125908377215173) (lf 125908377215173)) (lf 62129856946225) (lf 918844288233209928)) (node (node (lf 855771350710796430) (lf 116010423418930) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912724033677) (lf 3244301) (lf 7600896314765679738910)) (node (node (lf 34637904994347) (lf 130856045379694) (lf 34637904994347) (lf 34637904994347)) (lf 1777865) (lf 3408201) (lf 116559775957038))) (node (node (node (lf 4899282953) (lf 954863182198341686) (lf 4899282953) (lf 4899282953)) (node (lf 105015911276715) (lf 90170691289124) (lf 105015911276715) (lf 105015911276715)) (lf 1908841) (lf 11543101475)) (node (node (lf 3691241495) (lf 954875279510765644) (lf 3691241495) (lf 3691241495)) (node (lf 40136939708425) (lf 1044949474168602666) (lf 40136939708425) (lf 40136939708425)) (lf 16443662549) (lf 116561319788628)) (node (node (lf 15369347237) (lf 950357389050527782) (lf 15369347237) (lf 15369347237)) (lf 1071971074416656526) (lf 3408159) (lf 900806795214782494)) (node (node (lf 62126769446953) (lf 101165808287752) (lf 62126769446953) (lf 62126769446953)) (lf 6241820749) (lf 3424597) (lf 112161729380416)))) (node (node (node (node (lf 1138823) (lf 100059853537326) (lf 1138823) (lf 1138823)) (node (lf 16443138197) (lf 114361558433800) (lf 16443138197) (lf 16443138197)) (lf 1876163) (lf 3342701)) (node (node (lf 5167489029) (lf 7527172404258653405242) (lf 5167489029) (lf 5167489029)) (node (lf 35738356146207) (lf 1044928582776586282) (lf 35738356146207) (lf 35738356146207)) (lf 15906726059) (lf 107214598504502)) (node (node (lf 1532059) (lf 950340894765252622) (lf 1532059) (lf 1532059)) (node (lf 8560226109437932765320) (lf 936856487249608764) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2056379) (lf 837764099294576670)) (node (node (lf 57727649128457) (lf 116010826219570) (lf 57727649128457) (lf 57727649128457)) (lf 972894631594852500) (lf 3260715) (lf 4295344168))) (node (node (node (lf 9463472261) (lf 113254932676654) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 1044923083876270092) (lf 34638307680295) (lf 34638307680295)) (lf 7852630117) (lf 3473785)) (node (node (lf 86871016292486) (lf 927851479636181056) (lf 86871016292486) (lf 86871016292486)) (node (lf 581699) (lf 104465953980478) (lf 581699) (lf 581699)) (lf 130307833233612) (lf 107214866972730)) (node (node (lf 103364831641740) (lf 116010825973780) (lf 103364831641740) (lf 103364831641740)) (lf 59929625468997) (lf 3162371) (lf 86869740470302)) (node (node (lf 130303739125925) (lf 950363987596787772) (lf 130303739125925) (lf 130303739125925)) (lf 1728663) (lf 3375425) (lf 8053588008))) (node (node (node (lf 11208302727) (lf 8053981230) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 936842190511226894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449944167) (lf 89620801388574)) (node (node (lf 1220629) (lf 8053981248) (lf 1220629) (lf 1220629)) (node (lf 8412634141899923931268) (lf 8560036937906308562980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1657386792662138928) (lf 109964249989192)) (node (node (lf 352291) (lf 134154579869812) (lf 352291) (lf 352291)) (lf 936861435992506508) (lf 3440913) (lf 837756400431480862)) (node (node (lf 26941189316623) (lf 1099005866588143720) (lf 26941189316623) (lf 26941189316623)) (lf 679963) (lf 3391821) (lf 837769597792239670))) (node (node (node (lf 13422895238) (lf 7600959378354602573878) (lf 13422895238) (lf 13422895238)) (node (lf 9224227824150619963546) (lf 765703206855852070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 62129453998121) (lf 11544060016)) (node (node (lf 12282224791) (lf 113258020077646) (lf 12282224791) (lf 12282224791)) (node (lf 99135754527523827993837576) (lf 127555697705008) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8121147447) (lf 10939760752)) (node (node (lf 88859811120685952419553314) (lf 950367284655325222) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 14027448521) (lf 3522847) (lf 918821193724297246)) (node (node (lf 11289668611578869858322) (lf 1044923083607834632) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 778271) (lf 3490135) (lf 11543740480)))) (node (node (node (node (lf 1335435) (lf 954863182198259758) (lf 1335435) (lf 1335435)) (node (lf 16443187365) (lf 936856483759947784) (lf 16443187365) (lf 16443187365)) (lf 1892547) (lf 3457393)) (node (node (lf 11610988677) (lf 900822188109135930) (lf 11610988677) (lf 11610988677)) (node (lf 34638307647519) (lf 104464342564912) (lf 34638307647519) (lf 34638307647519)) (lf 16846250155) (lf 102259078201402)) (node (node (lf 12550627467) (lf 116010825924622) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 1062963873886076988) (lf 1663051) (lf 1663051)) (lf 14020088513050675347548) (lf 954857689606422558)) (node (node (lf 10994736881380318601250) (lf 1044951123972915250) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 729111) (lf 3195187) (lf 100063074762792))) (node (node (node (lf 10000375941) (lf 8322023470) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503480342) (lf 747685508603494414) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7852564517) (lf 3219847)) (node (node (lf 113260302033030) (lf 109959484866624) (lf 113260302033030) (lf 113260302033030)) (node (lf 1613893) (lf 855787294031331388) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 112163272884288)) (node (node (lf 10551960982613777399822) (lf 1044951121959649300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12249052438445024641036) (lf 3260675) (lf 7527091324072197799966)) (node (node (lf 130303739076749) (lf 1062965523153518652) (lf 130303739076749) (lf 130303739076749)) (lf 5973385289) (lf 3506497) (lf 112158508154920))) (node (node (node (lf 13355835527) (lf 7379535399074901999670) (lf 13355835527) (lf 13355835527)) (node (lf 34638710399019) (lf 1044949472289554446) (lf 34638710399019) (lf 34638710399019)) (lf 16040927463) (lf 927848736225869854)) (node (node (lf 1220741) (lf 7822347338732888768584) (lf 1220741) (lf 1220741)) (node (lf 5302198343) (lf 1044936279626416164) (lf 5302198343) (lf 5302198343)) (lf 9224480056519836713138) (lf 112163273277516)) (node (node (lf 1400995) (lf 116010826104868) (lf 1400995) (lf 1400995)) (lf 1695823) (lf 3178773) (lf 954849988058808350)) (node (node (lf 61026049810471) (lf 720654014831771656) (lf 61026049810471) (lf 61026049810471)) (lf 104576584825608356753915930) (lf 3359055) (lf 100067101868086))) (node (node (node (lf 2885804043) (lf 7822338321638029361206) (lf 2885804043) (lf 2885804043)) (node (lf 173727132655674) (lf 846768000148668454) (lf 173727132655674) (lf 173727132655674)) (lf 15638249700) (lf 112155286855726)) (node (node (lf 1261056275651919880) (lf 950340894362599432) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 110514274869385) (lf 1098982770468175920) (lf 110514274869385) (lf 110514274869385)) (lf 2023607) (lf 13087244408)) (node (node (lf 126455045701766) (lf 1071972720931880998) (lf 126455045701766) (lf 126455045701766)) (lf 1745107) (lf 3309861) (lf 954849989938020382)) (node (node (lf 12550856883) (lf 6125057697579801018376) (lf 12550856883) (lf 12550856883)) (lf 14497218720) (lf 3514795) (lf 109962706518088)))) (node (node (node (node (lf 1089541) (lf 102258876825646) (lf 1089541) (lf 1089541)) (node (lf 16443023509) (lf 1098992667415445512) (lf 16443023509) (lf 16443023509)) (lf 1925283) (lf 3178869)) (node (node (lf 2080497675) (lf 918836586618650682) (lf 2080497675) (lf 2080497675)) (node (lf 12819292319) (lf 129753110380592) (lf 12819292319) (lf 12819292319)) (lf 68727060930667) (lf 918836589504331834)) (node (node (lf 10403094669) (lf 116012436537358) (lf 10403094669) (lf 10403094669)) (node (lf 15772262603) (lf 9003074060844199149628) (lf 15772262603) (lf 15772262603)) (lf 14020088509751603462204) (lf 819741997224280094)) (node (node (lf 129205167038635) (lf 116011094704188) (lf 129205167038635) (lf 129205167038635)) (lf 581655) (lf 3326259) (lf 102262098051112))) (node (node (node (lf 13221666949) (lf 109959484866606) (lf 13221666949) (lf 13221666949)) (node (lf 135802505339063) (lf 846764700405825550) (lf 135802505339063) (lf 135802505339063)) (lf 15638241477) (lf 3441021)) (node (node (lf 3288440841) (lf 112158508154944) (lf 3288440841) (lf 3288440841)) (node (lf 97926681115943859833552900) (lf 127557308776552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943823) (lf 13087146048)) (node (node (lf 105014166282383) (lf 116009483894820) (lf 105014166282383) (lf 105014166282383)) (lf 114912724082885) (lf 3326211) (lf 819742001921966110)) (node (node (lf 1062952877763674252) (lf 116012436979780) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 729161) (lf 3227973) (lf 100067101294638))) (node (node (node (lf 73735) (lf 837769594302578742) (lf 73735) (lf 73735)) (node (lf 34638576115755) (lf 87970862727188) (lf 34638576115755) (lf 34638576115755)) (lf 16040911047) (lf 107212987891742)) (node (node (lf 1237015) (lf 109959485194312) (lf 1237015) (lf 1237015)) (node (lf 13490512007) (lf 1044936279760633894) (lf 13490512007) (lf 13490512007)) (lf 68727597867093) (lf 113262784905294)) (node (node (lf 1315106069458231330) (lf 1044951123033391140) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 131405666967695) (lf 3424537) (lf 7600959365160463040542)) (node (node (lf 4362477615) (lf 747685508200841224) (lf 4362477615) (lf 4362477615)) (lf 2056395) (lf 3490127) (lf 954865387127341114))) (node (node (node (lf 13624254603) (lf 100063880544310) (lf 13624254603) (lf 13624254603)) (node (lf 12685107373) (lf 1062940782262845478) (lf 12685107373) (lf 12685107373)) (lf 1925227) (lf 837769597188259894)) (node (node (lf 153937533632520) (lf 116010825875464) (lf 153937533632520) (lf 153937533632520)) (node (lf 114912455598217) (lf 130855843250224) (lf 114912455598217) (lf 114912455598217)) (lf 1693419988264484952) (lf 86865713889310)) (node (node (lf 22542605918217) (lf 14161477680) (lf 22542605918217) (lf 22542605918217)) (lf 1744981) (lf 3227943) (lf 86869741076510)) (node (node (lf 12685090995) (lf 747672308155727880) (lf 12685090995) (lf 12685090995)) (lf 876647) (lf 3309923) (lf 112161729773644))))))
set_option maxRecDepth 524288 in
private def p17463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e9e09a8ba58e0e0aa25d1c29f0f012e865a2862896d70ddc5b54b9f89be2cca2d0c6450b411e1e31484fc8bdb19142f683a289e313c427a84248f031e143c0825107ea1e1c0f58aec973b136427e478184a21e022dcc5bb0b71285e2d7855b054a03e41398a168bbb18642ee4b9b80ca03f25ccc31d06c52c6e23584a116352cd614e8b34972f0ef423584fe972b022c0604b9386f60f9250dc6450aca286a5c8c06513d92e3e03280f68f031e043c2878703c22a4a2b7c5bb0add168e31685a2971b18b42af40d581aa007250cc4e10b52188631286208a1b143428584248adb15b450c82a69713143c14e852c970f09f40964b8586ee0e425b7c37707192da659c80f880e30384506406f80de001c0384b2d83c20aa250fc50504ea146a0fbc1f704d928760708134943704e4051878094030eec1ba8a00943317dc2db4a17819e04a214cc29901de2cd250ac2db0625283e31e863a941b0fbc14481070269179617985c78bca18f42e345e78c5a179a500c38901f227ee2f2863d0ab9276e05280c293ab17dc2b647078aca19142d746f1851e1e020b0c02d02c11bb61e2838e8c3f0b041c74611878203f2232c07d16b9118e23284630769170631885ab8bee158a2cac58b0ae1162621d8476810b02141f2457b88c212545b7817a8ae7116c5b0455980a60ed2298c6110b5500460088a0e8a5f02040d242bf855a0ccc15f426796e215c2101c5f50b8107365c1857082c7052c0b1415f8ae618942d48278805313145c740119412007c4fd801102fa280411c815903162e1a008ca090052004411c815902e6094c00f89fb00aa27640ff8a1302be15c42b986350c4a16242d48267140a072403b8594802300a411c8159002210540ba401182b208e40fe801102e500a65048159140200a40e7870703a207344ec8a1d142a02042ac4029805218d42b8815f803e27ec0af8205143d057e0a5843702bd00a65008159003e27ec0a5820303fe08144ed8a13143e187c0148a050af6095c50a8529143a114c24285308053007c4fd814b142600a40ae85730c4a182421b86f1092a123c29786ec8de3282437889d50176276404081a88de301f40d446ed9436287459684810945187e00f89fb029628244ed802902ba15cc31285a91402094c2bd8267140915ee2c4857b032e06541ff800102e1099e1298267142a183e15182768b2b052c0ca4557878a0ed208bc14b085a058a08ac117022a0072298c14f0af616240b88001033114be28a8a1a892f14bc0024341892e0f92169c6250c110686158834b05a505e6156843507060afa0b4c34107c9007e5c28a1f141e05e40b4803d13b62e1450f8041142e0e0c5c48a13003e00245078165040228340a880c701a2155c298859503ea09640d08a048b1718d42ca417989a60804506416982f22da44ed8a0f1712284c5c28a1f02a6111c0b481af040228143078a0d029e096426980c703ea162c254c5990c4a16320bccb6913b6283c5c48a13170a287c5048a1b085e14545c88a1909961bc440486ed0f761bcc1008167030a283450084d3018e2e3c50e81790b2a14c4303861f0952138c1948b8c82f311840a98178971f12042278b8e97232e1450f8b891426286c28a842f141e110423b8201089a115c5068a1d165a054426984810de22e3e25184070c0e18d42fc417982f207ca5c6c37f07060b4c50b4b8b85620b4a311c6110c452e261088a0e96b7120c0a7807506662d6a5c3c17508b628620d0c15304a606825c2c217141d2d6e5ad81988c1f281450487070392183c02a89d88c1f281450481530e0e072c0bb8461143915062a0860e970718d42bd457f88ae11da29ac5350afd2e062c98601880e15043004b7f8906065a5bec4af0c6f122c24683e48b17162c0cb89d5090606dc50d458b80ea06522bec57d0c6e162a5bdc5950c6a187a2cdc48f034907be06381ee8a7314e42cd4b7996e2169a5bbc15302d12dd6158804108960b3a5b9c2b10082112c168455984ce2cf229ec53d0ab12dc631a85888b2f15f431b859682f308b40ba400382a2000c02181f3045a05e25b7c00f03492db65a3812c8c1b129c048860d0a9317d42a44b6b878a0e425b4c215141d151e2a38b678c4a16fa5b2c1530082112c0b44b638c4a15ca5b0c05502ed2d7e219802902c517ee29a85fb080d2d7624a81a496b712942c486350c0d12d61e183f6896712cc20584b496b3053c02481d502e12d5e2a580b78c8a159205ac0b5001e02da5aac04708a205c25a9c08707c92d4604183e4969f020424781a88a8b0aa42a1c62b0c5a16ca23ec47d0e021d94236876281f718bc31885430a8a172c2b182f1073e03ea5a6c6190b951c1e5008a09038a281223ec47d0e0e11ac382447d88de11c43bd447b88fa102423d4b4b86ee0f0c1da49fd830a05f44fe4b4986da0c741b2451182120502249c49509850c56289851108490c3e18a83a7061d1246249849107c92d1e085810d00392d1631e85e482230444044436b864a0daa2efc5450bbd2d0e2948b4186de0b6c1b44b3f85b60dbc1b24b3d892a06a259dc0fd16731594322855a84d706840d2810f092e12641f2426984d60f8c1344b378906128a59ac11302852cce1e084fc965f0a345974b318212050a597c0e702692cb650e8a1b098e282203dc07b00fe0f92595c14b02c1) (ReplayFast.packedGroup 6 0x37606e838486bb0d7409d47ef81ce2da43f74c1189de3022388c1b90e22070a079c0c901e5303e0708b691439303607180f8870f0ae41c34bbd89be2ef2605c0e10e7906ce03b81c9032903fe0d980fe98130ee45f5c4df07d22ef2511ca0f0a3609cc09449d79446275c05f8a3a8ddb043c5f542c9859203643764c0797fa0c2a602ca0f0acd170e004806a800b170c0024c0381020072600c1e301852ffe250833a86bb2d541ae4bfd806a2e2a5fdc2b507c92fe626f8b2e97ef078c05180c297eb01942358b3c97e70a5c5f8c0a302712fbe2218bed8912109204ac00901292fae287826c97d3018c5f2863117cf16ac07e4095812a2db25f2c46d0a012f8e045812c978b02945e2835a97c302940994bdf898212fc2124bdd8c72145a1ebc50507ad15be2b7863297b7143c2964bd985b60d8a5ebc3d106752f562f98bb509f12dfe2508b7f06692f4e1f0835097a301540bd4bcf968e04a25e6c2d707d92f2e2258b8a97930a4c08387ee978f0d741ad839f178b0f4c0994bc3856e13645b745e585720f9c2f28386977b03741c442ef85de145a2edcb8d0bb518b6077862c976f0b5c0528b9d0bb503de07b8388973b2ed41784b7f87a2145a29bc2770a6214da5b0c03500d52d7e5ce8b8487db02941f64b558bba15aa279c3a109f9135e233831083f713cc0fd84d6969f01ec04d4b3d93f617045d745c7806201aa20ac41509d507e617985c7070903ae07581f893fb02544fe4b3381022d722edc5690bb60fb2597c9fb0b821fb2176c39f05d9124626c8bb686c312441b08326940313dc1da49fd86420d3a4fdc0e301f917f607885fc8f0f02dc09945d38ba617a22efc5df0c351916074801c8c7b128426641f983f2033231ac449059d18b614f81428c570eec26f83e9071228045a283a10f0d0b9e27783bb06ea137c1f487ed0c4e18a42f68b4505ce0e12312c3d306b10046008801f044518662ca81f28c2710fc16740f793f603da27cc4f9073a0baa302c08b066d180e0188035071d17fe02883b48bfb03ac00e43ed87da2ef207dc3bf01f5000e0aa800284d7055c13541618872058215fc431057d15ee0ab857a8bf3060c4fe41ef82a207ba2fbc18716a917d60a78b7e8b77052c5af413787de04da0f9c15103e507c60a881f083eb05440fa4171829a05c20b7c14d02dd06660a78198832b053c0ca419b829e066a0cbc14f032d0aee15682ba857b0ab415e435987da0d621c4c37507110e161ba838482770fbc09d413387de04ca09cc3ef02710d761f6835c86b70fb41ad415d829605722c3c5bb0b0d0e8e2fb83a28aa717dc2a945cd8bee1732299c6250a65174e30c85d28aa318642a845858c3216122f9c62d0c5514fe31e853e8b9f18f42e744878c8a121a1ebc64507ad16b62d686128be316b430145c38b5a170a16cc5f505b117be31a85ee892f18d424b44878c0a121a203c5fd080d17be2fc84068b8b17fc20343d78be20f5a29fc5f307ad0e8e2f783a285b3171416c40058a7e001229bc537000914ce29980048fdf039c09ac3ef02691fb62778b328fd70fbc59746ed86ee1bb20bcc02b02f114be0ab852e8fcf05545b0446582ae1192388c157169d16fe0ab8b3c85970ac416542d185620b4226bc37b09ad03361be80cc82f705540bd417782aa05da0bac15502e905ce0aa817287270ddc1c9438f86ee0e3a193c2b5064d0b3615882cc859f0ac416741a982ae06a20d1c1570345069e0ab81a6834b055c0d241fd82b207f22b9c3c70b7d158e0aa857287231fb42b287eb08da018c0f4839100de11ec505439187820f1c1c8862b0c6218b42fb86150ac61c442df87e709a212843f7471182921c4407e43918a020e443f74bc1806a0d3a388c0e10e212ef609983d306b11fa618e83508723137c3f4837707212eae21e84eb08e3105423b439189b2036c1c8406788e2019a2f5c2db0769175618b808b06a116fe1b883f685a70b4c2df45c9975617222e5c641071b17dc2ea42ef8bd61902033c37700ce0f045de83a1073a03f42b085630c3217dc2e5863105de140415b84d907192efe30c839d0b960bc25dec377078211c45de84ff073e18bc31886190bee172c2b182ef01ea0adc067838e977b0f040338471177703f42e084fe97730db41a64a1d87de28725dbc0cf17092ed631685c88abf157c31685b305491666312859897670df41da4bb189ee0a825d7c4ef09fd0e1e1ba8386974f0fbc5d34bad8b9218b42a74bab8c5a185229dc0050bea14ea5aec15716b92e8e21d84248f0b038407c478380c603f23c0cb4d0ac117ae2fb85ea8aab16ec2aa45d78c8a175a2cdc03100d103fe0ab859a81eb03fc1cb80f48e0f16842d746f9971a16ca30fc3770c3d1bc616b82f08c7716e415546178c32185a2b2c56504e61bc43c281490df2038431d878305121c1a31dc27d0ac90926124863a8acb1bc43c287810f06052437c828901c215925d0c28901c21c1e15287071419286e50785b08f031e0414d81f681bb2e8427e40d581ba035250bc31d07c907de287810f03ed092631e8628848f091c1d982488f170dd426f83888de31e145d186f901c21bc43c182890acb28342b286450b5e1e2c3c4c27505491bc63c28ba30df21bc43c2810f17461be4070878907820fbc50d8a16975303bc14f8b3097471e040778ba31661)) (q (ReplayFast.packedGroup 6 0x2d1c1928bd90a420f921acc3eb01c20f040528359073a2dac27e83d50f0e189a1acc0a506320fac64d835907aa2b3c2ec45c18782019423580fd0b820e5266cc06510592d4e14a883084d72d4c1354cd789de13f22fbc5f3171a168c4fd87ed1846184411a823709a6031c0fa85970bed13a606d84e899ab137c4ea4cd381c2333228dc4df0a3533461f0812c89d313a45c24ccf851a156c5c680b70b4216cc09c8237039e0aa2666c1df174902a60548c12999716fc5e48cc9821a0f92663c3e302590f262fe83c8998b103c20b847699870f741da4cb1881232c223ac40f082e11d255fc47b157d330603c8cbe96eb0fbc083850516e932fe02580ae979701045e54cbd8816104c23b4cbb861211ea31ac3c3170a18d45934cb781b604ba08fc11f07c92c362638b0c9793021c0d443c985be0d8219ec15302ae06e219cc33907920cf22b7c7ed0ade2f22289ccb7088a0f9428984ae8c270bf4309478b87721e2a2c4c43b1962162265cc10f0a1e09ba65bc445091a12ba65ac48f095d32ce21d84751963104c2574caf891e06a2641c04b00d12b262508ac897c3102c20d84ea848b09140fe4455990611525eec0e117c1172e1f5833d0b96145a1c9c21707250f5e28283d717b9320e206841b095d0f5e1f783d696d7320c27e409b80fa026a1c9cb6b0725115622184ea880f08d411b81f508aa101a656c295143903ae08580ea97e303845f84c0182122cc40a28079180132ae05b8ca9975e20ca5baca0f168a0fac1dc84df070a2dd43244ca78a1e2d4c1374b758656145a1c9cb7507252f3e6408281179d32961248394994709d45d045df8976304c2ef84cc994303fc5eb4c9f8976304c2ef863c982712ec60942a794360a9a64ec4d909be31c44124a15878e0dbc50a4ba581460a3c5d2813899370c64052813316aa0d62383c2a90e0e08d2584cb091559326613a8b69192f286c15549d5851a038459787ed0c4e18cc05b85b9192d169607085a50b4216ac4ea85af0c22325e09c80bd0551325655183f51601324e1f580e10c4e18a431880b70b9e283c2d585170c220f541e580b9026532360838289174d2f5e54f83f515f92ace6458ab29577323455d43cb87962f5a648ca95191f0fd45784c8d87ea2c5a59cc28901c2287459c861099170fd45854c8987862b52643c3c109fd32161998af897770f045dd4b0987ea2c22641c2490a2d320604b828101ae04ba63fc10d012604aa63ec43f171531ee48b83b48c930dd41f3853e89f7304c2ef84ce880f14e4203439589f60e5428045e588d617921ebc10707ad0bbe1dc82ee8c8f191c324801c98f3043c13e8c7781b604a263ac3c706de0fda639c3eb057203721d3c3a707ed31c61e18c6f81b62e121c3c3e7070d300607680c900392da61f58b6897e70f043c14b2f87822cba5f2c3c117c92cf61e08b3c8bcb0edc2f24baf81ce2fca4fdc3c1175d0b661e089fa855f0abc16c438b88920e2a5dcc4570b1103ce02680f281570c9405541f7853607da0b0c14b02c10afe01382be964f0f0c1c745578ada04da1b0c3770aad07de13e81f681070f940418360964b01946004add85622b5606d838e955f09d45b442a3955e0a8c5494acf941e145a501c2b1056a2ee24fbc3c316dd1bc61db83bd0dc90bbe26f82ee8bf32c9457d84c7164d17264fb85c90bf22b3c0c48a028b9327dc5058ad502fe2b7228fc6f10b921342177c3e905de0e221c5c38b05a1146628c83cb0a3d1fbe14987ee834300ec22281a084db082c1364c6d814e1dd2635c15902ae09c207fc07d01fd31a624d84248bef05342fb45958b2a07d2615c0391855319e2058b768467099c1194c65890a065a631c45b02e9318626981f498bf062c2b24c5d88b608ec0ba4a1d820e287262dc44100662dda626c4371899316622d817a98af099c0b14b5b88622d6a62ac45b18a7013c0bd4c518906066230cc4d3018e18640b14c4f809e01a25ddc0e117753136012816296f32de413c4c4b88c205d2624c05502e5311e052882e988b013c0bb4c43809e05ca620c04f08b605da381c0a701461c0a023c047187530fe2308176987b12140cc4c3b88a605c261cc4ab08491e4604085be8df71bec0528790986f17c42c14b2b88c21f9a119c02502b908c611983a1046100860108b2a986b0bfc5ba4c3380ea07140cc4111891212ba055c0ab022130c6181843f006a0b425eac1d303b22b6a014c42700512b2e04c812c958f0ef42358bd48347068c0d4807d03852b0e5638aa109962b0a4ffc1a9037127e6172847493ef27e40c58185031e27da4fcc9f9031a06044ff49f9959627e2617c013002a13c2616c0331857111c5bb4c29892a068a565c18715952f462308bd0984f027406f8140800b001415e4c258816130a248c5f3171a12423c0c3c108d6019407e878105e5308e1e080f898430f045fa4b5f821e04aa248c3c10fda124407c47ef89de0f045e481070ad21fbc2f980cf16bd118e231817a8c3f0f1430f4c1f891a0c9a066c0cd00392a060e78a80983b00dc01d838e81d32cc40748109075203b40a28127071e01e401d801c9837141428d4c1980f202ca60bca91152a0964542442d822605120e6c42d165607340b840e981d22cc260ac1090251304e18c835a9817038c605464581da191206ec4df01b92da625085050a39) (ReplayFast.packedGroup 6 0x1fae025801c89f3137c27c43d787d62dfa175c3d705d61eb60708c8c85d70bac3d64787851a039c5d343d78f0e0f5c05482eb01c2333413e881687af0bac43080e701522284666828d05d60f5c2b485b30fd60a940808273025602643f2478783ee0bac0d6c0e10f0d069601c807d035a319c0d248a396ae030a44ec0a5109113b6276813690b30fa4425c4df143d1776147880c87af0384277828d0bed0f460fa83fb02c50bae2ee82eb1096328c1e883d709be328c07085c101c215cc666882087af15cc449846b07ad212e175884b03ee2164070827d021e07ac094812b019e02646118b8d0b660aa414687d2911f10e40b1484b9096216631580cf0d3d212e0708ccd10950f5e1eb8abf06da228a155c6f905550bae25a8ca318f2322463880db068e1364097827305020bac3f0469f84fa043c094432780f60c9a2eec0a90bba328c34f888f10b2335444d488f81c209f40878129019e18ac611887709de333c420469f994631c463c84d913aa21622eec4f703ee02a40708ca3113a1a7c35088cd1136137c31580cf0b82177444748cd8d421a7c06d88cd0bbb17743ed48cd81b618d464087da8adb015405741358ada04d23c5c3e90f1522461a3812685930b0430f89fd059121b61f48a1e874f0db41d38b988aaf07ac052855687930db41fb42c985920f2406a4817908e1f340878815813204aa31dc28f051a20721ebc0e107ad146631d863285d715cc25a83c306da07ac15585af0b6216cc05b85d7141e17cc1758519072a13cc44884c5178913ce1cb84f285d711ac1de85f305d60e745cb44f987ce0ae423584f88f5b079435e45018a020f9204dc1ad01351e5614083908f1b13dc14d8bda89f30ef427c45e988ca09ba2ecc2b9162515160878b8689f30e142f48b45169a18a427c44fd8a8a13f2280c50f194e09bc1cdc499064d0e660f582aa86b3028424b4325814a0c641f583ef020e0a2428281370732159c1cd853e855f033c09640a98a0202a419285d90f2a094c17282af03d60384666850f021e04c4194878d04fe207425087ad102e137c3158c93072a0d640678467102a04b450a8093194232fc5a1826e8f5b09fc087837718e2322406d8513025a2b3c559479583ee02a23c6c32909661e545eb45d9864a0384666850105ca02a412981f7055e2062280c3250152043c12980e1065209f43c681f70f5a33340f585d91022140440b47ad815207dc194810f04fa1e3419280e1199a0f0441d884b103221442778c728f2b12843e646c387862e122d2c2a90df2308a157c9d501c233341e083ef09de0a342fb85d90b4a15a411b82350fd604e402484d3079e040c05280bd03ea184459e859d0ab6114415785ec87972e3414185ca864b0c9405486c303ee1eb408783c10f2a13bc1e580e1175e028c0f185690ad62e342a880f90182033c5f143cb90620f2c41b479581c20f04436886709be2fa43ca47ad9192234443484df0fda32ac313432581521b0c3d683c706520c94466810f0a1e0ddc6388c8918f2036c15b8513025a022c0708b3f092215a42e88baf0672128441b4b3f90da203c25081e319162b3e650820504e123360708869092215a46544325821e143c1bb83e5056a0b2463583c709ee0a6c192852d194e09bc24a83268f77152c06145df83c6177a3d6c7ad01521b0c0fb8329021e1e341e087bb1162218c27788b707970f9c25084df177a13f45b580cf0c5204b42e7808b07951eee070850107822fd443347ad865202a408786c30f1a07dc46488b3078221a42778c7311a11e3606d812d0f030f0c60e86348d8709f4054456f86de0b6c1e38c071429140615c878085d717cc5da850117860baa054c0e1015215bc36187868bb303842ec4787999a20aa361c0e1191a33340f588508d7b07ac3dd456f8ade02a22eec281078e2f3c09482df01e2330a2b7cca301c2333464e856e8bb313bc14685f70b9716cc154456f81c2333465183c1104e2fa43c643d780ca029416b85db0c210f4665181f981c2333441340a981c207e4446810711a202a444680e107a2041c46683d7116e23443d88bf308da07a42ad8561016e185c09984cf013a12dc5a044ed96ae03021ebc0e105721e0446843d181c2041c36186c506ee31c41e184d90ade21b41e882c9064a2344054c8c7014a04cc2b585dd015220da1e8c3c3116e019c3d841f981c20f041e881f907ae221c44484df17d21e621ebc3eb01c2041c282839909da0dd426f8b750ace28740998295013a20bc1f58b3f062e0f5c250883289db03842e58569171a2fcc3d541f987d60f0427688871102137c03282b903f211ac44445cb96a62872276c0e1078213b426f88b111921576032846b01fa2eec5df856089db03841e084ed16ea159c2ae8a1d01fa0a5466c44ed91621704464439987de0e621e8cc89056e0ac463884d907d60f042e585d9111212841ac888509da2dac27e83d10c52173c19a45d981c222042e088888b9731c464482b7056213641e1837707d603841e083ef020e14142b785cb0942176416486bd10d20c9446183998632029464d8133073217ae29f85668bb30f0c45980670f59172e1f580e10a2e18e432080b70b5604cc07e80b90b950c9627b85eb05b60dbc07885fd168e0c941f2852106c513b61b782db05921a541bb84ed09de2d2c42a80f10bfa))) (q (q (ReplayFast.packedGroup 6 0x181605d89d28c0327844f2825913d117de0a684530c01172e07183808a0302745fc44918bee16ca1d3c6f917350e0603283bf0b9603f21abc06508d62e5c3178631169a16ac17841438f9a050c66983908287050c3eb871d10ba18d20a1c1430292202c0898c211011050e38e839101c233343e6411381d21fd407481130e2603841c881eb174a0e52089c0e902861fcc08984bb0729050e07481430fe20db41d383f70a520ea4598411381d20e440a187f103d60d5c08987d9072a0a1c280411382262cd4287829d075e03b41f286670289050e07487f709420ca4259839103d62f5a074c14301d10c6604e8283179d050e2b984b3078e31d41c881eb0ce2050c337839110020c643eb8ba90e3a02a44054319863207ac15485af0b6216cc31285cf0e3a04244058b8d0be6038c24887ed184620140678381070618140934143878e15cc338839105061f4440580a90e3a04245d48bcf02861f5c1d783b3050a1f94287808317b51f461e385730ce20e440f584b30cdd19c61c881eb0ffe1ff4175871517521f44338828b072919c627780e3078213f415484df0b6612443fc466f89422f5a074c5730ff603a45d487190152201a074c5730ff6075440380a90e32201c27788070ce219bc1c8880901d2200c31584df173e033c314869f141e21b43f045db877e2e3a16bc0a505ae03842ed8b9a827703840518ad902752b9638c871b08d61c4a56fc44917f92b665ab8b2494cb2b7c0c58ad8940b29940c58a7c91770624532487f820e303a43ec23b189521ee0718b9a8f07038c3c147bb814a2d0c3dd486980c6041c40b485d853e1c72309c3470c2520661da824308c5203e2288473186e2d620fec25303f914062808a968f9717c423947c9809a01a23e2c0c718c11f0e172806a8abb03841e0855c8bef13bc2fb479780ca11ac15485b3176a2e34178c2f11735150e1dc84df0f12150c66b473b81c612422e3c5c700d600bc093468d8c8a0ed2345c511002a006405940f58df203d21e5c36d069d07560ea887e873f019406241d58f2e21a43e1827303ca018c0ea885d10d21a2c34687c50e76052434f80cf073e0f2c07a45cb971a172a3e2c86901c22e9440c47c390d207940ea885d04fa094457541d583aa052439d8ca310d1075643e88690f8621ec26f886d0c8616e40ea88688f8721a4175873b0d161a34074c10901b604a4140812701d20ddc1e18c89096a30741a38523169d07560ea881884df044c287829d04dd0006229848503ae00023e0cae505d228123dfc43b095d1c8613a87e28e3f0a2c396470b802619a600b80b28ccf0c8405945dd900e0bac38c45b791761d6405488ce8a8f28a405c89e289bb177426d8731050e1c7a26dc28505161c8225cc54701210c9e19383e4804310dc0104293903e1c8c149880e893f11ac57d43958f960e54334866702920e4438587cd0f92328c0f587c1027207dc3df43958f96127c2b987c30f9a0e441ca87c700cf0f0c0338564872b127c2b987c30f9211ac26f83e9072a18a45a28a0f0f16287c067869f0f81127e3e687c50721121e58c8b15098a2c5a1aec2d7014a0d72203c13f01690e7e08980d7073e04aa1d1c0d7073d075613a8287054904e607083c107de0a342778b7f0f0e13f42d785b30b6e0f3c1e983d5020617dc26e84db016e16841d18407027208dc25c849f03aa121a5fcc36d16dd06f60df821b03792fd60a4829897d30a7c31ac0ef1789180e29d85908b2b180c31a42a385462ab21fcc3f9080216540b14a8d86f20dec1ec83db18d12a2e5b885f482eb08e40ba4a81946e2adc12a825f15150f462c68b630b320f4251bc25504b22a320ecc1d915422a0452441d9946e074c0ec8a70946f28ec0e88a368b87003c2e14305860a11ea2c1c4d303e505c62c18593000305c4000819897370efc5cd4be3809630625e4c0d7012e04b256bc1e503d220ca534cbc914d114062948aa0873f04846004397810206a21b3c50f0a010bc61cb839f05e109b610d826c85c704245ba41cf86c60d9c17180ae809301240e7817095a32b4456b818515992f3e084814497932a4c0c58ab0965b0a2c5964bc789ee14b25e2c14916612f0e11d81728f130a143c447c58f8a1f2425984a103d62a7a09bc107051204da5a1c5d7016e2d0a1dbc013002e02ba1c3c3b7070d126624c8bc897830f045f442e781c60b9a5dfc3b917f103de1dd80f6955f0fac55749d593aa0d3a1acc09f06b12ef6146828f103509fe087827f15952eee51280bf14a50c562878b7506a20d3c22283149307260c1f24ba7802a006415980af06c918962eb80b7014a04e409b839f0c492e4e0708138970f0e0c57c409b8072026a232c29510a909ae287810f04de09ac23283ad17b5294614781df014629421ebc4d907ad2dfe14682a881130c840444b7586f22fea5a9cb53025917a60878125013217a25b7c31d06cd177614485dc96d709cc09643d7856e0f5a5a9c3e102360d4a5a1c0a5178d03ae06980ea9683028c59248cd919a04b218ac425062a2e4a59fc0db0a890e261c28389056e033c59eccd1069d2cee2228b8a9627043c635438b807e0e2a305c2790a62182a2eec28d0bb92b3e0c18046957f05640ab8268956711142218b6e93ab111425848cd87c22f045a3481781c22cec099455980ae15620fdc4e703f5) (ReplayFast.packedGroup 6 0x2f4448843f998ba257c1fc852912c50fe624286a30992113c2c985ad097905be0b9825f04a60fe44a8895712b2249c4ad8213018e25940b7893f054204fc1ffc0bb122105be0e28075045a160c29c85810b1e31443518c3312c2258c1ff8bb902de100e0c2895e87f305cc12f83f9042225ac03a84030d46163429a86810dbe00cc64180bb1231100e4dc8529135d0fe603a896913420fe4351852913550fe60e2899f0b1a164c29a85ad0a5226ac24284530d0212f436f84c9098e269c4d481b518b507be05d891682e701d40b981ef07f2100c497899f12d208740e284011359100e1088217126225ac4dd81c508031f14254819487f325444ab8959124e0714109819512ca0f462c685990f8907be03a815b004a0f4406381ef125d05ce03a817307f224bc4ab8023018e0f421fcc17300ea07bc01180c707a20fe44ac858d042616643e2896487f306cc4888b2b0d46258a1e8c3f907a2066a0f7c0751262249c1098025127a10dc0b1857116e21b2c351893a82e705cc4978211126105ce03a814f0046031c0f7859d0a72163c0cd81950806071c29d804302e61004108823b135d100629c858f0d461b6c4d541ef818e008c03a814f03ea07bc202840103361634299822d008605ca36fc8ff0422240236dc14f0b3a14e42c7819b032a100c0e281c70a76010c61f852912d91b6605d890e8d972dc42c5819b032a06cc20081c503e207d411680c7121e2f4449446af92d625e410e89508c1b0dec1bb843d09d511e604582b707b20d4c1bb83830d5e1fe2157c08b056e0f641a98377120a19cc47b421b843602fc47f421b81160f7410d82af02a6183432f821b086a0ab433c8075029e1b2c4c589811256261c242820b061225f423c825909a611345c0819a8d971b2c36c820b125d1b6633c807518821a8c2c68593090a053c36c84d3131d1b662fd85f7089a25c418484788d97054c32f89aa8d47072c61e460d843619e44d4899f09060ccc21a802700ea1454306421b98b6086c0da86a3070624ba351c08b056e0f641a9867900ea0ddc35787b511721a8c495893903b6079c5ad46af866626a2351c3770f6a05e445c85bd16e225fc4d481db18a11a4604586628d1f0844096404988a20122343c03516751a16172806e88f310ec23c468183a22b3a33cc67912f5197e22b865e8cf30fd44a1467387060ccc3fc46658476310a331c3dd0259197e1bd837908762fb232ec489098519661408c5e8caf00bc1bc837d00f21faa32acb5717ed194e1bb83e48033005400c80ae8afb334c41e4047890a075c023857d03311936051889c8c8f191c35f81e30ce5191e0f581df0cf10a4e26e82928bdb078c2f640dd87d203722cac3c11819155e1e1859489b70a3426d4095803202521cdc2b50aad06de0db8c2a810f021c1cd463994060032297c7e7082614ba31ac495199518a61e08c0e8bdb029c64f40dd877203722efc0a70bbd025600b80948aaf2e9c006439381b60e4a238c1c900ee314220bc471082e2b42238ca651599105e0be818115dd10361d7814086bb2b0c1ae84c709922b021aeca9f098a2a72192c75d0eae137c3ad42e3881a11c216cc1cb090a09640cb40b1966a0ecc5c4400d8cce0034171813105b218d400c801501621a6409882eb07ea0d7419242e385b2003433383c1082e04240a482e30a0618b435786890d021a9c2778beb07d2137c5cf80cf144618a226bcb27043227da258c4ef01c617b200dc01b0d95105e00686670c990d7615882b5083a103c1a6834f013212c2192c40f083a12bc35086af0c9a1aa405284a114b10b6600686670d5901ae37184df0de5006e26f86d0801b0c940358417001a0ac415983c700362ce402e83f50619006e2b980a90ca21b4a006c00d064a01ac00d86570ae6195432e841d0842103c344866309d612bc32c84df1591006e03583c705620acc1fa8cc50615003620b8635001a029409b80b70b5e006c0ea87890de5006e0528137016e16bc08382890aae07ac13a8b7f0d2100360358417001a006c00c801505b2075432381490ae607ac3438c990d210b66192806b082e0ac427782d90cba05242b986d30de632241f5835d0dc50b6620b806b064a0a1428e85b30be62e3415882b3078e27ec26b82d88a3b07ac154435d86ba212a26bc05d09ad0d761248b9e864b105c03586350d461b9437b83e9064a18e432180b70b7201c432f81490cae1e2434743258dee09d428282b1056a147424e835d064a0dc41a6435d829215cc3758b690da901ae20b806b06b919460f587ac86bb1b3c1e086890da21b2c65184df10da194c31f8149175217cc66b868480d7105c00c801500d60b8c05981490a462f3a035c00d002a01ac23a86350842103c34486f109d60d7432f86630cba1964032846b09be28821aec0710ad61544070810705120194052835d16722edc06184c90dd50c9636a86f7064a197a20bc66500c61b0400a800d00d2194420b840f02922ea435f847704a211b450846518cca1b0431a8651014a1ae61e088688d470f1456e468b89be1aea344c3c315b919c655b8a37155119be0838bdc8caf03bc34546358db61ae4158866f0cae199c35181490dbe2ea434484ef191218d2337c6b90dbe328c35186678a1e043c5ba46358db218c65cf84df0c52283c436462f890630ca312c3c70e75)) (q (ReplayFast.packedGroup 6 0xa1c3a7402593aa12ca001c0030d220a042b24009927227441c189c08007000c33c808b07ba00240c18025022e06bc5b58028822f0094004818302fa000c33c8377124e058c4ab88fb186225740e58959042606c44b2838303d2200a012c009030605f4012808b07ba0ddc0b7892702c6255c4b188fb12c230c44ae84310666045c3048b6702f205ac4b2416f81160f745b58009030a060c0a68025000619e404586df02de24c44cf89b7137226d410082170902114c0ba8991137626c4269842f07060ab42e28203057d05be0d5821118b6269a014cc2d0dbd00260b7802901160f641bb800902e62f2c5b9817506a225cc17f818f11f905ce014800912ea05bc0ad8929004a25dc04583dd12de10c419981170c122d9c0bc8b6b0d5d00260b780030cf2022c24781af088e2ddc0048545034d05be0148951031606244b988fd197625c20b5c2130259045e263848106661292014c025000619e41bb8029004605bc34881170ac6116c0b581730312072462a8c31045a07bc0e981b483df26a44e081ff042610e44cc861913a1074e1bb8c31086616ec26384810af215042528333197626fa0e4c0bb11e905ce2b183fe82d7055c1bd837902d5045e0b786910052000c33c8281022e14bc1ff41178046062c4d381ff0426265c08b89cf018e15c42c58583017608b4624892082df05bc62281cb000619e40b78173038e0724480890703562d9415789028393072c0e380030cf205bc0b98029031e07240d5821116ca26b423c89a28393008c04589b71376267c4da82010ac605d44c88919136205440638073008a0ab41c184970b7a0afa0e3c21d042e267a0cfc515139d05d61ec837717962dcc17e835082e7055c1bd8379091e111c212416f81160f7422d816f031e1a3c4d3416f81160f740b78b6b0dbd05be20480030cf2022c1ee803316ee06ac0964029804a000c33c815706f20df449d816f02b605d4204845b126e063c497817311ee085c108892d0066013c49e893102a2134c5bb801d035e020449c890f0a2a074c33e802882eb000c33c816f02b6009449d815706f60de462288f7031e24bc0b98937042e08444968563088224f4498890f084a074c24789390a2a050c0cf8c5d10560954499416f924e062c49b85630db105ae2478ba2804b009436c81c9004a249c001867916661e4413d893104a607cc595892902fa05742ba85310c1e00942948932804b000c33c808b004a15143c8416382fa100a012c1cb004901260c28048804b07240f9802503de0ffc0be815d0ae2162c05d891903fe084c48a8925018e160c11785291235009601281c9000619e4045816304f605ac05d891282d711840e385be82c7055c4cf896b038611840b78175045100960e481f3000619e40128163041225aa0b1c16b03fe084c104897912ce254421b820702c508262308b5d038f003c0bb416b92d2071c10440258392000c33c816b0436267c0e380250c1a089a10dc15701160f641bb856502fa060c0c2895912be23ec109865f186225944b083530ce62572103c5710b161f141298c288393072410886908393000c33c8157092a086c49789a7039226840e5899f0356081c10e8b330412263c4d6891712d2031c11781850092165c2c141c9800619e404583dd025a06ac0e4421b86f60de422b8441084908261d683af0af6092c0e4c2631851071e1328c28804b105c2b240038006022c1ee8025025a081c0ff895682e7249c100892e822f045c0b18437139d0096001815902e6009434881ff1352197c32c89a6804b0094001807501160f7421981630ae22dc43178c51038e04b40ff81c883e700940118926839325a412289a08007000c4a383f5132905ce00181730d22081c108898e82e705cc001808b07ba07cc0e4812c83e701d44cd896712aa1a8c0be8232839307fc4ab8025039215c40ae817d12d1072603a8b710d4626aa0b9c1c90396000c03a802302e607cc100820503fe26e44ac89bb0d4610dc62b41f38006072c011817303e6267c10489ac83e7000c0e5802302e605540c9837b06f20ddc0f9822b040e26d422d844104362a3421289b1179612ac5b2422b8006072c26c802302e60f6c1d6822b0a5a09161bd837d04c209120f9c02302e601d44cf8207135610a4351858d16c6058c4ab417380ea266c4c886a30b1a2d8c4c78211042625540b9899c8397022c1ee8b6a8393000c03a892d127624bc3518201040a1634493893d16c631320b9c43702c5000e04583dd16d601d40b9825f000600940e489311266072c109893d086e058c2b88b710d4614a449d41cb925e0726001802500ea053c06381c90d4616342c88b630b3205740b1818b02fa0fec1fe843703e614ec116804307f2072c4b48c59134d072e10981ca87f325ac62c89b48397273c62c8978839305cc0e4894d07ea271a0e4c25f0a52252c1fa89bc836b02ec491416f86f60de45f7400380ea053c0b781c903961214351858d0b22164c2a083f9125e267c01180c7043a26b41bb800313462f2c5b28329036a26a421784c709490fe603a8193029e022c1bb8211042e24c44dd8023018e000c4d88bcb16ca06fc1a289b28007134c2cc82ad086a14ec2fd844d0005072e0b9825f039608444d7887d1371072e4d58b2b03dd07260b7817304be01d44ab895b04760fe40e581c912c6) (q (ReplayFast.packedGroup 6 0xb0464443bf893a128438a82c1077e187a248c395072111e625a802501b6322409783470f010e566698394877f04841aa424b8722050c01284910fbe09d423c871702920424089812917520efc067824b0fa51246058871708f3038466687c6816300940a4829d0161090623c85f880b30164120435795f60d5c57e447989922ca21dbca55017628ca18fc31f06a10916549818f13cd087612281c283f7142c0fd4019876e006410e447391462e4a220c4f317e50e1626f83e9168a283c3c583850a2e033c15b849d16a510ce32a8bae87db018c3844341868206a21c0c3ef070228720c6c5850ac106260c6818913ba063c53643d594ba0614530418b87aa04140818537086506260c6818b031227ba1cec1e903c61e3a1abc4c515fd088e0ac841102a6108c2758222850312641f2427d86ee285a112c251044902c605883ed04dd09ce0128aba849300945844011804a0042114c025045108960128224844700941114221804a088211fc0e3092108460128c9082eb0ccc0ba4207804a323a092c3831531048e2c38632823b137c1f48b9f0492306a07ec065077e0e641ab846b040e16ca028c05116910096012879481d319bc5ab89da804b110401280e903d611cc091805d04e60a0413e823f03d603f41cc85b10b66283c2f98b8d0c220e842798b9f09b231c40418aaf0e91009607481eb08e609cc140827d004a08fc1cc85b3176a2e342298112804b09f414080e903d611cc091805d04e60fd4092811d004a0e7411f81eb01fa0e642d785b30b6a175c2f98b8d0aa2185c30883a109e62e7c26c8c710ee20844394439d83d60e7445581350efd0e760f580fd07321dd42d785b50bae154430b839c88e70524091801505ca0a0408942c986e20b22026cc8916c201340288b4a802b042423980150b8d11ce08485c70b86001c009804b0805118e1e088590c6219041d08be6885b028c51d4361964e155c17b83608247048c3ca43fb87f610ca0c6c9e3153a063453341ef93ce07bc51540fb88d6019407d8b9687db2ccc216435394360e62093c4df0105048e22080e9024e0fd41f98123023a0524092827d050209cc0f58465047e0e642d785b10b6602dc2eb8a0f0be60d4c09a8b6910b21c4c38a861f0e2d0d4e0a4870f0fb202a407083530fb600941f687dc847f1f8c09a871a824f049c084862d01d20a04139811305ca0e6411f85b308d62e3443d87d4824f03a4220827d050209cc0f581270ae6044c231813515ca08fa231c70f05d61f8a093c2810966049c4f880650225049e250871505d61ff2074c27d050209cc07481490e322e843f040e9888209f41408463021218b40ea80e9024e036c6448891096903a6084862d03aa09f414080e9024f201c3f08543100503a614080e9024d118e14085dc804b0c7411580250912118c31b446580ca2822231c3ab173108fe032847b13dd05ae11f816a88af1854268445388d60194178439d84221cba1a9c2d5073a0d4c189413581c204d2227c9e315320ba454e44418502050a093c0db0f02049a21bc149178a0ea41fb443387d2146a07ec3c101c203f2121c1af16c903360498b4702420332120c24104851066220845b08ed0c1e1838a9486bf115c1af4417809a17fa20ac64d0e5d07760ee8ad6880b11042bf44038c8a1442183c307147d0ffe090878086e726ec4d88383126100065b88000860f02f44f4406d809e00bc03642f985ca0dca0e8c1d118750b3e17282ce857700cc627424384860ed2036c7c900da0be4183881882e3071422884730be205c2013c02709720aea15fc2bf03be07ac3c9435f86be124a1fec02f19050e9e1d380a3188d0e9e3aa80a70e450a9607183a7054904d60838134810b123c24c808503510fee26f8ca487f32abc602807087bf1d4c250875c8703041c2f5434189320d02176c065077e2ed45c682ec86f3221c44584df11190d6e1ab83a10b810bb617685da86a7119c643426384c61cfa19cc28b05a713bc27e41e783ce14645f242bf83b62b5a157c28117910aae02a8bc2812b003c04a42938076184a09ccca302710a461e084b084f707ac3cb426593ae151c05e8604844f07ac113426385161cba09ac289026909861bb8ab316f9097e1df81b084970a140d84245895627fa0a3c3dd028d08de1fa8ae084670db45cc422f895a30e2115c36d0fd1061e5388a9d030e278a113c1df0e5508765ef80b48427303437c8b2c8363157c606416d83be0f0414580e309de172c15481b109fa16bc2d985a10be62e3411b8c87181a1e0c0b6842904261f1210dc3a5142d084e3e5859e842312ec05384cd06b6030424e85d4841311b45f983a1190d081e1ce8b9c83ff106420f84c283e70f7c1a741ef817e2a4a041c8b903de1da4084884103be020c44d828702922ea4473887711ca038c3c483810b6616d446a8b8d0aa231d42ca88e3019e029c5ca8126810707bc3b4829d0a1e04240a48bc501622f3c1d7808283df334c42041d385660ad41b1800c83970ae419c41c9817a2eea0dac4090829058e3388a8102c6095c54341b183be06ae1458706834f033c2ca4175886205d416984a682f31374149817905220a5c3a0417988ca1cca07ec2ab01f905d62188027057505ce54d89ed017e28b20b7c07502fe011a0b5c23d0769058e5408aa6822f01542314029851e) (ReplayFast.packedGroup 6 0x1141d583a518c60aec1884045804a0114023c3db07ba064c1388377133e25fc4d689a7131e25a412c81850f3a1e8c26f87a0808b064c0de865f121625fc4d189ad131e25a44d58075055a10d426984850bee164c3514039921625fc4b488ff135601d40c180468013013c2cd40038012085c4bf8009042e083401282e5000600e433c84a7008a0c2410b89a4808b06dc02281530cae016c0248993132e26644b3842b0906132c0b8404987560eb41d783a518f609640d9858d0a6a269c024896880b7054c019837d096101164da89b70996109c2418171057625aa01cc02507ba026c09640038006002410b80390136242a01cc009038e002410b8003121619e40b283db07ba0024106802504e2085c1be803900aa23fc4b4898f0306096403b4039874a0eac188815302ca024c20c805a80130024253809b131a00940db89d113860ab449e802b0072067c4838045040226b2022c67913760f741ed837d04e2267412c80c7008a249402a8979030601de3cc81eb0f3d01160a7807708e20114301419f8012129c04d8679131a00940db82e502a6195c4e48309139e0aec0cf4009801200941ee898707ea04a2004c4a7013619e401c802502a600244d881b7138210bc28a84ab166e181c5b8847106e62472255c1eb03d21ec21b9c37d0cae015448184b312dd0026012800906e612aa004c435094e026c33c803902a606dc25580090706145424184b90cae243c23885930a82128c2658935061224da25cc37d11ee02f44878055125212ce0c186bd0f61026e1a6809a8963013c256c093003912ae1bb84a9895207940f488c889531eac0f587b8894f0094331440f804a04b20cfc9c313a210c44e884cb124a120c1ee84710b261504251840f033e0614407434d86e20f641a681b7069d129620b8068807b00f401c812e80b70ebc1d5837d00b504ae097812b0062093a24cc2b301310e1e1588bb30039021e0438c1f03750a9614282a483970e1c2e981ca81eb03d415441a3834606ea248c02d111d01560aa805488eb056426a811482e306140b840cd812e0332056c0ad084110de08481490225105620a864d18d9016e02d801c885b1e6c3d982750f49103e4ba89790a2a25aa0cfc3db07b2103c0cf89b4876f0edc57644259536290c05e89ec803f072400f41df83be10b2210c0d701a60072075c0eb04a1006e06980d7003510764ef89e302fa277202ac07900aa0072207c9cd07c9014602580508813276c2a580b70bae2f32201c03105610f2606c837701aa0d5e19e805706910a0614e8523050107260e48bbb017228c2120c2b5028108761ab8241099617e210dc21b0791019e10e806687971c4403340cd819a019a117c22f00cd0abe15780668773205403341bd837a019a13fc27f00cd0e8e640806687372b2c03343958956019a0b2c16500cd025e04b8066835f06bc03340938126019a0e1c1c300cd0e46256806682cf059c03341b98372019a0cec19d00cd0b26012812880032e0c000400d801a0b22066c00d01990d4e00688cc86930034346433d801a100a117c00d045d0ad60068644856700341d142b1801a17f214dc00d17bd035600680d484df0034278426b801a143212bc00d16d9093e0068b46822b0034212401d801a0072029c00d075e014c08a8b51003903be33f84f702aa056414f80ef049d08ce2878b1283a7107c20883f7069212ba0e0c33d00cd06ee0dd806682f700340bd800f00aa100a093cc7f00cd02660128149182901ae2048c24803700340ab8c0280330264033400d8d120034033840f083a12bc04c81c0801b003400c847506de0e6c0e98529086d006600c8639004a108420784eb001a15bc093806b0d9a1b3c36884a10036199c58f82750d3901ae31c81270562199c03586f70dce1bcc23582b904d62c8a035c019004a0ac4119827500d6128458d8b1105721b92035c0250842103c27582b10dc601ac2ec42338d521ab427c86a6824f103c006856f0032009421084eb0dae049c36a86d30d8e11ac58e82750cce1a8200cc6c500321a2c3604019804a108420784eb001a0acc14d80190c72070411980ff0a52191c1378af315ee2b8c12b869885371adc2078329001a0a6c662856e85371b0435d86b309f21afa093c1270da901ae03586ea84d70fd455e425f821205241184019801a1084159840f046600645a4424b80ca028c1478472837f00940df4231804a04aa0dfc1bf00cd070600682b1056a0f2a0a8c1c100cd0536142851c828705340a882308227009463b40b1804a32da033c1430226019c012862b019e092c058810f053609ac09640b1872202c40a1825f0e32328c3f0425f8286044c033839101620e54387827506a62162125c1430226019c1c880b10496097c1dc870d0a861c3a1dccca30cd619b43e781eb0271092e0a1806709be1c640ea828d177e1fb41258627017a02dc5c9425f8286044c03383910c56033c012810f025a0ee426f80b109221c3427781eb09fa0a0c1354113872202c41ca871a8163050c01280b1021205245d481130252033c24c87e30faa1c84142825e8933050c033878b1822179c3e784978c7e21621dfc025025d04d613a81348673137c19c424b82860f0403384df05a5019e1258067022605241c884910e3207ac03381130e26050c1fa83bf092e12cc5eb44978e26))))) (q (q (q (ReplayFast.packedGroup 6 0xf61fb823107ba070401e824f082e012c02783bf042a043c105825f00de0dbc5d88271048e0e9c0bc8a4083df0efc10a81ee839b11440c081cc84d30f8c16440d9896a03620afc15f0921090e0b38cb5037108ce50a801484370b6c00a41fb878e00520f3c0990292097c1bb83c30a46149c03d83c883bf10bc28a860b0945073e12f822b0169068e12981a280ef01dc1a581c080070ddc0018b7283670c3c00a419b8822054c21184eb033506c61fa81de834f15cc00a41358c3e0052097c31d02532f6400a40fd88d607ac1de806501fa0d6c28a851e802b005446e83c1039e04a444a813503aa0a1409787630132033c0d888de826b00540978be90ec504be00a88df039e04a465188948253014c00a81cf0ec6334c41d4053853a09a4022401583ce073c00a847103f604d40298283053a1c943b284ef07822cb427e812f0b6613640f68b8d034e0892029c1e7039e06cc00a81fb025207b402287250eca13bc0974015802a07ec3a181cf0132225c44c80db00a506ce00a82330d3500560f383150132033c12981cf002a09d410d883f165a00e637c8594802b005418a825f013211c4049810904a6090c0d98341042a06ea00ac039062a052400a825f013200dc1298135196632c40db80d508e205ec2e48251085a06ca01cc039062b073c0fd81eb03ce0a143b283c1029a0b4c2d884d9141e31c43b388590ec1079e09a81fb039e21cc0f3887485470a3c5f841fb862a073c09a825303f6334c151851d047e2042151c1cf19a604d4146881083f715f40e74135839e07ec09a8ca3054604d61fd8149026a073c0fd8343073216cc2f98b8d04121c021fdc1fb026a2ea41a181f70e86141423c83fb0ec109ce25082728687073c13a8342826b04d45f48764826b073c0fd81f7112e10ac09a447183d6073a215c1e110790a8e0fb82a310410c560e782a30ca22082151ccd3039d07ee151876703f62ea2151c1cf19a620fa10dc1cf11c209d444b41fb82921d9a0e7c1cf115a11c43a880a91169073e215831d06da11c43a880e10d6220b405181cf195a2ebc0998b931102218c08082830a1e1e3410d84bf098217a418a41cf916e22d41e0842b06da11c435885670ad22d1400c822b07220a8c45883c30e76218c18e80db03f6025414d81ce85470fa426f82a2885722dc2388751085611f444088b5014a1ae43d2447d916a10ac2388751116609fc41680cf09762d0c2f1878b01b622c2238c14908f222c445a8099019e2ea44318c11116d0ffe04b84ac868707dc3a141e783ce014c3b083c10ec60d0c39a81f70e8609d428283fb88fa0fea1a1c4df19ae18cc2dc8b2d0e49014e04c80cf04be00dc0a48ba9068621c4341878b00a6179c24b885686870264067825f006e05241e08c110d9212640298283112606c613a81b083cf079c087850f0ca6036c0878545164e0b241a183fe83cf10dc3a1843701b61b0c26c82750ec6079c380442b91b62364215875f013205240678ba910de304406d88d6885722bc6698838824b2a8c0928a5e884f00bc0198166883303845cd43db87c2103a1e5c3e304610ee62498150804b009459e40d5804a0352024c0250091016e012805a80ef009403b4085804a0212023c025008d04ae012812a810f0094043403d804a00f21cdc0250735049e01281268467009411943ad804a305a0e0c0250381019e01280668717009465c4385804a0e121c4c02507950d4e012835286cf00941b34373804a0ee21a6c02516bd058e0128162866700943004307804a121a16cc025198d0a8e012838884e300941514269804a2afa0d1c025034506e601281b8812b009404a4257804a095a126c025161d05460128150837700940dd4243804a2602114c02515e1087e0128a7683e3009454a41db804a27a20e3c0251559070e0128270837b009413441b3804a2baa0d5c7c115cd067e1908cc8833705641144193804a04241dc418d804a284a0b8c025060d059e01281c282cb0b941c5412f81c607840d5412d804a2ae2094c0250dd90026017807900110356208841f095e01da024c12701aa012206ccbcb0ae62dca064ca4514921314523409b831a0642044c283178e05e2042c1b9010a070a03bc15302ae06ea02dc00701b20122029c05301922cd2029c50f053a2cd40298bce809304bc0948c1d049d011e0d18495091206ea022c49904bd00e600c825e8013012c00e40038012009402480028013000c02083771796054c01280090342090c33c80390606011410f820b008e0f741be804f003a320c044403980060024121867906ee2f2c0a9837b045e0d140d083ab074a0c4c32f845b00710116001802506ee0112024c37717960f7410a839a808b2f2c1ee839a80130ddc0018bcb07b200641b8835080070d340128003042a087c1058009133e25fc4d189ad131e14540228679034a242c19988bf03ca1eda022c3dd07b6064c12c8271111a1e8c13c81db1516169a004c003042a0024024867880130eb41d78003042a082c022824d045a059c10f8025069a054c02d899f135a26a44c784d304b200240f8865f0a7226ac2c782d880b726344c0897d1312134c12c81b703e2242429c80750b1e066c23f84ae808b000c10a805b0cf201140db89a880b7000c10a8049835e26a2004c3ab074a0024188404582a6000c10a821f0416) (ReplayFast.packedGroup 6 0xeec109405180ce017a008c051001200444554051801200440288be9114202a43a7405180122fa402f8051035a1d3a02fc88d00be0044004405f90aa222c03081fb1116039c3a083ef0152220c18a888d01ba017c09a888681cf13bc34a809900e222340678c09110d01860048c2110a90046008805101ee041400880a90201004607b80ef0e9a004407386fc80a303dc07780510c961d3400881eb003203f404a840f07c2042c007846b00ca134407c861a801f07ec18a834f001e0b1400e405181ee018417581eb01c21aac0d38065081222941b689ed003201440954011894203dc07780110e8a0416669882281fb033c31580db0e91004600c80f701de03f417583bf019e18ac00840fd81ee006424e80ef00c208ac3a380fd062a2f4c1aa839b0582033c315874881cf07ac073846d08ad040607b806799a620a2030c0e101ee07ac03080650aba1024452836d063a00643f4834f088a019c1cd810110520a3c09d4067856e01940678119007e0bb4168854f04fa030c290850080c307ec18a8061019e048408c8067023a036c082411d869e0f644fe811d09ee0bf420183b4823b27f40bd842080cf018406782c1007e0b0c007810500ce0eac0b6826b033e1082082c6a50c561aaa033c0f703d603bc033832106a2261c1f285030a16148c05c849d016a294441482ef104902e614d836280cf13dc1c3400f89ee003c078817b076a000c033406189ee0254030819b0032103c253802502160b1400e82b1017103de077888b0e820384054888300be03dc0fd806106f22f043cc40f78782019423582d7110a0db400c8025056e207c1798bad16810186160838e80bf033c06d80e111161a4c34b888706f20fa43c580f70bc6179c032806100be02dc31f818b01c22f740998885013a086c5a440ef845a03bc14f804482070c7402640f98b56173417840dd89be0dd427787ed165e0374313805d05ce0adc14882d505f9039e2f98b8d041102e60bd83b480f70064167405582da0bfa002c28d03d60aa42d780b7172602842d081430b662e342d885cf01c6333411f8787020a040c1e983cd0202172c098822d00aa1e1407a83bb00c202e4002889f00320c541508a34800b0cec19b8431055a001202ac0cf0592103c045839b113e2ffc19b82ad005614cc2d48279040d008610d8368802302c43a4400d802a31f417e4009801a026406780e700121ba4370862b0ddd0026006809901a6047407c825f006e0524008821500f60024049833c80130524022809904be00dc03c8055001214a400e81b511f2010c49f894d1282253c03180210ae22e0c0e8894480f7003404c80d304be052408483a907e207ec0a08065001227b2008c00d0132034c08e825f0292042403d83a907e207ec0a080650012004203dc00d008a026406980f904be00dc0a489490a4601ec0dac357003904760068099041e086412f80370292042407380530c5a088c0da80451292071c55285290502047455a8a8914ea09640eb882681f300341d985271789039e21b800c80e3079c022404d84360d92006c00d052e0c0c0ea828d01f2013447988a9078221fc067828d01ce13bc03885690b4608d40f685f30fda136411240f9852e013418488e9061623cc1e0800d052e0c0c0ea828d01ce0fbc07c86290ab60f3c05b829117260b5404e80a5169223ba184c297009a23cc054800c852f16dc18181d5119e23440068833052e0c245d788890ad22e342ca830b819e09fa184c4ef143a15a42f98b8d083207ec3f78b9f11910c0e181830903ee2222184c00d0606233c07083c111a214142db8309118619bc16b85670ad207ec18a8b8d07ee03e40678019070a009416088c8861316dc4688505001a041c46783c106da0c7441980a3195a0a5440b8567003221fc032834f019e0b041df838511910c0e026800d19a62142172c03b0621016e005805a85970b9416542d185ca0b42166c2e505990c06172847a802b0c4c00a42ff8616005217ec30d00290bee17e801485ef0bfc00a42c185820052162c2c500290bd617b801485bf0bd400a42c7858e0052161c2c300290b761818014854b0c2400a422785f600520fcc3010029076e1e2801482f70b7c00a416d85ba005208ec15502f5013602681f7009a043c129800d03aa0a3408e8cd306b608fc5bf839b0032033c6088b3f095104760068cd3109d013600681f919460036006816d0e9500360268759001a07543bd84ef0efa0a943c4811d002a16cc312877682db1d643bd800d068e0752026c77d0eb21dec00681d504ea05b2006c77d0cb6013400a84f703b61ddc006876b07d61d640fb8c710e96136450f82270c85076e3ac877b0efa07dc3a5846300c61c12026c1db09ee0dbc026877683b71df43ac827503ee1d2a026c2e5009a01940c681da86df01943ac877d03ee1d2c231877a86b702a46698842844f16e4113434784a605b60b6872a868719741dc431586e20052113c72b050e089c154430f89ea0ed2142c30f002a0a145044311868e2e2a0a3c3af028d0ba61b7801485b70fd44ec418d87ea06320e1c10f03850a762108256850b2be41748afa84e307c40ed818f0259093e1888014848f07ac1ce420b83b6278419989ef13ea27c424184cb03bd07be0b38443048505e611883dd021e0f8c042803d83de00f4037c3c700dd)) (q (ReplayFast.packedGroup 6 0xba418a82fb0006021c1ae8167008e01ac08785210ca60b9202fc27504e5016e2918527064e107c1a44041952e27ac05e8a40807b06ec0d081b880771114088401f828e0ed409e83e4801f003c2228345059e0b2c1e183f500b5003e00781650892007c1fa83be803f00ec03d400f800631c4007815107ea049c1a683a30352102c168400f807600641664003801e2f2c2258041059e076c001815318de036c106803d186a0fd4058811300921a7c13481b7034a0f84002805f0ab2007a02fc26f0a4a126a01ec00f1796112c02082cf03b631bc106839301b6000c0a980d9007a017c00a83b102f6033412b405f80d2320c20b852500be06dc1db403d801e2f2c1c98589080a03f4004401f875a0ccc05e81711472096451e400f8082112c00f8101007a085408e82d104a200641cd80eb012a0f84007403d807a0c540d382c108960104080801f000a054c00c825f0156018c3d587b10dfe0eec282810701721ebc3d483850ace2f72031c1530082007c002803d0032112c08080ab04be0c54004815b00c6002405c810280c7018c0f4846d0782026c1d081228207018c0f4875b01d2231205cc103063a086c64180b905c6005204dc06303d211b404d8bf28157006412f8315024a04ac03180ab19060eda095c00903d600143d68708824b001413a8248807b0c0400f80050d0a00f40328009048e282a01ec0090d0a11bc23587bd0f5e006401e806504ea0632091c191024613fa03ec46f15f5007e03e850f0006006413f810f0462285c13683e5067e101c00f407d8d0a0bdc0208069000607e416e807d0a1e000c13f810f04da05a4295805e823b085c10a8b8481db06ac0d940ab940e014612380088037006c002805102ae2f14076819d0841006e0288bc501da006c129810900a204745e283b1075e02ac1b5834081572f141d780510a4218d2028c0510155035e00c84ae8157035c08e8bc50156070415a405182420acc0ac8050823b2f14076810904be048415986690289042e0ce8004820b2ba412a8af4820307ec1e182d081fb2c2c5868aec81f3296c52b84c514b103de174806081df07ec10d800c81a300c43e140c783d6078c41740bf985e105a007c00f026a066a048c253071102060dd834b037101f60bd8417002901d61c5800480c301643428b9080b307ec1fb402383860964002401d804601d400e8059030629ea02cc07500c201f410a8058803b01d4030807d042a007402cc05900cf1a7c002405980b201f403a806104020eb200ec07500c2008c0c1801d00ce29fa00ec023003a01d4030807d042a297402c8a6f043e12740df821704020a4c5418a7314f210bc28a838304b2134c2718b7b0f8901f603a80231526060c53a407580ea0774342801d054a2a6a03ac1dd13c501b63c6800480b3008c00e805900da0694132807513c606bc4f889ed06be27cc263800880eb0164011806d034a01d453880bf144d01d60c18a9300b20074011806d034a09940b9835f154228a40f881af153e120418082fb153205d428a8217192901b620e806180c205fc0c18a6680c3008c45d8a7080b3007465d8a9b003a03e402c8cbb02fa29aa02cc023003a32ec53d4033882e1f0a011c1dd152607744a2801d08b6158c6318c4502ee10941828058803b00cc0118061031201d45028081084e013c0aa81bb02ce01f400e837d187e01b2040c0fd00c206240118075140a00cc3328061004601d450280ef00a101d60c2817d14d9018601980f700ea02040d7805105560182040c07501ee00cc040835d08c221f45958051034a3114132408180ea03dc019808102f206943328050810301d407b8023006609c404881bf04ca020462487e70ada104c14c83968123069410b820b031e2b045628aab02022a3a03ac033004603dc03a821701a2024410a83d5018e06145398a7f0996040407c8a6e8203096424181de818f2b0453e8aab02f2069454781c504b20f442fa4075842e034404881b7042a0f540d780c7030a28bc5478aab00ea071412c8400818f29cc53784d3018e09640fa858b0b4e079413b40f7840200ca068ca83030a2b12048c21f030a04b2011c033153a03dc0c38a710302299c10b8aa301f22a1408081b714520854100807514be2a441d680c700461f142ce85490a7a0244068832906fe1a1c09241018302299c07c8a85042e2a8c21481f1153e120c28a820115220eb426981df04f211b450c40f7928a00cc07780f70476014407c8189009e30fc03680fd81fe05e2036c16700da017a07cc1a502f103de07781f10066310c6258c490312099455081b7034a085c54f835d075a2a8c24081de81df00cc11c820118860622073c26718c900ce0198a9280cf06dc0bc403394d22ac41228033030a313c53a4061836e0aec132405f843a0022028c163037a0012008c6850436320c034836507b2105a002c05f00a2004400280088023004402f805119a62032028c01100ce218402f805101ce00240f5806081cf1d3c033c01100ce1cc404c801100a2033c31580db10b5019e004805100be07ac03080fd0012014402f81eb184207ec03080670e921cec09a8b85071e174431f83d70e89019e1e084df09b60b4a030c25f0292026404580cf0b2a15845c685510b66030418c82a880a3004402f86ab10be01443a6809900e2002406788a71052) (ReplayFast.packedGroup 6 0x2ee0058101106a0bbc41840b9918e02ac41b40b18132006c0298be904be00dc0a48109074a0ea41e181fb0a2205cc0b88be300f2034c05285230a5205a42058413083618dc4fc81fd027e03b412c8b05160e040c5814083862e015202bc1dd0d0a282200ac015001e093a01dc00b02ae040405488d2806b002c46580a90ead002e01a80b1001600d605d8149017200d401d80d6806b02ec0a4808301d6015c01a808501e100d61e080b901760afc0a4803505a5015e05c82bf0106334c04280c7019a04e402b403b99a600ea041c0bb017209d405e814901ae058c12485b10026283c6388859010502f665180b8817702e405d8275057e07c205dc0530176019c0678083017202143158c0b01ae333401d40bb878612d40078ad4817302e407080d8817302f405c809900e22fa40678083182202ea070c0bd01d6038408780f881df041c14a813a81d7136426f8c71010501ee15f8275192e0472037c11902a1012610d82e900ed00be5c38a628027004c5d5821702de004c1bb84d7052612d408d80270376024c052808504a1009e221812f06ee0542009c0130432085c102809904a202140b7802f004e2f8409781a2805f03ac12883f307ea012450480d5040e261c08283ff00ca05ec0b5402789ae003c25a401380de004c27b8250802701ec01784a504320ddc1ee802700260fd4164407b842e05ba02ac2e90251012615f81dd0f5e03e405486fe8083086c03b403985d203ba01ac28d05160102005c04900aa00d404c805301e6033c01c814c800b002c00240098012002c03d405f80be002202dc00b00b505d624f800882e7002c17c417180160b32006c00b001903be00580ee82df002c0f7416d8016090a0b4c00b064d0326064800881ab002c06a414d829a00220b2c4330011058e1cc800882b7114c00440fb81f600220acc00b06c1055e00583df001105561fc800882a7002c130415180162df20a3c51d0011051627c8008828709ec004413b827600220a0c00b0f7d04e609c8008827f0c1c004413d97ee002209ac00b196104ce2ef8008810f002c043412f80161152096c5ed001104ae2f28008824b13ec00441239826002208fc63d001104765578008822b2b1c004411180160442089cc210011043e5e080088207131400441018942002207ec00b095d03e600587a681e7002c47540f180161cda041c00b01050366005875281af002c3b640cd801619d2063c00b0ced02f600588bc8177002c43240b980161ad2058c00b117d02ae25d800880fb133c004407383c20022035c1e30011018e268800880af002c409405580161dba01ac00b11d600240f5803502920264084825f019e006c04582830a3a16cc2da8b8d0aa2308c61380c0806b002400581eb00aa00d43b7405580161cdc66988128093002c66988468083002c393403b80162112019c00b000e15640258032806b1eb4042403386ee0032013c00b15bd00960848121081a047a00fc0850e3e1cf200cc0a90eb9004e342806902f60bfa005c0090032097c01d8247003228c40098a5300e6007c5b780ab15f60ca4019802508d2009c0058af880671c0c37d40138076007c00c8013072a0e440e080b90162015a012c0ab007601f200fc247003e02ec00c803b0392282200fc0190076007c01a8024803f018c00c80ab0076007c1bb84b50786149401982c106aa015432e401f807602ac00f806300320d5432e845f00ee07fc035839504de0d3c1f0804106e600ce1f98032803f02ec031806b03fe006401d800302020b441a183f705ea104c22e85290a42007c02480bd061e02fc15880f306a502f601d8247130d012605d8019007601240cf401f828e007c19083488177018c05cc01904be02d2031c4c10076006418e834f000608ac1c881c1045e09ac1bd8063142d02ae055803b0032004a055c0ab04a210ec65e80d7015602ec05c823d00762ee45e3800b03e502ee18081fa817310ec05c845908ed02e627b83b5087600ec65e8bb901ae002c02040b18212064c058839a804b00c401240ab81560022058c13f003502ae01d824715d901de0fd82fe8077006403b400580760012029c0530009029612983408113094c044409b97ea001204ac34d000900a61298028810f144c002408583ee0012040c10f000901de1fa817880c7043c042404187b20d3a00bc1fb05f9004e1aa800302cd002e031801904be0024007800b013a2dbc020806514121a14031400b8012018c00c825f001e000c04080770026055400b800b02ae02bc3e18a4f144a292c52d8a4d02de2762040c445087e073c07c40778032097c007808100ae01dc1f983a30201015e5b78b990756015c17080af022a142c0cf408180320e5418f40778032097c05a800f00c6020401a80768103097c05a891f04de00cc03bc06513b1018e00c825f0012003c00182c503f6069c161812f016a020403b81670392123c137806314a6296c16d84c905ba295a031c00f016a01240e48041094a2822020c1e3018e07ac0204049930e247c05d890c808f0ddc137855880830294391400f87ea003a01dc10f06cd003e023800f044e049c174831505be0bdc0018063195e00f41bb826107c600ec06a8049010e04240448040810f03c45004041816a0a84020407b8e461d4c2f6875480c7043c1a682610341011e00781270012))) (q (q (ReplayFast.packedGroup 6 0x9600086dc8047000433d4021850e002200fc2a900110076000884880330004429401780022072009c0010efd00460008774801f0004397400d80021cfa003c03702420cf2001c001001e006410d8007002201640fd8121012e19840018013002e2e141fe800c8027000c0088019000e330411940038012002c0008011001e1984003801900b204840fd808b04360afc010804d096e0f6418b8323003a08cc03b805d056e000c062854d0b9e0cdc1f38779170a0b1c009826f017e05641ff80cb044100760008009001e0044003808b057e119c03e861b0aa60fb40624017801210f400c8011057e119c003808b013a03042aa861d00fa12dc09483230126025c0fd8cc10072011c0574011800e007c04c400784be006400383db081e013408680af0032001c1ed804d00aa07ec10d85250065001e00c81fb0436005c0038023000e00640fd804b0022149400e40178032086c0128031007e005a012c01903f6086c034802381b6003200fc12100c1006600482bf0d0a1192007c009057e018400f8023001e048400180191461003e011801f001e00240058001057e08a44c28afd14c6000c00c8af914620ab4195832f00560694570802516f217d2012c009029e0fbc083825d004e14fc050809f0ace3144506858d01ca14ca011c0090016007c00782bf036e06bc0018229130a2be45188ae1011a0cc4196802505b2008c016828904ba0e02016c00b0002000c57c8195041a16340548b010c4210d401784e4804f00241f78107026e09742f5402580120afc00f8987088e01bc030402380120afc570822900462ba200fc0010012009403082bf0452261c569801f088a009c07f816c804f00f40dc83c30236054a012c0010012002c00782bf07de08a457c8ad3055a10e40a5802d004a009c57081b9011612442b885750aee2dc4298820304f20a24083825d09da027c1ac819901ca0c6c50685670ad619242a8839f0579009e0048001057e2b4c114815f0012002c00082bf01fe28c41968331091e2b4c016814b08720ab44c2822907de041c048849114a615c42ba83590c46039450685670a7e096c283850915d217bc054844d09c22c042218474804b000400482bf15a6261c1148061003f059c57e81bb0126048408d8a630b7615d429880a504f100763428020801f334c00440018012002c080801d00e600940408001001e2bf44c380868003002c0048025010200740398101004e2bf44c386370282000402481750496007a000c00b0012009c00e807302022bf40128081130e18dc0a08285026a000405a865d14a62bfc5ea808518a5009e0058009004a007409680730002009c05a8035007602141dd877306721ce201dc0090362007201ac0090016009c0b981fb004a020400e812d00e600040808bd702a61dc405488ec804f0ba41fa8026803f009400f4027801600240128081003a01cc0808095153e251407f86370282113c013802500ce025400e80011982034402781d8803f002400e80730002007c04285cb0e79009e2948074804b002403d800a803b00240058101003a0afc5eb401d8016002409a8001003a12dc088865d0886111421d89f7004e009417482bf023e051430d872d0b5621ec0aa8085103500964fb8027004a0102013c00b00021ca4054884c804b002c004800105720514126872d04ea14a40428bbd16410076004800b003a0afc013843b088a111c208820704ea020415780250ae22dc401a8c65046e03fc1fa8a3115f62b4c142808f0076042c14e403b8086013c0e68ada806b0fd457f402587ea2be42488ad2803b00240138445088e0afc01280ff0422007454c8a851542299c13a80e702c100961e580250129009e00480fd091e122c23f82bf004a020431b8679032e16345b18987001203f40408637057e1234245800f13060fd42488095036e254a012c00b00120afc0008275023a0224153400180160024000805f00a5000600481090292026412f82bf024e018400d8097036e03fc0f88945001e0fc453380d5003a2a1413a8a99005a057412082b5013614a42b881171542000453840198016321457e40098016002405480188013009400c8009004e0ba401a8084804f006409880250012015c41a803b010a028c0358cad052a15ac013847280af019402b87ae806b03bc41a4025801621ac00c800911a60404012883500d62ebc0b2856b004f017430b823308ce018a012c01910d601940b288348033009400c8027010a1cca013c00900b60ba40fd802500321d6c3ae808100e2009c0a98035064a272c06e4071804a1d6c004805b05d207ec0ab875d138a2c2c06e801318e21d5a02dc02500321d6c04281130e65006600580250eb600641e181fb006a05143ae40258012026412f814917d2033c04580f701b6002c01288d3119604040e5402580160194095886709de03ea00cc00b0eb6193c004875d02ae0fac2828019064a145c320863f0b5617cc22086fe8033002c1f58ad509d231c427382b709b20a6c28b86410c7e0e3408a80830669002601280190012002c00c81010152231409988348033002c012801911a50096084809904be052401b801b0162148c0388511004a0ebc1d8807f00b501c604c801b016214a4293814904be1c2c03c8071016615644a6809900a6033c05c8505017602ac462862b1181) (ReplayFast.packedGroup 3 0x3c04c8be9008a033c00b828301c60022002c1fb000600140a4809904be2fa40298127003600842948527002a00b40138007015602cc4a68558802b0264067814900a2000c004803701be038c2d785110056175c04e802e800b01440fd8003007600cc0058011015600bc01885e108ce16e400a801f07560a0c01480048067000c0098027007a2d54017400180660002001c2e9000500262d28008800300041318008807b0a8c004403b8002105201cc0f5001100a60048001005100de0a38008806b050c00440338012000431d400b8152002a018c125001500be091800a805b000437a402b800221e2013c00111e1)) (q (ReplayFast.packedGroup 2 0x2e3401e815b002500060018051000a017400080090076030c2a580b70bae00f401780108013000400281fb0006052412f800900b22f8c0e981ff004a0a9405380c88003001402e80510006008c00e80090076003c3dd847301d212dc03680008013052404c825f024e2f8c003400580a2001401180190016) (q (ReplayFast.packedGroup 1 0x16001800b0031000e00180010132006c14180cf00d6019401c400380020194001813d0002004c0898035001a00a404240038002152c2a780b7176a) (ReplayFast.packedGroup 0 0x600040118005001e052404c825f024e018400380ad02e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17463 : (runProg 6 (evenMask 217) (s17463,get4 s17463 0) p17463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h40 h64 h76 h78 h84 h87 h90 h112 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u88 := (R (R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96) u120 120)
  have good : Claims4 f s17463 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5492 u22 22) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1335 90),(R Z6800 u40 40),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u49 Z2499 49),Z3774⟩,⟨⟨(R u65 Z232 65),(R Z5708 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z7317 u16 16),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u49 Z2682 49),Z4472⟩,⟨⟨Z618,Z5994,Z618,Z618⟩,⟨Z1878,(R (R Z7676 u40 40) u88 88),Z1878,Z1878⟩,(R (R Z3078 u28 28) u64 64),(R Z5199 u84 84)⟩,⟨⟨Z993,(R Z6458 u88 88),Z993,Z993⟩,Z2174,Z3503,(R (R (R Z5313 u22 22) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5533 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1354 90),Z6876,(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u113 Z2518 113),Z3845⟩,⟨⟨(R u8 Z305 8),(R Z5730 u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z7340 u16 16) u88 88),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,Z2748,Z4524⟩,⟨⟨(R u78 Z708 78),Z6150,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u109 Z1925 109),(R Z7797 u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u128 (R u127 Z3239 127) 128),(R Z5224 u87 87)⟩,⟨⟨(R Z1089 u87 87),(R Z6538 u28 28),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u43 Z2224 43),Z3572,(R (R Z5370 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5560 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1394,(R Z7060 u16 16),Z1394,Z1394⟩,(R u113 Z2552 113),Z3878⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z5768 u96 96),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1768,(R Z7388 u16 16),Z1768,Z1768⟩,(R u127 Z2830 127),(R (R Z4580 u96 96) u124 124)⟩,⟨⟨(R Z772 u111 111),(R Z6238 u16 16),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1975,Z3328,(R Z5258 u96 96)⟩,⟨⟨Z1146,Z6638,Z1146,Z1146⟩,(R u43 (R u12 Z2252 12) 43),Z3639,(R (R Z5420 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z5661 u126 126),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1493,(R Z7183 u16 16),Z1493,Z1493⟩,(R u113 Z2614 113),(R Z4246 u126 126)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5814 u124 124) u126 126),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u107 Z1827 107),(R (R Z7572 u40 40) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2968 u26 26),(R Z4678 u120 120)⟩,⟨⟨(R Z906 u22 22),Z6334,(R Z906 u22 22),(R Z906 u22 22)⟩,Z2038,Z3436,Z5279⟩,⟨⟨Z1210,(R Z6766 u16 16),Z1210,Z1210⟩,(R u109 Z2326 109),Z3688,(R (R Z5460 u22 22) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5504 u22 22) u120 120) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1340 90),(R (R Z6823 u40 40) u88 88),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z244,(R (R Z5713 u96 96) u120 120),Z244,Z244⟩,⟨Z1575,(R (R Z7322 u16 16) u28 28),Z1575,Z1575⟩,(R u113 Z2708 113),Z4488⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z6054 u88 88),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1882,(R (R Z7735 u28 28) u40 40),Z1882,Z1882⟩,(R u45 Z3125 45),(R (R Z5206 u84 84) u126 126)⟩,⟨⟨Z1001,(R Z6478 u88 88),Z1001,Z1001⟩,Z2178,Z3517,(R (R (R Z5324 u22 22) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5539 u87 87) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1358 90),(R (R Z6920 u16 16) u88 88),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u49 Z2524 49),Z3859⟩,⟨⟨Z320,(R (R Z5748 u120 120) u126 126),Z320,Z320⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z7345 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R Z2760 u22 22),(R Z4540 u120 120)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z6178,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1943,(R Z7837 u40 40),Z1943,Z1943⟩,(R u128 (R u127 Z3246 127) 128),(R Z5229 u87 87)⟩,⟨⟨(R Z1094 u87 87),(R Z6554 u28 28),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2230 107),Z3601,(R (R Z5375 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5570 u87 87) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1408,(R Z7065 u16 16),Z1408,Z1408⟩,(R u113 Z2556 113),Z4208⟩,⟨⟨(R u65 Z434 65),(R (R Z5775 u96 96) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1772,(R Z7393 u16 16),Z1772,Z1772⟩,Z2847,Z4598⟩,⟨⟨(R u112 (R u78 Z807 78) 112),(R (R Z6254 u16 16) u28 28),(R u112 (R u78 Z807 78) 112),(R u112 (R u78 Z807 78) 112)⟩,Z1985,Z3378,Z5262⟩,⟨⟨Z1151,(R Z6666 u40 40),Z1151,Z1151⟩,(R u45 Z2299 45),Z3654,(R (R (R Z5427 u22 22) u87 87) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5668 u96 96) u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1513,(R (R Z7297 u16 16) u28 28),Z1513,Z1513⟩,Z2641,(R (R Z4315 u22 22) u87 87)⟩,⟨⟨(R u107 Z551 107),(R (R Z5833 u120 120) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1853,(R (R Z7637 u40 40) u88 88),Z1853,Z1853⟩,(R u90 Z2992 90),(R (R Z4710 u120 120) u124 124)⟩,⟨⟨(R Z932 u84 84),(R Z6362 u28 28),(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z2047 u111 111),Z3463,Z5286⟩,⟨⟨(R u8 Z1220 8),(R Z6770 u16 16),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u45 Z2335 45),Z3712,(R (R Z5467 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5523 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1344 90),(R Z6843 u28 28),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z5718,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1583,(R (R Z7332 u16 16) u88 88),Z1583,Z1583⟩,(R u113 Z2718 113),(R Z4508 u126 126)⟩,⟨⟨(R u109 Z659 109),Z6110,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1887,Z7778,Z1887,Z1887⟩,(R u109 Z3150 109),(R (R Z5212 u22 22) u96 96)⟩,⟨⟨(R Z1015 u28 28),Z6498,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R Z2204 u110 110),Z3524,(R (R Z5333 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5545 u87 87) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1381 u28 28),(R (R Z6976 u40 40) u88 88),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2528 49),Z3863⟩,⟨⟨(R Z348 u72 72),(R Z5755 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7357 u16 16) u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2782 u120 120) u126 126),(R Z4554 u96 96)⟩,⟨⟨Z724,Z6198,Z724,Z724⟩,Z1961,Z3318,Z5247⟩,⟨⟨Z1130,Z6574,Z1130,Z1130⟩,(R u107 Z2239 107),Z3615,(R (R (R Z5380 u84 84) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5582 u87 87) u120 120) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R Z7110 u88 88),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,(R u49 Z2579 49),(R Z4216 u96 96)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R Z5784 u96 96) u120 120) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1781,(R (R Z7424 u28 28) u88 88),Z1781,Z1781⟩,(R (R Z2866 u40 40) u64 64),(R Z4616 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6294,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1993 u110 110),Z3395,(R Z5268 u96 96)⟩,⟨⟨Z1155,Z6694,Z1155,Z1155⟩,(R u45 Z2309 45),Z3674,(R Z5446 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5674,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1517,(R (R Z7308 u16 16) u88 88),Z1517,Z1517⟩,Z2648,(R (R Z4356 u22 22) u120 120)⟩,⟨⟨(R u107 Z558 107),(R (R Z5850 u124 124) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1862 u40 40),(R (R Z7654 u40 40) u88 88),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u127 (R u107 Z3037 107) 127),(R (R Z4715 u120 120) u126 126)⟩,⟨⟨Z959,(R Z6378 u40 40),Z959,Z959⟩,(R u112 Z2086 112),Z3488,Z5292⟩,⟨⟨(R Z1276 u26 26),(R Z6775 u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u128 (R u112 Z2478 112) 128),Z3733,(R Z5473 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5528 u87 87) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1349 90),(R Z6869 u40 40),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u113 Z2514 113),Z3830⟩,⟨⟨(R u78 Z293 78),(R Z5723 u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1610,(R (R Z7336 u16 16) u88 88),Z1610,Z1610⟩,(R u113 Z2726 113),(R Z4516 u96 96)⟩,⟨⟨(R u78 Z698 78),Z6134,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u45 Z1892 45),(R Z7784 u40 40),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z3180 u64 64),(R (R Z5218 u22 22) u120 120)⟩,⟨⟨(R Z1065 u22 22),Z6518,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u43 Z2216 43),Z3557,(R (R Z5363 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5552 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1388,(R Z7055 u16 16),Z1388,Z1388⟩,(R u49 Z2532 49),Z3873⟩,⟨⟨(R u8 Z354 8),(R Z5762 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1742,(R Z7365 u16 16),Z1742,Z1742⟩,Z2791,(R Z4564 u96 96)⟩,⟨⟨(R Z749 u16 16),Z6218,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1966 u40 40),Z3324,Z5251⟩,⟨⟨(R Z1142 u88 88),Z6590,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u43 Z2245 43),Z3619,(R (R Z5404 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5655,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1471,(R Z7159 u40 40),Z1471,Z1471⟩,(R u113 Z2604 113),Z4232⟩,⟨⟨(R u78 Z503 78),(R Z5799 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1807,(R (R Z7502 u28 28) u88 88),Z1807,Z1807⟩,Z2946,Z4652⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2018 u40 40),Z3418,(R (R Z5273 u96 96) u120 120)⟩,⟨⟨Z1167,(R Z6742 u40 40),Z1167,Z1167⟩,(R u109 Z2322 109),Z3682,(R Z5455 u22 22)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5691 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z7313 u16 16),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4408 u87 87) u120 120)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5966 u16 16),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1870,(R (R Z7667 u40 40) u88 88),Z1870,Z1870⟩,(R Z3073 u64 64),(R (R Z5193 u22 22) u84 84)⟩,⟨⟨(R Z986 u84 84),Z6394,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 (R u107 Z2139 107) 109),Z3496,(R Z5301 u126 126)⟩,⟨⟨(R u90 Z1283 90),(R Z6781 u88 88),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u49 Z2491 49),Z3765,(R Z5482 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5495 u22 22) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1336 90),Z6801,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u49 Z2500 49),Z3800⟩,⟨⟨(R u65 Z233 65),(R Z5709 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1572,(R Z7318 u16 16),Z1572,Z1572⟩,(R u49 Z2688 49),Z4478⟩,⟨⟨(R u45 Z631 45),Z6002,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1879,(R Z7718 u40 40),Z1879,Z1879⟩,Z3105,(R Z5201 u84 84)⟩,⟨⟨Z995,(R Z6466 u88 88),Z995,Z995⟩,Z2175,Z3506,(R (R Z5316 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5534 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1355 90),(R Z6885 u16 16),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u113 Z2519 113),Z3847⟩,⟨⟨(R u8 Z308 8),Z5732,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1627,(R (R Z7341 u16 16) u88 88),Z1627,Z1627⟩,(R Z2756 u22 22),Z4528⟩,⟨⟨(R u78 Z709 78),Z6158,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u109 Z1930 109),(R Z7818 u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u128 (R u127 Z3241 127) 128),(R (R Z5225 u87 87) u96 96)⟩,⟨⟨(R Z1090 u87 87),(R Z6542 u28 28),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 Z2225 43),Z3575,(R (R Z5371 u84 84) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5562 u87 87) u120 120),Z88,Z88⟩,⟨Z1395,(R (R Z7062 u16 16) u40 40),Z1395,Z1395⟩,(R u113 Z2553 113),Z3879⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z5770 u96 96) u120 120),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1769,(R Z7389 u16 16),Z1769,Z1769⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R Z773 u111 111),(R Z6242 u16 16),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1976,Z3335,Z5259⟩,⟨⟨(R Z1147 u88 88),Z6646,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u112 (R u107 Z2269 107) 112),Z3641,(R (R Z5422 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z5663 u96 96),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1494,(R (R Z7232 u40 40) u88 88),Z1494,Z1494⟩,(R u113 Z2616 113),(R Z4248 u126 126)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5817,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u107 Z1828 107),(R Z7576 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2971 u26 26),(R Z4680 u120 120)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6338,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R Z2043 u111 111),Z3437,(R Z5281 u120 120)⟩,⟨⟨(R u8 Z1211 8),(R (R Z6767 u16 16) u88 88),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u109 Z2327 109),Z3707,(R (R Z5461 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5506 u22 22) u124 124) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1341 90),(R Z6824 u88 88),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2507 113),Z3814⟩,⟨⟨Z247,(R (R Z5714 u96 96) u124 124),Z247,Z247⟩,⟨Z1577,(R Z7323 u16 16),Z1577,Z1577⟩,(R u113 Z2712 113),(R Z4498 u120 120)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z6062 u28 28),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1884,(R (R Z7755 u28 28) u40 40),Z1884,Z1884⟩,(R u127 (R u109 Z3143 109) 127),(R (R Z5208 u22 22) u87 87)⟩,⟨⟨Z1002,(R Z6482 u88 88),Z1002,Z1002⟩,Z2201,Z3519,(R (R (R Z5325 u22 22) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5540 u87 87) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1359 90),(R (R Z6922 u16 16) u28 28),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u49 Z2525 49),Z3860⟩,⟨⟨Z341,(R (R Z5750 u124 124) u126 126),Z341,Z341⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z7348 u16 16),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2770,(R Z4542 u124 124)⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R Z6186 u88 88),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,Z1949,(R u127 Z3255 127),(R (R Z5231 u87 87) u120 120)⟩,⟨⟨Z1126,(R Z6558 u28 28),Z1126,Z1126⟩,(R u107 Z2232 107),Z3602,(R (R Z5376 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5573 u87 87) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,(R Z7076 u40 40),Z1409,Z1409⟩,(R u113 Z2558 113),Z4210⟩,⟨⟨(R u65 Z446 65),(R (R Z5776 u96 96) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1778,(R Z7399 u88 88),Z1778,Z1778⟩,Z2853,Z4600⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6262 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1988,Z3392,(R Z5264 u120 120)⟩,⟨⟨Z1152,(R Z6667 u40 40),Z1152,Z1152⟩,(R u45 Z2300 45),Z3656,(R (R (R Z5428 u22 22) u87 87) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5669 u96 96) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1514,(R (R Z7301 u16 16) u40 40),Z1514,Z1514⟩,Z2645,(R Z4325 u22 22)⟩,⟨⟨(R u107 Z554 107),(R (R Z5835 u124 124) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1858 u40 40),(R (R Z7643 u28 28) u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R (R Z2993 u124 124) u126 126),(R (R Z4712 u120 120) u124 124)⟩,⟨⟨Z936,Z6366,Z936,Z936⟩,(R Z2048 u111 111),Z3464,(R Z5288 u120 120)⟩,⟨⟨(R u8 Z1221 8),(R Z6771 u16 16),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u45 Z2337 45),Z3713,(R (R (R Z5469 u22 22) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5524 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1346 90),(R Z6850 u40 40),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u113 Z2511 113),Z3825⟩,⟨⟨(R u78 Z281 78),Z5719,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1584,(R (R (R Z7333 u16 16) u28 28) u88 88),Z1584,Z1584⟩,(R u113 Z2719 113),(R Z4513 u96 96)⟩,⟨⟨(R u109 Z660 109),Z6114,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1888,Z7780,Z1888,Z1888⟩,(R u109 Z3151 109),(R Z5213 u22 22)⟩,⟨⟨Z1042,Z6506,Z1042,Z1042⟩,(R Z2206 u110 110),Z3525,(R (R (R Z5336 u84 84) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5547 u87 87) u96 96) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1382 u28 28),(R (R Z6995 u28 28) u40 40),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u49 Z2529 49),Z3864⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5757 u96 96) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7358 u16 16) u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2784 u120 120) u126 126),(R Z4556 u96 96)⟩,⟨⟨(R Z746 u16 16),Z6202,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1962,Z3321,(R Z5248 u96 96)⟩,⟨⟨Z1131,(R Z6578 u40 40),Z1131,Z1131⟩,(R u107 Z2240 107),Z3616,(R (R Z5388 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1466,(R (R Z7112 u40 40) u88 88),Z1466,Z1466⟩,(R u49 Z2588 49),Z4220⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z5786 u96 96) u124 124) u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1782,(R (R Z7428 u40 40) u88 88),Z1782,Z1782⟩,(R u49 Z2902 49),(R Z4636 u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6302 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1994 u110 110),Z3397,(R Z5269 u96 96)⟩,⟨⟨Z1158,(R Z6715 u16 16),Z1158,Z1158⟩,(R u45 Z2310 45),Z3675,(R Z5448 u22 22)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5677 u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1519,(R Z7309 u16 16),Z1519,Z1519⟩,Z2651,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5869 u120 120) u124 124) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1863 u40 40),(R Z7658 u88 88),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u107 Z3041 107),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6382,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R (R Z2098 u72 72) u120 120),Z3491,(R Z5295 u124 124)⟩,⟨⟨(R Z1278 u26 26),(R Z6776 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u128 (R u112 Z2480 112) 128),Z3735,(R Z5474 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5529 u87 87) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1350 90),(R Z6870 u40 40),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u113 Z2515 113),Z3831⟩,⟨⟨(R Z296 u72 72),Z5726,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u127 Z1611 127),(R (R (R Z7337 u16 16) u40 40) u88 88),(R u127 Z1611 127),(R u127 Z1611 127)⟩,Z2731,Z4518⟩,⟨⟨(R u78 Z699 78),Z6138,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u45 Z1898 45),Z7787,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z3181 u64 64),(R (R Z5219 u22 22) u124 124)⟩,⟨⟨(R Z1067 u22 22),Z6522,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u43 Z2218 43),Z3559,(R Z5364 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5555 u87 87) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,(R (R Z7056 u16 16) u88 88),Z1391,Z1391⟩,(R u113 Z2549 113),Z3874⟩,⟨⟨(R u8 Z356 8),(R (R Z5764 u96 96) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1754,(R Z7366 u16 16),Z1754,Z1754⟩,Z2797,(R Z4568 u96 96)⟩,⟨⟨Z750,Z6222,Z750,Z750⟩,(R Z1967 u40 40),Z3325,(R Z5254 u120 120)⟩,⟨⟨(R Z1143 u88 88),Z6594,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 (R u12 Z2246 12) 43),Z3620,(R (R (R Z5413 u84 84) u120 120) u126 126)⟩⟩,⟨⟨⟨Z139,Z5657,Z139,Z139⟩,⟨Z1473,(R Z7160 u40 40),Z1473,Z1473⟩,(R u113 Z2605 113),(R Z4238 u120 120)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5800 u126 126),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u107 Z1815 107),(R (R Z7506 u40 40) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2947,(R Z4664 u124 124)⟩,⟨⟨Z883,Z6318,Z883,Z883⟩,(R Z2020 u40 40),Z3432,(R (R Z5274 u96 96) u124 124)⟩,⟨⟨Z1206,(R Z6758 u40 40),Z1206,Z1206⟩,(R u109 Z2323 109),Z3683,(R Z5456 u22 22)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5694 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1550 90),(R (R Z7314 u16 16) u40 40),(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4414 u87 87) u126 126)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z5970,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1874,(R (R Z7673 u40 40) u88 88),Z1874,Z1874⟩,(R (R Z3074 u28 28) u64 64),(R (R Z5194 u84 84) u87 87)⟩,⟨⟨(R Z988 u87 87),(R Z6426 u40 40),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u109 (R u107 Z2140 107) 109),Z3498,(R (R Z5307 u120 120) u124 124)⟩,⟨⟨(R u90 Z1284 90),(R Z6787 u40 40),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u49 Z2492 49),Z3769,(R (R Z5484 u22 22) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5497 u22 22) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1337 90),(R Z6812 u40 40),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u49 Z2502 49),Z3801⟩,⟨⟨(R u65 Z237 65),(R Z5710 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1573,(R (R Z7320 u16 16) u88 88),Z1573,Z1573⟩,(R u49 Z2694 49),Z4480⟩,⟨⟨(R u45 Z633 45),Z6014,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1880,(R Z7719 u40 40),Z1880,Z1880⟩,(R u45 Z3115 45),(R (R Z5204 u84 84) u120 120)⟩,⟨⟨Z996,(R (R Z6469 u40 40) u88 88),Z996,Z996⟩,Z2176,Z3512,(R (R (R Z5317 u22 22) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5536 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1356 90),(R Z6895 u40 40),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u113 Z2521 113),Z3854⟩,⟨⟨(R u8 Z309 8),(R Z5735 u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z7343 u16 16) u28 28),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R Z2757 u22 22),Z4530⟩,⟨⟨(R u78 Z711 78),Z6162,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u109 Z1931 109),(R Z7833 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u127 Z3242 127) 128),(R Z5226 u87 87)⟩,⟨⟨(R Z1091 u87 87),(R (R Z6546 u28 28) u40 40),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2226 107),Z3578,(R (R Z5373 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5563 u87 87) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1397,(R Z7063 u16 16),Z1397,Z1397⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z5771 u96 96) u124 124),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1770,(R Z7390 u16 16),Z1770,Z1770⟩,Z2841,(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R Z774 u111 111),(R (R Z6246 u16 16) u88 88),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1981,Z3337,Z5260⟩,⟨⟨Z1149,(R Z6659 u40 40),Z1149,Z1149⟩,(R u107 Z2270 107),Z3649,(R (R Z5423 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z5664 u96 96),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1497,(R Z7293 u16 16),Z1497,Z1497⟩,(R u113 Z2617 113),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨(R u43 Z525 43),(R Z5825 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1837,(R Z7612 u40 40),Z1837,Z1837⟩,(R Z2972 u26 26),(R Z4684 u124 124)⟩,⟨⟨(R u90 Z926 90),Z6342,(R u90 Z926 90),(R u90 Z926 90)⟩,(R Z2044 u111 111),Z3460,(R Z5282 u124 124)⟩,⟨⟨(R u8 Z1218 8),(R Z6768 u16 16),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3708,(R (R Z5462 u22 22) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5521 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1342 90),(R Z6833 u40 40),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2508 113),Z3816⟩,⟨⟨(R u8 Z251 8),(R (R Z5715 u96 96) u126 126),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1578,(R Z7324 u16 16),Z1578,Z1578⟩,(R u113 Z2713 113),(R Z4500 u120 120)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6078 u40 40),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1885,(R (R Z7756 u28 28) u40 40),Z1885,Z1885⟩,(R u127 (R u109 Z3145 109) 127),(R Z5210 u22 22)⟩,⟨⟨Z1005,(R Z6486 u88 88),Z1005,Z1005⟩,(R Z2202 u110 110),Z3521,(R (R Z5329 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5542 u87 87) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,(R (R Z6926 u16 16) u40 40),Z1360,Z1360⟩,(R u49 Z2526 49),Z3861⟩,⟨⟨Z344,(R Z5753 u96 96),Z344,Z344⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7353 u16 16) u28 28),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2779,(R Z4544 u124 124)⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z6190,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,Z1950,(R u127 (R Z3263 u111 111) 127),(R (R Z5232 u87 87) u124 124)⟩,⟨⟨Z1127,(R Z6562 u28 28),Z1127,Z1127⟩,(R u107 Z2233 107),Z3613,(R (R (R Z5378 u84 84) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5574 u87 87) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1410,(R Z7089 u40 40),Z1410,Z1410⟩,Z2575,Z4212⟩,⟨⟨Z455,(R (R Z5777 u96 96) u126 126),Z455,Z455⟩,⟨Z1779,(R Z7401 u28 28),Z1779,Z1779⟩,(R (R Z2864 u40 40) u64 64),(R Z4608 u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6282 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1990 u110 110),Z3393,(R Z5265 u124 124)⟩,⟨⟨Z1153,Z6674,Z1153,Z1153⟩,(R u45 Z2301 45),Z3658,(R (R (R Z5429 u22 22) u87 87) u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5670 u96 96) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1515,(R Z7302 u16 16),Z1515,Z1515⟩,Z2646,(R Z4327 u22 22)⟩,⟨⟨(R u107 Z556 107),(R Z5840 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1859 u40 40),(R (R (R Z7646 u28 28) u40 40) u88 88),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2999,(R (R Z4713 u120 120) u126 126)⟩,⟨⟨Z954,Z6370,Z954,Z954⟩,(R u112 Z2077 112),Z3465,(R Z5289 u124 124)⟩,⟨⟨Z1254,(R (R Z6773 u16 16) u40 40),Z1254,Z1254⟩,(R u45 (R u43 Z2393 43) 45),Z3716,(R (R (R Z5470 u22 22) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5525 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1347 90),(R Z6857 u40 40),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u113 Z2512 113),Z3828⟩,⟨⟨(R u78 Z282 78),(R Z5721 u120 120),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1586,(R (R Z7334 u16 16) u88 88),Z1586,Z1586⟩,(R u113 Z2720 113),(R Z4514 u96 96)⟩,⟨⟨(R u109 Z663 109),Z6126,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1889,(R Z7782 u40 40),Z1889,Z1889⟩,Z3176,(R Z5214 u22 22)⟩,⟨⟨(R Z1063 u22 22),(R Z6510 u40 40),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u43 Z2213 43),Z3553,(R (R Z5353 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5548 u87 87) u96 96) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1383 u28 28),(R Z7010 u40 40),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2530 49),Z3866⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z5758 u96 96) u124 124),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7359 u16 16) u28 28),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2786 u120 120) u126 126),(R Z4558 u96 96)⟩,⟨⟨(R Z747 u16 16),(R Z6210 u40 40),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1964 u40 40),Z3322,Z5249⟩,⟨⟨Z1139,Z6582,Z1139,Z1139⟩,(R (R u107 Z2241 107) u111 111),Z3617,(R Z5391 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5653 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1467,(R (R Z7131 u28 28) u40 40),Z1467,Z1467⟩,(R u49 Z2591 49),Z4224⟩,⟨⟨(R u78 Z492 78),Z5790,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1784,(R Z7429 u88 88),Z1784,Z1784⟩,(R u113 Z2928 113),(R Z4640 u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6306,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1995 u110 110),Z3399,(R Z5270 u96 96)⟩,⟨⟨Z1160,(R Z6725 u40 40),Z1160,Z1160⟩,(R u45 Z2311 45),Z3677,(R (R Z5451 u22 22) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5678 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1523,(R (R Z7310 u16 16) u28 28),Z1523,Z1523⟩,(R (R Z2675 u120 120) u124 124),(R Z4389 u87 87)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5958,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1864,(R (R Z7661 u40 40) u88 88),Z1864,Z1864⟩,(R u127 (R u107 Z3042 107) 127),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z6386,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u45 (R u43 Z2103 43) 45),Z3493,(R Z5296 u126 126)⟩,⟨⟨(R Z1279 u26 26),(R Z6777 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u128 (R u112 Z2481 112) 128),Z3756,(R (R Z5477 u22 22) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5530 u87 87) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1351 90),(R Z6871 u40 40),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u113 Z2516 113),Z3832⟩,⟨⟨Z300,(R Z5728 u120 120),Z300,Z300⟩,⟨(R u127 Z1614 127),(R (R Z7338 u16 16) u88 88),(R u127 Z1614 127),(R u127 Z1614 127)⟩,Z2734,Z4520⟩,⟨⟨(R u78 Z700 78),Z6142,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u109 Z1918 109),Z7789,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z3182 u64 64),(R (R Z5220 u22 22) u126 126)⟩,⟨⟨Z1076,Z6526,Z1076,Z1076⟩,(R u43 Z2222 43),Z3560,(R Z5367 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5556 u87 87) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1392,(R Z7057 u16 16),Z1392,Z1392⟩,(R u113 Z2550 113),Z3875⟩,⟨⟨(R u8 Z359 8),(R (R Z5765 u96 96) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1755,(R Z7378 u16 16),Z1755,Z1755⟩,(R Z2809 u63 63),(R (R Z4574 u96 96) u120 120)⟩,⟨⟨Z751,Z6226,Z751,Z751⟩,(R Z1969 u40 40),Z3326,(R Z5255 u124 124)⟩,⟨⟨(R Z1144 u88 88),(R Z6606 u40 40),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2250 43),Z3632,(R (R (R Z5415 u84 84) u124 124) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5659 u120 120),Z141,Z141⟩,⟨Z1475,(R Z7174 u16 16),Z1475,Z1475⟩,(R u113 Z2612 113),(R Z4240 u120 120)⟩,⟨⟨(R u90 Z505 90),(R (R Z5811 u120 120) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u107 Z1818 107),(R Z7507 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2957,(R Z4666 u126 126)⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z6322,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,(R Z2021 u40 40),Z3433,(R (R Z5275 u96 96) u126 126)⟩,⟨⟨(R u8 Z1207 8),(R Z6764 u16 16),(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u109 Z2324 109),Z3684,(R Z5457 u22 22)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5702 u120 120) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z7315 u16 16),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4415 u87 87) u126 126)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5974,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1875,(R (R Z7674 u40 40) u88 88),Z1875,Z1875⟩,(R (R Z3075 u28 28) u64 64),(R Z5197 u84 84)⟩,⟨⟨Z990,(R Z6450 u88 88),Z990,Z990⟩,(R u109 (R u107 Z2141 107) 109),Z3500,(R (R Z5308 u120 120) u126 126)⟩,⟨⟨Z1306,Z6788,Z1306,Z1306⟩,(R u49 Z2493 49),Z3771,(R (R Z5485 u22 22) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5503 u22 22) u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1338 90),(R (R Z6819 u28 28) u88 88),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u49 Z2505 49),Z3810⟩,⟨⟨(R u65 Z239 65),(R Z5711 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1574,(R Z7321 u16 16),Z1574,Z1574⟩,Z2705,Z4484⟩,⟨⟨(R u45 Z634 45),Z6022,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1881,(R Z7720 u40 40),Z1881,Z1881⟩,(R u45 Z3124 45),(R (R Z5205 u84 84) u124 124)⟩,⟨⟨Z999,(R (R Z6470 u40 40) u88 88),Z999,Z999⟩,Z2177,Z3515,(R (R (R Z5323 u22 22) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5538 u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1357 90),(R Z6918 u16 16),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u49 Z2523 49),Z3858⟩,⟨⟨(R u8 Z310 8),(R Z5740 u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z7344 u16 16),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R Z2759 u22 22),Z4532⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z6174,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1939,(R Z7834 u40 40),Z1939,Z1939⟩,(R u128 (R u127 Z3244 127) 128),(R Z5227 u87 87)⟩,⟨⟨Z1093,(R Z6550 u28 28),Z1093,Z1093⟩,(R u107 Z2228 107),Z3598,(R (R Z5374 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5564 u87 87) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R Z7064 u16 16),Z1407,Z1407⟩,(R u113 Z2555 113),Z4206⟩,⟨⟨(R u1 Z414 1),(R (R Z5772 u96 96) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1771,(R Z7392 u16 16),Z1771,Z1771⟩,Z2844,Z4592⟩,⟨⟨(R Z776 u111 111),(R Z6250 u16 16),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1982,Z3375,Z5261⟩,⟨⟨Z1150,(R Z6662 u40 40),Z1150,Z1150⟩,(R u112 (R u107 Z2273 107) 112),Z3653,(R (R Z5425 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5666 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1503,(R (R Z7295 u16 16) u88 88),Z1503,Z1503⟩,Z2628,(R (R Z4313 u22 22) u87 87)⟩,⟨⟨(R u43 Z531 43),(R Z5826 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1841,(R Z7618 u40 40),Z1841,Z1841⟩,(R u90 Z2982 90),(R Z4688 u126 126)⟩,⟨⟨(R u90 Z927 90),Z6358,(R u90 Z927 90),(R u90 Z927 90)⟩,(R Z2046 u111 111),Z3462,(R Z5283 u126 126)⟩,⟨⟨Z1219,(R (R Z6769 u16 16) u28 28),Z1219,Z1219⟩,(R u45 Z2334 45),Z3710,(R (R Z5465 u22 22) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5522 u87 87) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1343 90),(R (R Z6842 u28 28) u40 40),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u113 Z2509 113),Z3817⟩,⟨⟨(R u8 Z260 8),Z5717,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1580,(R Z7327 u16 16),Z1580,Z1580⟩,(R u113 Z2714 113),(R Z4504 u124 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6102,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1886,(R Z7776 u40 40),Z1886,Z1886⟩,(R u127 (R u109 Z3147 109) 127),(R Z5211 u22 22)⟩,⟨⟨Z1008,(R Z6494 u28 28),Z1008,Z1008⟩,(R Z2203 u110 110),Z3522,(R (R (R Z5330 u84 84) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5544 u87 87) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1371,(R Z6927 u16 16),Z1371,Z1371⟩,(R u49 Z2527 49),Z3862⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5754 u96 96),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7354 u16 16) u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R (R Z2781 u120 120) u126 126),(R Z4548 u126 126)⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R Z6194 u28 28),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,Z1960,Z3317,(R (R Z5233 u87 87) u126 126)⟩,⟨⟨Z1128,Z6570,Z1128,Z1128⟩,(R u107 Z2234 107),Z3614,(R (R (R Z5379 u84 84) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5581 u87 87) u120 120) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1412,(R Z7101 u40 40),Z1412,Z1412⟩,(R u49 Z2576 49),(R Z4214 u96 96)⟩,⟨⟨Z459,(R (R (R Z5783 u96 96) u120 120) u124 124),Z459,Z459⟩,⟨Z1780,Z7406,Z1780,Z1780⟩,(R (R Z2865 u40 40) u64 64),(R Z4612 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6286 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1991 u110 110),Z3394,(R Z5266 u126 126)⟩,⟨⟨Z1154,Z6682,Z1154,Z1154⟩,(R u45 Z2308 45),Z3672,(R Z5443 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5673,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1516,(R Z7307 u16 16),Z1516,Z1516⟩,Z2647,(R (R Z4354 u22 22) u120 120)⟩,⟨⟨(R u107 Z557 107),(R (R Z5848 u120 120) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1861,(R (R Z7647 u28 28) u88 88),Z1861,Z1861⟩,(R u43 Z3009 43),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z958,Z6374,Z958,Z958⟩,(R u112 Z2080 112),Z3467,(R Z5290 u126 126)⟩,⟨⟨(R Z1275 u26 26),(R Z6774 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u45 (R u43 Z2395 43) 45),Z3722,(R (R (R Z5471 u22 22) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5526 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1348 90),(R Z6863 u40 40),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2513 113),Z3829⟩,⟨⟨(R u78 Z290 78),(R Z5722 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1589,(R (R Z7335 u16 16) u88 88),Z1589,Z1589⟩,(R u113 Z2725 113),(R Z4515 u96 96)⟩,⟨⟨(R u109 Z664 109),(R Z6130 u28 28),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1890,(R Z7783 u40 40),Z1890,Z1890⟩,(R Z3179 u64 64),(R Z5216 u22 22)⟩,⟨⟨(R Z1064 u22 22),Z6514,(R Z1064 u22 22),(R Z1064 u22 22)⟩,(R u43 Z2214 43),Z3555,(R (R Z5359 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5549 u87 87) u96 96) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1385 u28 28),(R Z7054 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u49 Z2531 49),Z3868⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z5759 u96 96) u126 126),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1731,(R Z7362 u16 16),Z1731,Z1731⟩,Z2787,(R Z4560 u96 96)⟩,⟨⟨(R Z748 u16 16),Z6214,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1965 u40 40),Z3323,Z5250⟩,⟨⟨Z1140,Z6586,Z1140,Z1140⟩,(R u43 Z2244 43),Z3618,(R (R Z5395 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1468,(R Z7158 u40 40),Z1468,Z1468⟩,(R u113 Z2602 113),Z4228⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5796,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u43 Z1789 43),(R Z7448 u28 28),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2942,(R Z4644 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6310 u28 28),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1996,Z3412,(R Z5271 u96 96)⟩,⟨⟨Z1161,(R Z6732 u16 16),Z1161,Z1161⟩,(R u45 Z2312 45),Z3680,(R (R Z5452 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5681,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z7311 u16 16),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4391 u87 87)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5962,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1867,(R Z7665 u88 88),Z1867,Z1867⟩,(R u127 (R u107 Z3044 107) 127),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6390,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u109 (R u107 Z2129 107) 109),Z3495,(R Z5299 u120 120)⟩,⟨⟨(R u90 Z1281 90),Z6779,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3763,(R (R Z5479 u22 22) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5532 u87 87) u96 96),Z35,Z35⟩,⟨(R u90 Z1353 90),(R Z6872 u40 40),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2517 113),Z3842⟩,⟨⟨(R u8 Z302 8),(R Z5729 u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u127 Z1617 127),(R (R Z7339 u16 16) u88 88),(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2736,Z4522⟩,⟨⟨(R u78 Z702 78),(R Z6146 u40 40),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u109 Z1924 109),Z7792,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z3184 u64 64),(R Z5223 u87 87)⟩,⟨⟨Z1077,(R Z6534 u28 28),Z1077,Z1077⟩,(R u43 Z2223 43),Z3561,(R (R Z5369 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5557 u87 87) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1393,(R Z7059 u16 16),Z1393,Z1393⟩,(R u113 Z2551 113),Z3876⟩,⟨⟨(R u8 Z365 8),(R (R Z5766 u96 96) u126 126),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1756,(R (R Z7383 u16 16) u40 40),Z1756,Z1756⟩,(R u127 Z2827 127),(R (R Z4576 u96 96) u120 120)⟩,⟨⟨Z758,(R Z6234 u16 16),Z758,Z758⟩,Z1970,Z3327,(R Z5256 u126 126)⟩,⟨⟨(R Z1145 u88 88),(R Z6630 u40 40),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 (R u12 Z2251 12) 43),Z3635,(R (R Z5419 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z5660 u124 124),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1477,(R (R Z7176 u16 16) u88 88),Z1477,Z1477⟩,(R u113 Z2613 113),(R Z4244 u124 124)⟩,⟨⟨Z512,(R (R Z5812 u120 120) u126 126),Z512,Z512⟩,⟨(R u107 Z1819 107),(R Z7526 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2958,(R Z4668 u126 126)⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z6330,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2032,Z3434,Z5278⟩,⟨⟨(R u8 Z1209 8),(R Z6765 u16 16),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u109 Z2325 109),Z3686,(R Z5458 u22 22)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5703 u120 120) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u78 Z1553 78),(R Z7316 u16 16),(R u78 Z1553 78),(R u78 Z1553 78)⟩,Z2681,Z4470⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z5990 u28 28),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1876,(R (R Z7675 u40 40) u88 88),Z1876,Z1876⟩,(R (R Z3077 u28 28) u64 64),(R (R Z5198 u84 84) u96 96)⟩,⟨⟨Z992,(R (R Z6454 u28 28) u88 88),Z992,Z992⟩,Z2155,Z3501,(R (R Z5310 u124 124) u126 126)⟩,⟨⟨(R u90 Z1334 90),(R Z6794 u88 88),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u49 Z2495 49),Z3773,(R (R Z5486 u22 22) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17463 ok17463)
