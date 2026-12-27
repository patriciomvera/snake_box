import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 140750240251924) (lf 57349)) (node (lf 26940786663461) (lf 684626311284719632) (lf 8707800048277673082928) (lf 26940786663461)) (node (lf 106115691421873) (lf 918828887084220460) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325703) (lf 3408255) (lf 129754720993336) (lf 92919001325703)) (node (lf 59926672416811) (lf 864770300809052176) (lf 8560226102284798001212) (lf 59926672416811)) (node (lf 936859236700815496) (lf 1144026463994478638) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 12348489740) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 86868935073822) (lf 855781796741529636) (lf 44531361898505)) (node (lf 91882494649641645491191848) (lf 864774695634288664) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843434569) (lf 8265060189303468556360) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248985321) (lf 1062952873400696844) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269787) (lf 1008913531129298998) (lf 1153055656166457382) (lf 1269787)) (node (lf 9076653869361651925158) (lf 864777994169171998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 1099000916571226162) (lf 614427) (lf 614427)) (node (lf 3490065) (lf 1071961174449176590) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3359063) (lf 127554355527716) (lf 1597579)) (node (lf 31339370061833) (lf 7379409277394614468624) (lf 8707691962986127622194) (lf 31339370061833)) (node (lf 565315) (lf 94565516656684) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 855781794862481416) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793297612932) (lf 878307490117713936) (lf 16376119412) (lf 7379454317793297612932)) (node (lf 59927477723149) (lf 1143993478645940240) (lf 1071984267414585448) (lf 59927477723149)) (node (lf 42336231399437) (lf 864791191529979958) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017630414) (lf 882795691481792524) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 114361021636744) (lf 1008913530189774888) (lf 8707709969688055742500) (lf 114361021636744)) (node (lf 100067571941522) (lf 900803495874592792) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085573325) (lf 1004392885984198664) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852630077) (lf 140753863868428) (lf 7852630077) (lf 7852630077))) (node (node (lf 1540244) (lf 123158389325882) (lf 7231952432688632627242) (lf 1540244)) (node (lf 106115288719513) (lf 900806794409476126) (lf 106115288719513) (lf 106115288719513)) (node (lf 1040479) (lf 792708304429219848) (lf 1040479) (lf 1040479)) (node (lf 3309861) (lf 96766955749396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 103365502009386) (lf 13221568645)) (node (lf 128104984289445) (lf 7527046280379342618640) (lf 1153049059901898802) (lf 128104984289445)) (node (lf 13758931077) (lf 8265069181109560524844) (lf 13758931077) (lf 13758931077)) (node (lf 15638012073) (lf 140750240153608) (lf 15638012073) (lf 15638012073))) (node (node (lf 9887797105876965343236) (lf 107212584730648) (lf 17181802604) (lf 9887797105876965343236)) (node (lf 1062952877763674276) (lf 7084306412609045069848) (lf 1153052360450097232) (lf 1062952877763674276)) (node (lf 1062963875027697860) (lf 1008911876090232890) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312604388730732592) (lf 936842186350477324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 927836092177694764) (lf 1153052357497307172) (lf 1237015)) (node (lf 4094107669) (lf 7084306415907579953182) (lf 4094107669) (lf 4094107669)) (node (lf 1999044) (lf 12348710968) (lf 1999044) (lf 1999044)) (node (lf 140204578889919) (lf 855774098683625486) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 303139) (lf 107215269527616) (lf 1153049059365027882) (lf 303139)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 855762003652886536) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 7674584206371291693076) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 130853695766576) (lf 7305658333200028598407)) (node (lf 58827026571307) (lf 7527091316375616405520) (lf 1153035866164822072) (lf 58827026571307)) (node (lf 57729796874249) (lf 113254932627502) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194667) (lf 1044913185854963724) (lf 7584194667) (lf 7584194667))) (node (node (lf 87420906365063) (lf 1144021517937393688) (lf 855777398694952996) (lf 87420906365063)) (node (lf 62125695688749) (lf 83566776401944) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858267791) (lf 7527172407557188288576) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800631) (lf 828760191729549324) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759301641) (lf 112163272884270) (lf 8560118003799113007142) (lf 31337759301641)) (node (lf 11437512781245968695318) (lf 86865311285278) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 103367511432038938879508502) (lf 1099000915631702052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3350935) (lf 7674638246268285353998) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 1144026468625399884) (lf 8707691961886615994416) (lf 1026915284114751620)) (node (lf 140200551833759) (lf 1008898681950650408) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 6789203541226405904404) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 1153049057888632852) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 7379382255796850196496) (lf 8781695110963702595632) (lf 31339370061863)) (node (lf 141300197744817) (lf 1144008871808188460) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 3539327) (lf 12752224316) (lf 92918464454789)) (node (lf 33538124898317) (lf 8265042144118633463824) (lf 1153035866433257532) (lf 33538124898317)) (node (lf 1663051) (lf 1144037459110920238) (lf 1663051) (lf 1663051)) (node (lf 69826572574767) (lf 13959299084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44533509398541) (lf 1144003926154002462) (lf 9002812838871671652388) (lf 44533509398541)) (node (lf 97318390276241) (lf 1008889885857628184) (lf 97318390276241) (lf 97318390276241)) (node (lf 62127843434513) (lf 927851481917931592) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753999134952) (lf 129755123646476) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3959644179) (lf 1144021519950659638) (lf 7674638261661448142890) (lf 3959644179)) (node (lf 9076653868811560468630) (lf 1008893184392511518) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 1099000916973879352) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 8707800029585975410702) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3391835) (lf 93469628776486) (lf 1089541)) (node (lf 97318121824421) (lf 711647913478176784) (lf 855787295239274546) (lf 97318121824421)) (node (lf 1663171) (lf 7600923344060025405484) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 8560117987306438590472) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1006739467) (lf 89619862257680) (lf 17181474884) (lf 1006739467)) (node (lf 103915728511147) (lf 711652307900809240) (lf 140753461821550) (lf 103915728511147)) (node (lf 59928820162573) (lf 900819988549009462) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 1071946878649925644) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013707411) (lf 107213926809644) (lf 1044939578161299492) (lf 12013707411)) (node (lf 1089971177395601554) (lf 918817894384107544) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573265) (lf 122606552645644) (lf 123709085573265) (lf 123709085573265)) (node (lf 1711434935858593852) (lf 96766553096206) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1288081172555055118) (lf 13087146042) (lf 1153022671085568042) (lf 1288081172555055118)) (node (lf 12416639129) (lf 918821192918990878) (lf 12416639129) (lf 12416639129)) (node (lf 2089183) (lf 882780298318807048) (lf 2089183) (lf 2089183)) (node (lf 3227943) (lf 12751896596) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 127554758180906) (lf 1006706695)) (node (lf 101716705222793) (lf 9371720687753653223440) (lf 1153055656971763762) (lf 101716705222793)) (node (lf 6912811079) (lf 9371954890327439704108) (lf 6912811079) (lf 6912811079)) (node (lf 7449960491) (lf 8707908112678497615880) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121270329483268) (lf 900827138058944536) (lf 6494001601647080685604) (lf 9887797121270329483268)) (node (lf 61026184060971) (lf 9371702677753190219800) (lf 1153052362060709992) (lf 61026184060971)) (node (lf 129756332400836) (lf 927851479636181050) (lf 129756332400836) (lf 129756332400836)) (node (lf 16577880243) (lf 1098971775351734284) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893331) (lf 94568939651116) (lf 6567833615037838524454) (lf 10268893331)) (node (lf 7852204053) (lf 756691606333358110) (lf 7852204053) (lf 7852204053)) (node (lf 16376168596) (lf 14966980688) (lf 16376168596) (lf 16376168596)) (node (lf 9445881521099197104318) (lf 6936723447322287325198) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 927851485340483656) (lf 1153055656434892842) (lf 1351843)) (node (lf 4094124077) (lf 9371720700947792756776) (lf 4094124077) (lf 4094124077)) (node (lf 1892581) (lf 8781289765007005958152) (lf 1892581) (lf 1892581)) (node (lf 3326257) (lf 6936723450620822208532) (lf 3326257) (lf 3326257)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 103366038880306) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 9371765723749927010320) (lf 9003074058645175894072) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 900825483422728238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 738671705165299724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 107212987285534) (lf 8781415881189735350308) (lf 113810124955783)) (node (lf 35737416622097) (lf 927825091356901400) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405532717199) (lf 9371846814931498893376) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023655) (lf 140749434142732) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988180) (lf 10939662382) (lf 7231970444888118886438) (lf 10330573028832560988180)) (node (lf 101717107957911) (lf 927828389891784734) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 140748629106726) (lf 1630359) (lf 1630359)) (node (lf 3211529) (lf 1153018271159943182) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952419553314) (lf 1144027565989544014) (lf 7231970450385677025328) (lf 88859811120685952419553314)) (node (lf 139650863194270) (lf 7600923341861002149928) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315726437) (lf 130851011411976) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8707664924895688933396) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 91270471270436) (lf 1335429)) (node (lf 57728185999399) (lf 684626315713904656) (lf 1153051258790969392) (lf 57728185999399)) (node (lf 141300197695665) (lf 8264961094718503436332) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274535) (lf 6936741458422261956616) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111941) (lf 878285499884830736) (lf 129754989428796) (lf 110512261111941)) (node (lf 26941055082509) (lf 8265060158517142978576) (lf 1153052359107919932) (lf 26941055082509)) (node (lf 13893214411) (lf 918834384642457654) (lf 13893214411) (lf 13893214411)) (node (lf 110621361578709332567834670) (lf 16375513100) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 97316511015049) (lf 92369915854888) (lf 7674674287159932289060) (lf 97316511015049)) (node (lf 105564995944616) (lf 7527136356769936703512) (lf 105564995944616) (lf 105564995944616)) (node (lf 62128917192781) (lf 8265069198701746569292) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753864818872) (lf 1044949469739221004) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1269899) (lf 109964249595962) (lf 1153018273038991402) (lf 1269899)) (node (lf 3825655833) (lf 7527136360068471586846) (lf 3825655833) (lf 3825655833)) (node (lf 2056347) (lf 17181696190) (lf 2056347) (lf 2056347)) (node (lf 3359007) (lf 8781695092272004923406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 12752044070) (lf 4630585349)) (node (lf 101716705222823) (lf 756683906128085008) (lf 1153024870645727282) (lf 101716705222823)) (node (lf 11953940559313576148996) (lf 7527172396562072010796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807456308923179341512744) (lf 7231970428395444469768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 878288798956634136) (lf 134154378182736) (lf 10403045515)) (node (lf 130304812884139) (lf 7600770210677578252312) (lf 1153051260133146692) (lf 130304812884139)) (node (lf 100344827939109294114947140) (lf 918834387058524214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 846767993437601804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 107213926907948) (lf 8560226089090658467876) (lf 1220629)) (node (lf 7852204083) (lf 9371873814539030609944) (lf 7852204083) (lf 7852204083)) (node (lf 123709085524113) (lf 122608163454988) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884832141406) (lf 12751847438) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 105014032031887) (lf 900827140743299136) (lf 8560136020396645777450) (lf 105014032031887)) (node (lf 12416524441) (lf 9371873817837565493278) (lf 12416524441) (lf 12416524441)) (node (lf 12986944728738600517712) (lf 1071931485486940168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 130851816718356) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 17181261866) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 918813493921431568) (lf 8707709980683172020280) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 918834384642424878) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 1153055654153191432) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 927848735823216664) (lf 7674593222366639472676) (lf 25840603766799)) (node (lf 25841409253391) (lf 7084324427007554584600) (lf 1153055660998295662) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1008918473160097850) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958579) (lf 846773490995822604) (lf 958579) (lf 958579))) (node (node (lf 10671546515) (lf 1144021519279570988) (lf 8560081975002093977638) (lf 10671546515)) (node (lf 7852040213) (lf 774706001218994206) (lf 7852040213) (lf 7852040213)) (node (lf 729111) (lf 1004393987374891044) (lf 729111) (lf 729111)) (node (lf 17249067201) (lf 6936741461720796839950) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351717) (lf 109962102440008) (lf 8707664940288851722288) (lf 1351717)) (node (lf 532541) (lf 927833887449923624) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 90169080578056) (lf 1876131) (lf 1876131)) (node (lf 3522869) (lf 9002776801278559600660) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 129754318340146) (lf 79790579942186610048679940)) (node (lf 128654404575394) (lf 927820693310488592) (lf 936853188714823740) (lf 128654404575394)) (node (lf 128107132035271) (lf 105560632983598) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 1062930883167813644) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 927828394321764490) (lf 107212987383838) (lf 6936768495413189017636) (lf 927828394321764490)) (node (lf 35737416605713) (lf 819738698957897752) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 9371864829330008408128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114783975) (lf 1062950674377408524) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 100066497347638) (lf 140750240399398) (lf 84122774184073)) (node (lf 135802505339063) (lf 819741997492781086) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288921) (lf 140752455024682) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 1153019370671587342) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 123152819290179) (lf 8781496952580097933360) (lf 127005875314855)) (node (lf 35738222010417) (lf 900812291967615016) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (node (lf 3473729) (lf 855785094202720276) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 101166076067876) (lf 1335431)) (node (lf 57727649128485) (lf 711647909048991760) (lf 855785096215986226) (lf 57727649128485)) (node (lf 1153027620231151792) (lf 900814488306401324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 7674638242969750470664) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 819744752043212816) (lf 13960200272) (lf 110512261243017)) (node (lf 59926672416781) (lf 927820695592353808) (lf 140750643249220) (lf 59926672416781)) (node (lf 13893197963) (lf 7379562420672666271798) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712696983758) (lf 801730896981164044) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 96766755192968) (lf 864783498371137576) (lf 1153022670682914852) (lf 96766755192968)) (node (lf 1466419) (lf 9371810764144247308312) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 1144026463994773580) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523833403) (lf 1062977062656868364) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261716) (lf 113260637044794) (lf 9002812842170206535722) (lf 1261716)) (node (lf 4362543145) (lf 9371810767442782191646) (lf 4362543145) (lf 4362543145)) (node (lf 761933) (lf 639585914816921608) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 1153052356020912142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 17181229094) (lf 4630683653)) (node (lf 128105521160359) (lf 6715389541134645952528) (lf 140750240497714) (lf 128105521160359)) (node (lf 112713432342661) (lf 9371846803936382615596) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108608430249) (lf 882809989696618504) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 107212584632344) (lf 134155988795496) (lf 13624500363)) (node (lf 130304812884133) (lf 6346436649659320827928) (lf 1153049061915164752) (lf 130304812884133)) (node (lf 114912724082885) (lf 1144014369366868022) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 801734195516096524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268876933) (lf 878307491996762156) (lf 8781695104366632828964) (lf 10268876933)) (node (lf 3422855189) (lf 6346436652957855711262) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322190992) (lf 11006533668) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141304358985967) (lf 130851414065166) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 999903581552459918) (lf 927848738507571264) (lf 1062953977073467434) (lf 999903581552459918)) (node (lf 11584825526706189451290) (lf 6715389554328785485864) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140752589668560) (lf 6124958618387998687240) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 6567779561946705330196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 12752126000) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 1143993478645399568) (lf 140750240546872) (lf 8560118009301034107016)) (node (lf 1646665) (lf 1144014369366392878) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 828740400519954444) (lf 16846250155) (lf 16846250155))) (node (node (lf 81604190059559036492267526) (lf 107212585173016) (lf 6494019616045590200356) (lf 81604190059559036492267526)) (node (lf 11142328842871013425166) (lf 8264916047727113371672) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 100949364644899552838074382) (lf 1144027563506122810) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 1062946276330831884) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 13086703662) (lf 855781796875747366) (lf 12282159239)) (node (lf 1499191) (lf 7600833264370896437278) (lf 1499191) (lf 1499191)) (node (lf 778263) (lf 122608298524708) (lf 778263) (lf 778263)) (node (lf 3227907) (lf 8781415869095107444750) (lf 3227907) (lf 3227907))) (node (node (lf 774711505958748292) (lf 1008918479804039244) (lf 855785096081768496) (lf 774711505958748292)) (node (lf 12886450348) (lf 7084369471799921393704) (lf 12886450348) (lf 12886450348)) (node (lf 1892515) (lf 97865662087176) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 6936768486617095995412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605869320014209028) (lf 3506557) (lf 12752191544) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 7379562399781945344016) (lf 7674728343549600366652) (lf 1417261)) (node (lf 114912455598217) (lf 109958679560238) (lf 114912455598217) (lf 114912455598217)) (node (lf 1067481769849749676) (lf 11140382732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9002803831672416895012) (lf 9346855575561)) (node (lf 62126769446953) (lf 7600878297068635340824) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 1008911877164236864) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896633) (lf 104466221596684) (lf 16577896633) (lf 16577896633))) (node (node (lf 101165338640532) (lf 900819991971561526) (lf 8781695105466144456742) (lf 101165338640532)) (node (lf 105015642841239) (lf 7600878300367170224158) (lf 105015642841239) (lf 105015642841239)) (node (lf 761883) (lf 1062946276331118640) (lf 761883) (lf 761883)) (node (lf 3326221) (lf 7674692289463813898254) (lf 3326221) (lf 3326221))) (node (node (lf 1035920284480454790) (lf 139648916504688) (lf 1071961176730878000) (lf 1035920284480454790)) (node (lf 175926223011888) (lf 819749693805674540) (lf 175926223011888) (lf 175926223011888)) (node (lf 6778560549) (lf 855774098280972296) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1153022669609173012) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 1153029266679037972) (lf 90117)) (node (lf 31338833174565) (lf 6715299469142098378768) (lf 8781587024572645507120) (lf 31338833174565)) (node (lf 141300197744829) (lf 927836086473179180) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443613413) (lf 6494001586253917896712) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3441023) (lf 130854232637496) (lf 110511187370119)) (node (lf 33538124898341) (lf 9371810759746200797200) (lf 8707800054874742849596) (lf 33538124898341)) (node (lf 1044945627757707400) (lf 1008919572671741998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856929871) (lf 12616957964) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44533509398543) (lf 89620801781790) (lf 7674647265562168016932) (lf 44533509398543)) (node (lf 91882494582086001678942224) (lf 900803493190123544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523123217) (lf 918844282663174216) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248985273) (lf 1071960072789655564) (lf 17248985273) (lf 17248985273))) (node (node (lf 2080595987) (lf 100066497790006) (lf 6567833617236861780010) (lf 2080595987)) (node (lf 9076653869361651925142) (lf 900806791725006878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 140752455090226) (lf 1007643) (lf 1007643)) (node (lf 3522833) (lf 7674728318260832927758) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3424599) (lf 129753378816036) (lf 1335443)) (node (lf 57728186064937) (lf 7526983229984559317008) (lf 8781478939281100046386) (lf 57728186064937)) (node (lf 614467) (lf 1144008871808286764) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8560090965708674318344) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793767399558) (lf 900827137522073616) (lf 2097342) (lf 7379454317793767399558)) (node (lf 90673421238059478307651620) (lf 6198817661073102192664) (lf 140753059168360) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 9371810780636921724982) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712696983758) (lf 936838887815544844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3422724115) (lf 92369916395560) (lf 8781496945983028166692) (lf 3422724115)) (node (lf 133053122240674) (lf 9371846792941266337816) (lf 133053122240674) (lf 133053122240674)) (node (lf 114912858316945) (lf 1004399483054063624) (lf 114912858316945) (lf 114912858316945)) (node (lf 1711434936395595868) (lf 1153002877996924942) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302559) (lf 7516667939) (lf 8560118005998136262698) (lf 1302559)) (node (lf 12953526455) (lf 9371846796239801221150) (lf 12953526455) (lf 12953526455)) (node (lf 778271) (lf 828737101985054728) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 97866467393556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 12752076842) (lf 11074183301)) (node (lf 101716168319113) (lf 7600833256674315042832) (lf 9003074055346641010738) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 927836088755142700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 1153029265873731592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 864780748853870616) (lf 134156391448686) (lf 81000834017446539126980612)) (node (lf 1062952877965025444) (lf 7527028270378879615000) (lf 1153055658985029712) (lf 1062952877965025444)) (node (lf 114362968260804) (lf 105560632983610) (lf 114362968260804) (lf 114362968260804)) (node (lf 1990771) (lf 1044928579017981964) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 927848737165393964) (lf 1153055656032239652) (lf 2080579607)) (node (lf 7852236857) (lf 7379454321087469649950) (lf 7852236857) (lf 7852236857)) (node (lf 1605780) (lf 14966784056) (lf 1605780) (lf 1605780)) (node (lf 140204578824383) (lf 8560027918612425900046) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 319523) (lf 1144019869408149568) (lf 9003074050948594499626) (lf 319523)) (node (lf 4362575931) (lf 7600833269868454576168) (lf 4362575931) (lf 4362575931)) (node (lf 876645) (lf 7674485120582419595272) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 8707601874500905631764) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3482023) (lf 134152230699056) (lf 1122313)) (node (lf 32438747488267) (lf 7600878292670588829712) (lf 8707908139066776682552) (lf 32438747488267)) (node (lf 99135754527527676485877828) (lf 123151745237038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584194661) (lf 1062927584632881164) (lf 7584194661) (lf 7584194661))) (node (node (lf 113809185431687) (lf 774708756708950046) (lf 7674611236765148987428) (lf 113809185431687)) (node (lf 35737416622121) (lf 864774695634190360) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405666967695) (lf 7600959383852160712768) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986798647) (lf 104465550426124) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 113260637044782) (lf 8707691956389057855526) (lf 31337759285257)) (node (lf 11437512781245968597014) (lf 864777994169073694) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827015) (lf 140752454975524) (lf 1827015) (lf 1827015)) (node (lf 3514795) (lf 8560081961807954444302) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1008919579315667022) (lf 9002839867066505691184) (lf 1368103)) (node (lf 105565935550622) (lf 1144006672785031208) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990819) (lf 114358336749576) (lf 1990819) (lf 1990819)) (node (lf 3473723) (lf 6936777493816350752788) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3539273) (lf 9003074038853966594068) (lf 1106053)) (node (lf 26940786663433) (lf 7526956208386795044880) (lf 1153049059767681072) (lf 26940786663433)) (node (lf 106115557171377) (lf 819749694074175532) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547813) (lf 8781397851398063046664) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499205) (lf 13086703651) (lf 107764756545596) (lf 110510650499205)) (node (lf 59927477723179) (lf 900799097828081680) (lf 8781695117560772362300) (lf 59927477723179)) (node (lf 5302231115) (lf 139646433361966) (lf 5302231115) (lf 5302231115)) (node (lf 62129856700463) (lf 15570108428) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44533509398537) (lf 1144021518340046878) (lf 1153019372147982372) (lf 44533509398537)) (node (lf 106114751766673) (lf 83570400378904) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 1008916275210747976) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753999134904) (lf 17181425676) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3959644171) (lf 105564055535674) (lf 8560081977201117233194) (lf 3959644171)) (node (lf 1515577) (lf 86868935262238) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 140752455139384) (lf 1826971) (lf 1826971)) (node (lf 3473689) (lf 8781587005880947834894) (lf 3473689) (lf 3473689)))) (node (node (node (lf 872488965) (lf 3490139) (lf 96768163708966) (lf 872488965)) (node (lf 101716168335525) (lf 9371657637358869921808) (lf 8560136024794692288562) (lf 101716168335525)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 8707691939896383438856) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885787659) (lf 107212048302096) (lf 127557308317776) (lf 2885787659)) (node (lf 130304007577771) (lf 7084261376612771282968) (lf 140753864474740) (lf 130304007577771)) (node (lf 51132458639373) (lf 9371846809433940754486) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856913489) (lf 1098968476816801804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 1062953976670814244) (lf 12013723795)) (node (lf 4094107699) (lf 9371864807339775852568) (lf 4094107699) (lf 4094107699)) (node (lf 123709085556937) (lf 122606955347980) (lf 123709085556937) (lf 123709085556937)) (node (lf 14020074998952721350716) (lf 97866064740366) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1288081172555022350) (lf 139648916504634) (lf 855787294702403626) (lf 1288081172555022350)) (node (lf 106115288604825) (lf 9371864810638310735902) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826975) (lf 936823494652559368) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 114359142055956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 129753781469226) (lf 2617319431)) (node (lf 128105521225897) (lf 819734300642885648) (lf 855787295641927736) (lf 128105521225897)) (node (lf 13893181639) (lf 1144008871808729132) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 8781695088973470040072) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 918823944382414872) (lf 6567788577942053109796) (lf 1171471)) (node (lf 26941189316623) (lf 774702701878804504) (lf 1153055660595642472) (lf 26941189316623)) (node (lf 1695823) (lf 1008916274136809530) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 140748897206284) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671562903) (lf 107213927350316) (lf 6789194543922755797030) (lf 10671562903)) (node (lf 4093943829) (lf 9371702681051725103134) (lf 4093943829) (lf 4093943829)) (node (lf 729171) (lf 15839518828) (lf 729171) (lf 729171)) (node (lf 9445881518900173848766) (lf 855775198195269646) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 1008916278633300040) (lf 6789203556619568693296) (lf 1368227)) (node (lf 499771) (lf 819747494782418984) (lf 499771) (lf 499771)) (node (lf 1925349) (lf 1152999579059339272) (lf 1925349) (lf 1925349)) (node (lf 3375413) (lf 1153012774004375572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 12752142386) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 864770297587777552) (lf 1153051259327840312) (lf 90068884532266470469812234)) (node (lf 114912455614661) (lf 918839882200645678) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 792714901499052044) (lf 7315693645) (lf 7315693645))) (node (node (lf 711647915559436422) (lf 819744752982736926) (lf 1153014974101405732) (lf 711647915559436422)) (node (lf 62126769446959) (lf 1008889885857529880) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297862) (lf 7600977398250670227520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023607) (lf 846777889042399244) (lf 2023607) (lf 2023607))) (node (node (lf 84628054252196339615170568) (lf 13087146030) (lf 7674692302657953431590) (lf 84628054252196339615170568)) (node (lf 135802102669491) (lf 1008893184392413214) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023575) (lf 140748629205030) (lf 2023575) (lf 2023575)) (node (lf 3227913) (lf 6789203537927871021070) (lf 3227913) (lf 3227913))) (node (node (lf 88859811084653856798556166) (lf 1144027568137027662) (lf 7674692308155511570480) (lf 88859811084653856798556166)) (node (lf 1144019871287656606) (lf 8265006128515753967656) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852597349) (lf 134149546344456) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 9002812830075578630164) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 93469494558756) (lf 1597573)) (node (lf 57727112241161) (lf 9371630615761105649680) (lf 1153052358302613552) (lf 57727112241161)) (node (lf 869299194305118384) (lf 819749697698054188) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 1153014972222357512) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001391241) (lf 878288798419763216) (lf 130854501072956) (lf 92919001391241)) (node (lf 59926672416805) (lf 918813496337596432) (lf 1153055657642852412) (lf 59926672416805)) (node (lf 15772262603) (lf 1008906378532044854) (lf 15772262603) (lf 15772262603)) (node (lf 110620845065368920025317422) (lf 2097164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114908697059465) (lf 92362869375011) (lf 8560118002699601379364) (lf 114908697059465)) (node (lf 105564995944592) (lf 7600923333064909127704) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395921) (lf 927853680941187148) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056315) (lf 1062963868517138444) (lf 2056315) (lf 2056315))) (node (node (lf 10671579283) (lf 112161125400634) (lf 6789203553321033809962) (lf 10671579283)) (node (lf 35737953558569) (lf 7600923336363444011038) (lf 35737953558569) (lf 35737953558569)) (node (lf 137453853294746) (lf 140753059438696) (lf 137453853294746) (lf 137453853294746)) (node (lf 3408159) (lf 1153049057485979662) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 127554489745446) (lf 1409392645)) (node (lf 97318121824393) (lf 7084306408210998558736) (lf 1044939579100823602) (lf 97318121824393)) (node (lf 11953940561512599404548) (lf 7600959372857044434988) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282128667113555558440) (lf 7674692286165279014920) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 774708756306296856) (lf 17181573200) (lf 11476787339)) (node (lf 103915728511141) (lf 8264852997332330070040) (lf 1153052359644790852) (lf 103915728511141)) (node (lf 100344237589254090412032012) (lf 9371864823832450269238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722695729) (lf 1044926379994693644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876947) (lf 864785690750451747) (lf 8707800041680603316260) (lf 10268876947)) (node (lf 4094058533) (lf 1008889886931681304) (lf 4094058533) (lf 4094058533)) (node (lf 1008921229322191048) (lf 17181696012) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884832075870) (lf 114358739402766) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 105014031999119) (lf 918839888039215168) (lf 8707709972986590625834) (lf 105014031999119)) (node (lf 864792845495894168) (lf 1008893185466564638) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348696) (lf 140746615259144) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 134150351650836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 97868346441776) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 927820693310390288) (lf 9002857885863061717048) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 927841584031383598) (lf 13893165191) (lf 13893165191)) (node (lf 16846282987) (lf 9529573388) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 1008895936929988632) (lf 8560036937906308562980) (lf 43432789811215)) (node (lf 61026049810471) (lf 7379472332187444281368) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 112157702848570) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 958565) (lf 882802288551657484) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 100066497314862) (lf 1153018272770555942) (lf 12282159251)) (node (lf 11363464596172407341076) (lf 7084324430306089467934) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 680007) (lf 1004399484933111844) (lf 680007) (lf 680007)) (node (lf 17248821441) (lf 855777397218557966) (lf 17248821441) (lf 17248821441))) (node (node (lf 3020234789) (lf 109958679560259) (lf 9002812845468741419056) (lf 3020234789)) (node (lf 4362575917) (lf 1008898681950552104) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 91268592222216) (lf 1925351) (lf 1925351)) (node (lf 3359031) (lf 1153014973027663892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 134152364916786) (lf 79791760605864921497911300)) (node (lf 1053936882281627786) (lf 1008885487811117072) (lf 1044939579771912252) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 1144019866924613678) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 1098959680723648524) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927828394321764486) (lf 864780749256523806) (lf 7674638258362913259556) (lf 927828394321764486)) (node (lf 62126769446957) (lf 7084369463003828371480) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092016033906830) (lf 8265069192104676802624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114783927) (lf 1071957873766367244) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094462601) (lf 107214597996598) (lf 1153029267886997542) (lf 101715094462601)) (node (lf 101717107859607) (lf 7084369466302363254814) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 1004403883784994864) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 855785093800067086) (lf 3195149) (lf 3195149))) (node (node (lf 127005875298439) (lf 123158389456992) (lf 1153024870511509552) (lf 127005875298439)) (node (lf 1441187618913452080) (lf 8265069178910537269288) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693637) (lf 6567779555349635563528) (lf 7315693637) (lf 7315693637)) (node (lf 3506497) (lf 7674674278363839266836) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 103365099356196) (lf 1597575)) (node (lf 31338833158153) (lf 6715326490739862650896) (lf 7231952437086679138354) (lf 31338833158153)) (node (lf 1153027620231119024) (lf 918828887084318764) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 8560081958509419560968) (lf 15638257831) (lf 15638257831))) (node (node (lf 6198790635083801870468) (lf 878301992559493136) (lf 15570813032) (lf 6198790635083801870468)) (node (lf 33538124849165) (lf 9371873810140984098832) (lf 1044949475510779984) (lf 33538124849165)) (node (lf 15772246155) (lf 7527136373262611120182) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663206) (lf 828752495148040204) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114358941237384) (lf 878307491728326696) (lf 855787294299750436) (lf 114358941237384)) (node (lf 3959873587) (lf 7527172385566955733016) (lf 3959873587) (lf 3959873587)) (node (lf 62127843385361) (lf 1008919573745631310) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114816755) (lf 140753058463756) (lf 17114816755) (lf 17114816755))) (node (node (lf 12617728148) (lf 113254932701242) (lf 1153019372550635562) (lf 12617728148)) (node (lf 4362543129) (lf 7527172388865490616350) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 9126903816) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 1153055654555844622) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 96768432144426) (lf 4630814725)) (node (lf 128104447402121) (lf 774698304637599760) (lf 1153029268692303922) (lf 128104447402121)) (node (lf 15369576645) (lf 7600977387255553949740) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 936853185225162760) (lf 15638241481) (lf 15638241481))) (node (node (lf 909820593553129611) (lf 819744752580083736) (lf 17181769832) (lf 909820593553129611)) (node (lf 846773498580123812) (lf 756688303369289752) (lf 8781713142954398154832) (lf 846773498580123812)) (node (lf 130306155323595) (lf 900825483422728250) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312605488510992432) (lf 828755793682972684) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253525) (lf 900814494413422636) (lf 1153049058962374692) (lf 1253525)) (node (lf 7852154917) (lf 756691601904173086) (lf 7852154917) (lf 7852154917)) (node (lf 1008921229322158224) (lf 14966620196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141304358985919) (lf 17181032462) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 999903581552427150) (lf 1008911880586788928) (lf 140750240432170) (lf 999903581552427150)) (node (lf 11585104750433446281258) (lf 774711498777133096) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101313232) (lf 6272532570977943535624) (lf 15101313232) (lf 15101313232)) (node (lf 3457325) (lf 6789140490831622602772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 114361021104176) (lf 13355835527)) (node (lf 1400875) (lf 819734300911386640) (lf 8707746009480191049784) (lf 1400875)) (node (lf 57729796874309) (lf 105557411708974) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 846754799297871884) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723237347941498886) (lf 1143997876691820568) (lf 6567806592340562624548) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 774702706307989528) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 123152819290170) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800691) (lf 1071953475719790604) (lf 8523800691) (lf 8523800691))) (node (node (lf 6715326495144419672198) (lf 105564055535662) (lf 8560090982201348735014) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 8264916051025648255006) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 1044957720103157796) (lf 974919) (lf 974919)) (node (lf 3252619) (lf 1153014972625010702) (lf 3252619) (lf 3252619))) (node (node (lf 1026915284316102818) (lf 112161125695564) (lf 7231952435987167510576) (lf 1026915284316102818)) (node (lf 106115691372703) (lf 8264961092519480180776) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990891) (lf 101164197019656) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 8707655917696434176020) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 107764488110136) (lf 84122371432583)) (node (lf 26941055131685) (lf 7527136352371890192400) (lf 8560172059089269456956) (lf 26941055131685)) (node (lf 128106595131529) (lf 1144024264971190318) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833036972) (lf 11408850956) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 26939175854093) (lf 927848736225869854) (lf 1153018272636338212) (lf 26939175854093)) (node (lf 62125695639569) (lf 8264961083723387158552) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434573) (lf 9371954901322555981888) (lf 62127843434573) (lf 62127843434573)) (node (lf 17249001705) (lf 882808885621522444) (lf 17249001705) (lf 17249001705))) (node (node (lf 828746454143238280) (lf 927841589735833654) (lf 1153049059096592422) (lf 828746454143238280)) (node (lf 105015642742935) (lf 8264961087021922041886) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 140752455073840) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 8560136005003482988558) (lf 3293455) (lf 3293455))) (node (node (lf 8486322021408760414342) (lf 5829855753602429288464) (lf 140750240481328) (lf 8486322021408760414342)) (node (lf 175926222979120) (lf 94561892679724) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906709733) (lf 7231862342004387381256) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 855787293226008596) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 9002947938064399990804) (lf 90119)) (node (lf 22542605918217) (lf 684626312090026000) (lf 1153035865627951152) (lf 22542605918217)) (node (lf 106115691389105) (lf 1008900880973807660) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 6567788562548890320904) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111943) (lf 3473791) (lf 134152767569976) (lf 110512261111943)) (node (lf 24741897609229) (lf 7527172381168909221904) (lf 8781587031169715273788) (lf 24741897609229)) (node (lf 1044949476249747592) (lf 113257214492718) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856897103) (lf 1556492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 26939175837705) (lf 86868935335966) (lf 8560090981101837107236) (lf 26939175837705)) (node (lf 91882494649641645356941328) (lf 918817891968040984) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192783) (lf 9371864833728054919240) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443580601) (lf 140750105313292) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080595979) (lf 107214598438966) (lf 6789194546121779052586) (lf 2080595979)) (node (lf 9076626847213796245654) (lf 918821190502924318) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 122608298688568) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375385) (lf 1153029266276384782) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3490135) (lf 134151425392676) (lf 1597587)) (node (lf 57727649128457) (lf 7600770206279531741200) (lf 9002839868166017318962) (lf 57727649128457)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1153019370268934152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793767399556) (lf 918841536031588368) (lf 127556503011396) (lf 7379454317793767399556)) (node (lf 90673421238059478307602444) (lf 6346391613663047041048) (lf 1071986466437841004) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 7527172402059630149686) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 1044925280483049484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 1144021519011135528) (lf 9002857874867945439268) (lf 10134659219)) (node (lf 1089971177395601554) (lf 7600977376260437671960) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 1044957718224109576) (lf 123709085573321) (lf 123709085573321)) (node (lf 1711434936395595836) (lf 90169483231246) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10551960965571011592206) (lf 10939662394) (lf 8707691958588081111082) (lf 10551960965571011592206)) (node (lf 101717107875993) (lf 7600977379558972555294) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 846751500762972168) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 101165002326036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 107763548586026) (lf 13221666949)) (node (lf 128105521160357) (lf 8264916043329066860560) (lf 1153051258925187122) (lf 128105521160357)) (node (lf 1630279) (lf 9371873825534146887724) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 8560226073697495678984) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270329483274) (lf 878307490654584856) (lf 17181818990) (lf 9887797121270329483274)) (node (lf 26941189349415) (lf 8264898033328603856920) (lf 8781713156148537688168) (lf 26941189349415)) (node (lf 129756332400842) (lf 1144019866924613690) (lf 129756332400842) (lf 129756332400842)) (node (lf 16846332147) (lf 1062942977795899404) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 1008900885470511148) (lf 6789167522324991524902) (lf 3691192343)) (node (lf 3825508373) (lf 7600815249972386922526) (lf 3825508373) (lf 3825508373)) (node (lf 1998996) (lf 12617146428) (lf 1998996) (lf 1998996)) (node (lf 9445881521099734106334) (lf 8781388847497343172622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 1144021520621748288) (lf 1153051258388316202) (lf 352291)) (node (lf 35738222026797) (lf 8264916056523206393896) (lf 35738222026797) (lf 35738222026797)) (node (lf 876647) (lf 8559928836122088685576) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 9002749779680795328532) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13745036271623) (lf 3506545) (lf 17181311024) (lf 13745036271623)) (node (lf 58827831894059) (lf 8264961079325340647440) (lf 1153049060304551992) (lf 58827831894059)) (node (lf 99135164195684672269221896) (lf 7516667950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584194637) (lf 1071934784021839884) (lf 7584194637) (lf 7584194637))) (node (node (lf 113810124972175) (lf 878296495940796446) (lf 8560054952304818077732) (lf 113810124972175)) (node (lf 26941189333009) (lf 900803493190025240) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405532717255) (lf 8265042170506912530496) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023667) (lf 1062947375842476044) (lf 2023667) (lf 2023667))) (node (node (lf 10330428896601853558792) (lf 123156241842222) (lf 1153022670817132582) (lf 10330428896601853558792)) (node (lf 105015777091763) (lf 900806791724908574) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826967) (lf 1004399485067329574) (lf 1826967) (lf 1826967)) (node (lf 3547567) (lf 8707655914397899292686) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 113260637323342) (lf 1153022671488221232) (lf 30239724216359)) (node (lf 139650863194294) (lf 7379562412976084877352) (lf 139650863194294) (lf 139650863194294)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 855781795667787796) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1153051256911921172) (lf 1138821)) (node (lf 57727649128487) (lf 7600743184681767469072) (lf 8781713125362212110384) (lf 57727649128487)) (node (lf 141300197728441) (lf 7084369473998944649260) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 1153012773199069192) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 123156241842243) (lf 114361826410556) (lf 92919001325701)) (node (lf 59926403964941) (lf 9371846788543219826704) (lf 1153049060572987452) (lf 59926403964941)) (node (lf 7181295691) (lf 864791188308705334) (lf 7181295691) (lf 7181295691)) (node (lf 69826438324271) (lf 15838576652) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035389090457605750796) (lf 774711505823563816) (lf 6936804524210208047140) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 1143997876692008984) (lf 106114751733905) (lf 106114751733905)) (node (lf 62127843418185) (lf 9371954905720602493000) (lf 62127843418185) (lf 62127843418185)) (node (lf 135256306679992) (lf 936856480001851404) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302683) (lf 107215269134394) (lf 8707655929791062081578) (lf 1302683)) (node (lf 4362543159) (lf 1144001175226892318) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 122608298721340) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 1153035863346249742) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 101166210285606) (lf 1409359877)) (node (lf 92919941079177) (lf 6346436645261274316816) (lf 8781496953679609561138) (lf 92919941079177)) (node (lf 11953940561512800755778) (lf 864785693971841068) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129453998121) (lf 1153022668803866632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033271307) (lf 1144003925214478352) (lf 129756331606096) (lf 5033271307)) (node (lf 103915460059301) (lf 7379409281792660979736) (lf 1153035866970128452) (lf 103915460059301)) (node (lf 59928551661581) (lf 7600977392753112088630) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 140748494503948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 878301994438541356) (lf 140750240383012) (lf 12013756563)) (node (lf 3825623077) (lf 8265069170114444247064) (lf 3825623077) (lf 3825623077)) (node (lf 114912724066449) (lf 122607358050316) (lf 114912724066449) (lf 114912724066449)) (node (lf 1711431637323710524) (lf 101164599672846) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10551960965571011592206) (lf 139651063988282) (lf 7231970447087142141994) (lf 10551960965571011592206)) (node (lf 12953526441) (lf 8265069173412979130398) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 1044909887320064008) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 127553281785876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 130853293113386) (lf 2617368583)) (node (lf 128104984289417) (lf 79168729890832) (lf 7231970454783723536440) (lf 128104984289417)) (node (lf 15503794375) (lf 100059450884142) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 1153049057083326472) (lf 16846266603) (lf 16846266603))) (node (node (lf 43431850270731) (lf 918841536568459288) (lf 6789149506826970382372) (lf 43431850270731)) (node (lf 61026184060967) (lf 6715389545532692463640) (lf 1153052362329145452) (lf 61026184060967)) (node (lf 61028331806735) (lf 109958679560250) (lf 61028331806735) (lf 61028331806735)) (node (lf 1126035163149394098) (lf 801737494051029004) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10268893319) (lf 1144008871808172067) (lf 6936768496512700645414) (lf 10268893319)) (node (lf 7852236837) (lf 774706000413687838) (lf 7852236837) (lf 7852236837)) (node (lf 729159) (lf 2097235) (lf 729159) (lf 729159)) (node (lf 9408965512754617893054) (lf 8560036925811680657422) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 1008916280780783688) (lf 6936777509209513541680) (lf 1400995)) (node (lf 4094124077) (lf 92362869424168) (lf 4094124077) (lf 4094124077)) (node (lf 1990885) (lf 81372987424776) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 6567806583544469602324) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 107764085456946) (lf 40134926016521)) (node (lf 129204227498123) (lf 900799095143612432) (lf 1153055657374416952) (lf 129204227498123)) (node (lf 128106595147973) (lf 927847081589604398) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 801722100888010764) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600770206283894702214) (lf 878301993499017246) (lf 6567833613938326896676) (lf 7600770206283894702214)) (node (lf 62125695688721) (lf 83570400280600) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191291231262545068174) (lf 8265060184905422045248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783987) (lf 882806686598234124) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 139648916504622) (lf 8560136018197622521894) (lf 10330573028832560988168)) (node (lf 105015777091751) (lf 86868935163934) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830006422) (lf 1004399485335765034) (lf 135254830006422) (lf 135254830006422)) (node (lf 3293449) (lf 855781795265134606) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 123152819290147) (lf 8560136023695180660784) (lf 88859811120682653817520134)) (node (lf 139650796011678) (lf 864783494948585512) (lf 139650796011678) (lf 139650796011678)) (node (lf 7047258181) (lf 17180983304) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 1153019371074240532) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 96768029491236) (lf 1138823)) (node (lf 31339370061861) (lf 6198817656675055681552) (lf 1153055656837546032) (lf 31339370061861)) (node (lf 9445602264933595545776) (lf 9371765739143089799212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 6789194527430081380360) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 89619861717008) (lf 134153036005436) (lf 110511187435657)) (node (lf 33538393350157) (lf 9371864802941729341456) (lf 936856487383924804) (lf 33538393350157)) (node (lf 13758980235) (lf 100063074795574) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485263) (lf 765702099425329164) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559503) (lf 92363473502248) (lf 8707691955289546227748) (lf 114910844559503)) (node (lf 105564995911824) (lf 8265006119719660945432) (lf 105564995911824) (lf 105564995911824)) (node (lf 62127843418129) (lf 9371873843126332932172) (lf 62127843418129) (lf 62127843418129)) (node (lf 1040507) (lf 1071971067906097164) (lf 1040507) (lf 1040507))) (node (node (lf 10671579275) (lf 112163272884282) (lf 855781797144182826) (lf 10671579275)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321741) (lf 140753326932051) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 8781713106670514438158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 129753513033766) (lf 2483134469)) (node (lf 128104984289447) (lf 8264898028930557345808) (lf 1062953977610338354) (lf 128104984289447)) (node (lf 13758963909) (lf 8265042159511796252716) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 8560136001704948105224) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 878296495538143256) (lf 129757942218856) (lf 13624270987)) (node (lf 130304007577765) (lf 711652311524687896) (lf 8707908152260916215888) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 927841586313281590) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722499121) (lf 140748628738060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 864785697394393132) (lf 9002947946860493013028) (lf 10268876947)) (node (lf 4094058517) (lf 9371954879332323426328) (lf 4094058517) (lf 4094058517)) (node (lf 8265082710607389065360) (lf 122608298344462) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640414) (lf 127552879132686) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 999886538786652302) (lf 918841539252813888) (lf 8781496949281563050026) (lf 999886538786652302)) (node (lf 33539064487979) (lf 1144001175227334686) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348688) (lf 78074452492296) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309867) (lf 17181081620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 101166881374256) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1008885487811018768) (lf 1153024871048380472) (lf 8560118005452542083208)) (node (lf 15503777927) (lf 1008906378532012078) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 738668406630367244) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863553039) (lf 1008913529116033048) (lf 8781397866791225835556) (lf 43433863553039)) (node (lf 61026049810447) (lf 7527046284777389129752) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1144026463994478650) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007283) (lf 936845484885409804) (lf 2007283) (lf 2007283))) (node (node (lf 10671546503) (lf 107214597963822) (lf 6789203551122010554406) (lf 10671546503)) (node (lf 11363716799950966112276) (lf 7379472335485979164702) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 974931) (lf 1004400584444756004) (lf 974931) (lf 974931)) (node (lf 141304291655872) (lf 7674611224670521081870) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 88255274378863047984037892) (lf 109964249923656) (lf 1153019372953288752) (lf 88255274378863047984037892)) (node (lf 499757) (lf 1144006672784932904) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 93467615510536) (lf 1990887) (lf 1990887)) (node (lf 3408183) (lf 6567833605142233874452) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605869319544422404) (lf 3441021) (lf 17181327410) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 79172353867792) (lf 1098982775300456508) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 927851479636181038) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233612) (lf 140747420631052) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 927828394254614662) (lf 878307491057238046) (lf 8560081973902582349860) (lf 927828394254614662)) (node (lf 62125695672337) (lf 7379517368183718068248) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 927847083871420480) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 1098979471933243404) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 8560226090190170095654) (lf 101715094446217)) (node (lf 135802102669479) (lf 7379517371482252951582) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 1004406082808283184) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 855787292823355406) (lf 3244301) (lf 3244301))) (node (node (lf 819747502366670982) (lf 1144037461594194016) (lf 1044939578966605872) (lf 819747502366670982)) (node (lf 1441187618913452080) (lf 1008898683024703528) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 6789140484234552836104) (lf 7315693605) (lf 7315693605)) (node (lf 3522881) (lf 8707691946493453205524) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 12752027684) (lf 1204363)) (node (lf 57728185999397) (lf 711647909854298128) (lf 7674674294856513683506) (lf 57728185999397)) (node (lf 1153027620096901296) (lf 927836086473277484) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 1153018270757289992) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 107212047859728) (lf 15839248492) (lf 7379382255801213173892)) (node (lf 59927477723173) (lf 1008885488885170192) (lf 140751448555600) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 7600923349557583544374) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407344877774) (lf 846766893925957644) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 936845489248256136) (lf 927833893154439208) (lf 7674692301558441803812) (lf 936845489248256136)) (node (lf 3691405331) (lf 7600959361861928157208) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192721) (lf 1144027563506401358) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114816747) (lf 1099008059235991564) (lf 17114816747) (lf 17114816747))) (node (node (lf 1540250) (lf 113262784528442) (lf 6936804527508742930474) (lf 1540250)) (node (lf 3825541145) (lf 7600959365160463040542) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 738665108095467528) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 90169885884436) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 97867943788586) (lf 10000343173)) (node (lf 101716705222821) (lf 7084324422609508073488) (lf 9002947954557074407474) (lf 101716705222821)) (node (lf 13490495621) (lf 918828889500385324) (lf 13490495621) (lf 13490495621)) (node (lf 15638241449) (lf 1044939576282251272) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217707533) (lf 878301993096364056) (lf 130857722298476) (lf 42334217707533)) (node (lf 1062946280693907620) (lf 6715371531134182948888) (lf 9003074071839315427408) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 918839882200645690) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577312605488510795824) (lf 846770192460890124) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 900827139401121836) (lf 9003074047650059616292) (lf 10268876933)) (node (lf 7852154901) (lf 6715371534432717832222) (lf 7852154901) (lf 7852154901)) (node (lf 1008921229187940496) (lf 14966718512) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141304358953199) (lf 6493992582353198022670) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 1153029268155433002) (lf 8191210140077751713934)) (node (lf 11585104750433446281242) (lf 7084324435803647606824) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17181712606) (lf 6493893499862860808200) (lf 17181712606) (lf 17181712606)) (node (lf 3359023) (lf 6936714443421567451156) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 127555160834096) (lf 11208417415)) (node (lf 32438747504683) (lf 7084369458605781860368) (lf 1153029269094957112) (lf 32438747504683)) (node (lf 44535120437257) (lf 109955995090990) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 104463134212108) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 1144003925751349272) (lf 6789167521225479897124) (lf 87420906365067)) (node (lf 35737416622125) (lf 9371720692151699734552) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967755) (lf 1144037459110920250) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896951) (lf 1098975073886666764) (lf 7986896951) (lf 7986896951))) (node (node (lf 1253401) (lf 107215269134382) (lf 1153019372282200102) (lf 1253401)) (node (lf 11437233557518980268054) (lf 774706004842872862) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 581655) (lf 1062939679261351972) (lf 581655) (lf 581655)) (node (lf 3293443) (lf 6936768483318561112078) (lf 3293443) (lf 3293443))) (node (node (lf 8412490009117514285188) (lf 112163273179212) (lf 7674674293757002055728) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 819747498674798632) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925315) (lf 103363220307976) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 9002803822876323872788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 114361557975096) (lf 92918464454791)) (node (lf 33538393350187) (lf 7600923328666862616592) (lf 8781532987974186729532) (lf 33538393350187)) (node (lf 128107132035209) (lf 927853678659469358) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 11811553292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898509) (lf 1008895937332641822) (lf 6789203550022498926628) (lf 44531361898509)) (node (lf 62126769446929) (lf 819738702581776408) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523155985) (lf 1144019866925006912) (lf 44535523155985) (lf 44535523155985)) (node (lf 17249001657) (lf 936852081955274764) (lf 17249001657) (lf 17249001657))) (node (node (lf 101165338640520) (lf 927848737836482614) (lf 1153051258119880742) (lf 101165338640520)) (node (lf 135802505322663) (lf 819742001116659742) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007699) (lf 1004403883919212594) (lf 1007699) (lf 1007699)) (node (lf 3375377) (lf 8781496933888400261134) (lf 3375377) (lf 3375377))) (node (node (lf 1035927981061849222) (lf 6198790635077291409424) (lf 1153029268558086192) (lf 1035927981061849222)) (node (lf 1441187618913452080) (lf 864785690750468140) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 9002857866071852417044) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 1153035863748902932) (lf 548871)) (node (lf 57727112241189) (lf 7084234350616960499728) (lf 8707908134668730171440) (lf 57727112241189)) (node (lf 141300197744825) (lf 94565516558380) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 6936723444023752441864) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 3506559) (lf 17181376568) (lf 84122371432581)) (node (lf 59926403964965) (lf 7600959357463881646096) (lf 9002947960054632546364) (lf 59926403964965)) (node (lf 1044949476249731208) (lf 123152819290158) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826572574799) (lf 13153894412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361882121) (lf 107212987826206) (lf 8707664933691781955620) (lf 44531361882121)) (node (lf 106114751766697) (lf 927825091356999704) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412305) (lf 8265069196502723313736) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248886969) (lf 114361960628236) (lf 17248886969) (lf 17248886969))) (node (node (lf 3959676955) (lf 1144014371850010678) (lf 6936768498711723900970) (lf 3959676955)) (node (lf 9076653869361651826838) (lf 927828389891883038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1062972119954849848) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 8560226076996030562318) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 17181212708) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 8264852992934283558928) (lf 1153022671622438962) (lf 57728185999369)) (node (lf 1630403) (lf 7527136367765052981292) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 6936804508817045258248) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 1008913528579162128) (lf 129755526299716) (lf 1138699)) (node (lf 97318390292645) (lf 711652307095502872) (lf 140753327603820) (lf 97318390292645)) (node (lf 44535388872717) (lf 8265042165009354391606) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 1062939679260966924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 94568939110444) (lf 1153024869706203172) (lf 10403094675)) (node (lf 133052920774802) (lf 8265060162915189489688) (lf 133052920774802) (lf 133052920774802)) (node (lf 114912858284177) (lf 140752454746120) (lf 114912858284177) (lf 114912858284177)) (node (lf 1711434936395464764) (lf 91268994875406) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 1288081172555055126) (lf 7516741690) (lf 9002839863767970807850) (lf 1288081172555055126)) (node (lf 12416639145) (lf 8265060166213724373022) (lf 12416639145) (lf 12416639145)) (node (lf 1827023) (lf 104462731542536) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 103364025614356) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 114360618450986) (lf 13221798021)) (node (lf 128104447385737) (lf 774698308261478416) (lf 1153052358436831282) (lf 128104447385737)) (node (lf 5302198343) (lf 1008900882047959084) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 1153035862943596552) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 900809545872900120) (lf 17181868148) (lf 9887797121270128132100)) (node (lf 26941189349391) (lf 756688307798474776) (lf 1153051262549065832) (lf 26941189349391)) (node (lf 129756131049668) (lf 918844280247222330) (lf 129756131049668) (lf 129756131049668)) (node (lf 16443662515) (lf 1071950177184858124) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 1153014974235623462) (lf 3691241495)) (node (lf 7852204069) (lf 8264898036627138740254) (lf 7852204069) (lf 7852204069)) (node (lf 16376168596) (lf 14966816828) (lf 16376168596) (lf 16376168596)) (node (lf 9445881521099733975230) (lf 1153011674090078222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 918844288233209928) (lf 1153052357899960362) (lf 417827)) (node (lf 4362575931) (lf 774711502401011752) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 8707502788712033533960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309873) (lf 1153011674492731412) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 101167015591986) (lf 13745036271621)) (node (lf 90067113590792198824411146) (lf 819734304535265296) (lf 8781713129760258621496) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877768) (lf 139646432919598) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584194605) (lf 9932275724) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955787) (lf 89620801241118) (lf 8707628904894762926116) (lf 113810124955787)) (node (lf 62125695688745) (lf 918817891967942680) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 900825486107148352) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089207) (lf 1098976173398310924) (lf 2089207) (lf 2089207))) (node (node (lf 10330573011789929414664) (lf 123158389325870) (lf 855787294433968166) (lf 10330573011789929414664)) (node (lf 101717107957927) (lf 918821190502826014) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 1044957720237375526) (lf 2023623) (lf 2023623)) (node (lf 3178761) (lf 8781442890692871716878) (lf 3178761) (lf 3178761))) (node (node (lf 88858040197222780681601030) (lf 113262784806990) (lf 855787295105056816) (lf 88858040197222780681601030)) (node (lf 1144019871287656606) (lf 7527136365566029725736) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674647256766074994708) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1153055654958497812) (lf 1204357)) (node (lf 31338833174537) (lf 8264825971336519286800) (lf 9003074054247129382960) (lf 31338833174537)) (node (lf 141300197728433) (lf 7379517379178834346028) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449944167) (lf 6789167505832317108232) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 734170311808974864) (lf 127555966140476) (lf 110511187370117)) (node (lf 33538393350181) (lf 7600977371862391160848) (lf 1153051259596275772) (lf 33538393350181)) (node (lf 99740291179273090748661770) (lf 900819985864540214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438094895) (lf 15972810764) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10035389090457605750792) (lf 878296496611885096) (lf 855785095276462116) (lf 10035389090457605750792)) (node (lf 864788446778294416) (lf 7379562404179991855128) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 1144024264971518024) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753999036600) (lf 140750642249740) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1269907) (lf 109962102112314) (lf 9002803834970951778346) (lf 1269907)) (node (lf 3825655849) (lf 7379562407478526738462) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 1004417078730031164) (lf 1663131) (lf 1663131)) (node (lf 3522841) (lf 8707908115977032499214) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 103365233573926) (lf 2483101701)) (node (lf 128104447402149) (lf 6715371526736136437776) (lf 9002857882564526833714) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 9371810775139363586092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040680) (lf 855787292420702216) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885804043) (lf 734173610880778264) (lf 130855843250256) (lf 2885804043)) (node (lf 130303739125925) (lf 7526983234382605828120) (lf 1153049061109858372) (lf 130303739125925)) (node (lf 59929625468941) (lf 8265060179407863906358) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856716849) (lf 828753594659684364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 801725406134829203) (lf 94568939208748) (lf 1153029267752779812) (lf 801725406134829203)) (node (lf 3825623061) (lf 927825093638864920) (lf 3825623061) (lf 3825623061)) (node (lf 123709085556881) (lf 122607894986764) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 103363622961166) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 900825489529700416) (lf 7674692304856976687146) (lf 87421577519247)) (node (lf 12953526425) (lf 927828392173748254) (lf 12953526425) (lf 12953526425)) (node (lf 12986944728738600517712) (lf 1062924286097981448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 129752305074196) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 134151828045866) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 864770297587679248) (lf 7674692312553558081592) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 864791188308672558) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 1153051256106614792) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 927831143637172248) (lf 6936723459416915230756) (lf 17043571204103)) (node (lf 61026184060943) (lf 774702702684110872) (lf 1153055660864077932) (lf 61026184060943)) (node (lf 43435743043599) (lf 1144024264971190330) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 828759092217905164) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 1144008874291871788) (lf 7674638259462424887334) (lf 12282175639)) (node (lf 7852236821) (lf 6715389548831227346974) (lf 7852236821) (lf 7852236821)) (node (lf 974937) (lf 2097375) (lf 974937) (lf 974937)) (node (lf 17249067233) (lf 6789167509130851991566) (lf 17249067233) (lf 17249067233))) (node (node (lf 1466531) (lf 109958679560227) (lf 855781797546836016) (lf 1466531)) (node (lf 4362575917) (lf 864783491727212584) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1153002877594271752) (lf 1876163) (lf 1876163)) (node (lf 3424565) (lf 6789167512429386874900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 114361155321906) (lf 40134926082057)) (node (lf 94569476931722) (lf 918813493921529872) (lf 882809993186279484) (lf 94569476931722)) (node (lf 110514274869385) (lf 1008911876090232878) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 828743699054886924) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927820697673220230) (lf 89620801339422) (lf 6789194542823244169252) (lf 927820697673220230)) (node (lf 35737416605737) (lf 1143997876691910680) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 918839884616663104) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 1044936275599491084) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560971784) (lf 139651063988270) (lf 9002857875967457067046) (lf 10330573028832560971784)) (node (lf 105015777091735) (lf 1144001175226794014) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288969) (lf 1004406082405629994) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 8781451897892126474254) (lf 3326217) (lf 3326217))) (node (node (lf 100616656707719) (lf 123156241973344) (lf 8707709976285125509168) (lf 100616656707719)) (node (lf 1581121) (lf 9371810772940340330536) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 6936804515414115024916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 97867541135396) (lf 1204359)) (node (lf 26940786647049) (lf 6346391609265000529936) (lf 6936804531906789441586) (lf 26940786647049)) (node (lf 1153027620231151800) (lf 864785690750566444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 6936768480020026228744) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261177481) (lf 107212047761424) (lf 17181409340) (lf 110512261177481)) (node (lf 59927477755949) (lf 8265069165716397735952) (lf 1044942878441013316) (lf 59927477755949)) (node (lf 15772278987) (lf 1144014369366425654) (lf 15772278987) (lf 15772278987)) (node (lf 140203773452495) (lf 792723697592205324) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844559497) (lf 107213658472488) (lf 9002839860469435924516) (lf 114910844559497)) (node (lf 864788446778294416) (lf 864774698855563288) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 62128917192777) (lf 1008918474234003532) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007675) (lf 140751447654412) (lf 1007675) (lf 1007675))) (node (node (lf 12684845205) (lf 113254932627491) (lf 8707664936990316838954) (lf 12684845205)) (node (lf 31339772715033) (lf 864777997390446622) (lf 31339772715033) (lf 31339772715033)) (node (lf 794717) (lf 140753462091886) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 1153051256509267982) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 130853024677926) (lf 4630618117)) (node (lf 101716168335497) (lf 774698303832293392) (lf 1071961176865095730) (lf 101716168335497)) (node (lf 125907840344261) (lf 900814490990870572) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257833) (lf 1153024867827154952) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476885643) (lf 89620398587928) (lf 130857453863016) (lf 11476885643)) (node (lf 130304812916909) (lf 9371657641756916432920) (lf 8781695128555888640080) (lf 130304812916909)) (node (lf 100344827939109294114897932) (lf 1008906379606097974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 792726996127137804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220755) (lf 864785690951942188) (lf 1153035864822644772) (lf 1220755)) (node (lf 7852236851) (lf 1143997876692451352) (lf 7852236851) (lf 7852236851)) (node (lf 941365585509941392) (lf 140752454844436) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 14093884496544902529118) (lf 129751902421006) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581552459926) (lf 927847087293972544) (lf 1153024870108856362) (lf 999903581552459926)) (node (lf 32439015923739) (lf 774711497971826728) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315920) (lf 6051171642093026263048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326251) (lf 6493992585651732906004) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 103365904662576) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 79172353769488) (lf 936853188446388280) (lf 8560118009301034123400)) (node (lf 8486430125394151096454) (lf 100063074762798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 792711602964119564) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 89620399128600) (lf 1153012775078117412) (lf 43433863667727)) (node (lf 61026049777679) (lf 7600833261072361553944) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 113257214492730) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007269) (lf 1044931877552914444) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 10939220014) (lf 6936777503711955402790) (lf 12282224791)) (node (lf 11363716799950965997588) (lf 7527046288075924013086) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 679959) (lf 1004403882979688484) (lf 679959) (lf 679959)) (node (lf 3162371) (lf 8560054940210190172174) (lf 3162371) (lf 3162371))) (node (node (lf 95119098552453) (lf 927853686511222860) (lf 6936804530807277813808) (lf 95119098552453)) (node (lf 12953559213) (lf 819747495050919976) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 96766150443016) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 6789194534027151147028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014209030) (lf 3473789) (lf 103366441533496) (lf 79791760605869320014209030)) (node (lf 128654337392778) (lf 1143993478645497872) (lf 140750240579644) (lf 128654337392778)) (node (lf 128107132035269) (lf 1008916274136809518) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 11006148620) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1187857) (lf 900809546275553310) (lf 8707655926492527198244) (lf 1187857)) (node (lf 35737416572945) (lf 7527091320773662916632) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 9371873836529263165504) (lf 44535523156041) (lf 44535523156041)) (node (lf 17249001717) (lf 140749836845068) (lf 17249001717) (lf 17249001717))) (node (node (lf 84122707067016) (lf 878307492667850806) (lf 1153035864956862502) (lf 84122707067016)) (node (lf 105015642841255) (lf 7527091324072197799966) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 1044957720908464176) (lf 1007709) (lf 1007709)) (node (lf 3293453) (lf 7231970431693979353102) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981128999074) (lf 1144037463741677664) (lf 1062953977476120624) (lf 1035927981128999074)) (node (lf 175926223011896) (lf 9371954888128416448552) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564549) (lf 6936714436824497684488) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 114360215797796) (lf 1335435)) (node (lf 57727112224777) (lf 7084261372214724771856) (lf 8560118010396182773810) (lf 57727112224777)) (node (lf 1597507) (lf 1008900880973905964) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 6789203534629336137736) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 864780748316999696) (lf 15973466222) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 9371954874934276915216) (lf 1062977068159828072) (lf 59926403915789)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 139654017663182) (lf 104464610787340) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 114361021636750) (lf 1008898686447255592) (lf 8560136017098110894116) (lf 114361021636750)) (node (lf 7717969971) (lf 8265042148516679974936) (lf 7717969971) (lf 7717969971)) (node (lf 114912858317001) (lf 1144037459111051360) (lf 114912858317001) (lf 114912858317001)) (node (lf 139654823035114) (lf 140753326931980) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 12617728148) (lf 123156241842234) (lf 855785095679115306) (lf 12617728148)) (node (lf 35737953443865) (lf 8265042151815214858270) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 765686706262343688) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 93468420816916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 101166478721066) (lf 11074084997)) (node (lf 97318121808009) (lf 7379472327789397770256) (lf 1153035865762168882) (lf 97318121808009)) (node (lf 15369609413) (lf 9371864818334892130348) (lf 15369609413) (lf 15369609413)) (node (lf 128108474212521) (lf 1071961174046523400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887652990688889487364) (lf 89620398686232) (lf 134156257230956) (lf 9887652990688889487364)) (node (lf 1062952877965025450) (lf 756688304174596120) (lf 1153051260938453072) (lf 1062952877965025450)) (node (lf 130306155323589) (lf 927847081589604410) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488242360368) (lf 104465013489676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220741) (lf 918841537910636588) (lf 1153051257985663012) (lf 1220741)) (node (lf 4094107685) (lf 756691602709479454) (lf 4094107685) (lf 4094107685)) (node (lf 16443285653) (lf 14966734898) (lf 16443285653) (lf 16443285653)) (node (lf 141304358887615) (lf 6936714440123032567822) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1335331) (lf 105564055928896) (lf 1153035865225297962) (lf 1335331)) (node (lf 11585104750433446215706) (lf 7379472340983537303592) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589668560) (lf 6936615357632695353352) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457327) (lf 855774099086278676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 129754184122416) (lf 13356032135)) (node (lf 25841543503883) (lf 7379517363785671557136) (lf 9002947957855609290808) (lf 25841543503883)) (node (lf 57729259970569) (lf 112155286781998) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 936826793187459084) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 1143997876692082712) (lf 6936741473815424745508) (lf 113809185431691)) (node (lf 26941189365777) (lf 819738698689396760) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858300559) (lf 139646433361978) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800679) (lf 140749299908620) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 109964249595950) (lf 7674674288259443916838) (lf 13745439023113)) (node (lf 11437512781245968695334) (lf 9371720695450234617886) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 974871) (lf 1062972118612672548) (lf 974871) (lf 974871)) (node (lf 3326211) (lf 7231916388498450808846) (lf 3326211) (lf 3326211))) (node (node (lf 1026913085091496068) (lf 1144026466477916236) (lf 8560118009296671146032) (lf 1026913085091496068)) (node (lf 140200686117023) (lf 864783491727310888) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925283) (lf 12751798280) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 1153018271562596372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 127555697705016) (lf 110510650499207)) (node (lf 26941055131661) (lf 8265006115321614434320) (lf 1153029269363392572) (lf 26941055131661)) (node (lf 1044949476249747652) (lf 1008918473160097838) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307430383788) (lf 11945787404) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 26939175854089) (lf 1008913529518686238) (lf 6936777502612443775012) (lf 26939175854089)) (node (lf 91880723694654925561987088) (lf 9371765728147973521432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750412361) (lf 7600977402648716738632) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577798329) (lf 1044938474622779404) (lf 16577798329) (lf 16577798329))) (node (node (lf 101165338624136) (lf 1008906383028650038) (lf 1153052357631524902) (lf 101165338624136)) (node (lf 7010591510958326464662) (lf 9371765731446508404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 122608298639410) (lf 1007691) (lf 1007691)) (node (lf 3457297) (lf 936853185627815950) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 6346364587667236257808) (lf 8560226095687728234544) (lf 1384489)) (node (lf 106115691421881) (lf 900814488306303020) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241477) (lf 8781388844198808289288) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 1153024868632461332) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f3e2d9882f10fe1e4443e93cea7ff021c98153d1977606b436783cb28322ef49eb8bc50b4a4ffc2dd8181031a2f1c59c93d10b322f042978a2d062e0bf482b53d78b424f5aa0ccbbb07961c642d081ad0d9e243448793dd178a165c393887110e620c49fe8ab9280a04ec1d78191031e05e42a1817f029a0104013531582aa4c52a0bc19501ba06d2a0ac2fd178d1f6e3fb87daa82720dca08c8390fe5503e1e893b4a7bb16949ee540d905e502e43f887ca81304c40cd540788321c0c20954058276066aa01c16d0682059aa00c5a10dc21cc29ffc5a527fe4f745de53ff8b4a06b41e885bd03361c0c09d8ab9073641da2cdc5790e4d06b61e086cf035a16942d4859b0b4e2f145e48bc30b2e1c54393887110e62204399868f176d4ff62b885b2a7f71cc49fcc87d27ef21fc3f583f6835b06b41ec53f5978e168c9f9c7330d122eda9ecc5a327af165c9da93d910e2153c43988310b6506b69eb8b390b460f04367890d121e4f745dd8bc50e2e061c2cb93f117724fcc5e4872710e221bc439887f0f2620c444088270e661cc4340855f0a9e15540d685af0b0a032c26684f5091213bc5e153f387461bac36a875107ba1c3c3a3874b0c2a16449e253f1830e1c5c2d1814706360ef43ef88730f26069a9ebc6d50d9e24349f8814b02a2055c55c832517720e449f78bbd27ba2eec5e2831b27ae48e42069218a7e31b3c96f93d7178a4f741ec53d7878216742cb93ef177a0f6c1ef8bbb17722f2438b86e127ad4fbe1f783d8a7db04e40998026a7d7055c96f53e98b4a16f29f3c44b09094f9697f8726a7c721cc43853e18b46061c0d353df86360d529eec7530b794f6e1d793cca7b3168438a93d7a76a1cc49eac87127a721cc44053d18b421c549da887110e61e4c44093cf834e157c39853cd829605e297fd2ff10e14f2e0a78178a7931c5c5dd53c781a6043a9e2c6d70ca617929e0d3c127870e341fb53c18b461fac3f6887f10e61e4443892dd0b061c9a9dfc8390f314ef618d9066a7770fdc9dcc791276f21fc3f553b58e2a1c9a23ac4750ad94ece2d285ba83ab00ec0ea53b1886a150a9d7c74f178e2f2434387150e651e9603987a510d61d9a9d6c6f30e8d4dee0e5862326f54e4e0e593ad06ea15b43119392a75b072c0fb93798dd24de2991c5db0bbe4c8a3c6c8390f194eae05b8592a753194413853a78bb619da9d2c40f07b14e8e0e7932ea743192416a80af04d14e7e30d823526b94e76075939b80ae15b29ccc0af05a209a29cbc6eb272b1904386539380be07e29c8c0b304e54e3e21084ad08654e363d7879ca717073c3638324a7134d643ce5387839e17341925385880a0c529c1c44f004d4e0605580c6886310842184329839e005c194537f8bfa190a9bec46d0c854dee02f81faa6f3188c2b653778d8e0c8a425c86710954dd63258676a6e7116424f93408ee721b43b947578eae00229b8c6070ced4dbe32c8592a5a70724969536d897a164a9b5c16d0ecb1d943c753698b1a13120efc1c90c02077a9b3c60726cb07240ef536380b615b29b0c05f0ad94d7e30a8642a64f191c0e280ab095a4c9a9aec05903f14d6e0fa81f7002a174c13b53398c16076e0e481daa64f4c9c1344855806e02ac25693390cdd1d863b08854a6b321ac3d248518392011c30681de8f532144337475b8eb61ea29abc7b7108b171c3b08844a6ab13a42c953538cea4d46326864f0b254d3e3d2886b0f8107ce2f2802703e6179401386f5269b05641c341e18392182c36381e1001e0c929a5c7a70f6321b43d853498ca209ca9a3c1c9001a07829a2c1c903c14d0e3d787708cff072433f5341884a011c3068442a67f072430081da8f5f21ac3d7533d8ca219e299dc6eb0e194ce6063885390a61dde4168776a66f1dd43fec8670ff94cd6055828d018d4cce0e481d8a6630724023860d03b91e7e433879e84eb196c05c8274a65f04a4996c6c7064d4cae3b880c690831d6c42085c6a653195c13953278cde1ebc43588508cff0c84191800f0b9a078233dc67b0b9619fa990c1c5009a0b440f5531f8efa03ce43f879081e303c400a80f299ff33fc990931f0a1a13dc54c4cff99fe4c7c54584fb150d33fe67f8d0309fa342267fc5150a1233fa992c1cf2647063c19353218a36143c2818d12a63f2a3c549850115094c76025861103d54c6e0e79303004e04a40cc53198166194413b480790c6201a98bc5a50a6216ea98ac0e126154c4e17e82e915d94c462d2856ca61f08341008dfca61b1694290849109d94c2e0c681b4a5ef169c97b446d88da15b2984c6570d394c1e0ca8026a60b072430681e08ca719543298592a607063c0c88026a603065405d52ff90e620c297ec49909e515662c185810abe15742ac8731103b1a1c44384d10ec71d8c40e52fb8abe156439852f98b4e112c248851f09d94bde22584f08b73169429585b8a5eb376c6e9835b1bb14bce36583268d43195c13b469f8d42174c34f52f18f2221fc3c252ef875205f2976c73125d71e6441c8886a5d31bd42f252e7816e09d2972c60f0c921a4a971c38d06360d82970c31b07860d5296fc18d036d4b760a381a6a5b7167428e85710b6d4b662ca859d0a264b5e2b885aea5ab177c2e592d380860782750c129064937ee0e081d49b5337ec01a802f1b5137ee750802b1bf5) (ReplayFast.packedGroup 6 0x5be0e6934882cb05bc2a88164a8f705a4a3cd3f50fdd0d8e2a8854f06c551de41d94758fea0ff2a39c2e307e521864318860a8e315ac385546f85c60feaa36c7eb07f551ae0f283628f7f218c3df4bc18b462f029dcc14307ee4ee49f054438b460ba4068944307f1519e9f187eca5db168497653fb8b424feaa31c4910b255126239856ca86b12242c947998b3a165c38a8798a7ef0f2c84b43818d0e424a1bfc37f0ad60e02976d2ed034d4ebe1e383f69793069c5e3d3b907f52f1627180f097874edc1fc4bbd812a05f25ddd30303312ee6043807b004d2ede2d5818d036a4c5406e811327da05da3eac361077a1f5459cc8730fbd1f4e43f87d2904321fc410856095731bb437885e48f231e44a244a2d8b0650023c8c791078e4fda487c33320311fd63fb87f4906f20dc1e38bba921b221440dc863103521f6035816c903b168c9d747998e6250342d941d9820a41920d6cbb7178a4f745de81d9035a1e645dc86eb0e1a24345e385a50b762074516831705fa4154a3186eb029e4bbc9e5856d08fa04e402a809e8f332ae459c8147121e2f245db8bc527ba2ef448687152802221c41c879910fa21fc3f58bc70b4a16840d685bb103a06ac516831701a60bf45e1906307f21484390867b20bd2ae65db8bc527ba2ef44868bc70b4a07642dd881d145a0c5c17e946715720e5482a4bb7921e2f245e38715035a165ca1a882f10fe21f45db94238b42508aa34c34902cd506e0c6941a8b5f15bc28b85aea82b04ec9e5490d83b206b4486946117712436a348b39282a4f744868bc4a8d350540ec818d28362ee4a338ab90722421aa33c1d928cb052c09d8178a8c70e6c55c54618dd61c2aa2fc715280150a60358166a75f1c549d792dca83b1fac3f9887f10721e4441b9429034d4ff6a0e93fc8f371fdc3cd545da0ee42541a3901aa8b714bc2dd41d9921e2f242d081ad03b20e8c5dc86e127ba2f1438a8597286a20bc43f942f90fa1cc23ebc8690fad50960b4941190664fd64348788a7e71ba437285e4921b243c5e485a1035a2434a00887d110e21fc41c882f0f3250d42bc92dca7771c64a2493afa5d650025e0d3bb034d2eeea0883f690e321cc438872883b32ef41c5890f17922eec59c81d917822f142d285bb178e1c5440e8a2d05fa0fec3f5887f10fa4fd25e0c90f17920e2c2d094251572050c2b89459177f1fac3f9887f10721e4441b81a70af216ca486c90f179216840d685830aee4b74a0f943483b3428c5df81ad218e24341b29075067a0cec7da9027008607625dfc3b3177a06b4863890f17920e2c48683a917722efc38a93f8977f0d341a790271f6a04e40ec4bbb977a0e2c2d5941517762f142dd890f17921c545e385a1103a28b417e83fb0fd621fc43e93f2903b13d45e3890f1792168429493170a5e2f0c5df8bc1275e111c245881ca7f34fe4a0053b7a76e21f25ddcbbd28b62ae42b8838b121e2f240d68bbb0e320f0c1fb87eb0fde21fc434887d0f124beca178168a8b72ef4a12c38b07522ee4a12945987a20fdaa12c90f179206b43f587f310fe20e443e8837280215dca1a5415a84a2ef2487c1ad0dce50545de87510e1650545de87510dce06b44878708a8a70514a29490f835a50545de83af157250bc1d18bb9028a0e2c5dd93dd121e2f14a298b38a85f04c42a2490fa82a2ef43a886e7035a243448783df285d515e2ce81870b625076417887f02865072a2ac5a907be4b7aa0fd41f0f21514e2b8859d030e4bc40d354518e3a1c6c2f2544f8e361b32a26c79928220fe2a20c2d523e150ee07284eca82b50943a78bc5282a1b9c0d6943b2881511621a8540a883165c5e39441288a172c2e98bbb0e2e0f1ca1a8831106e21cc41c88710fe61ca41fc86650d6a1acc3548bc1216e42bc2968642a86b16742d98571286951165e383ef288a2edc18882eb20c2418c34587211786417c33d86770c0a512e2918491098551165dd859d178e0fbc2d4890d0e2e51145dc944710fe1e44a248b39262a07d45db831104e20bac830903b05a640aaa24c14727c1511e2cb859d0fd620bc43783f90b6a1ad43945445978e0fbc48683e116722edc1888271030e0bac830903b07f20b54a21c7f3277e06a2a20cbc70b521d34389871d17760f1c2cb859d213e51041fc87ed0fe621cc41c8871106e1ca435385b4a8831aa4356909d213650fe2fd8676a877509439f943a87e341e41f89058a87b1224263543b978e0fbc5db831105d64162a1cc6650e5950de41c8836a84b2eec1e383ef284950d655c943382761512a12c3d9284950c60948320a85f16a43a3874b0e3a1c6c30a85410bfe1792978d2f102d150b60a193e0a82b50545168bc70e9e2f1428e859d0b2e16d441b88390fe62eec1e3942ca82b0fbc1878a2d282a4192052c44f0ad9028e051800b014950b6a0a83f8a8570e541fd54298aa216caa13c31b246150965e38bbd176e0c4417591f2a7a30bac1fd41ada7a22f242d481ad178a1d3c2de53c98e2e0f1c3935377863648a20d6d3d117924f245de81ad177624341e5908907ba2ee418d937720d14f269e493d1179206b436783d10b2e1c9c84b908910e21c0439f8873211e2f1c84987ed0d5a0fe2a11c6890e6550861c88360a79f16849e7541f90fe20baa0ec791034d506e2d583db02ae06daa0cc3cb0e4d)) (q (ReplayFast.packedGroup 6 0x4fd441893e3102215c433284b10afe1c8c394834f068605a29d4c4471c17382c43653a5889611fa9ccc39729914e3e3678722a6b700f40208542a64f056498ec0550ad910fe21f8540a61f04c42a352e182a6009a5dfc70108f6150243fc59f287921ce36a93c490db167ca69459d8b3a2efa435c59d283921a6370946a90cf15c4a2b4863851a4c9a42cc38d25c1213e1a794b883ab17e40ea4843839a4d6a41fc1cd275120f60e19398907317cc9c7482d856e4e92415c20b261d1fde109931c8353168c0d441e78386079a2dbc59d0b6d07ae0e181ea83d3070c0f44269838a09a2133c1c504cd09ae0e2826a885f1084217442d884210b2219c4210865134e2cf84d28b6b16742da47318b421cc20d2c5a3034906ae2d181aa8e67168439947378b421cda26cc59f09b1135e2cf84d689a3167c26844d58b3e13523f3c7f70fcd1f463fb87d08b0b20e42c2475f90721d7a3c0c8390f01202641c88088eb3219c3ac476b90ce1daa412c86d10491fee43687fa8f77218c3dd477f90c61dfa2b0c8690ac11f3e43487ce901b21cc406481190e620423e6c8730f991ee643987b8904721fc41147dd90fe1f723dec87f0f791fa63f4885890531fa442747ff8fd21ffa3bdc82d0ef51db6416876c8b8f21ac2e3475790d61d5a2e3c83d0b8d209e42185c6904b20fc2e3458590561612411c8270b09203641485848ac3208c2b0475f904a1582247c80d091d00263af80088eb31d6400454d58e32061c97654ad8c2207b60e181ec8b5f16742d741a78b46069aa54c5710b6316742d8547d84e2176c137945b803a0c9aa27c18d2863052c0db47358b421cd29e5c5a528b54e861d493caa73f073ca185397838a4e829c8c1cd27214d761d39396a693072c9ae53158b564c52985c5ab26154c660e69318a65b073c99652fd8c3e4c22979c5a725f94bbe0e792f28d43073435052e7839a4b9a0eec1c903b907ee0e581fa83fb072c0fe426f839a09ba0fcc1cb03f107de0e581f683eb072c0fa449d88521272221c425088513b62d384ec8b7f16942df4457884e115a13bc1cd04ed09c60e6827084e7073413944ef8b4e13ba275c5a709d513c62d384f089e7169c279474d8b521d323a2c5a90e891d262d48748864f073c1934325839e0c92190c1cf06410c8e0e783229d43073c7504e15829e4bba0ddc5ab037506d62d581b4836f16ac0db41b98b5606e23a3c5a90e8d1d2e2d4874a90031bb4a2745bd83964e7a13ac1cd04e916ee01393ed029205da2d9c5b3035a30b456885bb147a0bec03483170b7a028c6eb45bd835a30b456885bb147a0bec18b94b5295116ee2d285bd295a16842d285bb09ea516c98b8529184e3094614857300de18b44004789826206622d9d4d515a216cc56881ad073a1e220dec5ab0379201606585a928fa2d4c0c683e102ae06f23c4cc2b15a206b451e80690ae230b418b92db05f614744198d732692477470a886908e61e240b68141028a15b43758c0c8b6730ac0d685b3184a201461654cd8ae2157c3cc52df8b564b7a402c06f0ae2167428b862d0b6e20cc43488050f12119c2ae839d02d916ce61581ad299a0e7461685710b3a165c2d9883310d21e24a6b93b1184e19ec332926aa96352c40b454cd985a30ac0d6839d0eaa537c2b8859d0b2e16cc418883310e621a440887890b2e15c40b694d700c615142a193b10e025332a71c67b29c3199484054df828605145a993eb18195376226856ca9ab30ac2cb838b15a215c42ce81ad0b6620cc434878907661baca6a8c2500de05940b6813102862d4ca6dc18d033153565688c2b0ae2165c2ce85b3106621a43c4838b035a30b4a6a8a3d062e01a417d851d02ca05b409881410a8a4ec4a5f87030a724812a6acc2d0ae2165c2ce85b3106621a43c4883110e620441c594d70a8a4ec42a194d50e06309c33d847929b3144433292bea9af24d449c8131027e04dc0b4814102862d4c2d59315298553562cb85452762150c38294cd984e10aca6885112999534e0d2858109a5534622585270909533e33290c0a99b30a4332848b0961532e60694c9828a4b5e2b8859d02da504496b54c789221312a62d36b1075530ea0b8026a7d716a41f093eaa98304fc0cc54bf8b4e112c2b654bd8e1a52ee3138468a9730d241a8910ca96f2ce43c94801888e122c34384671002134209ac17902fa04d45dc54178b56505aa5ac5a50a5616eaa59c5a50d0e30a429285baa963051460654af85f61afaa56c74f185d52ae43c88139072204a070c0dd01c2009aa54cc270cf6199482f54a78b3a16caa52c5a30286069aa51c4ff291152869fa816ca93f4edc1fd549da76e0fd2a4dc7eb07f152664348804a92f50440b254958f1221a43f783f6a927153c9fd478f8f1e11943fb880aa923052c04a8176a85f21fc2d0942ea91f0e4ca3953d38e3250023efd3d30fbd4f3e9e785510a9e4bb2a46c6eb07521c3aa1ec6b909a2197ca1e543b8b56112c293943aa75b16ac1f093ac90032054400548ba8f60ff25e4c5a3179152262238466a90f1c3c30c856ca90b1b9c3855483a5f230a23aec009105a1d729fec5a327f94ca60e69328a903050c0b4547f80d205b296ec5a325b951f60688bfc9c17035c5fe47838fee1e0a6ffce4b1bfe081c705481590fe20529a4c1ad01463854034806d15a5) (q (ReplayFast.packedGroup 6 0x15745dbc58103492d4e225853895a3502c40a8a3d8e2a208634387370ab6135a402c14b176d1d7e32586788eb30f840db45b39036221439a415f8b420514370875f110e1cda086c10d02be30b225bd40b0e65057e27a815f147a14749d98c2a821b2b44086854d0a9e15cc2b88c25185652d49d993e9184e1494616874f185230bc24586870e2a10ee268842d921a1cda086c15f147a2b44086842d0b2e16646158c27276652d42908c25126630a40988447126e1d62216c10d08762014499813f02624fa42168c2d02be2b4425b8c270cf65334332809d00aa16cc85f44b788764fa43a78c2f021a4ecc4028933026e04c4612815f147a2b442908c29088e12dc2a087030dee2084606893716a6055c9859311265a016c22b8623070924de0a180d302ce4fd4a8248218b420514a6f83910dc21e146a08820896f10ec9f4874f185e1c540868805126604c4612842b0a7e12da499c3d90341201621d93e9276610b40868c2d15a252d4613867b299a19942398479217e150c09885b38e9e1bdc61793110e2a050439181670eca21ea21dc42d021a30b40af8a3d15a230ac2d8883310764fd43c194df181a10ec61285b30856150c0988167298653fa2d9c5b110664fd4a4c883127c611942ae94030e4e1c5c60b443b985630b40af8a3d0b661904a6586eb0e1e20143aa442d821a1b3c21d8c250a8a1504098842b085a4fa43a78c2f0e2a12de25b875996a6198e0c683d9033912de2d98ad10286541c0b38c0d0f160e9c3758807297910b661585b1299620cca979499297504362168c2b0b2e0432216cc2d15a2057c51e806b184a52d461386650cf64ecc29293e90e9e30bca599528821b2b440af8a3d00d6309421d8c2b0b6220ec3c1883327ea20c49f18811105e03cc6168ad102be28f40358c2500c616cc320810d16a606342d986412a3a30b40af842d026204fca58934506260962216d3b10336309c1e09438821b2b440af8a3d00d630940338065126e24cc0a184b7034a160c0c181850e461d6400486630cca1dd43ff8c27018e10b421a810d0d66429221dcc2d0d9e15142a09445027e10ec613867b268a1994811834d07b24242a99c157261554c6a4c8466aa5f1c4438686e70ea954b62bf8722aa571a1ca94c69f2179520e0228198896f018c069948301f230a4613844b0cca120c21584b6aa4f055c37983e10705549621595238262150aa90c55d02d9547e375870eaa3b1b5c21d8540aa371bcc1f0874caa33190431e8442aa2f013c04e486d81a621b25fec81b0f2d20164028bfcaa2b124c2f255138afe1cdaa88c5830e61543e079940b145b28b496e54838196034ca41550d81a206aca85d2eb0e61542601e809caa0f5004a6f8765111154163ca881910d95346a68940089d31574232449d8ca613a424e54e9889613b2a71c68b01aa3e2aa6fc145072205b2a6bc4950985532e2d98ad107160e9ca6554c381962ff608782ed17f9057ea61815f29ae309c616850d262e3092970c15925c1535e9e594c2a9a3221ca67d3bf0355530e2d9815f185630b428b8505184a30a449cc097127150362af8166a65f5034a5349398c82534249ad4e905fd209e26b890d0e651d8e3b1886482bf209c0af8529185230b42978c270a6216cc5688935127219ec33294c31f5e533c0a08145028630345a983a7282e4cbc0b094cd00fa0224089802729a7049c0da54cf985a19942cc8c25088e15cc24594cf0e9e535c61781670d0e534c3c254cfa99e30b2a6bc44709161d3c617868709a2205c40a881110b612c422f86b8a987057c413852f0b662b4449a89390262530c997816329be5332a61c13129de4fa29e2c151004d382e38a873082bf30ac0af8e0aa753199435e4e0b95a2209ca81883327ea15c47058063022653fc0b34e0ba9c62b442b88935127204fc09b950310664fd4a6b8391181a530c5a98e0b0286059a705c939126a04fc09b8ad10ae2209ca81883327ea535c1c88c0d29862d4c2d9882f102a03cc0b093a91c1630946138c2d0cf64f1433290c10856117c2a087012169382e293864126ba30a429f8483088a382a9d4c52d0a464ea2a61d31502ae530aa81c5710b6d538e60b83d907963e9a0afcc2b026216cc49a893902be537e03e80891775057e0af832f0262151436a8ad102c606649928dd8a99b309c616867b0cca379a0afcad10b2e057c96b94df299a30ba0afcad10ae204c42cb85b1105e03cc0af94e3033153fe0a0814326162d4aa71c181031a069c5a9532f984e538c6164827a9fe3eac9978826aa03189c386532f95a224d409f8391181a1baca8086d7268a407c196932f20dd54061c590b10a821c341a385ff268a407aa7fc5b315a2209c0b181311bc6022403e893512722eeaa7ec609088553ee24884eaa9f31a2c26b4827a766209aa7bc58109a553d62f78dfa904f209c61554f382a204baa78c6530d3953be3818544904f2b442d9907d074e30340a285710b2e16c441993f502d204c42a2870321651d763ae8826a9db1bcc3a354eb8bfe110a9a6c1ef26994ea661293a9185153a642287c8a60b011c98254e7905e16daa72c48b09a1534e40a84d088c71c34215862708c552c62d98ad107160e9ca5854c98afe1ca2a5cc0450885515e3448734897712ec2c9543d8d0e1342a0ec71528454f162ca94a91066) (ReplayFast.packedGroup 6 0x4872b37c345065e43b2b36d66d1fce0d14881566d865a0cbc7e0566bacd60d141979106acd7445419c9220acd3192c33a56679f6a409c1a29086accb01440b8964aacc7039c9805661888a1a04279565f8ade13fc2d84127824e02c4013565d8ade16dab2dc719284559662a6855d0b62507c0d3565782ae0f6c0dd56558a0a1a1cb2987370a9e156c2d88c2509a1594e4428887103650dc268854d0b615946343943d0dc216cab27c087027a05dab26c13b033158c62b785172b09456e76890f1053e47ba31ec63d0e1942de02085ff08f6110a714d0bd20c21acc85b4e238276150a6fec2770575083e711911321a6083c6fe4e239c46080c10d8e089c4738a410291609c07218441a4df19be2086410682251bdd37c66f8821f040e380a6f8d6311be13816711821f040e3812711d15b040a388ab25c03d01415926b24911d050a3bf2b24c28905063a8a871d1af1d820a6c87156479d260a6c8135639ac8e58e475e82871d3958e61469638ac8f3c04890828523655916b2282890536439ab22cec505063a9ab21c3b52375590628b850b13b958fe495831b125d58f673d82831ced58ee88e8efd052247aab1cc29f21bd44f613f8ee09d573aac89e829921f158de87d8ead053244fab1ac32d204d58ce32b8270ac63084c864562f84ba410ab16d079065a4072b15c23f2665436e86d962b050e0a14772562ba20e0a3474c50dba32e436c14f8eb8ac5358a4b1591d104f6441ab15c281050e43b2b14d19723060a4c86d56278c0e4b4ab12c38f21f9588eb11962522120d247dc5625868e0d147f55623a44a3f841a890fcac43181c0ed486d8c3e21b2b0fd61f0a261474594561f94221444505561d89aa15d42d8561b831a530498a80e107fe57f2b0cc5950b61585e2ca85110b61585607480e7004d584e07f8f3a8013002421856118086011c2a1560f8bae177434e560d8b961a72ab2d565294d582e2bf84d0ac130c8c36586c90e8d581e22584e3090958162b4815509da12640135603858e0b3c8265037859640dab00c13f034157fe0c6819c81c3578c07055fda6060672070c0e1260f578c0dd81b902aa4c1aafdc191031e022403e8026abf31c5c39355718a2a55c2afbc2f520bd57d62968120abe715c4a5355f181ca047aaf7c8290f4557b62b48482ab9357b4ae48339066a406aaf6cfa320d20d2c80b55eb8dc21e629f8c3cb27e157a6a5b83bcabcf0cdc1b055e58d2e10baa79c19329e5578e0a892deabc306340cd4fdb85220a7c7ed55df95f60c6c58455dd8c62576e039876d109957662718538abaf13e4aeac48b09a94f160aa93c4a87b143424584472879574e1ef8746aba3199438b8728ab9f063c19055cd86360f2c914556faade0692ae5c18f033557267d383331f39571e2c28878926f111c49b55c581ea14a407555c38e3a1d32ae0c31b2b7156fe3cf8774ab7b19b439455bb85764c6416155b984ba4652ad9d5b32b7656e48c3829b1d6d56ee13d8291051e3af2adcc283050a3b42ad9d5b321e23a5c14490d8ab6756cc74a829521bd56de13d8293051e46caadac283050e47baad9c27f04fa3a72092c12502b556c602195af8c164d12ad6c0cb03494bc60a192f1294924de0358936ab5715dca53447188e215b230bc6190c2e15b2ad4c31b14c9566628f84c2ab2f0a0c1479190ab2b5654acc5585ab0a16c2acad595066e565aad3c5ab0b520fb2ad2c333204d568ea1292d8ab4305140b45599a12a5664839559fa112101c84b559da86e16c2acdc6c71d411cae43a872aab330ccc8125597869a405aacad0690676406a3edc7db11114f7e1e593de8f87117c85447b18f621f0aac9c3c1033556467298db5020a3ca2ac7c51d0b6956360a3958b8b3a0fdaac4c099074a541a21ec43d027e150aac3c7610cdd5616a17882eab0701a40b25581a7c61e4aabfc00d013955f61d19460aaf74f8c39340098ffe0022abcc2ed0d121afaabbc0b3004d123e420848eaaeb145c61c557385da043a032c84500ca0022ab8c66509694dc63289370aadf2ff426b556d8e321cc2ab5d42d030e1c643c9879516724fd4ab4c167280605b419783bcaacf0e440b45565aa1e20baab1c5130a3230c2ab0c4290b25557e036810eaabb20ec3c1810eaab7554c605555985da0344087555787461d1c3a595510e1e1c7438d86150bfa1792aaac0d1035528b6a2887448fb31f643eb93bf110628b2aa9c1870e324f3aaa8c7512909506638b9418aa9f4baca164bb781a62edc26a554d8c821c3aaa5c0d30349552610b91e4a73301a49cc46978ffe1e8a34ac6970d2a1792aa3c605088555160ca80e7036912de3438715096d550e381817eaa83115c2b6553f8d161af2a9ec86f0e4554ee38b8822aa7303cc0d45537877a1f9e3f3887aaa6b1d3ca42552f892a131aa96d437294d24ce0a6809e821b043409d8932aa531e0c43d5507829e05f2a82c44b09d553fe0a68176a99b1994a9684b0a99721e4a1b85b4985302040a68c28a987122c41146cd8dca1b32a5ec56b02f152ee2c784c4a967111ca7254b181c6009a436c05903f91ea6223886c8b8f171c3d4543987624296049817e9a83052ca0b931527d930be3738744985b18f42f24c2b892213ca614c3b102f5309e0a5930a984b206c41a4c17829605f22ddc14d0b75303634384d709aa)))) (q (q (ReplayFast.packedGroup 6 0xe1c1bf86ef064d5eb609d8e23075605fc04c80412e295eae1d6830708395ea60219364af4f1f641b057a585ce452abd1c5cb0b9a1c7abd0c129064d5e7e2298536af3b050ca86579b83ea07dc02e9378af331514a7e8542af2f11e49ad8442af2b101485140b9817209dabc9c07d03de093abc8c1c9039a0aeabc7c333222d5e361eb867aa9d711dca7556a3ad464d92bc5c12907055e26302864f0ce95e1e572970915d15e161eb867b217d5e0e3288674af03174c33a577f8ca209dab09cded2c264192bbec66d18955dee2ed8276aef3013c04d5777a1023ebc0b18de6aeeb494c1a59116aee70dfc1c38153064d5dc60a1954aaedf1c5c38a8cdeaedb59ac7fa8fc3065a3fa2bb5c6f30e9554f638b953b2a795da630186050a915d9e2e685db0ce95d961e58b08aa77168ca9d576389f25862bb0c0f303495d7e3039344a963037ca58575d8c164d92badc44f08fd5d668db9191051e43aababc45309e55d56b049238aea70d2c89b575187ae0682ba7c34b204d5d3697f9418985b1bbc2f18c2c8fcf56f41e6825d0fcd56f638b95bcae9750b453b47e78fce0efaadec3cd2b795d2633680bd096952466a09490ae8f13e467a5745828a568aba1c0e526152d4e2418b53090d30b622594bf185a4b82ba0c5132c315cfe2858a8aae7b1b3ca19573b879209741df5739a9025044af957378b0606a2b9ad35b02ed5cce17582f315955cc60a194d4ae5f061c1e39442ae5b0fd4a338724ae571a2cb9387630d795ca628a868b2e4e1d8c1dd57278d165752b92c599078e5bac9f3d46707f12f1e29293e690af03445e381aa904b209442b57238916034c0d28bfd09a55c8617c82f303594ee61e193b8ae3f04dc09f8026ae3b1994392571ba1ee56d48c6571983220672b8bc4270ad95c5671194fd28655c4e2298532ae23497493584ad1ded04be0a4812e9ce316440cc4e6b8322126405d4e699ce239a41498e6aae1f073c0e58384ae1b063c0e783250bc24c0a54bc5150a2213ec54b407991022ce41de407780ee000403c553b830e54eab27ce232866593ca7e48ed829e024c1d2817c91d723ac4768026ae1705340418176a9d3149ca7457098a4a4ecab83c6650cda2d72b82c52927654d3e106934eaba31664ae854d1828e5342b63c6512d8d59c613f9670ae071b84a2b567f8ca259fa1afc34906bd56d613d95b4ae03051caaa56f18b525bc2092c0510249598e24c9662ac5700fcb154759816609ba0eac1570eb107060e081d4907300dc41c56ff8d92176c2ea869d0d961d32b05c6872c161ccab7ec3bd0fca2ce49df88812dbd5beea2681a8adf316bc28b883510c21b02b7bc4ff088e1342b7ac593093b02d424e557380d655cab79c14b02fa505c5dc56f1884e5bbe373856caddb1c64b2a56e986165ba2b75c3c72ba15ba61eb82beadcf109471156e58bba173c33b92b6ab3b567443c56e386160f5c13b82beac930f040d050d5a7c64ed26ffc4290bba109c2eb85292c9137c66f88dff0426087c86a56e1875e1b9c3a8870eada31c7c2c952b7884a10a426352b5a56a47fc35492b6ac931a6c27551798a5a130a89cd6231fee0cb47e24e4b8d3613ca704c23f03b937c67259179040a44e2415cdf12da220ac86982171c11438eb2490e2adbf061cb6ec7312db7157c0d356d980d24b5ab6bc1d12c720a74b2256cd8de65b32b6ac425084e025424056d39d9e3bc41408ebaada337c470d90f5040a4542b67c4270dd65b360a7856cad970ebc0bc56c982ae0e1ab63c2ab0cf15b160a5856cac4b3e8c19d8f9ca7530c6cb124c2d81be126427643bb8a2a4ea21dcc3bb0b060ee2396c63718591c9639285770e595b0e611881d18155b062bb858327f93486b3b8d20ad7f12fc9a056bd8016003407a4d2381a6320a3fbc1c30fed34866908d22abdf57bc31756bb839a09cc2ee8026ad731654aa94d879ae20a146994d739ae60a646c356778c3607da6adc601048e00fc0ee4d2584fe59da690cd211a4a085c6ad4d21843234826bbc48b0e2a5952691cd531a46087c6bb48638be6218ab5bc64704d134861128d20ad6b187c0fb56b380b207d2b58cc6d01a6293ab57c6450cdd4b9626692e49acf014c0fc4d6580a607d26a8c61b03f12d165a28d651aa208646b34d65841a08046ad4b459aa635dc1038d6496772d1459d407181f201240384b458b4e16ac06a80d116895ab622c8532ad57165caa947a1ad4e1e82b54c5a90b4a1d52b53c777017d4f3e38a93cead4b0fa41c1569180965a42b51c5cb04ed5a8611980530c3e07e2b4fc5a90b560fa2b4ec04b03d95a6e07b80f0ad33013c07a56978c9209a2b4ac60f0c615a4e02682d72d23184c0f5568f8ce21792b46d32126964e5a5e8c0b30d412cee2d385ab1676034c5e8568b8c625a2641487acad0f02bc1639675acea0bfab42c5a70b521a7a894c61f269137e6059805901e90d7e1a0834522490d761ae821d043638f21aed129044e37e20b8c35f0abe0d72092c17102495a0e01b842f266e0302b40c02f1bf559fe30382af0cf959f632882ab272159de0559676acf700d46fd567988f24d02b3bc64905920c0cb3ac7b104d14d3e026861105960c0c9a781eaace717042e2866eace302ac16282689fc359c47f0834b21f959c619a83331f7559b634787329fe759b47f991110672) (ReplayFast.packedGroup 6 0x196c05c532b806e4caac7bc597279d57f6b0095fcac0b0544b0247a98a061ea2b75c5992dd5612ec2584c2b1eb01acab456d9873a5b62c79c55b0e6d63c6249865cae9b165cba69812b1df190424158ed8b2e15c441993f510624f8c3918729318a0d3ca40547f873a51fac75cf61283163a60c3940b01e61c64b6e58d58d0e56aab9bc0f331aa0344b9b582fb05e20eaa7bc50729ed639e28c965cb1cb141c2da94f7105d638e31a98e1889a11fab6dcbc107ee55ee2c1957b0fd950bea1787eaab5703cca0587330e6a160cb6d52fb8fd61fcc2ce940b286e56ac97d58df8e2a0f44c6ec38d27f1636e1d3870cb1b318b4b7c58d7857e4d9c15d58af87aa62bac6ad40b01e64becaaa4e9d85323a72c69c82f0b696346b80941f0b69435686a8830b19f509496d58cd8e5a0962c65c60125a5632631a870eb18f50440b358c58e460d0c39454698e2a1ca27b0d46902d9397e72f81051ec15d4eba99288b1870e4c1fd58c18e6a156cb0558bf81ae06aac5ec7152cda533c4438551317750dcc0954cfa99e59b2c5cc6cf27b156362b883952b19533e44380d7299d62de38a8732b1631e149fa80f3106662c2c38c78502d90e5e1cb8868aeaf1244bab4bcf979e035c5f45869b0e261a467358718a2e61c2c55c069315562d628e9398b1671a24b608733110e50dc9df98b1abe615e4a5255658ae2050c37095652d8215e497658af8cce1ca2b9cc5712e7162b63808258b1570e5c0b654f7902a03cc06981ab03521574a7b58a9828606aac53c57130255f6627c97d8b14b504c2db58a385ca043ac50c49501750f161e282dd07f1627e2cb8728b13b14742db589ba606164ac48d89114f214746735899898e1324248853ab12f43ac89f828d1d5962560a783a52d49624e04097fab123146428b8a80b11f165c9da588d892213bac45d2ff0e5160f638b866730790bc617882f70359518e2d39462b1135c045e64c2b8d0211146154c0d81a63032c43d3b127465112c42d5531409620e2b38060b1031fec424587f8ce60b0c30684c6b0eb061cc3a587d80da119ac3dc4910a3e5412c3cc06b1a1d61de37983dd0e952ede0d28bb70af2205441794a8ac3b1e5c079881b105e5872c3ac0d1035161ce580831b15e5067e0cf84c2b0d3145cc344e459c8a44c41029174b0e31414671586f8d1e31c2228c4510ad961b60228480b0d7074c88c5747827605fa40cc5112e8d15f631386b88ac31434a1e86870916111c40c843b0afa1582c34c4ff19e9619e81382012071110661485430882009ac32c1ef00c1618e14f905eae675ccc57682dd15b5618643583f8b0bf145c2db585d905e5972c2dd52d0fe56166021933285c70be41718c78b0af37b481382052071134e08c8121019613d426958559c061afac08d3f53021614ea228b04b0a342cc39f909887e30fc4844584f80865d72a35c14728d5613630286030a811d8e280844701ae1a2c3b158418a02111c06b9840b097181433b58498ba619dac23d8470a2e13fc66b58479992141466652e78ca24b9ac22c58f0339610e2ef8676b0831a2cab7583f8cbe5b4c1468299230953e622394f8b04f0f54c13583d879a1ca29cdc05b27354ff62cb93fcae73165cb9c54cd8b325332c1dc147179160e698f810eb06f214c337583585d2043ac19c5cf004d60c6248852309895df6332977cb05f1fd41fc582d85fa0fe2c15c66d0cca304ac14d47907f9609e3338724a96712c4be68722a89b51340d344f789ee52cac12d31314020bac5085823886a388aa7fd64d0276388c0c8818f0882009c5dc94fea70710d49c1807f0901608621a93b1303f535cbd95761aec221bac0ec86b3031606e1e3871727ce1c9ac0cc2eb07f15bee17e80d32df5605ea099812b02b14849d957b3887a5eccb8f58138b2e529aa9cd5390fd51d8e35f876309ad60460989480b01f1fd41fb580d8b321ca42bf84b0b0170be41fe580985ee0feac03ce232e2a04ec020817eafc3122cbf0580585fa321a5fec0d309162ff2c01c2f717e960069ad817aaff7053cbfd57f7827610f4b8597f6afff032cbef57f79c461094bfb57fd829e0264bfdc3a502f50bbe1778a34aff34e0c24157f7a6065932bfac59927915fce91c9001067244b2bf8c33107795fbe3ad877497fb06ac5fe97e0ae4b0bf4b9257eda7925faea3383f6afd30bf41fe57e781a6122c2cc85a3030e1c5c0d485530f26155c40657e587a21c92bf1c2ed15c55f8627e84d2afbf0b6c08c57dd869e4212bedc3690ad95f662ad94e4a707109c9c142f385e60f3c1fe57d78efa043abeac31320bd5f4e3f783faafa31dfc08745538b46154ab91c6f30e89154e24580d309fa5c8c0d285532f9f20343c957cd88565f2e3678540af9310ac25857c784f6449abe2c7150e2e3312be1c5992b791e963fb804b0f495f06be082eb05e63012be0cc8705ba311abdfd7bf190e0be45e957bf85c60bac5fa57bd98c6215c539487187ee2f043f6858310e11bc6378874c833f163c0cf47e78e2e16643f3485785d2215abddc81509b15c9e27d80d72e4d5ee635080b92f6f06442c957b58e9a1c6cbb957b3a5c202927f0cfe1221a485c19c8feeaa6f54dca0c57818b925e02b68c5e10bba10a4b6857b1885212649f657af8322053cb879717264e4fb2725c5d7084e17742148e4a8ddf)) (q (ReplayFast.packedGroup 6 0x31acd7c45f2d055b362d496ccb35b063447a88f3260566ae0a6931cb21b643480a5913851a4362c24c5c93091643681d82851cf95dd60a7814b07c53016344868f188524e649c8c04ade715ccad04939a7d2301c49c99050ea64ecc9e58c09321a043249cd905127256d69ee810c927324e4c8951218dd615b286fd0df2b6e56d48c350dfa1e2448414090dea9a70f2ca134c01829605f4b79811129a5213e600884f2ee966a61a690fca21b0cdc91250ffa21a0cc41a390fea21b443419d9216b34f090499f556f888e140c069956eb34b01ec04a81732a816206c408632a71300bcb4e93891bf5668e159962a9fc73f8cbcd59a18bea0a7cb3d599f8d0e142438a83bb10b663ce40a940b31e65392ccec5710f31666e0a78382a8d70e3ca3558bbb17621e23efd73b0fbe55b2cccc88116725ceaccbc56f0a165f0cccad2ff2c31664e38c81872df966460c393fc80f31c6418d807927a55cee38b973aa3b34764cc8840107fe4792cc8d1d924b2102c8fd51d9881a100c20791d8b3132204441888916721f5c3fa83b9331205c2cc7d85b07f154b62a7952cb31b165ccc5c571294e20ec3fa9908a8ef15c41cd94773025662616283f4b30f017c0fc59858476027acc1c38d275d65be2cb857130b665baa9bc71706360f2ca9b548fa91e07943f587d302e166061e898fea5f71fac97d886b281654462a79510b2ff0f94a27597d82ae4b7a9fcc39527f162961cd8571314a0fdacbdd35b2f3165e62fd8710afbb1b9c3a553938e7e1a7a917c2c505920b1c816908322523cb2892c49b0cba164405d5109a2123e9c84a834920ed44268848fa506863eca884c3412fb940de252845d085d3fae19c833d20493f8e1b993929e4f0ed4821426b8156191c13541fba6f607ec02e856c859b0b3483090371e710b3616682cf05ae40aa166cf29059a3c9a18bc2b7062d3ee67dc922f1fc60d341998fea9f733ee48849125067a43fa884c335069e44227dccfb91f7a0cdc7e24fe3a45e3f8c19d8ffca45f0d441a58339245d65de07e8e7cac8b0054006809aac7358e4b2282a105163a52b57c6a72d5d036e057939701b61dec3da59758f5a1edc002c1eb000a09a2cb9d09721461004832597182ae64740dec591037965be1ca93aeab430e54ad0487d81ae051c0d541278ae621f2045c121023e06740d0808b00fe049a9c1c52d087a4ec421a94d7026e4e0cb8f596d87ae57facb5c82f2816596a3eac6e1028e061c1e4871906361f52b95c66505d65caacb4c14b02fa5bcc08981930369659e7d2939f20cd24ce0bc893302fd6596a198e230c1204ec0bf9797276555ee2bc957aac9f5fdca7f964eaf4f1b84bd35963b2c60d1419c9226b2c73fe41968fecb2c3081410b9152b2bf3ed419c9074b2bb2d4c29e55a9ab5229cacadd95b32ba3f1c19a910ab2bb0d2c1998fecb2b7449c7ff8339246138de71b845f24fd65662268482b2af125c27959558d5a1acc9665951801a6542ca9c8511055654605998d6b257160c3944d219a425e6ac93d92732554d9e9b382bf2665653e0a59454b0670724c199364b29b47ec8b8820d041608049518e41326644b2ca5d94b24161aac902594b8d5e1ab495c5735827a5cd2ca4c6c70645651e830873f20c965160c381470349650e2d5818d262a57fc0cc971f07ae037424a93013246164aca0c049005603e4039593f8bda1fdc21787fb0f4d64f6add804326ce4d9415f85cb2f1f02cc13b52538a0e63ea8adc00d01dd3a768ad8e9c8abb15442ae846682c315cc2ae816108cd48969299109245e0cfc9125253af1e44941969252af1f0cacbc7589b82fe05f409c8565029a626aab0c5ab031a55828aac38f03ca0c6c8aa53a983a64ea2c9dc3c90636074c87f593982720682c9bc55f285d646e40a940b323564d638a873325d652921d0c3a12829555e1ee86f30ea2555abecd40b102a1a3cbec8736b26700fc0ef59318dd64c9ac97c0a9018564b6029822d0141444e8779113041a4332c95d0152032088c8104fbb9f760cf488b5929831a06e28add92922b60a3c1488f00a2b764a476c829b22b564a614e829f05263b4274ed9291d3a3a5c150915a9d3b0a5c74e5929a1ee3a9c14a9120b24f649c10c821520fd649e82e821d20a964969bc9540b247196413853a58a3e4e92c90c5950a2616d2c8fd00f24da0d148a155738a3655cac8ec6f30e99646e26b84d50ab6544ac8cc6f304ee19643a2442d835606a42ae855f0b02160c21684d89fef0db47fb5917801e003415682730bb60c9a995c4ad2655645601585e9095a54ae22f842e9fef08ac0fa4fef86420c8c00b85d503f9300e07b989119ca146c67c4c019fde3fdc1a68fba97ff2f0ca2f493998020fbc603867b0cca54ac856850d09f62ffc601893906225c8482f552b980e30043328c09322614a4a958c02b2270fbc6008a37180e644633d83130cca0bf482f590f85fa51dcac7590d946e0c4c29082fd18061a7c3439060b2170f44c84c39b07ed4e463289390b20f014c11981f8ab1356240d659058e9e4fa2c81c159070564064ba98fd829e1bacc7e58ff871a0fcac7ec3a92e1d18ee31d863528a160261cc9808ac3b33143438cc28a9b1e5cb0e881b0a9a135ac7dc5970b6963e62cb983c887f1b5c21f578987364ee224ec58f093912f625e97888173) (q (ReplayFast.packedGroup 6 0x412c0144e7b842639ea825c28d04f23a142008310a053103c8134e7980520a3403a8e79006239dc814828d047e366a814c28d050239f273cc07500520a0414690291cfa39dc30882291cf14126014828d1ced40a60ff9028a08b3ca4830905920b6651cceb50298be640a481ec8490ff610c2814c5f30c65404e32f9a0a9cf7184422f80310be664fc3fb86692d150d9e13c9332807300e4218412384f24c12014c075202609e40149305208900a632f80752026048c8258367047a37542158029209e41c4c408e7a86cf412c03a901304f20d9ccd3904886cf01d4809827930b2048c6ea8075202609e499890451f3e39ecc8a87f926b24ccc007933903b6413c2e69071067a40f4192835906ce40a40f6c04b0c22084c0f65071b4263e7a825c65f33fd048e32f812333fd1d5e13c803f2665048e03a901304f258aa03ac287053e39ea014c279267256c4ad781ff0052011c01f9a1f33fa6874cd38229047a68848258faf214e683c85a9777206a071405584210c22012c03a876726b21d5cb4e812306b207848385a21851a3e7c8229049207e40a422f991502c6012c3ff876f00e9687e0ff82791cce67dc7468e871b36669c114823d0be63a2c73c8e8108be1844025816300ea1da43b787fb105210bc3348630b417682c7418e7b05163a32b44c6112d1168766f3828d1ba9382601f8e08b4375e849928198b433159c38443178816092c18b5a17b42e404c14d9040b42f0a24142901ab10309e496985e70c0e6202d0ac2792c4e0682c40c279334e00ac021933303fe08a4c40828d216a429cd0790350c22012c3198849109a1fec3b6842f017a01cac40d04b20924114814991508be1844c405a13869240fad08c60b04f258449a25a0fa16a117c8535a0da0920a248475a0bb416412c1449090b4170a841469040b413682473d827b1ced6826148827f2025681e13e8e7ab40b5844ad75a0388b20272d00c84b0f6567fecfb99fdb3fa0a64146903ab3fb412c13f905eb3ef39f474682811cf5277e98a818d13c2277c0cc99f702ae67eea0b971eb3f3024cc1559f793be27840c694c101c20fbc1f258c385ee630acfac55d024d28f63cd88890f2e206c0698a3cadbf22043c987192dbd67ce37583a72a9967c62fc84310d2f1a5c0e059ef888e209acf6c54f02d901960338064b3d754240cc59e983aa1644a8d59e7a78a15b29bfc6eb291a4dfc38559e3b1d20f1ca4d59e1830e0f1ca265559ae6e1df4aac59db827605eaccbc09302316596223850309ad209e3478826ae93122cba4582b876205f2c07c2e907f14f6e09d93daafd70f1cc0b83f8afb31baca0e8689110a1efc43082d90d7e078c3138385265a1c32be9c18d2f5b16acb6856fd8dd60e12a89d5132ded56f6384870b0e5a0ecaad1d47902c91e3e215878ea72b14842614cb98ea616fa3c7c78f02c9315e62b87ea996f157c7054cb18a325612650c6170c8532561cc83fa98af502cb364c1387a2425a4c2c98519292df69fa97d295fb50cc3819964930b304c5be8c57130a32841c5839b28ca2bf262bc98519420f1c62b8cb70b2e32c4a0c86cf28662bf42b89813196b603c41d4cb1930a5fac6504c5798ae641465c4c57930a32841e38c1316fa315c57e839b031a1c5c654c3f727f61fbc2af854f27ea1e240b44c57930a513cc8283e49827261465083c70e2e068c0c3978915fa304c65b990519720f9cc7496fd0fd60fdc197813b1f51304e4c28ca12f122bf42cb94330d9e2f76a0c886f10f203cca1b93e116a71544c094a67a96e5cea4c2c98316fa5eb457e93dd196e15c4c09882f01e650b464a4983abfe4f7465b8597192a1c5c1eb8c1307822d4c96f81412f5a2bf42b88983130a529c418883327c64fd439395bd0d9e3d846589943288a67845334b53af5a2bf49ee8cb70ae20f7c64a8cb90e32676c658859518ae299c96c851310624f8cac286d90abe2d4cade975118252d4e65b8cb114ce4b6441993f50ae204c4ad181670716018c035806919522f749ca86410a7e2d4a62bc18d27ba32dc1ef8cb933b606746588c950e32315c1eb978d0806304cc1597c3332e09748e2886f19521d6413a97d929d232d2cedc983130a676cca18a66b3b7315ccb68c1305be676caff59e180d632a2cedc3c1080665cabd6d9db196267845338983130a04ecbd68bdd33c616b428999e7087a5c2c5dd59e794ce32a429e997b00da378acedd3dd196e04ec9ed8b7d304632a464a99e114ce15bc28c85b7105e03ccced59e5829205e22ddc5bb02f9678e9ee8cb6b3c359344c189850b1e16440c7819117720ebcc4d59df831a35040cc59dda9fe5fdcb8a59dbb0ea315acecc68f0e321cdacebc4e30d3d6756c2284c6b3a7073c0e5837eaa5717b4a9540058c2619241698004b3a34d643d793210b8a20f2ce7c24b0c853916ce790d104263912ce7c1d1043e3912b44c1eb2d1218ba7c1c14317f9370e7c38dc308be3e0a378c1f72d6a1bc2ce6c5fb0ce9130621a84c0b3970f1cc0c59c98eaa1c2ace3c6cb0b25671634582d8a92f525ca5359c384ea19449d58272b3830cb492159bfa13a1a9484f59bd8032007c07759bb8c8e02ac063934304d166e63548724b36f2e2c18d8b7cb36b41541989052b3671994b9651f9816a03ba8fbce7d01f2375a8fad1f523f21a948fb59b1a66e) (ReplayFast.packedGroup 6 0x4d61ef813527ba322463183db18aa62040e9813527ba2baa09ac1d307be24ec2cb813515c22bbc45c88b70e2e0c6c1e5945f11022ce49f183b90e52096c32f99432dd224a4565413587be04d449d8c6707224c5418d896f12da0f6cb0d95fd0806489c4a9d39f129765242a241359276517c44394370dc21c542b885972b0a13d4c40895912ae650c09a95f118be5d8c6304135861a0c2c09a493b83a60f6c56f8571189a25544a98597031a4c54afe94c132860f5c6288bf912764bfcbe1493b92aa254c2d8976309ea24ec62941d38296074cb65893dadce35020e9c95707b6254c0e7814b32220ebc48881d322ae05f4089930a83a7074c49e896512ce677a49ec93d02962ef44a58c750a0a31e24a5c51709fe321249ec14b2e85074e27a8cb8826b04d449e81d3039e07244888957327607240e783ff275124f61ef97d283a7074c0a5962c83a70634a6083df026a57fc20183ff266624f40e98abb071e61aa0e9c391310244640e98bcc927b2bbc5ea81d307224462494c6e11c1622049f197c331022b9a09ac135127a24a41ef894a92775d0c0729604925324f449d892918130384600c18d2981252e49c8acb181225262b895ea927b24ec0d6835903ca24f48149030927b06b409a83df12920e3c49e4949959e308c1cbc145072e1f5c441945e927b0f7c49e81ad03ca0d644a4894b22ca1024bd28c4a92970d641ff8fc892934c540fa493d835a07949e988830fae0c6c0b8493b835a04d41ac893d12760794493493d8ea2253c4598145125e4f4c44187d7072e249a49dc1cb039e58fc8ae41358296505c1d7893b0bae176409a493b82960d641d7817d1aca2ef4ca796cb035a24f46ad893b0c8524f649e81ac9277173c2e89969180232e48af893b243a312249ec14b075e2ef4ca796cb06b24e7cc8a8753127631244a7895118464874cb491569277052c5de86e10e2a24ec4a3894b324a24f249dc14b177a1b846a08715128a252449d99258b2e58c2c8ac3af02965b2c388853f1c4564460a599f8b1831a1cc7958ab85d65a2ac40d3d311061f5c3709420afcf221440d84f6afab0514bea547987f651e409357d990ae2b2abeac06b0ae60e545becb7d02d951b617e950b28d95dae0a18856ae434c9c9ad809aa3bf080c8ef569d91061f5ca10c14506365082b16cd412d9558ae03194deabab543c1ca946ca93763a4a4d4c0f8a12303aa85d40b102a1a1c28498c0983b5cdc5fc4a3f813260aa331ca3f296a641498b970927ba307461f8a49188a308cbf399050cc62d7a60eca3f27ba0434b849317320a52d42d68c1d2a1657543318b5cabab0434b8493170cc6285c5ac82fd333d542e0868c3d1482542c61d4c1da76613d460e8c3d1482303c61d4c1da76613d460e8c21148e5f9c6214c1d983a28ecc748c32983b0bf460799e31839571eb16906a9f0713ec332871528d21a1cc79886e986f571cae84c3390de5baa618c14b07ca06da607c6871f0528fec8293b3187213d461b95d5147e30c42908c330d0e303c5aa8f83947a034c2164c0f8b5a3e0cc828c3927ba04349d984f5186e575451f8c310a4230ccb1587eb05fa052c98580cb07a20fd41c5838d279a303c09997d9127158aeb4e8ad098634f740868c372baa28fc17e976b186157567c18c37320a30e438a93b309ea4f7408693cb0a5230c461986650d0e1cccc79888510b6206c35e95d505b65c840659996a08b0ba449c4f839f0630dc7c185ad2c5630cc822868b127158ae7c1962b302a30c2822cf8327ba0434bea8a3f05fa16b428489390626035482257d59f0658ac9e58c30ac573e0c9ee810d0b5a1994b159705186613ec49c868b05d61af442e93e32dd63062b15cf830cca127c33d93dd021a28fc17e97d4aa170bf4b154f839f064f74a85562b92721a7c189962b20c15a7606a8938aa174c5ca5a867b2d3a290408685ad2a160bac49c569da96a4c5c9f497092d3a6444086576b8cf6542ab4ecc3b0e9e043417e8c3f0e2a1a1c1e8968b97861ccaa85c6652fa93e0e9ee94b5021a16b461e93172e124ecc5238c4309ea3e0c5ae969d2d153e0e56d814301a6641462587151f0606ac2ad950aad3b310c523810d27d624e41898c4b180a03541749044ad172614c8298df189558ae2658c050d16312aa14c573285155d61f0976aa63f050c068931f034955ce0e581c904a1558e9b09924aa73558c520850b147d47769d18384a02340cc10e9010a2bf54e48ee915f04024442a9cd53921e608248685539840608548a7552b8b4e15b29ccc7d325c5243e833890f20ed4cc62ea86f526430c9c1c1531fa63e55ca90ed575189545be1c890668ddb1bb41915161806254aa0adc01b004a056cb8b514ba2c208648a5515786360e3c90e4fc986360f2c8ab8323273e19fc3638fc9219e0d448b7515983ca4562853c145024d41c62b8904b828a62aa824d5e306424562814c1f72d6607d42eb800b260d3a1e5668147154939e628993988f5754e41f94075a8225682026c2d1009a4c8406c877b0f5500a613c865f00ea39e4b1c83d900ea39e432f963900520a0481490149cf339e4014828d02463a1a809c349204939e603a90491cf200a41468e8b00520a3432f8279334e67da73cd01300520a3414080751cf2117c73b8e7d3346366a73cc029051a0a0473e8e792026))))) (q (q (q (ReplayFast.packedGroup 6 0x19d4b71467d8bc2177438f85cf12a25b9433e89e10cda25442ee802104e6004c2f080250b9e0c9c9a2966b1f5e352c4e2872a91eb004c2ee85e1004a00842e7838b07460eb41928989124a4d9418d88f504e62544c9d840b2dca19f4b1448f591c25d441eb8131033a514c0c6890a8d075b9c3414685933a588c198833b1f751a0e2ee86e70ea216a42eb869d30ee1d2c1ef815a8c53583c3a88c2f2dca16441eb819c891b5b9c2dc81a906aa004c00d89bd118a228447a89b109fe314495b865f0e2e165cb2e883127c61ca41e08867335a067217fc48d0d061a14356884119721f1403782fe891b13fc22396f710fe12343168629126931462dc81a9137a26d42ca835511ea26c427f96e7118a1094410d4a9104220c247ad6e7035223142dc89bd0ae20d544e085050b2e16c441893e3113631444da489b884a10a48bc48938352224c44d88f50e5e004c00d99ad2f5925561f292de91375b9c0d48893118a16e4cc889bc9127224c6e5889b11d2506c4aa489bb102226a6e5c89b112616e4cc889669137224cb7388b89127224c39785d70bba1a8c01083550036226c07a868f113617740108277209a3ce412e80d72c0623941859060913716ac397818d2da1224e6e5889b1125372e2dc88a72dce6644448489ba8365b9c448835511361b84b4e99d89b2b48946ca99a921fd3656912834321fd27162148977832e164a483c7512fb923e680b8699868a419a2dcc1a906aa17742eb85cf0b4a16e4b6793dd11f222849e589b5138219d4332990513d6271434c83e70d0e4a9247cc8f90e2e1694b67897701a665144e08509070264144e245b9835216e49ee88f993d623d22dcc1a90b724f7446288f90f2650b247cc599084a20869f185410d9e50622a9c1430aa516e60c381a303520d5400980210036241c07b80d301da23e49ee88c51382050c28487172a960e044e2874f0b720274410490791f24f749e588a091f34f744da4821936201ac6e543818f3622243cb881b104106a60d4890711f20e041aa96e7078e061c6ca88cd11b25bec9e588909b2b0f1c2ee85cf093e122c2cc88d90cea3e0cb75866511c221bc3a78d952a7506a61c081a92dce2352483c1a90702241c46a89eb8b5606349f4874f2da1278e1c9980a920f16acb67859b07de65fa47cc355035223fc1c088b1120e1694b6783ef0bba175cc82890b0d320f9c3e8c687213d06a61aa87d103521c5c1e3859711f2061c45ec86b13c60fdc2a89813105e20c43ee88bc91f323e41e3842512165f2c9eb48f9ade2050421396cd078e004c01280210036278c47588f910761fd49e148f98b2e597c2da925311f213d4b6a889293c7165c1e38717030e2f049f08793167222f69f183bd06624f220d4c7d107020d5445885970352278c2da41a9830e20bc07981a901ae22e23e8c3812fa6166c3e8894311791f462cb87d093c7141446c47d1884a1504367854302624f2442c87d110f5166e0a596f08703166c1aa89eb1f921c5c1c089e30286061ca6793fd12cd278e38b88ff0ae2278cc0943818b3616941aa96d113d63f241e384250bba175cbc485430d32241c0cb83809f935e2448549eb8bc2166c2ee871f2ac1278e417940b2cda23a23e1c7c3217526e638c86870e65166ebc4859b1372641447f49b9884a165c2b8981310624f8cbe593c892fb0e7cc05459b92fa26e43a786e71f9216a4b8b8141084a10a4098859a93af0c6c90c49b98b521b9cb8b81411f9225f4098842508524fa42cdc18d0a82164c36787130b3626042b8839b0f975094c09459b878e0e549ef831b0f961f3c3ee88750b360ef24bec4250a850d561aa89eb320a278a468c6eb12f90d5638a8355137210942a086cf07a2234439387250b32197c95b89d691a35b9c46883551372279e4f3887a93c70d544dc96e711a2278c6a0c571302620ec4f3c7f532152676b119139065e0ce488b497d8b4a5c5a47dc24732651caeb6b963886ab26749ee89e306aa27acb5588fb0e5625f44a1c6eb1f911cae21298811c4623421aac0250bc20c9c1e583550ea21caca13897c8e571d442ee85d70d3a61da1aad3dd13c6109c1aa897d0dd63f2447d899d2d5627acb668d4113cd0d564ce831b084a1c5c01285e106b20c941e093dd13c6165c00985dd0042173c1eb8e230a82250c139934511a2150c367839102620d5486d87cf0cbe1caa7e4c5ab02ae5c5a6a0c9e30b2e2344af9883107ae4f8c4a1983d133932e62b794a2990b3a6c75d82871de131d667b868b18e53166b0881de97970acc99c4ae58fd21eda2f5d351287d00e62f5845f007125263639949265a5dcc01292e89253090cbae43db8c8e59c209ac3db07be04d44c28c65191662049ed8aec826b31d42cb813507b60f7c4948c4d18b2292c38b83cb0a3a4f6c56f92db333a20bc418855f28164f8cb6c873331f21ca45e586a917f20c1c1eb9056925331d41ef892927b6165c5778ae10e32517c37083cb110258c49f194192ba21b3c572492998ea0f7c494894918cd24a61c898811252100c1ff908698eb4f741ed83df18aa318c64493db31022baa572cae7288a2b9262fc13118a70514ab3448fb41a3a2a224c4470892123a628c3cb2ba12f5607d8d9a9577002c8ad493ba86e63ea494c18d07be319c1ed8c5903360c6c1e5939f20d1074ec09854f1c15) (ReplayFast.packedGroup 6 0x394a1d84ed12be13d4291965d1172258234dc89701de109434d944b12c11a6e4b58967112e175c4ae869b12be145cb2e88b990624f8cb7589588d37165c07784250852149ca7496d5019622e40a195f3105e03cca2581a512c2160c33298ec8baf175c2ee896701de225c21384291f761a6c275852312c216544b78f8111d2554c4ac4fbb912e03bc212944b0b9e17744b589610cea19943a890c09f03225c0778429084e173c072813509e613b429196691f76427244bc96b112e197c7c04fbb81de148c4b5866512c1225e44b89670a3a165c7dd883127c6259c2cb89590e2e0f2c3944fbb8b6a259a7c0c429084a19942638960997332e44e0895d05da228265cccb912d60ba44554cb985d60bf444b443188be10c2520ca470cca290206dc2d501b526b61768cb8807700ec4d64071805601c2468c59911a10d562b983549cf3165473c4f73807667c27a9c5f3206d226e44d9382886717e421949a1850226827a5c2af26e13c9e325943e9ce70adc33d4e6f86ca0c8a736c03f3259392e72580ee9bff37fc0774929807e24a2714c2b125cd372e17482df021907cece981f28ac316842b04d778b165eba32bc6572f7130362848c0c9a9715c4ba24cb981aa5ca2628c1472f4d30de2b7985e976f15c4a404433807610ca486c737121a659251ed5a703fa01749b049f78dd2186c38749eb8dd218dc38749e1830e299cc3a49c5830e165c1e3986093631c0ca1949ad8bf257940e049a9a58e44fc10f8e4e93430b1c05796b6933b2654adf99a0932b00d425480fd018504b6096932c9323430435290ba93130a4c14c8e7693034fa429d497392e62604879820d22612606103820123fd25ce8ba914f043243424a1d11505323a6a104c9731286444c104821121e925ce4b9914b042a08748a84973a19a432411190d29287080410391de926f16ac2c9491789f22a6239ac7590e6923c67378e73066239b2468c4fd2e912276714889d0d521ab485a489da0be1a9482e473583720654137469986721a62351c2ad2b6118a686290b30d4e43022cdd09d213e1a9c84c4503abc60c8483543558a0624da0d4c425084e11fc089848282b71a3c39a40ef8b3606a4478862901de06a40ad99051359056e35180ef02b60d5438a88d10282533c4b546a381de0d540d4815b0b4a5b3c343872f0d4664d446046a381de16940c096d082b706a44b981a912b2006c2eb81fd0042166c07a83ef01de16940d483550bba178401280d7064a0f8c13b8f6d1e963d4c1ad81e505a63dcc48b8f8107621a8c373815a90ff142451e4683872a51b2314c0ef27ba06a44c640ef81de06a44d0459b81de06a44f589a081df03bc341887f0c5206a41aa89ad0b3626341ef87512c1e5f722cdc59b118215c427c85950b6220ec3fa894312e60e54a2c462981de21fc1aa81a909f218a434789589117646cc69468381de1a0c43fc1a913291a0e34181a906aa165427c887f0b6a20bc40a972712b121fe0d489a88d0706a447846298e2a1654245965331e61cdc417854f0b61153606b868f0a9a10b220fc5951aed0bfea0f98fa81df0bfc0d48355113a141c4d480ef132263ec41993f5083e230431488f1133a2602314c571084a109c4a1897320e2245c320962b0905107e1aa81a905fe22744d4850731f620bca8589ad0b3653dc47840ef8b5a06a41aa889d0a0e116429d81a9135222741aa802100362564077960f29c50bfe0d482ff1136264217fc355035226a428286832dce230431489ad05fe2054c2e42ffa56e197c223899d0a0a0fbc2b8888b01ee109420f84d72dee032c2bf85750af6057c2d88973105e20cc41a96572816526443088f1131221fc35e96e5317a1b6c315827905fd1a0e0d4868313192676345895893131a1ca894683933a06a4b7388c111362644c23965d105e26240a188f1031a1a0cbd64989a816205407981a906aa226c4c884471352582c4d693eb131223c24cec1a92dce23042b8842512e6226c4c898472cba20cc9fa95232b412626c5f8958930718b4a4449818286034c283854d176d2486343968a92371c5c2cf848b186d242e89f8f1f050a471247fc1570375208613f8e928d0717742eb869d33d116e60c39840891b0f84cb841bd87c24eb40ab81bc83530d540d496e7091a16e42838683118a165ca54883b0f0620844ae80d511fe043c17689c091ff1094213806300d663bc4d84821918a0d5428394a910761e0c48d806912ba0354c5146838d0620822dcc8210dce123407b96e70b7206a41aa8013003626f446a875111fe0f7c485892101360eb4aa64921884a109c2418641124201a4720490b8b72123407b8821035226f41aa96e711fe0f7c46a80130042006c04e89cd00d603bc4b380d51b8123fe3a886e70b5223fc340987702b523fe47f88d50286061c06981a50f2e218440d815b074665944e699f30e1e27cc49086270a1252ba470d41b1305224e8448f2720d520861aa85b92dce123444985dd0bc21c7c41088e091eb15ccc7a48e1adce16e446a81a9137a2384a0d988113012386b7385b911aa1c641aa88ff0286533c4b34821884a141c2cb955310425584458489391c227dc28385dd0bc2165c38f94a9105e03ccab0890b0cfb061cbb8448d891a224cb7385b90d0623844fb88f50cfa0f5ccb6819d121624d60c093fc924b)) (q (ReplayFast.packedGroup 6 0xa2c86c4d31a1be56dc14e971a9a5b0c6c8b74d2b9a5635d469682891ad934ae6988d6f052a34aa698c27f04fa34c275ed04d1d7a3b1413f8f009d8b3af48d982951d893af614b829905023af28d3c1ad20ca40e48d3820d267e42ea8d3d86720c943f68e590fd052648828ccc02921013ade3778387025252f24c4ceb71312408c1488e8c9d6f4054c318e7c9d2b3a5475b5183807e356cad787109fa309fc7ea8fdd06623f5a7e7c29923053f367e68fcf234e0cf48c94fcd9f9a3f4419791989f9b0d241988fcca31f0cc4764d18f1d920a648e152d3a5a61734bd0503784e209bc2e593469fcb3f94c8b93449d4f40dc7535603b40a150299cc27b05223b2a8c6d60321f53ade8c68eb7053e644a75bce97050e3ada86dc0ab21b666827e3d96326723f1a6a9cd5f0532354ab07c0990c820962af4c719030e57a4a165605ac0a583c7eb83392395583e1a2832d1fa95816877966f1f6d580e8c882851dbd57c6908829f1dbd559e75690fb04fe43aa4a1c94321dd516e14c9114a2eb647c8ba834706923f1a8bacff906a244627f2c5cb0b9a516c1394fbf9f7e45d47f24fbf865a0cbc7df555d825a164a834c2db2c6e0a4c1488f1ea05b3ea4197906aa04341a42095011a04240448165021aaba41fc1019020aabb081c108901885ff147417f55478a3a557496d5513a5d65552a76c37f0c3e551a884c14b297d0cde19b94ed2be24424007938aa9db0cdcbd0959b0b9a5ea4a2e5069a9da1004a898307121f0cdc487945d27465692487d567066f0cdc48790692c060cfc1a19017309e41ca487c32d06620cac19790952036613c7d34337a0ee419c4878335066e3e94c279084ac07419c83483411f4557c6884975d2b49039e07392f2abcb5cdc344885b0d795696ac2907720360d147d35585ab0a40641a58fa4ab0b0cfc1a08f9ca8bb5174ac2834d06864062ac2d085067e4092aa3c1f703f21bccc815535a03e41f4196906ea9db53b42079513060e54d40d0954d2a8d559eaa69109265a003cbae554d80865e842e69364aa8f422483c832b20d554d6a76840f2a26551a7fdd24b223654d41a3834524ea4e8c7fd5547a11241e419f901caa6b492c88d832d245153b6a8983d7082d36566ca94ecaa631b9c3a3552dab4a41d2a90c33320e9544e2089794aa17021c0bf54f78b1a1d0c27945f181aa209a2e3c5f10b8d532e2cb96eb0a22532aa71c32332921b2438554c18b2e62ba8dcc1352861463674a90f7231a0a1476c514387f21fac3f981d3a81650dc0e949d7871a275a870c6b310c53c26cb390190676421275fc32d0662450a4cec29f13393a7e7848ebf21c20a3474f4ebf853e0a1c75f4f099e1244ac14291b8a1bb3214146829f21b943e6a6094e323a60cb487c54e3868e0cc48764ecd9d9a0cc476e54c1a3c643bc19d91caa95f061c43583f6a8e70e64a394e6f8d8e39baa56c541295352e42a254a3881a4192a36c57329324fd4a908464a8a717cc01b842ea8773ccc07f905a8ee7040c0858db48ed3416c6f181051d1103063b487730181509e2f7821f1bf5509632482d304d14f9e0558205050a257a3d2c02b0f494f7e32a84c4a76f1cfc3aa53ad8e2a53429d4c36f0ad94e3630082410c854e0e11791288f63181c15c92d286070a0407f82c713421ec418153718d9e57e2990d12d065a48e26cac71b0de65dccc3b861f03f2005c0ac932086bf0d7cbd08d94a6c363f44bf534b826205fccb188fb26734464197910aa6671444cca95d0a19f613c8a54e07a19e381a974c66519f14b9ec268674a5870c6c64f5273a2f21b5c3845225b11616c290ec39127bd485e18d9238a3bf54c441951798bfe17f42a05175868a44028afc00f013d456e9f38728a2af08cc18a4a3da6f228f28a8c6e72a6a17f438750cfa19e45b25dccbb902ed453e3819230a29721442a151398086077a898d84b0cf5445e3ee87eaa19f087c86750cda2ce479c100820d0416446c9398e2f007e433261dc6651875444ea4e945ea21b0e341e3831b242d43fe38c83f727f654b43f950f5856220fa86dd38d2d6d1fa627193928b8b1714b3846918c924344356860f0f6e1fa434850d3ad4e1ed2868c2c92d2d433612281dea193045c15e50b588b2028a84cc64b0d3941c608a83149e0309f4780504da09a41c475b828b1da141c6150828d230d413676c918d051247ba81bd83f2da609fc8d24ea7b07e478274ace9505220a6413f90e69d2b3a54753827b1d893a5614082931d2940a69a08ffdb09e15027f7c34733813f26423884926b21dcca568001018d3f161e893d69f7b146428e8d029f77006c01080ea9a03340428a851115113406542851d1a0112962528f0f255a12a495844e78b4e139c2c944a7a4c24a241a192c2894b129495f84a71e3d129625284ad1e2d25ae1fd93b70e65213e1f1972307d10d7e427896b06be3ef41a38ffc9b2b365487f92249f03005c00e80ea9b2b44346ca496fb13214f24b5c84f06be0cfc1a18fc492cf1164aa3495f8c920b4c4af43eb8dd61b9c1f549618c920b4c055895fad224d2c134495d86ee3fba4acc95905d260124acca5505d62a72474da09321922e61d38322912f0ba4b9b80d12fad175e44b99050bad225e2eb8dff0d37006c0108e4b2fa603aa2ebc5d712ba225c4b5896701de10a4213869b11d2) (q (ReplayFast.packedGroup 6 0x5c6aa2dc20b21ad4dfe148945a93ef27dc9bf533d84f24cf2b01d3052c055c0e333866d19dd567e58890ed1625448e8918f03050a46d2aa5c46b0ad94cf674e95b3309a4cf2a64c68b299151ae0e88352a663567c83b46ef8dde4cc40fc47db8dc25c0c3ed946aa2f321bca05941d149d3036a5691790e1916ce43f86872a9630342af85b297cb2f94519806f14f12f96035806917c96186c3086890d0e31b2c30d86f19e95876b0e8cbe89831244260585f91061f5c434585d8822425a274c4e92851616e280815f8ae61b840af50ed89f643b20afc687088e057ac29c4070812475ab14ca1905d628a2174c2e92c515cae13f8e82ae270294b89856c980f0bf41748c06a8af283ca218aeaa51f12b49474c8badae2a841748c8aa4470baca4e9456a3271504a5693410bfe094a7b5cf6b24460b548c9559189f65caa7c1c5991f054e2610293889aef05d46bb4c2d8bc230b2a51c40b2945436e14390da886317b4218499d815226724cac29f1329514e08a95d8a3ef1aac8fb5427805e509a8a8c4ad28a53fde3a791509ea700c47a9458780b23fda24ec5870939112608a8bc48847108c224424f849e63321c0c71907014b960ff994c985b149c616499581522652026c0af009947de16a92e49c8b018c7224bd5ab2247dc07f8bd4acd70bf4b35584b8d524a9a0adc0d502b5611e2b98168af774bac4dc415b8d1e0ba4c07815b2d161fac2ad857f2f7561061cd8164ac5303443d546f58d1e58a2228c5a70dea1142c1fc4e10ad930963478c24927724ec3f94bb98296505c5dc582f85fa526a99fc42708524cfac14d46329e1602e9988d66b00b0c2408c56d785fa5b5ac01c46f013d5f9e993809cafbb05640f78384afaf428480e833b20d55f461cd8bb6a0a7414c831833b20295f1ec7894acaf8715bca5357b982860e6c5e057afb1be2612bd6c31931295e9e2da8c370a22614c581574985fa2482aebc2fd3005309627c8c252bad0e0e375974907055e9637583a733915e561cd947ba7f60fdc2af854f28f55dc634797e72cd95d8e66f8c670d163362bacd84d26a55d261c483a71fc5309661285b497eb261464381e517e95d1627680eea61f10ac9874dfd8ce237f2b94c52d31c55c9e367974cae475114321571ba6a219daa61c59f29855c5eb718386a2870a7c7414bc3829616acaa299ab004d056e5e1815a92db25b42eb80268d1b0ba48a145c78d1a171ab7bc6eb33355bc6b718384add3053403d817ca3170e548c555158fda0fe221bd68f0992131421b9514adcb517ca0e8a4aadc715b49bc9986adaf0bac52c5501aa021b023bdd80f15d903663bd80d8849f072c0e4824eadab07c412856d385d6663ab67c6890e2a62aab64c68931555a9e2bf83bcad3b18b423447f1afa21fc2b47c6732d1d4d5e2809356ab430e54c1495a0ad2f1bcc1f096c8a8833d74a209186aa8343240bb4149802e0524aa05691871a2bea9f2d3e5302558fe2ea963eacdf5144617566b85d22db29ccc5510a9e4e62b2fc38d222d595e2ff846d19410586a14851b02c1594e27f8b20ac7f176c34e49838a02260ab1cc7ed07e558b617585110d7d58ae4c29495872a5254ad0515b85d619948ad46bb8cca1aea074d54501d2009ab14c0d532c9588e2af8126a9431fbc2af94a0a9931af442d885d102a4f8ca6484d4a6d7260c037936b1015125e24b865ca7ab4f54b2d55e585da5792b0dc6b32155579e2ec85df0d39577601f82baab070e74ac155b78a2263eaad7c6150e1d56ae35591ecab2f565c844490d8d0e2432acbd0970812415a912c5970e2e0f2c912441b87461d441ee841b061a365288bc3c30636445c1fa55498a3a6342a6ad8e9105e62742a8854f29a953e61e3998ca22f445c1de546187525182a5ec041098d52ce39f9092a2df45bcac7549f820a4152a4bc2db23b1507eb80941f31394d5e06b94f886c707941c998c30fd61fcc3e9943706c6529a9a3c6010c161c3299fc4f301dd47e63699356a3c71b9c3a6518b8ae20fdc8c593f8a36765ac96d44a7894e4a24930833f068244dcc279006a31715dcc2d516f85fa60ba88cc39b07f93d86079882f302500b60a1871532161b44369839b0fd61fb43f793fb178203ccad593e327ea153c36f8183030a62a4a348f6129021914024802d0eb94456a008395293d443e16182bb309a5e0a883c37b06fa558a87bc7150dc2051ca00888111064f8c3eb87230e526314af3457b81ae209a0afc43b0af6057a876c6870e2a1664332848b31e6203c43794b2930715cc0378982a0535844814975d0a891a5e02d859309ce47e2219c6970865142e285965ca1cf0a3471550dda1ba0e6c1c68abca1bb2f641c88ac09fe33fc4887833924313f5e7eb91e3067a472a852c571292d321686e91a5190a0a1488a4fef82ea65ea74cd0a51d320a4c7f750a5865a0cc47554ebf9d7e489c885834724913a6674c90ed0532441a1d5c3ab2149437e813907532924e7c86cd0c706a23ed275fcebf22320cec936504dad66359408c4f0180961844aee42cfa36a0b3c7a84ec5a3163b5c14491ec9aeb09fc14a91b0843745c416291ba842b085488c90fb0442380210ac21b1c5a085470e421b843655226b7d7591ade5f1c8f94d6fab2e09f487d4d6d884e10a427580ee9a63437c6988d6d04fa0a5c8734d6da1ee) (ReplayFast.packedGroup 6 0x596c5b44ae9974a2e6c34389b9088e2214444881b0fea135cbff83f495632ac47c18aae95cf1c54bc48ae72dd63e0c437940b2cb62ba2573cb251636111c2bd8ae6805b39cc0168b871f062e12739cb070e6f3e0c582416d87821cdcb8498151ce6588c38a96df07360fdc9fd87ed0fde157c2a793e327ea05b4ae898aeadbf27ecaa18aaeac475e24b6f99e327c60bf4ae88a0a9ce7588c50e8aa917062e1417e806b0cca375c7398de6ac471c541e0899b07365ee4a3d8c6583021e224cdca0519522c124cbc66518ca0fe239bc3c10e6e643438a99f307360fdc9fd87eb0fda1fbc2af940b27c64fd44dc95d1144a2e9409394b517391cde38a90e7073600b450e8b8705fa3e0c34383fd170a1fac3f794b528164fd45c196230e6d00b638a990b2f721fac3f6857931aa4f8c393899b132e00b2cf9c9fb2e922ac2c86d7892fc36094cf150e7a1ce2812aa1d82d19af519cb754ca9b05a1994632c7ed13cb4f8cc6649d193a2276ea19813b2a85274639783c1195237fc98b93b3279614a4c86818d03324c5438a8c652fc262044c28157282e276c66b89d12ee22794b8f49d193a25c7a66bc9692e3d276e4ed971e98cb33346698cd72ee23192c86d3170e2a58a4c86978917422ea45d7977116d9643638a97e196422ca4597977115d958a65858b8b1346269cc868cd299530f04b14815b831a1c54c6f898502ae06d40ad982514af0e6c654415bb1be2614375872f27661c542d283f92d161faca058e0b0abe153c52b81990262056c1cd948a82b72bb40ad856d09c22cba52bd83f14ad58a61e097e133e658a4bc49824b3e72c2c5c589a3134e279e4f385792f715f8638a97e133c62ad4514839b07f24feca3d87ed0abe04c49f194790a8a2e8436794b52fea2ea2bf0cb0b1716268c4d399f2a9cb0fa484e40cd828a0c6c97181710772153c2ad94df20965f84a7280cd12bd67f613c83d8a75301ac6f3437186e24ea2c69c14331a5439e5548b0b181e2c1a72bc1071cad383e6d190e71c1d67deb9b87eb301d67ce0a183f9289a1fb42bc93e3005a4ed2429c4a910a538ce7198e65020e3e2acf8c0ab005d38ce08080f91e2938c62888a7a86eb38c4719437386e60dd2cf4c917153910c60188430aef3422c7b9901a8e8716a43a18656a4f304ac1904f79a7e22c2a719d2811c66117c93c4f5d81465de4020847e9da33b447bc8f5cb30b00fc9b2597984fe3bf2cb1c6d50e115d1621384292e893b467688e5a9ebb3d7407e91ea9da33b440818efcaaff0054abf5677b27e599402a856d0b160672a20c47b0c86599430b4f79821203ec7bc5287b30a385c768810723d528b655c8a2ca363180ccbc511fa23e3bfc14291b0a3ef685c7414ae595ca59da167c2cf28813cbecb190f11c2e087c8f64d519e5e3772572cd5100be4a1a54ccae523ed295e52b8a990d1e2a82cf3c1351431620e2b59882b3b301ac6ee596bb2d6415ace4c49f0a79670622c853cb2071854c814f2f9d0603e4797568781fe5a1acd8c05126395a260259688b26700040f555ef8096661a9cecddd1d06041c846528780ba44828d5d7190d4145ae8b591af05a64a128b6d99b27393dd61a392869a03146c6804e35801664ca718ce3524f611847184e3588b6117471a4949839e2522703cf7522ce0b448d54df79bee381a3a4d9230e9137de8b68207042637daa13c5ef043e57bca1359a98dd60db4387516da23e38d4102916cb34302a407c99168c5f1844317599d802a003405059958daa1c2acc2d995330909c613c8270b33716accf35997a78a4c2accac10b020a3bf2064c06b1a1503161d3951e8007031400180c8b2cf1bac1d940ed81da659c9b15987805601ca516c625145966166d299718212378acb5d9691b4a03ec6df596981fe041472d596780ae03b2002c7af000907ee30d81fa859f0b3c16482c71ef965964c28391162d658ecb18df7044a447acb1c219042e38d2ca6c4590a6d110e22c8442ab7f03dc0755381850a4e020e0d3812b7e0702ca3d5bf2d0162ae9c095bf2cf54e0601a93809e4f09e479340c7815662ac063534f81f64d3aac3c647058a561ccba593f82ea592a060c02b01520304ca05129845644a2017c02f0f42509a1bac3750ad91bfe37f8fbd8a263ef2c9dc053330964ce2e481f8922f245c549592d858a1844318882932e9649630d822f26915a5635296949c13181c15a8e08885f00dccd8842eaebf09e4baf573fb1a20aea37fc6ff0a225cfac8fc1750341214e06488532d5d645e2f484ad335d645613c867a8dff2a4c28b8a8483f71bfc0fd5629acd658a2177c2f105de2912c89c7152d155a461cd9690b21b16644f3c02d13ce4ed2c81c4e326115efebdf8beb19f20b9c637528f8ab6209a71bce3725193c1693f928f1e0963d632c978eb1df143454858e3940e2c3c0368ac0ad63638cb5880d101ae29f2c71ca1f172603545b152c3a5863302c69c1872899634632880b9275609daac0d6eb2b0250b2c66c59928d1630e5f28a06b17b19945c858af9736288c0358aaeaf9f061cbe7536f81724dbac55d34321a14ba69748cecb1471accb44c5e92d11622e2a084bf27654e9e2e693a6b0ef196438f586fa09e418c13f8e90b0d700a47d744e980d615cca4c93f509d1619e148901aa28742448a1901ab0c709e4189571bb09a)))) (q (q (ReplayFast.packedGroup 6 0x2a6c9d9930b0fd2057c17a85a52102246c1549071056607fc740903f2032420c2b690db0d1613843448cf6974b376c550ce8101f23cb217ac2f502192a6e83c93dd07d125ae5558c0f162524365558b0f162625ac069855f121925ae5808aab030e2aac5878b130d0e55ba48dcddb293e3a0217ac0f706260bd21c0c1870702069246fd0ed17250bd617a905491b704c47844859af7650b226bc06b19d216cc67144d382860bac2cc915b0b065132232c66513a1057e26984652e0a03bc26b815f07de16943a793cb2766277c33283d9031a0fbc60097590f7a055c93c83e501c248d44d5831b130d1ef60c68199262a25aa232c4d307de1d3c25b84d30e9e4ecc27a818d09ae057c1e093ef04f21ef4c0a852b033204c42ac939f08ca236c46f8a1315fe2c8c5988b0d05fa0e3422387170636445c1fa85790b02062c3f587ed0fa61f7440a87cd27c605c41dc84d110b21ca430994250c8e1b448fc4465831a0664098852b302a1d3c1cd891b14d22a6c5468a770e2e0c6c23285410e021c0c90d921f08be387a232c27909ea10acb6b831b0ae6111c1cd911707ea16040c587eb0fde1f4c3ee8815293205c41dc84d11306257c232491b87360bf4bf487eb0fde1f4c9fa816500d6333c65594210a9e56822acd815031a055c375855903691f3e0c68157036a032c48d47bd89a61d3c9d984f5031a135c0af85a507825d643e797090f7a2a84367870332922e945098aff16560bf41c699b2974b0e6ca708ae9873632cc9de8cd4954315042158a7194e2284c57f8b2b05fa0e343328a952c7129c61cd8a710b32199454a87ed2fd22a6c53b848b2ba252ac2584a7187de32cc66a831b07ca140a3dec43d2e121d3c0c685a52da2055c37581b50ada0294b6b99bd019611ac5dd85410d9e1c0c9d1838503c61ef41cd8b2b1662246eac88aee8f7b5cb41fa86650fd6345464087bd33891f3e2d2818d2eb21d3cb6893b3078214dc0cc8131027e04dc57494ad29721b3c38087030dee2da448d86652e3a21d43e78a711646333c90e8caa94e329c41c68aa124b52da60ab970f01d206d2574c18d0ba25e8c2c9849909be665a573c39b214d2a5640893e3301929c653493a915fd246e5958a951966341417e85732b41134e4ed84d2903f311406b95908aaf33549f88cb289a729c498b84d702be0f043a793b3279614a42698ab716562c8c5988599161a061c48d85570b722bba269c3ef0e9e4ecc29484f527964c5c26b815f07820f643c7881f171a2e8c5d895d1088e122c4378879102a2024269898306122d2a40fc6650b320e6cbc48143199e33642b9844709164dac5f1830909a6046440b881f01964f8c3cd992b03492a86931845f1c550bce1799467304d294e529878f0a2a2b9a538c74f09ae057c1e08a71302a2a8455b8a1316622c340c396fa95436054a5a874f07820e6c1fb87eb0fde03cc40a949927ea2a84573ca2b2f1229da550c39b15422e8c5d8806b0ae6260c6ed94df16960e9c5bf4aa1af12050c66c87a9199d29c63a793b309ea135c0af83c114a6284c59595431619294e1cd878f0cca0fdc3f689d190224f8cb8e97cd30191e3e5d5978919a9135e4ed84d72796135c529818d02be6054a5a874f166e4ecc4e88d0f1a3a0e6c27a8573088e376c0cc870302621e3c2a044d794a6057c26b874f2e0a03bc98a818d07de27e40cc8c012e3e0384a0b8a6182ae0f9226bca5313ca057c066c3c10e9e2a8459b8d1927660e6c2cc84f519be135c4c28145275e1fac3f787d30fba20549fa80cd024e3474b848d0e89af4ecc0c685a502ae1bac0da856d1916138426b981b08d65f2a529c15f0e9e294659b8bb52f12337a4f2c3ef33f927465509879166d13565ab8f8316b105b633298cc82bf0fbc39785a507b205b40c693b32da213540af93cb262a06644e8815712d706d4a0b896a93a306340cc872f262a5b441f783e5325203744b5c11511335d64b8f81c9039a0af226ac72f07de12dea278e1507c9057e0b693b3031a27442d283c102be12dc3758157307e06d225bd8152e120f0425b84d505fa2ffc17e87152a862bdc652839b27f6157ca3c44d589aa517cc40888112d6282a26aca612dd621bca0596e4896f12dc17e8ca9160a3244bea8cc6896f296c537945f0cca2794440415f8e5e4ecc27a818d02be1bac0ab81b5019613542ac889905fa12dcc1696cf0fda31f44b5d3e32dd52486bc389211649226644c8a8f14a624869ea96ea91333e0c25b82eb14a115662d294b50ada135e02d869708ae174c2ea871e89ab1c5426a8e730736135c17e96cf12d61a1c63044d794e23e0c53744d5a96a066409884d52e925e5458344d594e229b4cf78a4c82bf1cbc2d2818d2da2057c26a945f0dc262041c68079110622243eb87f525c60fd42ac82fd1419135626a84d71132550c656489985fa1c5449044d794c63e0c53044d5831a1c54a5a819902621354ba4979515f11356531889914be04fc34389b9088e22044428b391036134426b85810912032c1df999704b64c020afc71509aa517c1c688890fea0fd417e8a0514e2057c7c18a6d296a29ba26ad6cf189912de34389b9096e22143f5885b10de206c1fa86bf09aa0e2c313857526e21c320b6c9db13a20f040b6931727664f2c29484f5005a2b9c558839b15d25bac7c1886f2816) (q (ReplayFast.packedGroup 6 0x1a1c392886f10ee2b4443080cb2fbe1af221dc43b19d116ceacf8b188ab34f2c0744381998a32f4b0e98f3197d0d5628a851b19c103a63a782f507160e0460b818d27ba057c2d293b32da213d41aa89bf15022c5c67e976f072226140cc86eb02ae04dc09f8c71261603a49884355a7ba0e040c685a52da20bd41c58c1706aa057c1e085590b662a0c53d866521da5d641c88a7d2eee297409b813f0dd62da22d9c15f27ba0d541c082f5276616cccbe815726161fa42d9815726161bac9d984f52f8a19f43328cf118d64c4422284e10be233aa33ec5b302ae4c2c37593b3031a1694c1f8bcf2eb242f22d9c3c10716305c2ac8cc72f8a15d40b6886f2816517c3998689189d15d61c88c9a8ab32c0458c8b11190257421c0c35527ba0bd40af83c1070233bc5cb8cc30b321d3c67e89db162e63a4af4886f06624ed21c0c74f07020d549ee82f502be0f042ac970909ae057c17a838b27ba16cc2ba86eb0cfa33a458c8cf100d61994606839d1bce1c045f782b9056e096233ec15f05ea4f741c585b307821ef440998bd0cca050c65e8ce131d219f4af44813a7ba539415b83e919591ef61e08b0119222aaa2acc559150629f48768a7a8ab30f0440985590dd61ef42a9887f317a19946078cea8aa75f146788b99198a33dc2cc81870aa521fe9d985370b4a5474a7282b726a632a45ea47bd92d62c622acccc70ab25f143de8be890270e2c2d9d5070aeb0f9c65982b7213a1566c5e866519e232f49dd8c9a8703057c9ee810d06aa0f04b81867b07022a04677874f19fa1c54c66886f10f2502c409940111a2261467a8e152e122c5c9d48ce687031d3c1aa93dd02be0f041c084d7950629ec8bc816c87034f740af83550cf60434b818380887743dc64c4355a7ba0bd41c5815f296a1d3cc0a843b150233d41aa8c170ab265921aacce719fa330c1e08b971be22c5c1aa832f2bd110eec0a93b309ea52d41c585a50782135c60b8559198e5f1421d8d15072232642238a5d0be2313a21dcb01161e2c4c57984470d0e1b8403c85810875135e1e084d7143e29ac5418a7914fa5f140c389b9088e1a1c440888516724f8c40d83bd09a20cc42ba93b489af0f046f8890d09ae1bac2d98ce9173233dc035835501a604c46da8ca9033116ce48685b3172632fc67198e92bd2050c33ec06b0ae61e1419781668b675f142d98b8f088e17c45b145b390fe19f465d85b318ca0d5226bc3e709ae0e445b94df187165d1a663ccc7163134561c88c9c998f0e4465144d79bbe01ac26b8187197524365038b1916021c644864ca9832203b22bdc4470af62bb2652d65b16c53246c748b1110de05b2640c86f281631f6b2d8ae2974b544ca0e42f58e9e0bd21c0c3132bed0bd60af93dd05ea330c1c0970519ea4c5c6738cfd279633bc54dcc71096f1c64bb843818702057c9ee82f5198633f42d293b309ea2a6c3818707096e2c5cc40898532fa0e9c2a08fe3270a654c5f64a9b831a066438c8a81137e27042d28c17174a2c5cc40898502ae1bac09f813718e215b4074c0e9088a17c467a438182be4f7417a8cfd172e1c541c093172766339c27a852919ea111c4afc57b18e10e0617a815f27ba2e5c5408cfd19862a6c9dd898507520e9c58b8bed02865cc403498e90a9e61c217ac38112be4f749d982f518fa04549858c2702ae0ecc18483d898fb046406e818d03324f2c98a8dff0b4a22641ec4c75a78a4b7a4afc2f50e06331c0af93dd05ea0e0438384b707b21bf463a82a912be31161d3831492bf09e40c685a52da206649d983b3273e07fc11883e525be64a42b499d7027e257c63e8c4492bf0f944e18cc5194645b418d80a71c4241248ca895f246d31f69d983e5192131d617a83810e0e4ecc63a997d02ae4c2c3f4889c98eb4f7417a83810e0e4ecc1f28ca932512fa6acf873311024f8c0b68bd9997a620464d49839fd641cc1a8901687034f749d984f5194a0bd4383815f0b4a31f45ec83a9074e2fa441682b3130614a434f83811fc637c45e7d86118e90e065a08bcf0701260e5418a6b140e28cc4c18a7d302a5c2453d8a79318619943168e48930743b44dc8a7b110652d4a4c898314f12fa69ee82f517b20e9c63e93b3194a1c1c381815f1902331c27a83a9074e14a408c80cb07024f2c98b870720522fa266cc79b111262da5f4c2bd105602cc02c95c487032d045ef8bef15822fa40a1838099031694519854110a23f8c4154bd985ea1c0c66393dd02be329463e8cd9276614a41f382f50e0e1c0c68a8bd919022f6408c83e733ae47d41738c4f18e62d8c9dd8c5a9a2b4f2c98b83090232345411591929a2b0c2415e8df904a5336650f8a8314d64eec52e47bd8d0e33ac5c987bd1939329617a8703194a331e2d285453116065cbac4cb387ce32b682c8e85020a377a652d3dd05ea1c1c9d98ca5074e03dc18a8bd51953675c44e4ca587ce324684d8e851bbe66fc07c99d71e613206159909b1bbe087c80e4bd996822f645ef93bb17dd31f69ee83d88f7b166487b42f585ea2a6c83c93dd02be5f4c1ec93b30b4a0f940ab930b0fd231f43de818d0b4a1564bac4c7d82ae4ecc2d28c7d0f7b4f2c3de4c7d9506293c2ac868914f619949334c45940e2ec6535988114b92986530930a85eb0bd4416891a85eb4f7483c8a9b07ca055c375907927ba) (ReplayFast.packedGroup 6 0x155e124870e8aa752dcca244d19dbe1344908454bac661d2226bce431b6612b472744d1895a47f2220c2071c1900b601693e882bf10ac27440cd93c22bb2016c74f019a2bf401640e985f6667a016c3c1005a057c3a98b19019a2c4458b816d10de502c63e8b00819b4f2c3a7802d0ea603a4066935b296a13449d994331c4604ecb2685210e0610940c8818f126605e42208141137e262c4d789b70b72256a268d4b501d24d6c06681a302be00b43a98b17013a545c4868055261910ee9d08984819b057c016875301d21694066943326b6593437b99ab335903360668aaa82bf1d3c21d9317005a1d4c07480630b4a0f0426893b309ea045c294997b032e5d64be2815f09ae16642a586650e5221bc43c8815070220240c3855319d233dc2b994c30b6613da2a9c5992f8a1994394886f281614a4876941d18d9152e98b93b30a5233f46738cf51536330a26bc143262e4ecc2948cef19c233ac65e85b918d5057e9d981130a52135c0af8b9711be2e6226bcb912a661612268d3cb08771d3c2a5802d0ea60f042ba84d70aea1d4c074935b0aae050c2a5815d005a0f0426885990cca1454be2872910de21e43c685532e125e6404e81310cfa50a4375843a8aa75f140d1855331d20e02268c5570286152c016875301d2018c678871509a232f22bac5570286152c016875301d2018c67e8cef0b32330cb9898e90a9e1e1443798ea8aaf1d3c2a5802d0ea60f042ab8575172262f45cc98cd10de502c6528b808aeb1d4c074854b02ba00b42d2818d0be24eccb84975908f211cc2a087030dee15b40ab857529c216165ec8cf08aeb0574663857521da34522abc7530a96057401680e90b4a0f0467e8b9719de1c542f8859927665c2427a847908e6150436786f7276a15b4437815728160e049e989848a970574016875301d203343a7935b296a0274a8b80550cfa4c3437583e72d623cc2268d42d030e63a4b9887930f0a153c59c9568819b52d42f8402d81d2033498b93cb0f7a00b2232c39920a900b6074802d019a155c3a793cb276613d42948117262e018c2d283c1166e2c8c5958b310b3219942cf844709161e3c55b997b08ca065c40188172eb2134458687172dd6061c43c85850a9616ce2d98d788f1f1f3c2328aff0fda4f0a2abc0cd262e00b407480630782155c409874f27664f2c27a997b02621e3c23287873081204e3a780cd0aae00b41e093b3279613d44ef84650fda64222abc15d019a4c5c01680e907821d3c68793b30ae6044c528818d261606640ab81312c5503363a780cc82b7169446840cd805a322c4b587531132056c06693b3005a03a42d2881312420f9c2ab866520b220b484e45578aae2eaa4b5c75302b6033407483e912f602044b5497b87d26054077897b011a0ec409d93a103322eecb8681c92b8d25ee1f4896b862a416244cc15b019a00b45da8cdf27e221ee4c287d182764e820adc7f1019b00b407483c1019a29449d9815b14262c3455b82fd030e0fe4b7d87ed16624f8c29095d11655056e0318a53073652d41fb87ef26b64fd404e81650cfa04c437b8544819b033407485f12e1252d4016815b161a2cac59896eb0f9e21ec57f87f53305056e06680e90be24ecc239847909ea5c24a5a818d005a16941e097590a86150438186f727464c440ab839b14e22ba484084ad1d0103363a983d904f203a42f894b5019a00b60ad9317005a4f2c07487bd810e5c52016c96b0fa2056c074806307824ecc294889912f6266c3de802d27762bdc7c18af8933726149dd962892f725ec558802d31022ddc7c18b7892f7261455a9881171522663a987d112d6056c39793b301d2045c1ec8dff262e1694375935b32f619f4050819711320e9cbac8c0d27461b5436b897b07d20dfa4bdc01f1cda07c415e826d0bc925ae9e5815a8cdb199c3368ba88fa3056c07487530e5e057e9d9815f022629820adc15b027603a43e89709302a65ea490c6eb029e63f49d083a933565ec40cb896b2d491f460ad93b301d21f44409c53708f2388a3e8c15b0276204c397815b0d3e1d4c1f494b501de03a41e093a1033206440c7943326b61c043818933088255cc16d89210fa2240c4b499f7115125ae2c986cb2f4124865ff897a90ff053c1d281789027056c3f8c13b29b515663f883f882b7056c2ac88132fc221fa468c52b304121fe38a83c1156a5b7cc0a99f290270f048738b0b302a266a0adc71501d217c4b8494b508b20f042ac815b1ce624847c1868714160bf4b4545598e2a03a403183c10ab11ef638a85598736156233ec05100aa4c422f8c18d0be2006ccf545f1831a67acabf800b0032013cccb4559a92615622d9c6ad291115661fb94a127f50bd628493c682bf64a408993b281d31d3c074931727ba057c2ac82f507160f0467e93b327961c5427a852919de33d42cc89db162e0e444c286eb181a1b3c9da886f30c263ca2acc55901d2057c9ee874f276613d429483c10b4a16cc33285992f8a1ca443783810be20634bac869f179e42f22f8c5990cca5f14394886f281620542f890ed2cb631b22f8d317173233dc674935718e516ce2ac80e9262e057c9ee874f276613d429482f507165d1c1e085b30b4a33c4670857519d60e743758be7181a1b3c38085f10cce04341848cbd04ae441cab1997d028231ac2dc8b908be3))) (q (ReplayFast.packedGroup 6 0x26e259ed5531569241ecb68b3c872f0e5ca0245bb8116241c9f699ab0b752cf659883d707da022c8104b3181160f5c3a897ab121d28bea168a2f03552bc69b782768b47168cbe7942c95930d048074abd884e109423f4ab78ae25d32164c33105920ee252cc6e10ade32c2518c6e9319128be6318a7301a22e2223ac475194124862b4817c920f0f5cc9c474987960c6c7259230872f04ec21e8e6c866b04ec0d0408bb2da022c9ee83ad075e0e8c1eb838b066a5d443a48131072e241c490973917b662045fb4921967a62045a54907957a2a8c9dd8ac8872f3cb455f4335875a4f741d1833517b62d1c9f88be0866b0e8c1d783ad066a15c42cb838b302620bc0798397120e2cf45178143030e34541e581a501fe2cc2483c5710b2e2484cc88b4b0ea24fda1cbc571302620bc0798bd7167e62245184335957a38c455f42d5b102347a045d96d066a1d241d19751273e04c49ee83af07ae0e2c0458985072e0b523a4d75106160f5c1d683a30b521b9c606993d024a59dca24811e872f334cb9c8b8b31022ed216acb0b29a6101cae6408baea204c49ee83a307ae0e2c0458397080e0b543a4973927ee324a3a4d3f716e10b5619a830b075a5d441eb8397327a047c27a8c0d00c6101c04583a302624f741c5814508320b5482444198b2e15c43a4439781160cd4ba8813106160f5c9ee83ad07460e2ca0384190ea21bf4383839714b25ce44838c9294b32dc41e5813f0a823c2442896771e5d0e5e9cf83972b9a0e2c5c48cdd16fe318a1cbd39f02620e2cb9c8397209a0c6cc40915916dd0e5e1c581312e722e341cb8b6081170cd418583d72f225d441d783a30116101c52c93f715e1296619a830b075a5d441eb97910116101c1d183af05aa3fac84b408b87464e7c1d793dd075a10643a8808b15e2241e1e58d8d2f363922045c08b2b9a2c22045d5cd0b2e2aa44608b0d0e2a1b8487b96310cca2c0c0458b04866b4f741d783a307ae0e2c6da8335080e101452c89851ef2165c9fb8b8b1be229d219ac3a3130a4f741d783d707163de44838cd3156e3da47258411066a3ed2669cbb319b64eec68f4ab7930a165c669999131022ada669ccd31cf229d2483c3af27ba0e8c4c28f79075a0f5c1c589070ea25824a98859103365ad40988fb52e722fd481c4fb5a42e2e2a7bccf79156936d67da8405080e4f741d683a307ae425c80e8db505aa40a4824d3f718c540a62cb98b5149a6644cf3501d875e3fac17390649fd70f2c5704db59b6a419216ac2e705a93ed61eb8fb50822428a7dac3ad0746501c2a08e4b10a256527b4c3d7033a16442c7858b03420eb4c3f97a92e7e0b0a796cbe12e722cfa784d7911136443c428975d0a813c0644d8b029d334b6cb0b8a22811714b40454e73af1e0462736d70b2605392e9cf95cb064132a62898ca89c934b9420690cc9c634fc45514843ac8648e216ac1e522a6210cb5a96b32322484c16a8f6894b3419452c8a5505f6321a715ce311c566584a2d4e319c5638041008e0c9c573874cb090fa9c0b12fc1614df3abba635a52cc2e505ce2a72194c1f703ea175419447cb82621f2a19ac5972aca5ce4af98d15105e01a43e98a5903ca05c419a933096ff051cc2f945e956f2ed455b8b7f316a28aa690cd651a4137c60348d149b6b0b9c17d8a4a9b2b425c6ca90271d4254826cad0972e9e3ed26bccfbb1c9534562b88143298a57ca680c5710286631caf94cb3a7464cb4659817a998f405c1979018886f10d4a2297290a5a1b5421b4cb3802e457a654c51d17512a9e5548aa7156e596c55a457d8d9e1c842be870c98cb147417d806d0c5a3194b308466994b0becaaf4aef961a61d45774ad195a24952648c3471f39322e843833120e92ee6036969c829305245dc4c818a3a38c263ec50719e920ae383882a88eb1bec23a4c658b5e145c3169854989f1bf4383856d26f6381488290cb042637ca612d63520e90d6e843907506b640e260bc6a52405064e2d5979a8293052c2d5819329e606d419180e50baa1b240a44c0db27a04625ffc0b90b252fbe37494dc97d337b483281051d252f6603482fb2a8d2de628c84e8964b2c942829652964b2cbc28b8b1c89f32c9428884f8964b2ca42828b2496ef1c0ccad4b69a88a2822598d85d20ad08e627d98c0818303e406041fb847207ea063c27f018d2cae016907695ff0ec4b074afd81ee340257bc5e92d292ba60ac986495a3100cc2946e58dca658a558c3a92ded2a6e372999494f7052caa04a718b32456a533c5cb2f8d29862b9936a94a70b6c74c4a3dab4e28f2528c595184927861098f0093bf1ba4a4349b987ba36524cdc02d21111a5e2b186968f4b084c3d2469185921a424bdc3c326ed13e627c8b2e92d715acbba874692671a04065988c92434cbc9e942efb3260c64c4a82ee90d321a4565490d881e23a247fc27911a220fc83495f12c6d237e207997291a3463499c956683a721bc0e9887891333b2c14f90ea905b1fac97d80f3281615e42bb96dc8b0b16146434813877a154419887bc9007165c9f247bd8b2e1ef23e7c1872e751ef6c5d95f888c7118c2a0478f88d24c3c0b3475387c2513a3a4c16b282216c22d9c59731f21414ace442387c223fa056c0ad0845154e0c380d10aa65cea2cfd051081e40ea2c2c18714ce50b22bac0292181) (q (ReplayFast.packedGroup 6 0x1362345c3c3063624e43cd8ad90722311cbe0868b07ea1fac3e987dd102a50842ad84d989b21604b53404d928e04e4522894501c21e6c56c8c110722068c0d98c4717860f7c49c8c1f24f20434175831b07860fd43f587d30fba50840b883b90dc6079402682d31ee21cfc7b74bc38f362b64624882bb102307a3cdc7f1066a2d6c68a83d88deb20ac71541398f36043460f83c302722b645e1969118220fdc0a2831b0fd61fbc3e993f5284205c4093854f03c630d4a4a94df209604c403181ad0c82580c2a2825507b265248a741398f36043460f83c30dea063409c943127d624e46088dcb31fe0e3418d87eb0fa61f740b883b905a60f64a59909697871bd49f581388deb1e6c0868c1f16b60f0c60f879b021a061ca2189388273312460f813918221e6c08682ef8e320f0cc6e413998920bbc5ad879b021a307c66983c30dd64e8470a813302721c644a28947178624e4620966d110a222440d87f50dea51ccac48c3499a71e6c0868cb119a62d6a177cc490f36043460f8cb1034603dc37583c305de526a3cdc79b1822348c56c8c1f1aee62046244d778ea21e6c6088c1f0636580c86f479b9a4625144a3941b16b61e6caab8c489a4734549ed8b5a9a2b04ec68a4d21830e54da68ac3af183e4e840bc8c1124f20c6c9dd8c492dc21d449a58fec9a170e341e8911299a72b64a0d810d183e0e6c1e3871707de0f640c693eb18922de456c940928f532c656c9789183d32861e398d299231b3ca07479b95b2307c38a942d0f36222462394231271322620195c69277141449d83fc98cb165c1e394ae8b631fac3f987dd286e16c460bc5790aee0ef2606c6cf0e425402216d66d25d610b25fbc5070ae2646ca734bd7a62a57f25e8c02d06692eae01695fe96630b6c5988b4a8c5f08443174b7f8d2e02c402d80ea96f304ecaf04b6f9c9a08148bd4b67b296484c96486b725812d865b091ff240e1a9c9044b6196c21ac4355920c96c3305c9004b4ba56a1abc35a92c496631ab435b92ba95fb39146f14aef9b0e358a14ecaef053a0a6c7464aef9cee0a848114aa799223e92517c49309892086410905093ef032c6324935867640621bfc14f30160dfa492ce7d1d060a3c73b4907868e431a482c40d294637b411290ba8f7f685cb1e91f68827409c860829f1d2504f609e980087db13e49d88b2487af10fcb91437f829e3adc1bf430b8dd6053c4fb91dd28c1022e1eb95ff01150326a0e945f1309022e04580c9061610743a8841307da1bac3df979127ba24123dfc9070f7d2416b009719221e4d1c9b289050bba2492482c19d0b165804afe92e12bf65c4c09047bf81920c2c0458413083a1d440ce858b2e3216ecbc887bf07da2414afd86eb03ae046498192e126c5241e064808b2dd20c2cbc897512dce5c649f646b989f608e4343885b0d7108266908208920b37f416149018c5a16bc28b91de8f7f1efc4808119024256ecca885232d7a5a8cc6b4901b33a37cc13b86510b96661416147bfabea14b46f9811f01662f44c3d96988dff2cb406b8aea8b8f03bc2938d6c8b771094a2580ee85930b2437f8a8931de2a722bec6e92b5d13060688d22882b387c1998df4860f147c26042d9826206040cd42c99f7a0b620b6d839315103269ee80c9120e506c0b68a2717662dac17683d7126a2e220b6cb31060e241c064941b082a05b45da871528362db42b88597294e20bca0587dd07ae2e2c1e5974d0e66565c164933082db05b44838571283632a42be85bb16ce19949128b608b771c542b88597294e20bca0594228afb15c4a0d8ca9175619949128b8c82db15c42cb89070dd6506c0458a291432288c5158e990a22199438a8689106220d49f1886102da15f4391441596620c1c06485710b2e529c41893e3105e502c24f8907283609e420a8b6d176a24044828715171655b41e5974d0e661b7c36d85c728d110562b88597082a529c417940b120e506c1eb85bb05da565c1e5941d171916ee2b88597294e20cc5b0974d0d9e15142a09445026210ac5bc8b64882b241ca0d8a291456241ca0d8a190ae2165ca53882f2816596c50e43078192241ca0d830707422aca183c0c916620c1c48385bb28362ad428e98fb105e502c5534307920e506c1d089fa85ff050cab542d995fa342c2878d1681930f5c4838307082a0b640a182ff283628bc3c987950f362ce49f193f511122bbc38a8733169650740648cdb1a2e0f2c3df4b4b98c6321c1e599932b2e4cc419899b881931c5439986811c16153c0a194cf283a336c68d81872ad261ec0644aef9912347c66e82ed126b0f2cacb47bfb3264cc42cc833128310b6648382ff126a1c543758415011616ecbb28b0915d62ccc06881872cb61a241768881110a221c59c87bf277e0ef416c81a50632078c0a083848b771bac1eb85ba926b0bfc48383d7060e0e8459a441585fe295420a8b31153e29ccaa7941d1539105617f89070742283a17fc2ff07ae24d40ce42ff882a2cc42cb890707ae0bfc9e789b98302067217fc3a105fd16ee0ce81a11aee385217fcaef05fe2cda20acb310b2e1054af9882f281603ccba587152aa62934a118a74882b241c20a98fd111d10561eb8597034206742c59719120e506c6bc86eb0b76284c5088a010e2a508c44394370b5e5ecc504430781160f743a88415060e) (ReplayFast.packedGroup 6 0x13441680e10e5e16b44ff84d5066e1b3cbd28406866f04347e2804c83730394026943302761b3cc7b93d90302564a09cd95f204d039606480e5154a580c09d94330daa4e845a798df021a0ebc5a88323063623e47d140e58192038450b804d01ca2d5403598e7106220cc9f193f5027204c42cb871502ca06e4b8398c4827301342b8813883730324026857101c2285c0728b5500d6639c41993f529be2d3c28c815d09d2560c21584330a82150c37595b1027e374469d97e681cb01342b880c903722d5c072944483730324026857101c2285c2ca92d9106220cc9f193f5027204c4ac181ad03722d3c9ae86cf28322d420dcc3911a9504e6064804d0a8a0396367974d16a1038602681390ae206e408680e507a21c54070413983720434064813901ee2a943318361169d06e6064813911c6239407281b9154a50cccee83ab010e5804a8581ad0e0a24120dcc0c9027203945a8804d0ae25c9c2a2413981ca01340dc85712aca165c09c83370e2a01341d185452c061b3cac28802866f01340dc8571302620ec3fa840283730394397804d0b2e554c56793a12c9a0604b6140e58276032407281b9066e107447288e32bfa05645a7988116a1107609d80e503720cdc098804d09ee140cafe8051083a5ce2281c04d0b7624c4b5c893e89ef0134cc8892e8807642c086433781922a9445a88b32bfa05642bb41b9819204ec0dc879b154906e609880c9009a06e447183370a05074e9fa8833302506e6098804d0b2e664449781b909ed0396098804d080603940e983c10fc215c40a198b10b3a059c031811905b60fe446f810c8fc3039409d879b809a1536b558ace83a7039409d854d03a60e2c3cd8acd18a20c64b0195950e061b546ca479b871601341d1810d105a51622bbcacd27762b3a0e9c54d02760134b01945d0d9e165c0e99419159d15360728131009a15c40a197393162059c031841d87160e6c1ce810d035a0c3420e9603315a5172072c0e5027603240268aa511ca15c42a695fd0aee529c417883328164fd438a804d019204ec552857102621cc42af86e102d22d3cb01838b07360e7408681ad061a5e4a2bbc59700991536064813b154a100c098804d0a07165c27bc04d0ae2529c41993f509ee0e6c1ce810d035a0c3408c879900c6503227bc04d0ae2529c41d87f5078242941fb8063021a525c08c4403819604dc09f813b009a039419b81b9116a2b2ca588ad70a9a294427f8ad511362b4a0dcc1b9066f04fc09b80cb019201344728b4d29622d643478a5116ae226c5aa844709fe209c2bb888a837301342b880cb1ec262a2072c13b0262032402688b311c65594c588bb712560e2c375970e8193013419b93150e2a03242b89813105e502c20180e52e86505c077971f124e59b44a040e5880604c40268337019215c4c09883327ea06340a0815702ce05a403180e5037257ac495892d07362f5c0868401023103960ab931501ca0374077971f072224aa201c04d019215c438a818d03360f04070c8030d9e1512064c18d03320cdcaff9315180203dc0d1813b026e22d4459802701c2505c0ab8acd06c2043420180c8866f0cdc086879b09ee01344ff8acb159e0f0c3464407959a0bbc56743378f3601349ed941b13fe2b343708acf2ada0c6c4438503286e639cc908ad315aa10d4c43960320da41d480b8403080e10cc0ff83368f371e6ca0d804d0ae21f84af58c0a8fc31e6ca0d804d310228e45fc91b311c11f5e51d8dcb17f51e6e086804d0ae2165cc09883127c632440268571302620ec3fa8597021a1cbc2d6854502621e6cbd281ad073251bc8528069146d1e6e0268571302620bca05945f10761fd451c83d1026b603c5fc40c98782580c026813507fe538c064888127c6623c3678ebe8cc7388c0a7842509ee238cb278a1689ef0f645bc436187de517c44093e309ee22d44598aa506c227fa27bc04d0b2e3244a1944d5835a0bc464a42cbb1662fea09cd55b009b0134ada82cb09aa013409c93cb2766198c27a852909ee24e2345c3c71a8a168a27bc715180a1ccc442881b10c21a2c61e84f718851a2e175935718761af209cc04d276613d402682cb09aa198c09c8a4712720bac344941d110a206c43093570d1504e626a81a307de04e4822831307d24162345ca430d7a148452044d587a2013401681a10d160134331845905961c5401685a50f362a945ae93b309aa285c9fc99d9169e64c4a8444d5a79614a426a479b97560132345cbd100990b2e1f7804d02720b2c1898c4b12720bac01683d120ad0b2e09c804d05962b7462589392766253c4a893cb100a14a461f881f16bd0b2e0268139005a308c16593cb187e312cac095ff16bd0b2e09c8c23078e29241658ca105fa312a165c13914920574026802d16be198c22c806b0be2377209cd905009b01345ad879b196204343458c49183e061c09c8c1106361d4456c83910e2e0f2c1de87e10fca1f5c9df8171328a1d248ec82cb12711a2e3cd8ad9027220ac60841398f36334a026c139148a25144a3804d28360d861ec8bd6809b30043cd8ad918220e440a28139148a4c544a28947009a505c013868b18921b84a2f88830fae0d8418c813729e51a2e09c8a45009a4c2cba18c4101963044a2a810d0d16307a26cc31b07221f4c3ee8815284205c41dc855b05a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c2e38abd0d02189cb1642738bae0bac1b096e711aa0e6c1b080e50b7627642e785dd084a150433a866509a21c0c8f041dd83ba03942dd85dd0b9e19d20eec1dd057e1774010827683bb177401082731d7a01320ddc0e50b7617742e7808b0cf20134009802105e20c3413981dd03763a7a201c08b131201321b0c0e501de14a46ff874f0b7d039607284072dce0d8446288d911222eac46a851d31f620ec3fa84031181039620396e706c22364462889105fa22c407288cd0cca173c2ee86750bae3eec0688f3681cb039446a89c51181101e20399050d35116e068816c883b116c71e440786c2101c23189f3083a32e427b441d8a2614644ee841d13a913de23189f306c22704c7d84e990760e6c1e8947488c7101c1b0842508c626f42a086cf07360f44bf487ed27c61c94b8e865f256e2762231c4070ae2627441893e308c64adc32f836109ab165c20b446386c2101c23189b50757165c1cd83aa88c716642038571313a20c49f183610cca105e21285410d9e1c8c392871707a22632203c8ab114e15c4203841d114a585c41893e30cca105a20ec0ef084a10a4acc4407914e22ac4518c3710624f8c20392b70cbe105e1b088a1084a150436797e4880f229c45583611142228c61b883127c6109445285410d9e0f44b8e4403b396175a1eec3c7301d0c4e38a91148377022c189840103750d862ee85e106c21c7cab08d7886c3022c026801b004a008400996bb005217742e787510cee4302178c08b0bba008417882730627022c02680130b9e4d1474a42f1811617742e78676858300b40ce41fb806e031a0ddc5dd004209cc064410d9d7a0afc02640e581de1094214939481c34104b95905681930b04395804d81c20394086804d075e032409d94332c060d82064c0e5021a0e8402640ad86360fdc3f587f30fba50dc60b94a6809b0324072810d009a2b745678751015a2b349f8831b154a51540d6d27920e902b645988b50192555c56e404d809a165c0648571302620bc418883327c65264b0181fb129a308c0dd871728320e2c1ce8391318a1b3c36886d3068e06b460a86eb28364d74625977d16be30e469c8e770cc254ec28b80ad08c507ee070804d302620bc07983c10dce1d440fd86cf0f7a200c49789310b061c4caab95d318164b745a841fb8ea21b9c2d480e1290a1c24abe840b075a07ec8d341bb809a15c4c09883110664fd49f185970192308ca0c86cf0a8a04c4b9c816916be0514a0d8c1481cb4fbc070c1bb01c2388c5bc842501ca285c47182ca81cb039408680e128661b3c0dd804d07a20bc419b8a3a85e30384b018e23084a50cc09d82cb212e3e9c80d81cf0e061a62072c0e102760e84725831281c30384aff8aa505e2038407295ff154a22cc45a804d2aae0434567973313890cde2cb8bdc85975804cee41bb81c20324165818d0376501456e41bb85960634a02804d0b2e0cdc08680e103761b3c1ee883127c64f2456743dd809a165cac78ada837703840268597066e0434165818d0b5603dc373854507a204dc1ee815707c215b40dd838325de1a5a1eec10d009a2b341c6990f15b50cde16580e101920cdc9ed8adc866f0b2ca0d80e1329e51541ef815132521d64567832111250c4eb0195c885970c4c16580e1066e2a945668e87071a5f621d5c3d1321d0cde165813b2866580cca495c886270b2c072810d0ea20c4c1d794e3212e421c1959074862703841658aa505e32b3c9f88acc85970394165833707a20432165c0e5059604343a890968597039407b80e1009a16b4b0182cb03fe0e9c189945d2b4a406c178853f2ef2422c22c99c908650bc602680e50dce16a407082f107562b4c28c908c86270e9c1f780f702760c4c60391d721e20d147ec42f181ee0134178953921190bc602683ef01ee0384178831315fd0bc6b0f908c8597013437385a9035a0bc41cc83fd0fe650dcc9098e731f613d416589c51832306c1d5d823276210d445a88b3303d0b2e47188e516ae60845aa40e58192038419a8adc81c30384072810d05960cde1ee87510746105a165c0c901c20394086941b16be308ccc8804c81cb0394a7c804c826b20dcc0940e581ca01340a185710b3a0e6c5fd93d11841039607080c918464fac5a840e181c2039409a810d009a15c4c09996f10761f5c3fa942a826b302c0728a3901c20434026857130260f1c41d87f50269039607080e5125a24ac60582cb17ae2d3a165d7890219071e0e181c702e10396070810d072a0514026857101ca06343e5819a81cb0134070810d01ca0384086804d03730f44ac640e5b2de2d42070c0e501c257fc5a740e181c203246118e4b2c060c6caca8d2d0e06437a072c0c9009a0384cc88c2281c31d4484b8e4b2c0654b2064c0c90d9e50cc072804d0b2e554c56782cb184103260dc80e5009a0cdc06483a10a99032619b83ab0372039406480e107160ebc1d68acd1d0e06b43ec886881c30384b0180e50192569409d8acd1d0e1b8438a950d15950eae02683c127ad03860dc960301c227fca19813b07420ebcad28361acce6524644433781c201342b883372e9a28ea19bc33701ca0134ab28571302630744174337809a15c40dc960301ca0e8c38a9813100620cc1e0958527ea51740989481067e0cac9d1901683730394026810d105a642c08681b901ca) (ReplayFast.packedGroup 6 0xb6c0e681c914f6148c479895b0ec626da04fc54502e603ac2d681f3003e26fc10283b10bbe174438186f90e0a027c04a94bf276214e44d9867529b1027e48c8011003226bc04f85170c5a045c95c4205803e07cc1d8891901d6165c0e481cb137e1bd4031817502e650cc37c8705168a15b42228205135e15bc4804205812a4ec42398c8112e508061c5870a82d7414481382851d25007e075801f07a22694102895700460bac4d5816b11de165c1e8820507ea1fcca1b85af131e663cc7d85710a0a1b9c45f9109133105ae175859712764f44c0e96d3133206a42c1856f019629c44c792f91325008e175949d2839007e00f80eb29f2008c199816b031a593445d416b8b2e0f1c38b838d02d6080446b82eb07ea1fb43f993e3286e1c9cb7585af0d9e232ca2288c684030c6c1c683330b2e073c10086e705e222a41b190670762248a178c14b063616ac0e481cb0bb2073cc889743124645540f2915d334a313a100c38d0e2e0f1c2cb82eb07ea06fe3f693e32e7a1c9a0b5c31b116e25a40a5916f112a6444ba1891112c6278c28287eb273216c2011c01f03e603ac1e385970b5a07340e481cb039e1d54011838d063605ac8cd910b22ba4f4c440888933124f8c3fa946907ea3ba410090da8047007c07594f90e2e0f1c2cb802311ae237445d916f02ae223c0df930b2e860e2c45b80cb119e488c282928e8047007c0a581f331fa255200fc0eb0392073c00f8c65066e0cc41a39016803f03ac00f94f9115d007e0f980230022007c0e7801905e263f447589b107c6275a178c1f30046004400f81cf003263f4475831b07c648e213dd02720ea0cec8634205873622fcc7e838d12e106fe0e581cf1176055cb7e416b93f205ac46e98fd32fd05ae1e18571015a261c0ab98a50a3a22b4282974313d103ae13d830d01d60f244f740eb84f603ac186835b11fa267c199897f06361c5c1e882f1111a06fcb2f83f50af21fac3f687ef0fa61f743e693e327ea05c41dc93c90e521b3c36886d30c8e50cc2a288d302620514a1089ef06a6153c371983d02d6211410287a32d010d6e4cf978911a64fc49b043338de6072c0e783e102ae0e22186c1f3137609eec8280eb83e609ec186835b1756262c016895b07d203ac9e59317136626bc25b9705136d03ae4ad88f3039a072400f81cb039e006444f80eb01a2381c7a083331ed909ee13d830d06b62eac16d80230022007c00c8361080622bcc7e8d0b11d5100e481839b05b60f441fa87eb28165074473436186b60c34016827b05b60d841cd81c9039e0fec0dd81311f722ddc7f0436184f60c341ad8bab005a0b6c0f981c9039e0d849f498fd0806342c4b8440387860f9c914911b1ff60cec381927486c30b6ccf188be86b70c340f989c306b6261c1c681f313864fa401683d10392073caca870320ed0d6e0f989c3061a09ec16d80230022007c00c8bab121225b41e898fd11ba0e6c0a183f30fd603ccc5f98a913d20344b8288ac861b27d413d82db03e626ec17883d10e2a0fd43f5940b28024d84469947b02620c32178c38d05e225fa186c1f313760f441fa830d0fda4f8c9b0854511a61b3ca0785792f72536c47e430d8332060403c899e84f707cc186827b039a07241ad804d057a197c4dd838b0eaa27bc1b083c985d625921b0c3d10392073c87d91d506765cb21adc1cd039223a213dc27b061b00b413942f1873663f4469427b83e626ec0e481cf0eaa3f1c09d88d3073607340e591a922ca4794162896484e707340e497912b6601320f9c5df0ba2022c33b827303e6103c045804d039a072474a41f383e6022c02681cd039223420f9c01304e6022c02685e30bbe07240118011003e17440e78401081607cc13d8677130a199c922926b065a44fa13dc2730816072c0e7835a84e7022c026827b07aa09cc0e681c90116013469882bf8ba2610a13dc08b009a177c0e681c90ba209ec33b8d3084f7022c026840907aa022c02681cd0392073c8939231236e35bc196827b080a2b42139c1c91ff6104493b417d829a1bdc38199ab02f9077601695e083771fbc9fa87eb281603cca529511290106ae2e4960c83531fac3f980f3286e2d4c0d540ef80260734abb40e580265ba40bf93ff0331009614d90e480434f4c4408b39011601341e4831b00420ee40c0825d237100861e480788037022c0268403081e104a009c1a901de09cc0ee82db01ca16ec2128e230026271c466964109d25972009c4251c46173c07285bb0bba19d400981bb0bad004e009830d23560322009c1dd01ca004c01280210b9e006c9a28309306506ee0d48273057e0bc2077c1dd01ca03bc2128429084e149ca748111090106a6186868103ba0b6c0dd80e50b760d844f989d90b32199420b887710c21af435d84f50a1a189cba281a913990c360ee80e51ada045499f427386c206ec4e080e50b7626d44de96e7118a15c4b0b883127c6199426a41dd8376109413981dd1c4623120eec361037609cc4de857104e603942dd81bb136a0d844de89c103ba0f04999898c84e70774b73827305e323641cd836113e615c407285bb13ba16641e08cb5294d09ceb7385d703ba0f0407285bb05d609cc15f947711990afe2cc82bf0b5e20ec3fa83c130310afe28885990b6a0bac1e0883b106a1fd443082bf2232232215fc0e501de)) (q (ReplayFast.packedGroup 6 0x419462290868313336c67c8c87078a09e41ec8cdb190e1fac3ee89b92e75019638b83c307360fcc3f793f50fda4f8c3f587dd0fa60c6ca10965f0772153c37186dd0af206240c5826529be50643698064875f0f941cbc14b19f20e5c4ac83a90dd63854a469461274223ec9d185c722ae0e121cbc9ef100905360a68363027610ec9f88cc2829b04ecb65814d075e05fc0d0801f06c2151c0cc858f297a19821c9c66103390d8e3f88171172e0d8c9ee8bb286c705c45cb875102e22e5c045804d07aa165c2f18a29176a1c541d78363282a608c4c28a5917410d8e2d685e31452022c026890306c232a4336867b25060e5c29e41718fa21b843eb8b6d320a2ecc2cb898502760d8c5149439169207941c983d128e61fac3e999b702e10d8e5b6966b06c62d241d8817f01322e842b79649331d1f5e37385a9031a513c0a58c270e76007ca6d893d0d2e15b20a4c7d702911b8637083ef111e2ed2370c7d111222db44c2838d0dc22e2ccdb956d07866622448c3ef0e5e223e5d58754911b207c38648898116013474e883f2b650a5e73e82971d19159e2b485672de107ce04581f2800b4d6400248878dd61cb41c34885910a596c2bc9998910b4f54c1e47a3803e1e8a009c01318110b2e00982ca9107004c5eb439780260e5a21bc013086d21ce00996148293004c0a4415b8026056a434c01314592116009999a906f004cccb482b802659ba410c0132d1d207e00993f2900b004ccef47e180264f123ecc01333b91f5e00994908f97004cc4d47a38026650a3cdc0132c9d18ee009863a8f07004ca7f424f8026093a39ac0132e3d1cb600992e08e57004c39646f5802657f2368c013260d1a5600986948d77004c9f6469b802621ca34cc013157119e600994508cc7004c98d466180264c0a2f2c0130bc9009e0098026850f242cc4b82871131178e1d7807b8276004c0bf807b2a16007c5dd429185223aaa2b2c56524f2236c342459f87c65f5a2b2d45d0aca167c2eec02d0ea91596009856b28ba177438685fb0aca007c93c86851002065c9a993510e5a0e3c0a693ed092a25dc2f0c73b2fad177693c8ebe89bb1d3426e96fe8bb317647ba911c8bb30cfc1a191348b1326143328c9a871f43741c78399073a2bca1a2c4590c85054e009984d0a8e007c0168543097a0d143aa96a90bae6524996955d02a61c7439d945126f225222bbd86919ca33cc2808cf88a074de41c243459f8e1b549928543097a007c2bb9949265a1bac0a9870f0a060d14bac450380265a3c30a86170b12140a2bbc57700990d166c58d63068a34da2e8c5d10bb20d1480945d9a10a0d4480c45d78bae1a6466345d79f463e941968f9c8ba32a9c7d9420983fe08222e7d891180629fa2e3d0fb23ca0cb48ea45bb9b16358c1968d828b63421c2cfc907204d151e87a808b009a151c486859e8a8f022c9d39a1b21ea15d402687b1340a0ccec378fcd0666151a2cfc08b0b3e15d447f804c8b3f15d47a5808b009a2084832459d802631d22bac08b0aea5da42a18677260a19442a64575881e022c02687b10aea15dec26971b0cee194457745758f6238a42a6c40f05b6022c0268e93204e0a142cf433386920cf419945479fa223c2283c40d0765140e24f85930336358c6998d9705620adc01a8d71018e35ea27ec013309219dc2ef864b2cdd13de874829b1d8d0a7614e914289ab42341508e8888e73a9c2318281051a3b32209c33d21090d861b0808b206e022c02680290825118e7e78eb88853280450195c11409109e22f87a4884b109c7534413af1a43040458361260a104cad88542881310242129221067a49a2209c40d2f1a4204209978d2f0a0d247d7442588120d2419792428827103c1b0978d011601349698413084a109e2138331241e3c7413f91c2884f4744772827f232d10961b08417811640da209c40d2f1a4202208d00d065e4912204d00b1fd20cc47fa440781161cd2202c46f0ad90a7e7ed8e68852735cc697429185260a7c90782910525100e11a8ae4879325dc6a98d2886c35e3400d42939e3a0a4c76e435ba1f2294c87e937f1dea0cec74d435385e254d2199d13d23950bc619982f106a613f42838d1686a767a4199ca97066614142848a9086672a5c547830d8a3a3442178cd1b122e144c6894205a35249ac1468ef683e715d402641cf807a61b20e6d483099105ce009801f2b7903ae37386eb07c9027e009931533f5007e0f9801f01d6027c4618571039a15143678172839b007c0f981cd11e603ac04f88c3026215c4c09882f1066502c9fa81cf18a625d20e7c1cb039e1bac199815713860e141c58cb702d10736009801f03e6027c46180eb0b2e178c2ef81c90396073409895f32e723404418883307160e7403193e329324fd448c824f04aa189c32096c1137e26bca608161009a0c2444f41cd8a8a1b3c2b88173ae9a262a04fc09f03e6007cc8080eb13165cf42cb8d2128ca23ca04fc13b01d607cc00f89bf040a0ec42ef80110ba2027c0b981cd0e0e1c149d88547136619d4a7594d8839b07cc075801f0762081404f8173137e24642ef81c90ba24ec44d986750cca26c44d44173937e0b6c48c85970b5a07240e585d90ba226bc321856f0a2e18b42d798d915fa20cc41d865f0cce1994a4c8783009a26cc0b9889f0a76329424889f682e7) (q (ReplayFast.packedGroup 6 0x13458580cd87fe022c58b8597019a6094222841b303501361ff808b162e01b455a818d027a2cdc2d488d7262a4fac0cc8aed130a2c2c1c6831b0dce027c39a804d092a54bc2c9853f0e361c740b9440787fe022c58b806d156a063409e8b3711ae2ca42038a1127d62bb44c2819916164e7c1c6831b0026027c37381b3009a49147749273244e12a425683b3247e48ecbcb86e0880f0ffc0458b171652648441d87f5019a1dea1ffc06d156a04f459b83ff162e0f7ca0d88e128aa101c93c8b0b063656e457643ff93ca0ffa20dc6cf0ade511459043ff80da57fc55a40cd819a0f3458540cd81160f4458b406d819a2c5c03683c7161501b60368a11019a0ffc58b820100ca235c44d8b210ade604c41787dd1616061c38b8c652fe20cda1ffcb0b027a2cdc1008065019a2c5c632838b0dce0cdc9f883990d9e2614563854126ba18f4a544201827a641459b40cda7ba01942cb8b0b040203344c2813d166e34843679550840303344c2813d166e1d4418d874907fe5d52066c06d142204f420d8b3680db033457680d1162e4c4c09e8b370402019401680f70346235c1e8874f0dce16fc27a8b0b030e1c5cc3a87ab0f261e5c1c5839916721dfc7fb806d0e1e2b1c1de983510560cb40318bc51e7e0904cb54201819a2c5c1e88aed035303440d4980e819b022c0668b0a80db28c44f58b2101462b1c03683991c4d04f609e8b1704025eba1f6c3ed04022612222d825331d0fb609e82ef162d04f60458b0b079a04f44c293d311022ce418d83b904ba2bb209ecb0b027a165ca0d8b3c84031cbc1008065027a2f4458b814907a22eac55a99f715d908063e885ad0e5e235c38a868d14221f7c58b875507a21bac1008ab50b56055cba1930b0ada2cbc576809f019611141f6882684034f6441686cf04020fda3efc68d1422506c55a808b0e2a235c5768b0b030e1f3c3ef87e70fca2ce42af854f165250dc9df8881113616dc0d2873309ea24cc592468d8b2e1a34a0d8ab52aa62c2a346cb1707a21a3457643c5873a2fb2026c3c500990ebe1d7804c84f309e47f247d784f24dd215fc279057d10de21b804c8fab09e4b0147a3ab7601323afce050099022e045804c8a9709e42a5475984f26122371c2790ebd1b86c02804c8dbb208402646d384f2632a345c27925a519fe13c90368cf709e48c1467784f2670a339c279287d19c613c91308cdb4324026416f84f205ba2f5c2790bd5178e13c98588b4709e49c8458584f2669a2bdc2793245154ec9e804c89fb09e4b1344d984f220fa25bc2791ab510ee13c932887e709e4b1043d984f21d62188c27928f909d613c827483c309e40f0430f84f219fa185c67100990c2613c92d485730ae402642b5856a01320ebc1d700990b7e13c9344856f0adc02642b385660132158c2b100990abe157804c855b0ab402642a7854e0132155c2ab00990aa6154804c84db09b402641db84f2076a16cc279061d0b5613c831085870b0c02642bd857a013215dc673009909be15d804c84cb09e433b41b784f209ba0c5c3090099062699e910f0099052609e80650292062498b93b309ea14a40c58cfd19ce33d45d584470e2a257c5cb418b82924ecc29484f5262e062c59b8b21165e1c542bd81b6831705249d98529279600b40c58d191a3a16642458bab176a5dbc3458cde831705240c581b7a76614a498b93cb17562e845d78ba9171612dc5b641ad8e32168a0c5c02d07361c541e897b905b251ea0c4cbd100c9052653a814917a228420a4ca812f122eac514413da7ba0196032813d11c205245d98b33011601342c28cda829304f44c283a100c904f60a48065011601341ea813d153a321c16f9596829304f454e80650116013464382df02922ccc1c891d88293019466d808b009a04f454e8c870aa64f6c5d9413d80ca022c02685e3166604f41e0836119b60c6c1c887170f462ecc3ea8187087e347c1de87510fca13f49df9831328a346c06b8c86827b0194045804d07aa01942f18b3319b6425c3a882d480cb019409e8d1f0dce321c18589850b5233e44f78cdb27e22ecc0c6930b02922ccc2b6805b031209944ac4189a616032c38b830b130a33e41c683d113de0fd4b2f87eb0fda15e426c93e31a365064aa286cf0e6a15120a4ccf9061626140328cdb27e22ecc0c681b7063604f468f86e7071a27bc0b8814912b228f40c58bf5062a454a032c13d1a3e1b9c185898519b601949f88bb280cb06b4185898519b60c6c6438cf9071a04f468f8189009a27bc4f689f102962ccc1e28a9d12b201921e2c14b031a49e42b485a90026300439f873b036621142c980b9092a5d647b583af876660141848243057906b6185898519b60c6c0d6430b99b633e44f78c8706162eccb979789153a2ccc1cbc14f0f350c2e09e93eb1a3d052649e814883170ec4c1594e30e1e09348e5413d8e5e1d5467c8c130e5e27bc66d875503162ccc1858d91289e2ecc9dd8985029e1bac1d4948d0f36388c1c399db027a11b4c9d430b83162ccc3978755075e0c2c54e818b166633e466d872f07822ecc1f399e333261bacbd695d68617062c599872f0eaa0e5c1f3814f33f20ea49d08bbd06150e5e0c58b330e5e1d540c683971861062e67c8cdb0e5e1d544f79789073662045d98985031a055c0c58265813e06620c5ccf912b2) (ReplayFast.packedGroup 6 0x46c415882b9056e007c0cb97a10b76171c75f935126a614fc2f2849f146227ac2be89df2cca0854063843321d63ab40fd9140900b1b24bd0477b806a1dea063cda923fa46f495980c71e1d1f9638185408433086421947919b2e1ab46c9477b81564e043ba87710f3e1ebc6fd85c304d11d8e858907d068e407a385d39f0a891bfe37983888ddf054c8ba46e1a55644b41a890008d77177423ad0d9204d0ce619c913522060cf47e0433988ea48f419c90048aef407c837833b216113fe82d8e8901f63cca23ac33b06a23f9a1dfc447077e173a223c44714fe145403244478a26144454043bf877e10dcc3d8c8119dd10de11d8c7d15010efe0328ced30f608ea1c3c3870a3a14645d043879442145c514437f805a2d1c0438bea847708ec679850914fd08ee28e850514f906a6016837f070e06a427d823a870f20642828cea86ff019440c8cee85d300b42bb808705d201945d084ff175d0ba601682e9047614045cf42e98a2e14145ce423b805a2eb40438cf2835300b45d3808719d904ce0168a27010e29fa072d1a324c60a3477740df869261aa043c08701ca061c1e087170b2e22f2043c0e52f1200b404380e5030e0f04a2b80e5005a021c03281330dd6061c06f81a90b4e08ec09081190a46032c2708b270ada5bac0a0976084770fbc07299fd005a019404383c103160adc5628aeb306251cc66b8b26835300b4032808707de67f400f83c1165a08ec0c58ac515d61bfca3995910fd62c9c40a8437035108ee016808701be048408c84f501962bac0168087165a0194072871707de67f409986eb003e0bacac88b27086e2c7c22385b90ec6209c0a086270c5a2cd456285a9074e558c12b41a9a6ae2c7a06fc02d00ca021c09986eb01be01f403f9327158a2c7c2d382f90c5a2cb43b18aea81bf4d6c1f780e533fa00b4043871700ca061c00f83c10cc2066439a80df035239ac12d82b1077e60c43ee8c33164d06a61f780e533fa007c9ad866103321cd406f802d010e1c5c032818707822cb40d4811f047610dcc508b1f04b60efc57587e310364d5a11dc02d00ca0f045938533012e11e4562854107321b3c3bd41a9805a021c59683ef33fa01941548aeb0dfe6284ac88b2681bf00b4032808707de67f4099801f0196044c06f8b2d15d656441758b27086e535c58f999d0a7e1d8c1d38627267504ce04380e50dc200b4bc48afa810f50cc0d486e1026600b4043838b01ca061c1e08a6505d231520d4c02d00ca021c1c583c10dc204cc01683b117b61b3c00f877b0f0632ba043d74702661b8400f802d0352299404387d8835304cc072802d0dc25cbc62a413383520ea40a786eb03460fbc1f485a902665bc470a814f0dd60ea41c28053005a16a400f99f9013208cc11d822d12b21c3cb02873b0d76441c24c8976826706a407281a307de0fa40168133029e67e44ac8319030e0f041fc87eb0fba1c5c1de41338b5238541d4814f0dd60dfc09993a086ff4cb419384750e1506a670a83a9029e1bac0d1802d070e0dfc02981a92dc61bbc6c28f81073234d459d8a348353053c1d486eb070e3854558823b26764e8c9d040e5803e0fbc3c8880501ca1f942cb8791078206a45268a75303a5b4c2c1856f14e229b4c118a6e83531f943c886e1078206a409d93a1189920163f287910dc2007c1e08805192e053c3cd8a770352319a402c7e50f220f04c5c94328fcf67dc63147e5805a1e4437087df8fa2324a23ac70d0b9a11d23c8c3c10fbe1f943c8804d160a199428898fb13a220c23f2c7e50fbe165c026801f07822b840d496d3140a15bc78047e58f221f7e01683c1161201940a1839b2f720fdc2bc85830fda1fbc43893e327ea19943938cd10d9e1514a228131308e332a3c8c3c10ae2050c1cd958a8dc31e44370838d028e0f04ac68bc10af25b6c36787df28662c2a3efc7910dc2051c1c683c1178215e4ac6818107ee5b6c36787f3286e5934bd347aba86628123c8c38d0f211b869f8802d00ca1eac01686e116120e340a3801f07825ee41fb85790fde21c4b6d93f50cca1b3c6688545113604c4b798cca8f5700b41c681472f791dfe1c683c1291d1dee17c99b281cb50cc09d879b01ca39c4381896a8dc30e340a383c10d1b2f042bc85bfae7a5b6a1bfc3a927423854476813306fd101ec53941312f90ebe09f8735106e016c42240e7a9b604fc9f586e7031a16ac00f93150026027c39a8569036667f407385bf080e02ecbac858d09360ebc346818b0dc21d142be94f08dc304fc00f802d0dc2046c299877b0e0211dc2a0477b8e1a14fc24146e1822e0284a8e8bbf08fe14fc446468d803e101c0168119057a047c9a38533012e4d922dfd4db003e004c98a8735013e15a40d980e733fa4fac373818d0b5600b415882a901721d0c222826d0232047c2c992730e3605cc29f952f0a6618ec04b81f510d1039e2d580e71cd653dc32b456b8ad603ac96f44458e762ffa06ec5e90c22084c31840cd81ba033220dc6dd098d101e066883687ff1b0470185b684033b24907828d1db906565b08b310d662d2a09ec81f0ad903360ca98a080db17b422f89e0809b04f41008065161603341ff813d04020194026806d156a063446b9315033a06641588013013e1cd40d998a0827b04f459b820100ca01340368ab5031a16a4bac404d880e)))) (q (q (ReplayFast.packedGroup 6 0xb41e0872f0a821514bd28045026e27f4439947318ae28321c3c3070046165c1c39553143d0e1e011808729f227ec1b0d73d1f890c1e011941b01161c542cb83a10faa0c1c50e8a052be663b432f801a860f008c1d183a10b2e506c45785712aa6022c1b08a290a8e199c2d99225144a0c1c1c348af8046165ca0d955313f5008e011802d14e61cbc0a4888514a9008e0458133031a0664045802d14aa29fc1e0813b141e0e6c0118064885b0e7421642c784820b52106c2c50096083207fc1230565036616389a101fe012406c87b4817702ec01348a584821c3a450c40f212d226676188a11dfd0a6e8f5829b21e51aee7488e77067639fa0fdc6bb03f513de8d7997923d50a0e89184f705120a0c7544693ad8a0eca070c89901c1103e452840f115e1a4c04548af914a103c45748b3a5be15a40c6849129f61ce449b44c189822dac06a8bac91633d647ab86ab1ea922be3df808a8da3578c43986d0915b49441468eea914b103c45688a52ebe022a456c08b115a103cd0548ad881e022c0ce88ab832206da454c4f505e24bdc16448a7b362026a452c0430341228e0d0819d007a1982012d11f004a0a241418ea4914309f476b489b84ea15ec9d581b68cef1efc33b829c804b0094761489991320a54d034899a0760a2473e482586ce076c00793868d27136414e468f8d1e2fda03ac57100ea629a335c6d72865191633286450cd620943494895ab460fea398c14307f62f243f587ef0b06502c9fa99ed0e61083610698a288671c74219477b850a1dea2b3c2853155158e2b18566910f674c44348938a362ee23abd36711190f5e31b83d6842b040410a406d806201b233dc7570cf52246cfe80a684f309e4156488f9d2a0af2446d5b304dd1e3e2ae878e907f5a14c14482d8502561a413c20d325910b62808a6081af035c347842c85873a74161482187a2279a40dcc5b01aa32fa40cc0f7157506eec85839b037513fe5f298e2838313fc0e08e5302123ca20e0c10332ed031e0e080c68fcb1f94492829530cd1f964929057053640520b7c16f055d1ea64c2839100991e86774832f1ce91df674990c1053241923abc2430ead02b61e180ac836b065c0ab81b5017263d44bb474784ea1312377da010c5d1ba62ff944082e3021c1cd817100991b863708347065a3602370cd610662355235dc6e10d764094370c347065a41ca35dc331202d17e66c4833b1aad0bd617a877d01e620543d445e19ab235fc1968d848b8f4c8492c45bb9f7e3fc22bed38b2b3667922b2cd3b1a860cb469f43538a720d4a25dcc25210d10ce2d48653185d106691c9001065e49621ebc3a72da90f160ab927886530ddc19440a188b2028215cc79d2cf50adeb25966526390ac605a8734849f165c8524219820a02fa10bc1432b59085608180fd1b410706080943a818f397c0858e56814f0ae406380a70382085405380c70572022c10b836506d608642c8812d0e8e1aea10cc0a70331085eae7994906461b2cbb394632c7e30bc1f286e0842b029ca7780c6838304e40a9c703019903c63d08dfa819b260cb128fb2814f065c063808b014e03346a7808b003e031c0cb80a7019a61349a897590bca1b54372854107ae4db41d3871b07ca428a066d84d003e177438185a90cf215049b69758814f031c15c85d52f42029c383870504f5029e2ea97a10dd2065c15c808b014e12f429f87090bba16a42f08592814f5e0424f8197018e0ac415c82b7003e1f94078944b014e0334c50811329ad033637480cd0e6a5a6402a8051049e5a142b640a781ee1ba408c8153014e1cd402b845500b215b4b42862482a7054c87d8edf241600bc70e415382a6380472182191c99054e0a98ead225e44ec2f699ae82a7085c2198f0f005e4aba066c0cd075d03c606387e50dd204ec0cb82b105720adc078815320a237b4749902720ca42ec08299f082a767ac02a80511a9e15b2078c08b018e5e043f2849f0dd204ec098838b05620ae415b801f005a11642269959274a11fc03184f501e216ac1d78bef2c8a05040ff815321f600ec8fe4153842a1062078c0f120a23cec7499027215202bc2fc842e818f0ae400f808b018e17742d481c102a6065c09b9759078a1c04996853f0aca518c2c984bb092a54d439a975b05d1159639d95c6878b17742d4984d0dce007c2a0870d26da1cec38d86790c2e186cbb98564849f628408c873500a601543124209878a01320e0c08b018e177415c81530276039c04580c70bba16a40c6935105720adcbac801f02a61b9c1d784950b261c6c9f5984d0cf21ce439d92df0ad2159438086252f36093c031853f098613d410486cf02820ac4b31813b0262127c32f802d0afa16ec0e084198b8e1bbc40c82ed083231ba40cc41900c91bbe20c8a7e8b8f0134bf18a068b770f04392887910ee50dc43085c7009a281c57182ed0b75171e01683912a06327a2ddc04d162654fc571457d8116031c2ee85a9031a4d4415c82b72eb2007c0a986e7075e12542c9871b27d6613433c87390e764b7c2b485650e021894bcd824f00c614fc26184f50412050415898a10196598c09d8131093e197c01683c10afa5a441cd838d009a609456f8af90b2e53222bec215038343bc8c28ecf0382476a10ad825083225620a9c1530a8907ee842893520cd031e15c86ef1536) (ReplayFast.packedGroup 6 0x1c042a24321aa9a223a14fc351053d007619085db003a09da1f7c8510a810fb6991827687bf0b243b143a38172223a1bcc37924f10e863a6991d0dd90b9e00f802d0c821cacc7884970a65086601582188537102414d829905ce3f5a14dc29b11e10e262068546870f1b842fc8d7c85bf18549c6870107160b7c30086150e0200b40e4808b2d521d5439c88010bca0cce32a89770a890b7e30086d305be0ccc006843a81bb17a4359803108be40f406e43678f065fdcc038fef13b50c7e38a86650d710c762d4871d0926164a187ce6905323f0a173c2e706920cbc8e942e79fba0cc47ea42819d4e10947668281231e118a14dc29b1dce0cbc77a429b86920cf4770428ba552612c8fd426fb2ba131cc4c84952ff10986396838884bf0ec44f542278c9a1c7a102c26f31a20b0a02fc05f00ba4484bcd41e185363b520a5c0d7320a29ac52e814b00f229fc0c9c3cb0ae21ef4c0986cf106615149fa8c5e82972974535831b07965cf453f8597150257e46908879143e50dc0a582050b5e293c1908a79147e28cc18a819303ca0b9c8a441d3a5fe56da06bc0d714fe078403c857104be04c41138a5d03a6314a113c0d714fe078403c85710b2e098411397a484c3098412f813103c201e406b8a7f146613fc1ce90a484c3547412f813f0262035c53f81e100f215c454180210b2e604c41993f518a629743758a6b2aa65d341e58a1f0d9e16ac0ab97a50a82229cb718a3326ca11b46fb425f81ae29fc0f080790ae21514113c6cf2e9a29aa0f0c0d714fe2a0c0108b79143e165caa98a6a81af0784c0a8a7d044e2eac06b8a1e844f2a0c540868709961c5453f823b0b2e16d44459655105e133c40a940b2c15035e541871501ae293a108d939072507865418021113e2f4403c8bb1276616940f086f4840b063409b819883c31bac0ac80a52f3e15b20edcf3b01fa3a4a0e1d13b21ae084c70040ffa866039638499670e2100860108a82807308441138dee801732140728ea7001600e470799a301fe3aec1458eea81ff0a34150919c8073002c07f8ea7190a00e40e1828d228a08a40ed85c9269266847a741c39d5e02f611481db1c6a0d9a01cc00b01fe00c421085e9190a070c308804b1cf602f40f6835903c23aec323825f061e00e477041e1801603fc025821308be00c475391510ffe1dbc039820501ee103cc3140ff9d4e32140f0828d0542468407f919c83c33a9c6428eed1d7603fc14588ac817b1eb441487a70ff6117c8b0866901b9002e7538c85234a3bc414480ab24a2668c07f8e0f24b600ac21085ed001649a45e5822922c602f43d387fb086102f60258611038a07b43fb835904c207849108039863a0c7c3ae400b8512494407f925b0bda1b3c05e85e303b60d9c7fa84090b92002c01c88250ff20d649ac81ed03f2458a05ec45f03fe08a48b186110c66117c424884d0ff61db48b080bd2bdd0d861449050860f2a8ccf08abe85df08f445242dd849a155a151c8fb12521c3a131c3d1079632ea0d2c0790286051450d407980f2281c1e88263142601e4503804d304a2804344991280f301e49ee8a0e80f3165c1318a1300f2022c1318a131402506c501945f11021ee49f182a3081e013417081a48547506c5018263142600843a48a0484c70a8c9f582ef140e28141e88a0304c600b45078597009a6094cc087ed0fe64f8ca1b95f92dd616bc3678b691415098e1318a0514060bbc5038953221a0ecc1778a07221a0c6c38b83d1009a6094cc091cd24621fb4125873f0e9e4f8c915922d141e1a94c4f426394060bbc5038a0504c6254c4bd4263860e28041778a0707a2281450182dd12a628041778a0706361dfc4fe921713ae46543838263304a48cc8e782b304924404771802f1c410c1e1778a0714060e34502831b07a2096c1dc8b390fda60941fa42dd85ba67f4c3191e685df0a8c04583df0ea2152ca0d960908510a8ec8282a30116281c4fd8a0f304a271450242a394020a8c170804c85470a8c1778a07081e28041838401140a152cb17430787aa0bbc4508a0685df0fbcc3142a393f616a45008a0504ba0f343e787e30fba1eec43782a333fa226c8c342a3809a069650283cd1402097433398f90546283c0e8802d1111008e1b0802282d366c433040238046165c03cd88513f5008e011807931be280a03cc02116f1008e2cb83ef0b5a1cbc1e887d1140a43fc9eb83990d9e5e944fe402180460f042d08169060e1c64010818700f2165ccc88a0305de21bc43c80f3281650dc70587330abe153c2aa8681034a16dc41180cb099a13d424484ef14c500860b48021070e280c50d8307004653e452e808b14962214470438782d200843f88a1a80430c1c1e0988127a601e4440857927c600844fd82ef87825cf4afc4021860e0c6c1e093d311022ce41dc82ef04ba62040b48a010e5e0084cbf42ef82d21cbc045997f01160c1cc4082ef140d0c1e183816914b6008c1e0945f11024f8cc4786cf0f550c1e0b48a5b00460f048c5839114d6022c52691d905c229d20b4c30702d229ac3e88a0500460f04cc64169860e008c2cb8719005a0f0439783870ae2200cc09879933161b3c419855f0a8a5e949fa813114660e740b4438780461c6418383870fa22804503859707421b3c9e4886f2816596c1f643a19402281c0ab930b003e)) (q (ReplayFast.packedGroup 6 0x1944c298a50326330a03ac0a70486092415e4013811e06cc00f8013011e06cc016801f008605e42c699fd014e01d4099853b0a7a1b44a6d8045098d04ce0d9801f005a04ccaf6817d0da210d429c417d808a39c2099c0a70b1a007c0168479098e14e4368803d1ce101d6016875502f21ce404785690dce008400f804300ea17c47ae847f1ce214fca8e870d0cf208dc3124075805a1d540bc8739011e15a4cfe80a702a24bbc389813302ae008402183c1090a05f485690ab215e41bc352804d00ca26142b88803067a01d20bec14b014e4da40be953505661da20bec7030a824d042bb41798266023c0d981af02ae15a401687550dce16ac00f80430e9a67f41e281790b56138c29d95d929b6164c05a84b90b3a00f4241417982f21f8405a859282f300b43aa86e70e9a029c0e6849d12ee05e419c87031fe505e601081d7071e141c92b4133811e06cc2b4802d0eaa1b9c010817902fa1d3409999fd03a504ce27a801f008600b445986d1059204ccb0341d3814e13d40d7801f005a0bc40e684c5016a1f820bec4f5005a1d542c6873933fa13ac053936905e105e600f8012826702447ae409f886e08ec032408f805a1d540c686e70b56007c2b6808325be1cec34b4083813e536a010c0210fe2007c1b3802d0eaa021c1b194330daa19ac09d8087003e00b41e0808302660bf40bc8399071a2d1c5bd97fd31265fec046814f2e2a2e7c33080630a360c74047855882f30bf4a1986cf010e007c01683c107fa1fb45c493e30e2e4f242bc965f02ee2dea047c4c108a21792041d4330d9e021c1e08083143a532c3de8a230ade608c51040838b2e0f048b74021803e0d9c01680210fe22e54041808f193e4fc4660408f803e05da041c021005a33ec3f88b950106053c64f93bb1981020ea19813b0e0605e2010c7f12e7a165c04198910b6a20c4a1980210e06020c0a6808f0b52165c00f83c127c61c9c39295f90e26199465e8a6b31ca32fc19984910322063c3e5817d26b6009a047c59707822e3c2d7883128664f8c36795f9170100860418597078200843e894330d9e023c5c78b990a324354b2e408f8b2e0f049eb8ca31a423312041c08306c6608c3f898bd17222e041e0871703a6627a041c59701060d640a59823029a1474aa498fb10624f8c1e08c6b0cca0a7a041c29b05020b9c2cb8879286e16d400f802d1c2a020c04786610eaa05341df843719021ce4a3142818536165c00f804307820b9c1408e150d9e020c04787272bf2198438983338b2e29ac65e98e528c632fa173d82319350a6e24f829b0296648441893e30b120f0414fd73d0e490a6e02183c105021b3c0a6866503a61c920bbc14f0276388ca0a879b2d9a5cd41d2817700aa600a056c57101590a061d4933a8017002c21242019986620467e400b88e6002c140833105320802149c0f509ce54aa148d06708263e920efce7f1bb203e479541cf8d5a4a9206fc0df217d01ee1f385ba80871c1c149829b053e0a440e7802d0e020b9c02181df0ea9010e19981cf0e0e1c0417383870526029c021829b057a1a1437d807b0ba618d415b8e7283bf20041c38685003e19e40ef85e48667073c383870105ce0e1c342829b053e0a4c148801f005a18dc3aa88010cf2077c39542e78e020a4c021829b053e029c14881cf003e00b447d82ad02421d542d48801068e18dc395867906660b9a1a3c70107dd01ee383807b00850c3e3ec935b2e8d010e380804285bf21cc41b40438e0e073c18788010b520a7c00f80430c6a190431d85e50a8a0a6c149913903bf029c15e865b12ed010e0e781fb0a8a065c18781cf100216a416f8293014e007c156804303be1cac38e865305ce125cc788cff20f90b7e0e781fb05be190421e81de85bf0a4c0e781fb055a029c00f830f1002151402181df05be1cac38e8a66861f0a442ee429b8526073c159870105350a7e2fe8601039e0a6e38381fa852767f4148c1cf01161034207838905221c041ad42918712103c206808b039e6844369829a839f1c040e7808b081a103c1c4837904f209d4148829f2f421b2c4bb83c9068e0a4a14fc29f12860d241878fb686f3073c1c4840f33fe022a1bbc91b20aa420c81f8d251d01073e2ee85a90e021bec38399fd06ee0de430a873f0e720fd49cf97a1032e25dc2e683df0c860e8c2b483152c7e13740e78c2c87bf1854159802d0c82062c41f84dd07bd0fd6cfe83770e0e1c041fa440995860e6458843f5856617421bcc3770e0e17741bc8409273e0fd2204d6970b7a12321bcd9fd0df617742d483790ada185c1bb82b3014e1c1c380840902525e840cb92ef0b9a164c1d1864103162dfc21894b928c612e41748762886300b4c4c896f11521d8a1d1c3a30a81102615987070ba10e8e2ff937c86ef67f42ee87070df616a438083a306f2185c2b6840908620ddc05382bd0ba216a4094819725de2ffa1bbc3790b52007c30088fb0cf20e841bb843b08af04645ea82cd1432021c527443b887604845bf443b80b611c42708456886310242ee83a306461b2c1f183a088131c042ee818d03aa1c2a1bcc12b24f20de4977991c87471c1ccfe85dd0e7210241d187010ba110a60bc814f24f10e8e05385a9074625da204c5dd0e721cfc38386fb0b521c041fa939f2a9a010c4bb934d0cc6150424a951887eb) (q (ReplayFast.packedGroup 6 0x5c47d9832f20e505c619883491f4502d609580b502e241e205ac021016a00740bc81d70256004c00f83eb07c65f740a94171804205e481641538cc20662095c891003a02d4121822b0072004c021812b33fa0ab40a94021816a010c010939f27462014c6d4021805a00843aa41358bd21bbc1ed402182e2007409a860b00421ec405a8039008616a438186f704ae065c29f817c832f00e401080430d8a1cec39c9773113a1ea483c417db362007c016897702fa025c0cb8735092a1264299419792ee007c158811e82fb007c01695090daa1cd424a8499093614e4c7085e482e304d40168755032e05c405a801d045a08ac351860b03fe00e4010801f02fa0ddc37b874d0f5207c433c417d8b52187c00f817c832f00743d88039003e010c44e96850c3e05f60cb869a82e300743d88039008600b40b893b7113905c605a801d045a08ac35181ff0072004c1f481710e7e0dda0b8c6cf004200b4032804d02e215c4ba68cc2826b02d400e817d045604d20bec01d0f6204d400e80b5048600e4009804333fa0ab41d3815387c6426c82c9043206242741068dde826b02d4009804301aa0f8c83590a1066241e206ac3a72675014e2d3983e803b02d402983a70e060074009939f0b3d014e00e99fd014e02d401c8013003e010c128825900a603549d182bd0aca04d40929379026504d612c825100a6007c1eb81338daa1b5c39a826d0bc903560fd933b273d033613b86a12b85007606a80b5019a05f41d3801d117104ae1d380b481ab67f40538039057903360a985d6816b004c01080cd0d9e02d41bf81cd010e2a8c55b8b3e816b033405a80390086433cc9340cdb3fa02d401c80210086033406a80a700720af405c85d1032e07ec6a199c73435033605382ad10a215244288321019a035483f90811d0240fc83d922f21c1035699d838e819b66d483140b5b3fa02d401687550b5200e40668fe32055033601697bf019a02d43aa85a9014e010c7f190330d6640d2066c0210e060e2c009804d0256151205ac02d0eaa16a405380210e060e2c01c80130086078c05a97bf0a8a1504098819710a20af405c85930e7263d444e82cd009a5ce45b640b5805a1d542d480a700421bf428387030072010c82e905f0c2217a41f7906306b2414c80a836927120d446eb8fa1336204ca01cc02d33fa03343aa85a900721bf4010818b0a0e1c0c1c580130a8a065c09a80d50e760d941b780b512ee062c15982db005a15b40d781a90aee136c299846b0a8106a609884f50352046c97b82b6835f029cc1881af09ea0ba408d846f099106be15985770972150209ac02133fa0acc01c80cd031600b43aa87030a0e1bf42a28197026a5f5a0d4c02d078213d40d4811b010e0ff403187ef27ea059427c8ab2826b16a41b48129026904ae098812a826b5e84977856d2dfe0e842728592825715c4b9c8b97026a2e2a066c039019a04ac381801333fa0acc18a83a70b3d04ae622939e819b0c5401c870333fa0acc06683a7129500e6cfe82b302fa67f41598039031604aa0aac4f5099222a2095c197005a1d5437385a90026007c02181370e1a4cb4ae3873b07c6164cbee8735092a12641a94039b3fa0acc0538013004200b41e08155007204ac0d98399073a2c545808aab0e2e165cc4f818710de1f741de831906620cb4bb6912b1aba357c0cb83e90e7650d4a9e4039804267f4159801300865aa418a8117071e1bac0d980392dc60dec1ae412b805a67f40aa83150eaa00841c782b3014e004c09581af03660e641ce8209162a1994204859b30620ca458985052a6906ce1bf81cd010e0e6c55141afb3fa00b43aa8021071e1bac15982db0026010c808837f2f6a1cec0d79a1b070a05040d981cd97be2b04cc88b408367004c010839b060d06be0d786d50d9906be1c786eb0d8e1c32095c5a90dd6010c39f94ed02561c320aad07901aa67f415980a700860c540aa81172102420c83f90191bb6183c352942682ab0c5407b99fd05660aa40538021008606bc0aa9080835f67f4159817c82574cb4ca4812b2e2d05f62eb85d102f304b40cc4155826200b4740907f207e406483e80ab0d6200bc032824f009904cec9f84050a81035601693b6816b15b402d8593016a0a4a060c0d50d1d00e6107821d007101d605385ab29b606d415e4013802600b43aa802101cd004e0168755002667f40c686e70042010c0ea80c100ea141c18a870d031a64a405385ab088a0664c27888e818364a439f930b014e06342d5801f005a13d445481cd088a62843f0408f9e263c443528f1480eb00b43aa801332521cfc0c681d533fa029c01080430782023c44e82a90086004c016875533fa029cc94873f078200840c681d5011e064c44e82b305b64c2c1e281550ad20504373801f00ea175c38681310d9e0304099817907f21fcca1b817d046600f4a8486250fc2547436a91250bc905e600f8ae301aa0ebc7358b12826705e40d781330ae20e44ba68c8c835f00b46608d2d193d05e61cd8aa11129030601683c1029601e41cd98a52b52419a03ac1ff33fa008401683c107161c0c03a86bb019a04c40bc83fd0fda1fcc9f1943702fa2254c52948b0ae603e406095d114e5064e79a8f390d4a3cda0bec07903be63ecaef41798296077c0bc813330e505e601692c2826715c4c67408f809a) (ReplayFast.packedGroup 6 0x266005803f0072197c143888f237a44bc7c28647006a64bc3b887af272e20f495996a122e500fe06f800b334623ec01f80c5014e026442893650bce419486090bb2152191c359885481bf00e40059050813300e400590513346002c04c9064818b5d7c0724099b346090c06281ff11f6002c13f80a702aa026404180e701be1acc053817c81bf0b1413f80a70156002c01692c70c8e0f6c35a96750f5e4ae407b80fb1f26138c29d932b08f2037a073c2c504fe029c055800b071a0bf407392c707b61ecc3da875b0eee079c00080be81cf1acc860409982aa0b1413f80a70156668c12180c503fe23ec005802d01ce4b1c9a786111f2e05c413490d10b864b34075849f0132129408984e30a6a1164318884710524d643e4813482e31ecc3d7875b0f8204d60f4838d060103ae09a830101d61f1209ac38d1f9218ba04cc0a70116002c016849f268259e404b8099257e01341cd844681cf0554162827f3346090c062822d03fe23ec00580e707b61ecc3db87af0eb61d843e08301071a07a42e081352ce50556116800b207104d6323828d093e12a49a0967908b24ae48bb88272409039e47d800b045a039c8fe92af026a45ca075c84b0c5d039e14686470be62152062c039001647948d4827f014e0af4935803f11f6499435980c526ca21442e4925d10c60b146b39164818b49ac2f486b30c8e07fc11691650c22209c4168459093e4d04b88409d8486661201cc03902e101d623d935e80730654045803900ea00e40ca808b2d3e02e4154801f00161d0c062818d2aea2bc42c98015001a09b40598741184e49cc073870f0cf20ecc0a8809d046e1134434408381064b2496386a9241503160ca808b2d3e002c3a1884f31ea0f8cc8c83eb0072007c03d80c524e61c3ccd4867906de2fbccce817280730654045969f003e002c03d80eb24e600e43a187450cf21644c7a863b0c3618dc578999d02aa05ce0ca82a90116115a0aac039003e002c0ca808b01d61d0c3a2863b00f65a7c2c892730cf218dcc7a861929ee1c6c32c80a7005a06f4073869302e60e3c0cc89810a7e05549304039832a022cb4f80b907ca0fa40c681b50b2600e4c3b41d5806e20e499b80be81e300d407840b7816e0fb20dbc00b08ea4cb409c4195832a09d4cfe840b0802105c0db857b062202dc2f08592832b43d433f898881cb002c3be40a580f6002c07240a3807a01ec045809b0146014405286e700e905460ea808b02a208ac0ef81f107c6007c00586e50dce49cc0c684330bca0ab438480a7005a536c1d7853f2cc66564a97853519fe48146f192ad22ee4ae406e92be82a3002c37392730dca029c00f888f04a6054434a92fc82a3094c053888f00161b9c939870900f6022c00f802d0e9620ac61781e307c628f431198f502a2584ca6d853f04de120cc4c84a5032a2a4a0f8c1d7003e1f640f1c08b01cf039c1f141df85660914121822b03fe0ab4053800b254e4a8c8fd91711c821acc10d968883ab022c03a412f8016421a03ac12f07ca04bc00586eb018a1c3c03a83e8825f002c09786eb0e1e031403a81d4825f002c372807b014e007c0168323254e4a8c91c81df0d621acc94e91fb056644b409797f306760ecc09b813f255609240c5853f04dd077e03d802d078201943d4804d130a08048c580ad19bd07561f481718016428a07fc0a7111d01d607f870502ae1bac00599fd014e01d45e582a310a24b7c1b681708107655490886a50d66484a03ac157003e01d4041831481ff1bac0ab85ab01fd074e16382b4839f47acad591f083672df4c9b83fa835f19441324197a4da0d3c7fc417f832e002c0bf81a9856616c20cbc401001601ec1d9836502fe0acc13d40ff801603fcb2b854082ff100416a417d801643020b7c207207101ee0b7800b02fa053c1d4948d286601ec00f8e15061e388c23d8cb282fb50ccca4816fa86601ec867816e82e3002c86090bb215241946f680dd207105be09d800b027104be00585c682573c7c3598f1a81bf4ac435992ae80f7002c1d8813b00f61c44a38817b048e45d203dc13b076205fc005807b0cf604ec1d8887f0afa3f1a03dc13b07624f34005808b00f623ec151948d0dce0f9c06f407b80f604ac1d8813b00161b1c7e3407b81160ec409d93cd0016093416e948d0dce652403d412b814e04ec614801f011a1984005825f025604bc01382bd04da1b5c2f2412b82760ec421440df876204ec00594e3016b002c20c40438086378c94a845f2535010e0218e3908c24a5a021c45d083900a68c482891da9007644c8d751d89006e207808b00160384005808b081e004c3f2819d032205ba009c0132122417c14a8e8c8027004c15082968027415c14c8e8280170074009840d081e022c021801b34221ec4345830904e2002a00dc013081a151c00d401d802610342a38013081a103c0458989342205c413c8029003900e636a8544804347d401086b30d524a82010c1cf253d004ecfe8012803b037c8cc40138256008405a80131f5242841a49078802704ac00e82ad0072010c0be819706924154740907f207e02ac009872f0e7e1a44841419780420074156803900863eb47d08e671f3e02ac009872f0e7e1a447d8401380260fa20bec0b5003a0ab401c80130086418c85c904f1d2202ac1f4872f0e7e1a4486141718522))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc256800f085e02ac828400f801600b401c80712746003c015803308be01d4875919b23820cb438291a880eb12b40629334801f002c0168039112201c401980d9001e384c6938e511c024e8c29f85f51c4a135c19685671c5a07fc3828e4d1fc605ba038c00f001637b400599fd05660764cfe8033005a036401c800b218e414429f80ab03aa42a2019c89102f900b60078039001667f40538071056601ec043802d1c9e4714908917d01ce0b14105804b0eea1dc43ad87af0b8a07aa016d9fd00e201ec04380d9005a452c03a82b3014e00e400581ff048a0264019802b00ee4644268915301464cd203bc0390016041403b914722f645cc055991680ef029c01c800b00ee46f406e91c080ef00ac16280768067029c00780390016384c6e78e1d1c1a135c16280333375026612281d700ea182c159800f0072002c04c8e131b9e38747068e4d0c8e0b1401985e90d6666ec413849f08850266159800b01324192051c00b007246443ba87710eb61ebc06f91fb04d60c6c73791d48133091401c800b013245ec08991c0813304140ff80750072002c2f486b30146451c6b48d6b0156191c07380990ee21de43bb87af0ec21f1cb5b866f060a086c25184af0e2e5fd4737886f22ba0edc41140a3805609140eb82b3001e278422c80a32681021e03d99fd00e20acc053802d001e00e40058db31d963c7c76f8eb50c8e082c043824502563c6c2f4861101ba209c41693731e1d021ecfe80710566002c76f800f1b6601ec75a80a71e3e0364016807510a21c1478780dd1e3501ee06c802d33fa01c403a822b219d01de05596b733761ed4268877701cd01d615980a7001e00e400591c91ca23c8490a92cf0156039c3b887af13420f6c8688f9b230244a4968407181b2002c8638179027100b6cfe800b2cce029c09780d90072002c159802d00e21e8405280af018601d403b832f233602ac07387710f5e0f6c868915d2706491a03bc0c30566029c01c800b1fa6649407f40758442029c0528039001601dc1978fd300ea3c8a03bc0390016466c7b880758c8e01ec043968680e30364097802d02f20acc053800f0072002c80791c91ca2485479092cf02c602ac07382210eea1dc43b587af00e20f6c8688f9b23024e0c968402d8566029c01c800b005a403c8e4921525964b3c19786b3249201d48c0895d255500b6005802d2a3e6522016c00b0f4202d40618077014e029415980af0d66088c01c800b01d60cbc7e98d37060600b479140eb818601dc05380a5056602bc35982230072002c8cd8d83060600b47b840c3801e002c0618dce805b01dc15980af0446029c05285e9020a00b2057c00b1fbe0cbc8ea40a580161042016c077056600e400580a5065e3f4c0168fde814b01dc15980390016466c8ea802d8c8e00b4075407780160294804402d815600ac05f87750ed6026415980a7001600b41e0849f095a12bc25480af00b2433c0a881d713d6020c0fe806506f60df4afc813510f2058ca1b850b00ed02be15980a7001e002c07f825710a202ba0a8c00b219e21b40eb837b06fa04d40b180af00ee1164a7e4135a006401caa594fc81b367f401c800b20a2003c00580d91bd903fe7ef900d02263f2a06cc0d90d9e002c07f81a9014e002c8608e9320ca40e4089c64701ce4d0cb3840ff81b2002c07f895d214503fe0058c8a81b3003c01c800b33fa029c06c82b31bda41448608e9320ca039c3b887af13420f6c79d90390b0e428a075c0e70d6660da073c0ab0431037e02581e703da0b1490540d98d9e002c23a827b273e0d9485140a382a2127c1ac80a30005030e007800b1c5a0cbc71240af80164974197923a814b002c932832f2481028ebf781ec813302ac01590d304d501ee05780d880eb17a43238223058a1844cba88290c5d00fe01c800b03e5003e007800b1d2500de01c800b11a203fa007c039001600fc01b80750132029c15e80c30492003c6a780a2801f00e404c80a7007e0af40618249014a00dc005807b0df2353c0db800f114d030e01f800b09760294363803f2f42002cb3340a580720264053803f057a022c03a80c304920292061c03f001616c204cc00b007e00e40b54075806e00fc01c800b00ea2344143824d062e151c16c40758072029c01f82bd049a022c18a803780ea029c0058037218101d603a803f0072002c46882870aea093416a407580ea00fc0058099050a409a04cc075006e00fc01c800b014e0af4336913f258e044495f85ef1f2e026496696a122fa081cce882b881332a649cb4075806e00fc01c800b238a05ac0534037807e00e4005865f111e0a1c0888117006e01d48758f5b237e17d44ce84a9132a1de43b096af238e5a848a38207040647048d485ff08f61854ce74075807e00e432f888f0016045c03a84a9216501d632380ab006e00fc01c865f111e002c1438117022203dc04c87710ef21ebc3b080c3006a17d433780751f1a214c3588f991f2642dc30a9369297620fa03ac6470316002c9cb883d00ea4aa48bf8d971aca25746b3836d06fa0dec2814075822e002cb50917122ee05fc358860900ea45ea061cf47272e20f48a096a121ad026601f80390cbe002c14380f7018600d48134037807e00e432f888f022e0444005828701ee129404c8037018a64bc06180ab1eb503163ba87fd1071) (ReplayFast.packedGroup 6 0x15c41648b02861f0dbc1aa4263830e0f1c38b8c65288e03cc3ee881327c103b63aa833506a901de13193b306aa0d740768077061e14dc265835b139e274c6668a8b1742340cc7483c706d25cc4b97886f0dbe1b6c32298cc86b703b403b830f06aa0d6c5c18a212e4a2e6a1adc35502860d6c17e8ba5194231721adc35514da5604542430f8b5a1cbc1aa80f72e0a0524187835b0d0e64d4149c181058101de5e8835500ee2c0c5568b1b078e3e0cc17830f0a522822076cbd10b4a0d549e59815061e0d6c0768077181e01e2076c35506b60c3c38a8143059a06740c080a5294a4bb4c9a81310f2a1b642a7868727ea03b46668a8b02ce0f1c1498ca086bb2eac131c01b04c6006c397835c86df0bac62e436d89d2629a1aac07106a903ee07d83ba86ab006c5c78cbb06da29e41aa825b0b2e31a4c3a80f3105e300c2da436d80362e3c00d835504b626bc65d818727e24ff464c8397161d0d5600d990519d20d541878bab171e2f445878ce710b232ea1aac01b320a33a41b68ce117562e3c67386652e0a29e41aa95e518d10db6c82801b17562e3c5e88b0f279629e4673814319d22e94634436999b250b218dc3cd00e9096e665801b19ca0f1c12d8b9f030e0c6c544944318ed0c6e00d8ce504b62e7c4e5978905922c7a12dc01b19ca019412d82eb18ed096e00d8ce506d2329c18d838d078e1c5ccc0965f0fd61fb42bc87dd0f9a4f8ca0c872907721b3c32f825b0a8a04c4a3580c886d30da49f58d0c86d3272c1b48a8906da0b0c5cf436d803633941b683691512272c9dd8397194d0da600d8ce507860dbc1b48b9e86df1fc400d8ce5163e1c641b78b9f031a0f0c52b436f80365e24672436daf122c7a1b4d9f718ed0d9e00d986286b70d6c5cf990517461c545d083d12d922d921aec755010d0d6e5d0835b16ea0f441ae836587520e9c556840716850d761ad8b7507a20d7447b8397155a0d7e1cd816e86bb0c3c5d085050b5a14ec06c435b86b62884187835f06ba2e7a1afcbd1320a2ab45d1868317410d76929883b0fea0f44c078b6486b70c3c1ad8b9f320a4f2c5d18b9b17423e0c1e38b8286b723dc1648aad073602b45c1435387a205ba187c30f1a0e0d4c5d58b9c81bb0f4c06e4353861e341c5e88b1d06a63322187ccc90036338c1e38597061e2e743f8998b16390c3e664801b19c627141878a8705fa34221a9c01b2f12338a187c01b1992061c67189c927fa319458e838b061d0d1e0c685ab2a365bd4211433d8c5a146cc3e4197832e0d0c56442d580360b5219dc3d500e90ce600d838e866b0f44043433380360eca198d5db15ed0cbe0a18126865b006c1f143298b220672191c1310149082e98480c8839f01d407386a50415002e00581ce8643002c1ba419f8016067a18ec00b1e09004e0058012862f002cb00428380160a0a00ec00b0039081600582048623002c6fb4309801613da183c00b1a550c1600583348607002c1c9402580160092180c00b11450bc6005867685d3002c3f242e78016647a170c00b091d0b760059a148423002c10842cf801638da166c00b2e310b2e00584d48593002c16542c780161762139c00b04e50b0e0058882857b002cc2242b980160d7a15bc00b0f450ace005875e8563002c8b542ad80164a1a154c00b1da10a8e00582ce853f002cb3b429d801646aa14dc00b27390a66005996a852f002c6a84293801665a20c4c00b03110a4600584a6851f002c487428d80161d5a086c00b02190a1e0059a16850b002ccea42818016154a13dc00b058509e6005975284ef002c1f8427580165722138c00b0de909be0058eb084db002c77f426b80163be2132c00b22cd097e0058efa84bb002c7bb425180164932127c00b24dd08ee005927e846f002c8d6422d801647a2115c00b2115088e005927a8443002c8b4421b801649f210cc00b2509083e005928a841b002c781420b80164a42104c00b1ef90806005909283fb002c89340c9801603220fdc00b203507ce0058fa683e3002c6c741ed801649c20f3c00b1ffd078e005908883c3002c6a3419d801606720cdc00b0335077e0058e2e83b3002c94041d5801647b20dec00b212906de005914c836b002c8f541a980163bf20d0c00b1b4906560058e8282ff002c88e417d80163d220bcc00b20ad05ce0058ddc82e3002c927416f801641da0b5c00b1c2d058e0058f7a82ab002c72d4151801646d209cc00b235d04d60058f50825f002c708412b801636fa089c00b1c4d03fe005924a81d7002c94440e780164a32072c00b24a9038600592928117002c8f9401b8036002c04583d5212d037e15092be81bb199c03a40db892a5eda06cc00b2119031600590e28187002c44640b580165652057c00b01c1029e00587be814b002c0d040a38c221e7c3ad993329e90266005902e810f002c84b407b806a53d203bcbd1009900069cb87b50eee02a426680fd017e000406d407580164242038c00b2bfd00fe005825d05c2461c26c91ee8073002cb1d800b03c20a3c14a8ea2806f002c847403380160a72016c58b3361003e28a851300c9002e01c800b001e002c0458033081600b2019c033007e002a019c547001500b607283ad07e5003e2a680368017002c749802d01b2002c007853f218d003e00580d9218e002c854800b0072224403882870066)) (q (ReplayFast.packedGroup 6 0x126018815504da09bc0248213066208349c9826a825f161400940bd817a004a091c101020e0552058c3670025007624180768027004c26c80c30246067cb5f819f00ee1364058801d02d608dc22f812e833f048c115852d322902c609184d9060e08acc8a8f270ce614bc291864d26a2021c1be86fb23c6046405881b1273603d2091c4d90186048cc8a84d9018613f40cf412f834209fc097423784be09fc11b422b8046004c14c85a3015d075639c837c82f705cc01b845f045505ae0b5817b03a901b612f806d04d908b60b1845f04b9089613d8603029d06ee0dd828e805b207c138802d0339070608f81c1004506ee0dd82e7014a00f419986eb053e0894453858b03390896139807f04e106ee08c81bb014a0f6414041fba3c60df20ddc28d2c22030a0dcc27b2632030a08cc11917aa008a0d2c0f707d609dc20b8f3082f7117c1164177890e0c8403b414b803e1982046cf3101f23a1203cc45f00ed008e01180710296286c03c808d14b650b407987eb105e629c53299050292672c525414b82ee052c03c808d072a64149dc81b914e505de0a58079011a01c450e996f320a289a0a5c08d31be023403c839500e2008c0ae81a514560f4422286cf037501e603c8023011a01c40a5859707a205dc50d8a1d2e7a0e34bf64177811a052c1e8973d0b2e008c04683372782296a0a7c27b2f06030a0a5c07117a2289c0118a65028e02341e8838d0d19035e5e38076810b021403b409f856a1322011c7d100f2008c375808d00e20f441cd81e1010e05bc1d387030e0e00dcb90854102e621440fd821f142a28d4c8281ba804702342cb809f00460f44cc583190375008e04f808d00e228ac01194f91439027e2d4808d0dd601c400f817700f20c5cc53883327ea0f441b6839b010e05bc1d387030e0e229c2a2803702e604c411297d1142902361ee807107a6035cc82808d013e0f6c2cb80a502760f82046c14b07ba035cc8286e700e20f4c225814f075252fc0a78187078a0f6c2cb80d70b52100403b84290ade59744199499027606640bd8063336259643308467011a18b41e4444b80e20f4c06b990507b6664403c43e190ce01e2193c37d010d04a61f085ab02520c9c97796ff26aa546a223d82300ed10462258076863301e436780d702760c641e88447071a4e84534431980f22f4403c80d703460f440118a73277629941d486eb029e664c18c8410888f2f4406b8a9f088a0fdc2a898168377035ca1980790736151409880d7277206ec53b4445978255ec1fb443d89ea1434056443ba5f201da21bc5a929760c2c34c856c88670d8c043401b80365a7a0e6c01b0399074e00d81d281af006c06b414b8036052a218c01b103510be00d856a813f006c04f44298036173a212c01b179d0e0600d8380883b006cc5e441980364ba220bc01b2d61104e00d97028823006cb52440f8036213a1f5c01b07d5103600d97c48817006cb544409803626fa203c01b136d101600d8bea8803006c44f43fd803623ca1fac01b13750b6600d82d8862b006c18a43f38036230a1f8c01b19e10fbe00d8be687db006c67543e980362e421f3c01b19350f9600d8cee87c7006c67643df803626ca1eec01b14d50f6e00d8a7e87a7006c50f43c9803628ca1e2c01b15010f0600d8cf4877f006c67b43bd803631b21dcc01b16250ede00d8cbe8767006c5c943af803632721d6c01b19e50e9600d8bec8747006c58843a180362c521ccc01b15e50e5e00d8b188727006c5ef438f803632321c4c01b19790e1e00d8b00870b006c660437f8036262a1bec01b0ea90dee00d83e886f3006c62d4377803631aa1bac01b18dd0dbe00d8c7086d3006c5ca436580362e5a1b0c01b16e50d6e00d8b8086ab006c5b1435180362e621a7c01b15550d2e00d83e6861f006c63942f1803633f2174c01b19f50b8e00d8cc485bb006c66142c38036327a13ad4bb033907ce1b08e92837b048c0f98123016a06f43658275033906f609181bd2f4202d213ac58b05e107ce29f812d833604b413a41bd858606f40fd835103e50b0e1619025069e3e72161c34d06963eca12dc01305ba0ba204ac09500ed078e243807681db1244056d50500ef0d5403b990504b603b466682c3130a0e340f180ad0099078e07681e30fe22e82161c07703c603b49f58ba083c7006c0768ccd06aa0b0c12d9991009a061c2cb886b138a0f1c63c82e307ba2fc454599f92eea078a03bc07701da343a161c0ed00ee641468740ed80e20c3c5c180ed06d20d541b282c306b6165ccb783c722de1fc4504436585860d541878a2106ca096c2cb83c722dd0b0e0768369061e0b0c47b835b06aa65bc1648aac8587007c161435b86b60c3c5ba836f12f20b0a1b7c35b14be323c1b2825b06aa0bf41ad830f16ea1fc457a85712fd50c3e18780ec86d3641412d4365b20a03b603b80ed06d22a32076c36500ee03b412d8bd116460d549e58ccf2b0234121b4c35500ee03b412d8bd116460d941ad8cab072a5dac63d436580ee0da2076c01b0b5a03b21adc35b00ee333c1ad807706ca0da60388ba286cb0d541ad80772f12098c12d8bd116450d76332807486b70c3c9f58b83061e64149f5835504b60f1c1b29415155a629c41d87f533962d92187d90506aa096c131835504b60f444c7859706aa45bc536830f331e) (q (ReplayFast.packedGroup 6 0x4c4367835705e63dcc12887030475033e0b28be1074e0e1406781831611033e0498385019e013417e87531712318c1e8944307f215e42c181be82cb024c1c281b316120e7c0b28b892ed6318a0b2c18d01260e140d98b09073e01a40b281e083670e1404982f703fe033c0e38b89184e1d4cb598c9318c6079416c81b3036d071e049838503c21fac07982f703fe318c16c9701038e324a0f0c09330120e120d9c3d10709033e049838519ba033c5f082f70366342c64941b3819e2f841c281e116120e7c04982f719ba1c5403481b282cb1fbc9fa878902c906ce0d983fb0a9e50ba0f0c093019e0b6404980cf070a2f8417b81c7875211920c2c411053d033e0678b09070a0e6c66e83d131be324c1d3837d01c9033e06787f11711033e049838519ba0f443f3409381260e140678b09030a0c5464941858dd60e145f0899f051e0f4404381e10e061c1c18b8541033a21440b48fe30621033e3ef838500e22e241ac8be1009a0ca4631832d0fb6079466e86f107a20992049c071070a033c649809303160c5458483b1065a09da049c0cf19260e141ea801301260c5458440cf874e033c584838503070f441af40cf874e024ca8340679a823344026831500ce2e240c685ab009a5d641e8835c80cf0e540a2885718c6002617e839507f61fac07998a9019e1f4c0e387ed102260ec0c281830b0215e40c097d52baa068c1ac8789112a019c08080f900120c640de832d1e0d002625a84b30be610840044319b20a335218ac395062a0c64191833105264bc2198c573064308249d94319809a350418a8395028a0f44bdc844507ee06042bc86cf0fde066c438854127ea04c433296f304fe334218acd4100e22e2402682dd170a4ecc16b8209170e5944c828b8c85bb0b9c9d9414d882201da0a4d9b101350136038804c824f317c2a1404d829a0524026898527e20b72026c315009a38541d48093051d019620884ec809b049c0a48065029a165c02695f3105e03cca1682dc862b05340a4836f062a20bc079987505b90c560938065029a165caf998e73242013422383e481ef03dcd01430981ee6532183c0f733810a9607b82a4813703dc04d42ff81ee14e2178c0f721690b6607b8314824303dc16c40238242008a08dc11b0045047e08f802284df09bc011426d84da008a04bc097004501fe03f8022812b025401142e78a5e008a170c52300450b5e2948022822b04540114117822e008a044c0890045062e0c5802280fb01f401140e381c6008a088c111004505a62c58168840f370c0f141f383e6021a089c4150225028e10380a285931cbc20642a588b214ea03bc48500ed0a7e23f80768533120403b428d8a3e01da143c47700ed0a0623c807684ff10d403b427d887201da137c52d00ed09b6293807684d711bc03b425f88d601da04bc09700ed0246048807684bb18e403b424f8c7e01da11bc47b00ed08b623e807680ff01fc03b422b889e01da111c44d00ed086e2b9878e84275a14a784127b20a049a0a6c127320a05340268d4100c905360a683348293049c0a4990500c905261b2814908663504026415b8a7e054a0a4c3d106c9049e10d812706ca0bc42d6814902b62f44026871504462f4402683a50286153ca3f82130f09056e09382f10e2a086c5e8804d06ca050c20485ad02920b740c3942d31d25cc49dd87930f0a1b642a7855b130a2ce417f88f500c601dc0ad864107ca2f1c5fe83c084475e741b74127824e086c5e8804d2f12337c4d189a7104108863678444824f2ed410d8bd10b5a0524c6f89850dd601341cd83d10e2a240ca3d83f727f604c43f687ef0abe15149f193f50d9e4ed4093859900ee056c5d4421f8592008a10dc21b06fa0cd4178833500ca165caa982dc84370df419a836484275cdc1b7416382c6391a0e1c1c316de087c220420b8c8201da104c0770a62008a0fcc05f03f1024e049802283a7426410541bd8a5601da0a6c14d037a0e3443d41bd80ca06f41d48352837b0d8c4c281470b2e0f442df41b98372369c07e8dc0837304040838e5c83633dfc78380f91c75067e0cf9060823b0474011419f9bd20414747417d86d65f6a014c30900520a5413e8ec082d7375c3b481071cf902360468dde82c74ae422f92ac811f03e40474155879e004a03ccf0d1b563c44243807882a3620c38641358a4a01da097d3f528da54940b240bd83720462058c7c31bd90266b2380868087010c0f1407383925844181406d857a130a018d39b0e69004e00984d90061004e0ca8013050d012607b8366806300cc009c1bd002602c4018858502ed00c627a801305b60744024865f01320a943dc885d02e602f4137804b037a097c01880f7022a05540cf826d00da117c10980730ece4d64b4986bc8133004c0b980bd009202640e981bd002605dc09780b1022a08b2097c60700ee0d9c07b81150a5a09740b1817d2d8e1b8c213813505a6082204cc1730092181c05e81bd01f2008c0b5812f02ee06c403b852d0dc6026410d82d705a2054210dc0f90f4a0b820d8c1bd02f5067e0e9801282d73d2c024c173017a06f4097801300ea05dc043817b0092097c110822306ce084c025802b00ee03dc293833104364e4c127404980ee0d9c07b81150a4e01248a887ff0ede05ac0b1817d042657ba0b5d1510ffe1dbcca081ff05a9) (ReplayFast.packedGroup 6 0x2eac59f814301d1014e06a8bab0126030402980d5320a2f8c0268b3f038e0bf41cd873081d32e945e640d580ce049c02940c1818204c404982b3025a1512060c1c700a60e7c17b889480a703540608389038e014c03385712e8220cc9fa85130b2a024c1c9806900120e3c37596d92b060e740a08143026204bc1ad85430b56097c2b640d581820e240e3805300ce144c049839300d2378c060838900a6019c28981c700120e3c375809302ba3524cd8935b0135014e9d981c701260e4c034815d01aa04d402682f105f618b402982d91c35014e0e3809300120e3c375839301aa04d4026805306b6050c2b980e90856224c405876528fd03a604981c702ba035409a82f1072601a42a0854305661c149d1839d0225014ea99815700a50356c8282e301820e240498393076e03a402640c1838e024c1c980690182019c02682fb17560d6c0a180d5037a148417a83b681ab03049d98066818316b40e3857101260e4c034815d01820bc428c98e7106620d4a4c886101aa0de4172804d05b204a470c40d581960352094c2fb0c5a0cf41528c2b0d7d03060498393038e030406acbd900990306065843b0861024e06a83a702ce069c0c68199012604a41714093809a059c0d3837905da024c1c4818d033204c40e3816100ce4b6c41a88611066147434480c10d7a0edc32f8491298e131c0af828c834f059c0e3804d02c2019c96d882f01e60d6c0d1c19d028606040d34129831a108c094952682cf013417e81c7051e05860b0804d01260e240b385090a36068c1db416781260e245d5990502ce06cc0d1c1bd092209fc2614167838e2eac1ad990505c60134035955906f1058606a83a7038e0e6c1e88b2a81ab013400481c701aa64145d58c9716e2050c5d28c4c81ab01340e3806700120eac1c74033848200ca049c09301aa03ee093806681ab03541058009320a058464b804d0a2a31345d580fb16e1058606a820b074e4cec37599050b4a2eac0d9813508220a7c29f826481f706ccaac81350822094206ac09301aa4fd4419850b00ce058402682fd074e1e2c430850f0cca1b0431380fa82c3071c06a93f51066142c03399050a1e01ac0048c97009a2eac5b89559189903560e38093009a0bf41478093009a03543138161074e03ee99d86cf320a0bf428781c700d603ec5d58c67038e116c5c640fb8cca166428781c700d61c5439180fb10e90586c8280930a1e071c0358009192e313444b8bab16e1049e6a081c681f70e6c09740d581260134332850f038e01ac2b982fd0d822194404822108d254940b04093838e024c313820b009a01ac287866501aa019c07d9905081a16640e385730f0e1e2c9f188070e465f3423440fb8126189c105804d01aa019cc8282e30a1e071c03580fb2932217cabc837881f7071c2b984690aba10aca91816681ab024c0268627041619942cc96f905da0de2049c093038e01ac0938067324220c441993e327ea035436780fb02b7199402640d5801203541c740fb8b32127c39187250e2603ec20641278b3200241c783a70dd6641402682e3081a1c3433286cf0e4621bc5d5835b2e6e0de2049c009071e0e9c375837f093e1c34367859901260214048812700ce6414026840d0a2a1994391886f070204d4208815b053d049e004838f074e1bac387992110664fd441893e30b5a1c3404980630b321b3c24f804d06fa199439187250e2603ee0e3857100120e3ca018143068e0d6a049c0fb0126019a07dc59900120e3c37583a70e1a1b3c24f9905009a103428a86650e4621bc06b8380812700241c786eb074e1c341bf809327465f74138409380120e3c37583a70e1a648441893e31022144c3678543085653340264009838e013400480fb0126641418a82fd06262eac5c640fb801201c41ad4009809a071c0048067012615c407d941f06f103ee00480670126013409381a30712199428881c70ae2604c41993f5106220442cb98ed01f615fcbe441a3838e15c4c09849105c2131432f8145ad8263b2093c1c70012019c2b88093302620bc07983b710fa0de207dc127038d002602681c7320a00240c1832127660b9c18a82e3076e59441c44009809a071cc82800905c6543c607880f10b60edc0a2813508220b2440e94d10af21604065930d09e20e2434080fb2ae105160e3800903460d64c8282e32a1e1e141a58145065e50a41a0899a856721447fe8542851f0db403342658336163c0c8856d09da0564adf425180c601da032c49100c908863c6880933e9084600f821083cb020410841e185b206ea0e3c305009a071cc8281e1070e0f441108b0503ca2c346079815160d08861c381e505fa265c58641e5961a4ecc0c18b0705ce1cda0f0cbab1551071e1c383d100ce165c8b7814700e22aa41e88597038e0fe43f687f310d64f8ca1b85830e4e1b3cbd341c785d62b820dfc0270e5a5e2a0dbc071320a060c0d9c04d06f61a7c84f97630d0e1a24630418385ae4eca0b2c2b33399051e00f821e819f0f54009409387a201c400f8093043e019c06780672b1a051c1c68bc107ee15e43f99437009a0884bd340cf9a822aa2049c067071a165cc87804c80cf0e140338b0907a2033c649838d0fe250cc5c486cf028e1112033c04d070a033c649838d02ca024c03383d12fd21fb43f787cd27ea2b9c13f85430a82)))) (q (q (ReplayFast.packedGroup 6 0x12fc027818b05ba01f40868119053a4e6c1f581fb0515013e0ce858b065201c40e4804f000e0a9c11e824104520544224939b31e2207a027c071039208fc04e804f02d20434082981503490416152829d2ead0226039819d04fe013442894bb056a02f428d8088817b01f4011408f811e02f2080c101233d040e20790a2820300241da921881fb00f40b440fb83fa08ec18e803a81d3210c00440d583920afc06440c5801607643568218804b0a0c01286ab0189005600a81e2801f013400785090619031e00f86e7006102fe0be8324817b3e2c7c386a51f11008619686a1004102be111825d003902a601e80f68147013428d85150152028c057810301fa02fc35386ab017a3c640748ed8817b02f416c8e7c817b07fc0638ed7046e093c1238ed3018602f474b40c783fe012411982ab049a3acc76186132d1902fe07e8103041a3b6c16c823f04923aa419f8ef2815f13d402680a9014614540578e6502123d9c16c8049047e07fc1268f451f221ac42f78f950ace0aac45840af809a02a405186af0d4e1aac0578f8f01d23d92057c04d0d561abc27a851b0152028c28a80af05b20702057c1ff015e3d8c11b8247049e3d7c0618f3d017b06bc01d40af83fe01340248233047e0aac12688b11e86398405e8f4c8153013427a8123020e04040638e3305b2012435386ab1cc6398415a824b1caa0cfc72c40a3809a02a405786a70d56028c07e82151b5e36b416c8049056a092c6ce833f1b45028e02686ab0d4e1dcc28a8dbd1b32371c6e282d900920aac15a823503fe028c6db8db9017b0b4c3bd40af9b6203f46e440a9834203f409540a39b3e03f46dd405f837206c2015c30705fe1044422401b844601da00ac51b02c5001e00d819f00be02f4003804d17d2028c7a58015020a00ac0ca40a3800e006c0cf804d014634f405e889d17d2046437d939b00e500ae00d819f00be02f40dd8007002a041401582450e02246c1a18e90814704143548e8c802b02bc00a903b2056258473e401b800a046400d8be880cf207c9cd405f8232016403980bc809712fc221402b820a1ab47454007823206ec0038dd702e6366c14a82b6800f00ac6cd8dd702e60a5402582af1baa02ac0e281d7000a0054122822f1236374c1628be900be067c3098649284a1ecc3ad81eb03d2001c1ac92f500ce378405186c30d8e21042fb8dea814705cc75083411b99019e25f94ea80bf006c08c404b9bce04346eb80050232012cc81819f0d520132025cde71bae3794017c6b3009900ae6f28dd7000a37b408c804d0d5a067c00dc7e919590016060806700be042c011400181820004832800502123a4a002c0011a9e029419482bd04e6008c08f803d009e19842c9400181aa00046f6801b1d26046c015967d20a207cc055818b056a02fc81387750ee200bc3b590bb0bf616f481c9857000a012ccc390c5006b18541a2401b8182035402690c10d6242ec0008ded010e3a4c05282a10952062c00187750ffa3d4c85480450a7e17fc8639365069a409a000c0d5009a353c04380c102223a4c0528f3b0152000431490c10d620a8425490bb0316185437490a90be65a0c00d834480033a4c0888f3b015238248138099006a0aac05f90510eea1dc400090c5069a5a84863903905a2028cce890bb04061c1484340e9849a0b6206ac0c100e23a4c0ed82cd020e37b402795be8037021c2fd85fd003503068598089203e03641a6833f21621c0c83e4097a7660df2049c22b336201da044c089208e036404982891d11024e04982b5215a025c85593b32166013435290af30a20df204bc09304823162049c09303760364121907d06860d0419590b11f564e8c837408981b20134044901f2166025c1a687032161025e0268089203e025c06c408981820a9c157905b012642b40dd8247011103061658f4b2159028629f80a4812f0cfc83e40938ed2008a044c6b52c3501be1e5800880cf366c6eb99710045017e0b5802280a766c4050401ba1821c84863401583fe06ea006c41104da0a62004c009001a014c03881c7009a0054033990503060c841bd869f00de38fc0ef83d1084900560ce858b00a60024067800d03fe06ec00f827100be006c08a988309ea01341668317057a02940e385ad01d21cb4a81856d2e2620cc115845529324fd4037862d002a086a00dc19d0b16014c00482cd014a007c9d9811b00ce00c437580e88013007c00681ff00a600240e3935b0376067408b816927661bac06a8066801b014c049800d0112007c03e8302802b1b5429f841a801b0b3404980cf001a075c00f8015012e014c0c5810d074e1bac06080fb002e063c0df801b15e103ee00f801501260e9c37580272fba5decbd040c180a6024c067818b012e043400681d7002a0e9c375801f0336054c05b97dc812f197c04980c100ce071c04b857300e203ec1ad8145302503ee06080fa802b03040748066801b014c04980cf0316030c13d977f00a6033c049818b018602cc08e800d002a09ec328801f0182019c0748153074e0f5c099825902ca150204bc053012e0c84033409780a6025c067818b041603a41d3825703de007c13840e98012071c06acd41071d030602981b6812701c459f891512260e4c0e3809300ce64144108be28127071c6a0839280a703540e38053012601a4c828be3009a) (q (ReplayFast.packedGroup 6 0x166001807100ae0a3416c805b065a0164115808515d101760198047050a0b34bbf405b8216000a02cc01f00060c0402940578006016400f805703ca078202cc00300ae00cc02382a50922131c18582bb0b4e029401e80f70032114c028813c80af000c02d80b500b600cc0ce82cd00e2011c00182a50922131c2718007056a0aacadf805900ad016e16680a500060a942d3837d018e000c029c06f052d0106333831a8067000c024825a8007000c0ce8033115603540678117006f0c0403e81ba8067000c023828506160aec0ce858b065200cc10281bb04e65844330807d011100ce0018047022e00cc137806f02f500d601b81790d5a0802019c033006a010430081c90006011c0dd819d2c220a14123858b0cc20c2c04440418006011c15a8284806b000c019804704de014c08b818b033a0a142c585fb0556100c01a83450baa010402bc07300b9014e019819d0b161644102403380060b9c0198053018623fc1be85a9115617ac13d4053896e033a019c05300660b52029c00304de17ec3ac81af068a09040534039821a1d1c0094029800a027a012c0391e9600a2011c08b01ce1adc0754013813a1322001c275004600940048003031609341e680128007008c00182d5014a0af405084c280831c1c38082b8804b0af401280030986029406780a0804b000c011804d1c12067405282bd0322130cbbf80250141000e001819d057a52ec261864b0c0a09f4020811b00ca01fcaf3830080835a14033814a8007008c0018491298e130c32586050ce2062c0ce80530149000eaf381ab2c7e0b74001861521324f7c2f2400380da000caf381ab0d3e1cf4020968500e2067408d8191297603d402d80570c9604f2020c041016705a40ce400380da06acaf38003033a029418094bb00fa192c029400380da06ac026849f010e02cc72392b91e2e18ac31680030fae037a001c0050006651c89b40b380da008c02685010a2e0eb40aa808f0316001434e8bf30c3e070a011c2730376008c05e83008143011c262860500e20284047800506520b340ce858b040a062c02980ed0166046c07a80678032019a059c0ed065201c4026823704d601fc180810303f60cb41b881cb2022247c06085051239014e2c580450a7e50cc00f866100ce046c40f80528143011c9d9408f861628ba030d9b101ed017678592a91c8245c489693e72375011e023805d059a169412f806103ba011400f87e1085e15b2030c0b30142011c02e8209026a06f4143800500c2013404780bb01a2034c1de40b3859a0014bbf80b3018502fe0ac912081770d541f489ad076502ce023805d026a082412f828105b22eacb4d80be8143011c02e8209026a0a040048bab2d360f0c14b408fad36064a030c29d01910176030808f00ba001416c827a80c30014023828104be0a1c02e808f04fe032417f806104aa02cc0ce85a70b1e164432b84f280c3011c0478287074e01c4026800501920ca414e832d00c10276002827a811f0274047818d0b4e12fc3029352811f02ec0508047013a169c02e82870502001405982cd011e56fc16c939b0dfa095205dc047013a12fc302825f017502fe00f810504e10286023809d097e181412f80a1017719d405bc64b32ad02d67498ded01f23cea050c0a1008e027402e82d905560a0404385a7097e0a1c12f800528a602cc12a8071033a0644039818f2b7e03a49cd86c9017d02ce02c81cb04e1028625f8605000a053a04ec05d097e0bfa030c1fb25464aa435292a680bb011c136826f050e097c140800500e2029429f806100ba062c0618df90231017604e933b03ea07dc02e8621033a162cb89409d833a162c1b9979a80c302340028047050e029429f807104be0184064837d08161b9c38682cd019a0dc41964061800a011c1408287011e04540c580a5008a01c412f82ab027604dc166801f004e01840ac927906720ccc196810101fd023e12981ba80971814025408d80120f2c04340738b2206342074047808e181425f83170885011e05080050192067405b80b48017031400586b70d5e083a010cb670099005e0498270800b1834023804f0886008415a8017050e42dc002401780e60084027967f0392011c306801708862144b3492e7097a1934047809d045602145748071065a023204ec6610175023e973864d2cd209c4115808500ae01dc0ce858b031a5c4c1f5808d83f6428a044c067023101ce027860d008e110c1908bab00420ad442881c904e24ecc04281352d360462010c60d008e013c221808d06422144046818b021a02240e480470c1a013c00b8443011e03bc071822b00ae0164a8c810d016601c412b804d00e6067401085a9016e0dc437f408f90a20224046818b023101ce026837d00e5023604481c9008e183402780170886214404e82a7048208a40838109011e39ac208802715d2620c422808c811f01340e482ff001e01dc00d8de304561984109808e82130424085c0712d35042600b85a7082221cc03b844909be09c4194865d00cd041e02780470c1a07244288443011202741208017059a041a00bc017026e054a083cbab004e08ac03b81352d360416574808d865a023204ec0070113013c3068047088621440e48083810a09c2027c04f014901ce34f8082809f0134039860d008e214429f827f033a01c4194858b0112) (ReplayFast.packedGroup 6 0x25c00883d1001a006c2a08005008e039ca19800f0666007c124829a803f062c073400fb20a003404686fd0a8a150402280110036011c1e8840b003e0e9c00780b304e24e6c08d400f813a003c16c81b4802f056c54a401180e6010400b805f00aa003404687070dfa03dc010840b003e004200bc00d011a1c1c37e80730816007c028806500fe056c01080118a82151409f80470022005a03fd433009d019602886fd081600340ae95030ae220cc9fa807f0a82151409f81310132314c1d3806480ff01442b8815b015101ce039808d0dfa1c1c205801f001a1504138807f0126033c0234073808201ca040c06f00e901ce038800d0102056c02c85410096004409f854480230044097860d00e502a69128008810300341c5805f00da165cbe1856f286615144199811009d01060068bd1320a0104038818327660c84040815b009715042a2813f008e012c19d409b81d20ee2040c083009e01b403c8715028603bc03283a70226020204cc04f0102052403480cf008e378a045cbab00d90106006808d08161bf49d9854117a201040238135019e66c405480a480e701d495e834d2265010609480470502033a017c10701160cea010c1070675005603f802c801b02943818d4f0e061be4010813d0a7e1c1404c80df0e061c1401086f9027a026401786030b9614fc9f480410002005486281170162003200ac07302660052017c7030df2008409e853f0e0a00bc057810d05b23f8c04d81c300de03ea006c00d003a088c34e40fb859e03ea086c703004214fc38280de805f1c0c382802f011201bc08e409b822e0002039c03d336205d404d402f8e06174c2ed86f9004214fc382802f00e6037e0c58249002a4fa40994073803e388c09f833334360674166807304c100be11881f880431be43828703005e041c30180af0042011c08680318c06007c2a1813f01be06440b48031023104360868d7a805f1c0c38290c120ca00bc85d4133825a04ca09ec2ef309d004e0cb8012806f030408b8273006d02b630284bd015e02b2099c127008e104400e404d8822049a020c991009900d6020804c805700d4026402380460132001c003005504be0018442825b000c183412b80065ab2094c0030611002e005804c824f000c17f4015802a0132092c0030449048e21e804c8243000c0a7411f84c6013208ec1cf009900fe01f804c822b0c7c0264113885a0132088d5b7009904363c8804c82170ffc026410980065d62083c00332290416606804c820762cc02641018472013207ec4d3009903e6001841d009903de001841881eb000c20940efb0b60132076d5e5009903a6876804c81cf000c0c440e5a9aa0132071d71d0099038620f804c81bf000c9a940dd8b72013206dd31f0099035600199cc81a7667c02640cdb04e0132064c5610099031e0019780818b000ca7540c380065d9a05ec9ad009902eeb76804c81730eec02640b5add60132057c0032cd1029eae8804c814750f402640a1a83a013204fc0032a31027617e804c811f0be4026408b8cce0132044c0030ce9020e00183f08103000c1f7407d80062c9a03cc00307d901b600183e880cf000c465406580060f9a02fc00307c5017600183de80b713ec02640598a1a013202bc5110099015628a804c80a31474026404f80060e8a021c003155d00ee175804c80730bb402640338d820132012c00306ed006e001804d322a0372007c003009a147428a851b001e31fc20883e30de616a4004972f174e055c2b64019808e1502009c0e103ce0d24072401192ce000e02680110006004c01d851b014603b402d401380065a1402b801b00720df4029873d00260b64b5082490022000c02780a5007a01c415e82cd0986221c030812504d60062009c0330022004c15d827300ae00e41be801b060206740288055086d006e012801b0149009602b8033004a00440018005002a014c021401b804a004402c814d0036074a02cc0030a3600cc008843f003e017436a853f04ea130c02c830b0dba1254248969b1032207c30e884480bb007c21f80572d0a00cc01280110006023c40f870903aa014c06d803100bd016601280110006081c03c80f91bc5015e00893b280a71cfc1be404f8102084201dc011018100960128707007100a61bd899a804b009400182d9009a009410580290076000a012c025007300440004025804a013c008800307aa0aa2012c40b007201342fd804f0fae004400185eb031a015c076851b0049013e00880530186013c036405380a60024001801107960ab2029c0110172130c01c82af009a000c11b803b8a3600ea01cc011007100a6008800304820484014403b802200ec07581710e020b1a01dc01100764984888834d0e02497a01dc011067e0b1c3809136805b08ac00e40198b525bba008c033008e000c01d81bd17a2014c0088019005a0c2c24984c6803300cc02382bb0509004600c801101ed00b6016805280af5a6c001405380762eac29080032d36014a01dc033008e000c02b801f00760a1415a81bb0106001a01dc03300ba032418582bb014a007c0ce803b007a207c0b4403b8006015c146803b00e25a6c6e88f2501f239da01dc033008e0a14166977f03a2030c02c80030066011c142830b05760ca40ce80a5003e015c146849f05b207fc01d9299103e07ec0e980fd015d))) (q (ReplayFast.packedGroup 6 0x2eb407e8b2c8007004c002815b00de01d4005805900ae016c0018c8280170004009800d000e00140ad806f00ea006c0b881b503b20aac15a8139035205fc055821d00f617bc3ce80f10f5e099c13480b50c92004443b40078002001403782db001a001c005802300a609da003c00500de036400080130076023c02c805704162f4a002c0010026056c0378075000a022432780af001e001c09384f30196027427a801b003204cc031800d008a1b3c087952901c50066007812d04160782007c00f00de021c38080010036006200ac09512420072007c0010026056c0378075000a02bc00d8047001e05ec08b802a801f0004009815b00de01d400280890036177c023801504e10016009815b00de01d430185fb001a0112001c0ad0309000600187f100021b9c0018005004a003c16c83b1003e2f44004802130ea0da200fc01300121c5c2cc815b004a015400282db003d008600980090e2e001416d8020801f004c00180010dce2f44012800505b6002416c8375076200c2000c01300062f44012800900020ba41a88111105e03ccc3a830e800700040019905001e2eac1a8400f802600040019905061e009405e83bf02b60e5c00480410059000e0078013000a009416c812d0416012401b8249008a1b3c00185950012056c38b80270e45000e009802500aa0fd400082e90dce0dd405e83ad005e03040098005004a0b6400680090e2e16640ad804900aa0b6c003812d006e082c03180910e1a1b3c391887910ee1e04430810f0172032c34092f3000500be00983750742001401282d90092015416d83690182034401b806302d9003e009800f004b00240008071004a2f44c82818306420d441cb83bf028603741874025828e00cc0028009005e1014012818a805f00cc0388005005e062c0e64033802601c400282db001200cc0a380350dce1c5c0068020806b004c02b8595001200041a88867072d00ce01983a107ea087a019c01300e2002400082e90b520fd40ff839d02b600341e5807501fe030c19682713436158c05f401f8f261e5c9f18861003e029a013c02710f100c638b802180660442002c0050042004c000800502b60c3c00485a517a20e5c1e580a700ea21bc0618227309a042407998d1015e06040c682a3042e0d42002c013001216a4c8286e7006a0dd40ad8039007a00140188540807b06ec373800d024a18f4090403987aa00fa018c01302b600140188080806f04b41058132806b004c004815b0e2e044441893e30796627a019c01302b6015c2ca8831106a4f8c4308723020a627a016c01301a200e402a98750f2e05b4031886101ae189c019400f80aa0302003c12d00990006000802d07e600d401e8037074216949d980070252003c1384037807a029409b813f000200b41f980350012039401b834f0772055caa282de807b0004016839900e200b4004800127760d3a01bc0130b2a122c05d40358026000401680350306026a01ac013005a01c4000834f00121664aa983a0805b1cbc5e8802180120f2c19340078002008400383b8804f50dc088401f820a1c8a00ec077008e0072000c0710001004643080b88003004c008801f00020c8402a815b000e0ecc07683bc800f004c19080d305b60b3413980a50582001c0dd818f007a02140134001803e00440098001076603841b440018e5e0df400084f5024e00d401b802c806b0eb408183bc805b004c38a859902b6122c08a81010c4e203c43784b10e4610ac3679a1900390006397837d0001007e009801100b2007c09580c0803f0044009872f276616942b9815b0b321c5400f80a5028600b4203804b21ee09c41d7815906f64e8c1c1402d8026168424580a30192205c2aa82931019007e00980e9076500460ae872f0b4e007c07c8715005a00840c193b327d2004418b80610dee012a008c72f0e2a00b4010818300d60ff42d380111bb609c41c88453017e0d82016c0130b3203e41b480570ae2586441893e30e461b3c1be8001006a006200fc0130e5e050c016802108220df400084f504da010c031822d02b61c54860804f001a1cbc1be801f0e1e032c37593ad0585013e009859902b615c4b0c92d710620e2c9f1938f0089010e009837d1bda01a400084f5006a04cc313820b080a056c2b8810b05b6001a016c02d00260164397837d018235347498035008e42a425584a1035a002201ac10701ea4302016c14327660b5c052813128521e14c748008804304d49d94013802600841e8839b001a05ba010c01300360084182806700fa4ecc9f4804704e2150438086f707a219f40bd802c8043029409d801300e2010c08f80088027004c02e8021043e013a010c0210011009608380348043004c010805100e201b40a193b305ae01e406e802480a3004c190802180be165c038806d2be620bc07981a28027004c04580210106004c5e8804f02860094aaa92eb014101060c380da80436414009c05f00a2004c205837d0dce01042cb802131f5011638687110dce0df2020c6cf002250cc2a085450e1a04fc04f80988027004402f805100821b3c0098711027e150404f80c50521010602f8051008215c40278e23027663ec41893e3019a011c0028279200d010602f80510b2e16dc010c83127c65064004401f816e46c4044400f88a602fa006c08d0022006c0068541008e) (q (ReplayFast.packedGroup 3 0x241e399050051000e00080130036056c0378075000a001c00185fb01aa02bc327800b001a003c07581b502e21c0415a82c6801f004c02b805b0246320a005c0130002056c03780750006035432786510bbe17ec0578007000a01c4005805500ae016c0918bad01fa087c596400b83e206d420182b0800700040098007000a056c0378075018e006c001800b01d606d4155800f02ee641c158805303d9003e009800100de002c003842b002e5452005c0130002000c002815b00de01d4038801b00aa016402b805b001602b45d680fd165a003400a400b8026000402c805b00ae0154001800500de01c40bb8185012a) (ReplayFast.packedGroup 0 0x800300e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36136 : (runProg 6 (evenMask 217) (s36136,get4 s36136 0) p36136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h62 h64 h70 h78 h80 h87 h90 h93 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u106 Z2271 106) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s36136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R (R Z7271 u31 31) u64 64),(R u1 Z3 1)⟩,⟨Z990,(R Z4737 u87 87),Z7674,Z990⟩,⟨Z1653,(R Z5423 u87 87),Z1653,Z1653⟩,⟨(R u113 Z2552 113),(R Z6792 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z175,Z3882,(R (R Z7358 u16 16) u80 80),Z175⟩,⟨Z1099,(R Z4864 u120 120),Z7782,Z1099⟩,⟨(R Z1885 u108 108),(R Z5565 u87 87),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2787,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z360,(R Z4237 u120 120),(R Z7436 u31 31),Z360⟩,⟨Z1223,(R Z5002 u93 93),Z1223,Z1223⟩,⟨Z2055,Z5791,Z2055,Z2055⟩,⟨(R u124 Z3089 124),(R Z7005 u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z618,Z4496,(R Z7566 u64 64),Z618⟩,⟨Z1408,(R Z5258 u93 93),Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z6528,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3397,(R Z7149 u31 31),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R (R Z7302 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1006,Z4775,Z7693,Z1006⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5460 u93 93) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6831 u31 31),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z191,Z4012,(R (R (R Z7375 u16 16) u31 31) u80 80),Z191⟩,⟨Z1115,(R Z4900 u120 120),(R Z7809 u31 31),Z1115⟩,⟨Z1950,(R Z5668 u120 120),Z1950,Z1950⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6939 u70 70),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4296,Z7457,(R (R Z405 u70 70) u80 80)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5025 u120 120),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2077,Z5972,Z2077,Z2077⟩,⟨(R u62 Z3176 62),(R (R Z7036 u64 64) u70 70),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R Z4536 u93 93),Z7590,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1445,(R Z5281 u120 120),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6719 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3495,(R (R Z7176 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R (R Z7323 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1028,Z4805,(R Z7726 u64 64),Z1028⟩,⟨(R u106 Z1775 106),Z5489,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u124 Z2674 124),(R (R Z6862 u31 31) u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4080 u93 93),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z269 u14 14)⟩,⟨(R Z1146 u70 70),Z4942,(R Z7841 u64 64),(R Z1146 u70 70)⟩,⟨(R Z1990 u110 110),(R Z5712 u93 93),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2866 u64 64),(R Z6965 u70 70),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,Z4342,(R Z7487 u64 64),Z512⟩,⟨(R u26 Z1319 26),Z5198,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R Z6253 u16 16) u80 80),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110)⟩,⟨Z3250,(R Z7074 u31 31),Z3250,Z3250⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4576 u120 120),(R Z7626 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1519,Z5319,Z1519,Z1519⟩,⟨(R u49 Z2490 49),(R Z6740 u31 31),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,Z7196,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R (R Z7340 u16 16) u80 80),Z139⟩,⟨Z1046,Z4841,(R Z7758 u64 64),Z1046⟩,⟨Z1856,(R (R Z5535 u87 87) u93 93),Z1856,Z1856⟩,⟨(R u62 Z2736 62),(R Z6896 u70 70),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z331,Z4120,(R Z7415 u31 31),Z331⟩,⟨Z1205,(R (R Z4968 u87 87) u93 93),Z1205,Z1205⟩,⟨Z2029,Z5753,Z2029,Z2029⟩,⟨(R u43 Z3018 43),(R Z6982 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z573,(R Z4392 u87 87),Z7526,Z573⟩,⟨(R Z1383 u31 31),(R (R Z5224 u87 87) u93 93),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2225 43),Z6344,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3328,Z7112,Z3328,Z3328⟩⟩,⟨⟨(R Z934 u90 90),Z4648,Z7648,(R Z934 u90 90)⟩,⟨Z1617,(R Z5368 u93 93),Z1617,Z1617⟩,⟨(R u113 Z2518 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,Z7238,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R Z7286 u64 64),(R u1 Z18 1)⟩,⟨Z994,Z4742,Z7679,Z994⟩,⟨Z1660,(R Z5430 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z179,Z3886,(R (R (R Z7362 u16 16) u31 31) u80 80),Z179⟩,⟨Z1103,Z4871,(R Z7786 u64 64),Z1103⟩,⟨Z1890,(R Z5580 u87 87),Z1890,Z1890⟩,⟨Z2796,(R (R (R Z6926 u16 16) u70 70) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z369,Z4250,Z7442,Z369⟩,⟨Z1239,(R Z5007 u93 93),Z1239,Z1239⟩,⟨Z2059,(R Z5798 u120 120),Z2059,Z2059⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7012 u31 31) u70 70),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u45 Z637 45),Z4512,Z7572,(R u45 Z637 45)⟩,⟨Z1412,(R Z5263 u93 93),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6564,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,Z7159,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R (R Z7307 u16 16) u80 80),Z35⟩,⟨Z1016,(R Z4780 u120 120),(R Z7697 u31 31),Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5466,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2634,Z6843,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z195 1),(R Z4034 u120 120),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1123,(R Z4926 u93 93),(R (R Z7816 u31 31) u64 64),Z1123⟩,⟨Z1959,(R Z5676 u120 120),Z1959,Z1959⟩,⟨Z2844,(R Z6943 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z440 65),(R Z4316 u87 87),(R Z7463 u31 31),(R u65 Z440 65)⟩,⟨(R Z1306 u93 93),(R Z5032 u120 120),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2084,(R Z6044 u70 70),Z2084,Z2084⟩,⟨(R (R u62 Z3182 62) u64 64),(R (R Z7056 u16 16) u80 80),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4540 u93 93) u120 120),(R Z7596 u64 64),(R (R Z748 u16 16) u31 31)⟩,⟨(R u124 Z1449 124),(R Z5288 u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6724 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3501,(R (R (R Z7180 u16 16) u31 31) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R (R Z7327 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1032,Z4812,(R Z7732 u64 64),Z1032⟩,⟨(R u43 Z1792 43),Z5502,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2694 49),Z6874,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4088,Z7399,(R Z273 u14 14)⟩,⟨Z1152,Z4951,(R Z7847 u64 64),Z1152⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5718 u93 93),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u113 Z2934 113),(R Z6969 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4354 u120 120),Z7501,(R u107 Z542 107)⟩,⟨(R u26 Z1323 26),(R Z5204 u120 120),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R Z6272 u16 16) u80 80),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨Z3261,Z7086,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4594,(R Z7632 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1524 26),Z5326,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2506 113),Z6745,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3551,Z7206,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z158,Z3861,(R (R Z7344 u16 16) u80 80),Z158⟩,⟨Z1065,Z4848,Z7764,Z1065⟩,⟨Z1863,(R Z5542 u87 87),Z1863,Z1863⟩,⟨Z2750,(R Z6902 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z344,(R Z4200 u87 87),Z7420,Z344⟩,⟨Z1209,(R Z4972 u87 87),Z1209,Z1209⟩,⟨Z2038,Z5760,Z2038,Z2038⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z6991 u64 64) u70 70),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4406 u87 87) u120 120),Z7532,(R Z588 u16 16)⟩,⟨Z1389,(R Z5228 u87 87),Z1389,Z1389⟩,⟨(R u107 Z2239 107),(R Z6397 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3352,(R Z7117 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z958,Z4670,Z7653,Z958⟩,⟨(R (R Z1622 u87 87) u93 93),Z5375,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2523 49),(R (R Z6776 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7244,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R (R Z7293 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z998,(R Z4747 u120 120),(R Z7684 u64 64),Z998⟩,⟨Z1669,Z5449,Z1669,Z1669⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z183,Z3976,(R (R Z7366 u16 16) u80 80),Z183⟩,⟨Z1107,Z4878,(R Z7795 u64 64),Z1107⟩,⟨(R u109 Z1918 109),(R Z5655 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2809,(R (R (R Z6930 u16 16) u70 70) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z385,(R Z4258 u87 87),Z7447,Z385⟩,⟨(R (R Z1249 u87 87) u120 120),Z5013,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2063,Z5818,Z2063,Z2063⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7022 u70 70),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4520 u93 93),(R Z7577 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1416 26),Z5269,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2327 109),(R (R Z6628 u31 31) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3460,Z7164,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R (R Z7312 u16 16) u31 31) u80 80),(R u1 Z39 1)⟩,⟨Z1020,(R Z4788 u93 93),(R Z7704 u64 64),Z1020⟩,⟨(R Z1755 u42 42),Z5473,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2651,Z6849,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),Z4056,(R (R Z7386 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1130,Z4930,(R Z7829 u64 64),Z1130⟩,⟨Z1964,(R Z5683 u120 120),Z1964,Z1964⟩,⟨Z2852,(R Z6950 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z459,(R Z4328 u93 93),Z7474,Z459⟩,⟨(R u26 Z1311 26),Z5041,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2093,(R Z6068 u70 70),Z2093,Z2093⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R (R Z7060 u16 16) u31 31) u80 80),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z764,Z4556,Z7600,Z764⟩,⟨(R u124 Z1459 124),Z5297,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R Z2457 u16 16),(R Z6728 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3519,(R (R Z7185 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1037,(R Z4818 u87 87),Z7737,Z1037⟩,⟨(R u107 Z1827 107),(R Z5524 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2714 113),(R Z6883 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z4096,Z7405,Z308⟩,⟨Z1160,Z4956,(R Z7852 u64 64),Z1160⟩,⟨Z2017,(R Z5727 u93 93),Z2017,Z2017⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z6973 u70 70),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4368,Z7507,(R u107 Z551 107)⟩,⟨(R u26 Z1327 26),(R Z5211 u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2214 43),Z6296,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3297 124),Z7098,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z883,(R Z4606 u120 120),Z7639,Z883⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5333 u87 87),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2510 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3570,Z7225,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z162,Z3874,(R (R Z7349 u16 16) u80 80),Z162⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4852 u93 93),(R Z7770 u31 31),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1869,(R (R Z5547 u87 87) u120 120),Z1869,Z1869⟩,⟨Z2770,(R Z6913 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R Z350 u87 87),(R Z4212 u93 93),Z7425,(R Z350 u87 87)⟩,⟨Z1215,(R Z4991 u93 93),Z1215,Z1215⟩,⟨Z2047,Z5767,Z2047,Z2047⟩,⟨(R u107 Z3042 107),(R Z6997 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z593,(R Z4470 u93 93),(R (R Z7545 u31 31) u64 64),Z593⟩,⟨Z1393,(R Z5247 u93 93),Z1393,Z1393⟩,⟨(R u43 Z2249 43),(R Z6448 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3372,(R Z7127 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z971,(R Z4695 u120 120),Z7657,Z971⟩,⟨Z1636,(R Z5386 u120 120),Z1636,Z1636⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3617,(R Z7249 u31 31),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R (R Z7297 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1002,(R Z4770 u87 87),(R Z7689 u31 31),Z1002⟩,⟨(R Z1675 u80 80),(R Z5455 u93 93),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,Z4002,(R (R (R Z7371 u16 16) u31 31) u80 80),Z187⟩,⟨Z1111,(R Z4885 u120 120),(R (R Z7802 u31 31) u64 64),Z1111⟩,⟨(R u109 Z1931 109),Z5663,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2834 u120 120),(R Z6935 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4274,(R Z7452 u64 64),(R (R Z400 u70 70) u80 80)⟩,⟨Z1254,Z5020,Z1254,Z1254⟩,⟨Z2067,(R Z5834 u120 120),Z2067,Z2067⟩,⟨(R u45 Z3121 45),(R Z7027 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z4526 u93 93),Z7586,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u26 Z1424 26),Z5276,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6713 u70 70),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3465,(R Z7171 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z1024,Z4801,(R (R Z7711 u31 31) u64 64),Z1024⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨Z2664,(R Z6856 u31 31),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),(R Z4068 u87 87),(R (R Z7390 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1139,Z4937,(R Z7836 u64 64),Z1139⟩,⟨Z1970,(R Z5704 u120 120),Z1970,Z1970⟩,⟨(R Z2861 u64 64),(R Z6960 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4332,Z7480,(R u78 Z496 78)⟩,⟨(R u26 Z1315 26),Z5193,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2099 u120 120),(R (R Z6233 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3239,(R (R Z7065 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R Z774 u80 80),Z4564,(R Z7608 u31 31),(R Z774 u80 80)⟩,⟨(R Z1487 u31 31),Z5315,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R (R Z2482 u108 108) u110 110),Z6734,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3528,Z7191,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R (R (R Z7335 u16 16) u31 31) u80 80),(R u65 Z126 65)⟩,⟨Z1041,(R Z4825 u87 87),(R (R Z7747 u31 31) u64 64),Z1041⟩,⟨Z1837,(R Z5531 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R Z6891 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z321,(R Z4108 u120 120),Z7411,Z321⟩,⟨(R Z1173 u31 31),Z4961,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2022,(R Z5737 u93 93),Z2022,Z2022⟩,⟨Z2999,(R Z6978 u70 70),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4380 u87 87) u93 93),(R Z7514 u31 31),(R u107 Z558 107)⟩,⟨Z1360,Z5215,Z1360,Z1360⟩,⟨(R u43 Z2221 43),(R Z6320 u31 31),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3321,Z7104,Z3321,Z3321⟩⟩,⟨⟨(R Z930 u90 90),Z4632,(R Z7644 u31 31),(R Z930 u90 90)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5353,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u113 Z2514 113),(R (R Z6768 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z7229,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z167,Z3878,(R (R (R Z7354 u16 16) u31 31) u80 80),Z167⟩,⟨Z1095,Z4859,Z7776,Z1095⟩,⟨Z1876,(R (R Z5555 u87 87) u120 120),Z1876,Z1876⟩,⟨(R Z2783 u120 120),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z354,Z4220,Z7432,Z354⟩,⟨Z1219,Z4995,Z1219,Z1219⟩,⟨Z2051,(R Z5779 u120 120),Z2051,Z2051⟩,⟨(R u124 Z3082 124),(R (R Z7001 u31 31) u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4478,Z7558,(R (R Z614 u80 80) u108 108)⟩,⟨Z1398,Z5251,Z1398,Z1398⟩,⟨(R u45 Z2301 45),Z6477,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3380,Z7139,Z3380,Z3380⟩⟩,⟨⟨(R Z985 u87 87),(R Z4718 u120 120),(R Z7664 u31 31),(R Z985 u87 87)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z5419 u87 87),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6785 u31 31),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R Z7256 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,(R Z7277 u64 64),(R u1 Z4 1)⟩,⟨Z991,Z4739,Z7675,Z991⟩,⟨Z1655,(R Z5424 u87 87),Z1655,Z1655⟩,⟨(R u113 Z2553 113),Z6794,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3883,(R (R Z7359 u16 16) u80 80),Z176⟩,⟨Z1100,Z4867,Z7783,Z1100⟩,⟨(R Z1887 u108 108),(R Z5567 u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2790,(R (R (R Z6923 u16 16) u70 70) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z363,(R Z4238 u120 120),Z7438,Z363⟩,⟨Z1224,(R Z5003 u93 93),Z1224,Z1224⟩,⟨Z2056,(R Z5792 u120 120),Z2056,Z2056⟩,⟨(R u124 Z3091 124),(R Z7006 u70 70),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4498 u120 120),Z7567,(R u45 Z631 45)⟩,⟨Z1409,(R Z5259 u93 93),Z1409,Z1409⟩,⟨(R u45 Z2311 45),(R Z6532 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3399,Z7152,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7303 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1007,Z4776,Z7694,Z1007⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5463 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),Z6834,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z192,Z4016,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),Z192⟩,⟨Z1117,Z4921,(R (R Z7811 u31 31) u64 64),Z1117⟩,⟨Z1953,Z5671,Z1953,Z1953⟩,⟨(R Z2839 u87 87),(R Z6940 u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4298 u120 120),Z7458,(R u1 Z414 1)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5028,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2079,Z5984,Z2079,Z2079⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7052 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z724,(R (R Z4537 u93 93) u120 120),Z7592,Z724⟩,⟨(R u124 Z1446 124),Z5284,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6721 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3496,(R (R Z7177 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R (R (R Z7324 u16 16) u31 31) u80 80),(R u65 Z69 65)⟩,⟨Z1029,Z4806,Z7728,Z1029⟩,⟨Z1780,(R Z5490 u120 120),Z1780,Z1780⟩,⟨(R Z2677 u120 120),(R Z6868 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z270,Z4082,(R (R Z7395 u16 16) u80 80),Z270⟩,⟨(R Z1147 u70 70),Z4944,(R Z7842 u64 64),(R Z1147 u70 70)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5713 u93 93) u120 120),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2893,(R Z6966 u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),Z4344,(R Z7488 u64 64),(R u43 Z519 43)⟩,⟨(R u26 Z1320 26),Z5199,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R Z6256 u16 16) u80 80),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110)⟩,⟨Z3252,Z7077,Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4586,Z7628,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1520 26),Z5320,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2491 49),Z6742,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3546,Z7198,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R (R Z7341 u16 16) u80 80),Z141⟩,⟨Z1056,Z4842,Z7759,Z1056⟩,⟨Z1858,(R (R Z5537 u87 87) u93 93),Z1858,Z1858⟩,⟨(R u62 Z2745 62),(R Z6897 u70 70),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z333,Z4194,Z7417,Z333⟩,⟨Z1206,(R Z4969 u87 87),Z1206,Z1206⟩,⟨Z2032,Z5754,Z2032,Z2032⟩,⟨(R u43 Z3019 43),(R (R Z6984 u31 31) u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z579,(R Z4394 u87 87),Z7527,Z579⟩,⟨(R Z1385 u31 31),(R Z5225 u87 87),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2235 107),(R Z6348 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3337,Z7113,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4656,Z7650,Z936⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5372 u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3594,Z7239,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3660,Z7288,(R u65 Z19 65)⟩,⟨Z995,Z4743,(R Z7681 u64 64),Z995⟩,⟨Z1662,(R Z5443 u93 93),Z1662,Z1662⟩,⟨(R u113 Z2557 113),Z6803,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z180,(R Z3930 u93 93),(R (R Z7363 u16 16) u80 80),Z180⟩,⟨Z1104,(R Z4872 u120 120),Z7788,Z1104⟩,⟨(R u45 Z1892 45),(R (R Z5583 u87 87) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2797,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z372,Z4252,(R Z7443 u64 64),Z372⟩,⟨Z1241,(R (R Z5008 u93 93) u120 120),Z1241,Z1241⟩,⟨Z2060,(R Z5807 u120 120),Z2060,Z2060⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7015 u31 31) u64 64) u70 70),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4514 u93 93),Z7573,(R u45 Z638 45)⟩,⟨Z1413,(R (R Z5264 u93 93) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z6568 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3436,Z7160,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R (R Z7308 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1017,Z4783,Z7700,Z1017⟩,⟨Z1731,Z5468,Z1731,Z1731⟩,⟨Z2640,Z6844,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z200 1),(R Z4036 u120 120),(R (R Z7383 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1125,Z4927,(R (R Z7817 u31 31) u64 64),Z1125⟩,⟨Z1961,Z5679,Z1961,Z1961⟩,⟨Z2846,(R Z6944 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R Z7464 u31 31),(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),Z5035,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2086,(R Z6052 u70 70),Z2086,Z2086⟩,⟨(R u62 Z3183 62),(R (R Z7057 u16 16) u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4550 u93 93),(R Z7597 u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1456,Z5291,Z1456,Z1456⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6725 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3505,(R (R Z7182 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R (R Z7328 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1033,(R Z4814 u87 87),(R Z7733 u31 31),Z1033⟩,⟨(R u107 Z1815 107),(R Z5505 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),Z6875,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4090,Z7400,Z300⟩,⟨Z1154,(R Z4952 u87 87),(R Z7848 u64 64),Z1154⟩,⟨Z1996,(R Z5720 u93 93),Z1996,Z1996⟩,⟨(R u113 Z2937 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4356 u120 120),Z7502,(R u107 Z545 107)⟩,⟨(R u26 Z1324 26),Z5207,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2210 43),(R (R Z6280 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3262,(R Z7087 u31 31),Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,Z7633,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5328 u87 87),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2507 113),(R Z6747 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3563,(R Z7214 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z159,Z3866,(R (R (R Z7345 u16 16) u31 31) u80 80),Z159⟩,⟨Z1067,(R Z4849 u93 93),(R Z7765 u64 64),Z1067⟩,⟨Z1864,(R Z5543 u87 87),Z1864,Z1864⟩,⟨(R u62 Z2751 62),(R Z6905 u70 70),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z347 u87 87),Z4206,(R Z7422 u64 64),(R Z347 u87 87)⟩,⟨Z1210,(R Z4974 u87 87),Z1210,Z1210⟩,⟨Z2043,Z5761,Z2043,Z2043⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6992 u70 70),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z589,(R (R Z4408 u87 87) u120 120),Z7533,Z589⟩,⟨Z1390,(R Z5230 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2240 107),(R Z6399 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩,⟨⟨Z959,Z4672,Z7654,Z959⟩,⟨(R Z1623 u87 87),Z5377,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2524 49),(R (R Z6777 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7246,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R (R Z7294 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z999,Z4750,(R Z7686 u64 64),Z999⟩,⟨(R Z1672 u80 80),(R Z5450 u120 120),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2588 49),(R Z6817 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z184,Z3984,(R (R Z7367 u16 16) u80 80),Z184⟩,⟨Z1108,(R Z4879 u120 120),(R Z7796 u64 64),Z1108⟩,⟨(R u109 Z1924 109),(R Z5658 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2810,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z386,(R Z4269 u93 93),Z7448,Z386⟩,⟨(R (R Z1251 u87 87) u120 120),Z5014,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2064,(R Z5819 u120 120),Z2064,Z2064⟩,⟨Z3105,(R Z7023 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z657 109),(R Z4522 u93 93),Z7578,(R u109 Z657 109)⟩,⟨Z1418,Z5270,Z1418,Z1418⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R Z6688 u64 64),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,⟨Z3462,(R Z7166 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R (R Z7315 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1021,Z4789,(R Z7707 u31 31),Z1021⟩,⟨(R Z1756 u42 42),Z5474,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R Z2652 u60 60),Z6850,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4062,(R (R (R Z7387 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1132,Z4932,(R Z7831 u64 64),Z1132⟩,⟨Z1965,Z5686,Z1965,Z1965⟩,⟨Z2853,(R Z6954 u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z486 78),Z4329,Z7475,(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),(R Z5047 u120 120),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2096 u120 120),(R (R Z6100 u64 64) u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7062 u16 16) u80 80),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z767,Z4558,Z7601,Z767⟩,⟨(R Z1460 u90 90),(R Z5303 u120 120),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6730 u64 64) u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3521,(R (R Z7186 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R (R Z7332 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1038,(R Z4819 u87 87),Z7739,Z1038⟩,⟨(R u107 Z1828 107),(R Z5525 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2718 113),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z4102,Z7406,Z309⟩,⟨Z1161,Z4957,Z1161,Z1161⟩,⟨Z2018,(R (R Z5728 u93 93) u120 120),Z2018,Z2018⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z6975 u70 70),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4374 u87 87),(R Z7511 u64 64),(R u107 Z554 107)⟩,⟨(R u26 Z1328 26),Z5212,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u43 Z2216 43),Z6304,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3309 124),(R Z7099 u31 31),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4607 u120 120),Z7641,(R u26 Z894 26)⟩,⟨(R u62 Z1534 62),(R Z5335 u87 87),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2511 113),(R (R Z6765 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3572,(R Z7226 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3875,(R (R Z7351 u16 16) u80 80),Z164⟩,⟨(R Z1091 u87 87),(R Z4854 u93 93),(R Z7771 u31 31),(R Z1091 u87 87)⟩,⟨Z1870,(R Z5550 u87 87),Z1870,Z1870⟩,⟨Z2779,(R Z6915 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z351 u87 87),Z4214,Z7428,(R Z351 u87 87)⟩,⟨Z1216,Z4992,Z1216,Z1216⟩,⟨Z2048,Z5769,Z2048,Z2048⟩,⟨(R u107 Z3044 107),(R Z6998 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z599,(R Z4472 u93 93),(R Z7551 u64 64),Z599⟩,⟨Z1394,Z5248,Z1394,Z1394⟩,⟨(R u43 Z2251 43),Z6456,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3373,(R Z7129 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z982,(R Z4696 u120 120),(R Z7659 u64 64),Z982⟩,⟨(R (R Z1646 u16 16) u31 31),Z5398,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u49 Z2528 49),Z6782,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3618,Z7251,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R (R Z7298 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1003,Z4772,Z7690,Z1003⟩,⟨(R Z1676 u80 80),(R Z5456 u93 93),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2605 113),Z6824,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z188,Z4004,(R (R (R Z7372 u16 16) u31 31) u80 80),Z188⟩,⟨Z1112,Z4888,(R Z7803 u31 31),Z1112⟩,⟨(R u109 Z1936 109),Z5664,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6936 u70 70),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4276,(R Z7453 u31 31),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1255 26),Z5021,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2068,(R Z5843 u120 120),Z2068,Z2068⟩,⟨(R u109 Z3143 109),(R (R Z7030 u64 64) u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4527 u93 93),(R Z7587 u64 64),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u26 Z1425 26),Z5277,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2382,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2382,Z2382⟩,⟨Z3467,(R Z7172 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R (R Z7320 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1025,(R Z4802 u93 93),(R Z7717 u64 64),Z1025⟩,⟨(R u106 Z1771 106),Z5481,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u124 Z2668 124),(R Z6857 u31 31),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z244 u70 70),Z4074,(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z244 u70 70)⟩,⟨(R Z1142 u70 70),(R Z4938 u87 87),Z7837,(R Z1142 u70 70)⟩,⟨Z1972,(R Z5708 u93 93),Z1972,Z1972⟩,⟨(R Z2862 u64 64),(R Z6961 u70 70),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4334,(R Z7482 u64 64),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u26 Z1316 26),(R Z5194 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2100 u120 120),(R (R Z6236 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3241,(R (R (R Z7067 u16 16) u64 64) u80 80),Z3241,Z3241⟩⟩,⟨⟨(R Z775 u80 80),Z4570,(R (R Z7611 u31 31) u64 64),(R Z775 u80 80)⟩,⟨(R Z1488 u31 31),(R Z5316 u93 93),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),Z6735,(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3531,Z7192,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R (R Z7337 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1042,(R Z4838 u93 93),Z7750,Z1042⟩,⟨Z1849,(R (R Z5532 u87 87) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2726 113),(R Z6892 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z323,Z4117,Z7412,Z323⟩,⟨Z1201,(R Z4962 u120 120),Z1201,Z1201⟩,⟨Z2023,(R (R Z5743 u93 93) u120 120),Z2023,Z2023⟩,⟨(R u43 Z3011 43),(R Z6979 u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z559,(R Z4382 u87 87),Z7517,Z559⟩,⟨Z1362,Z5217,Z1362,Z1362⟩,⟨(R u43 Z2222 43),Z6332,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3322,(R Z7106 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R Z931 u90 90),(R Z4634 u120 120),Z7645,(R Z931 u90 90)⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,⟨(R u113 Z2515 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,Z7234,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z172,Z3879,(R (R Z7355 u16 16) u80 80),Z172⟩,⟨Z1096,Z4860,Z7777,Z1096⟩,⟨Z1879,(R Z5558 u87 87),Z1879,Z1879⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z6919 u16 16) u70 70) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z356,Z4228,(R Z7433 u64 64),Z356⟩,⟨Z1220,Z4997,Z1220,Z1220⟩,⟨Z2052,Z5782,Z2052,Z2052⟩,⟨(R u124 Z3083 124),(R Z7002 u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4486,(R Z7560 u64 64),(R Z615 u108 108)⟩,⟨Z1403,Z5253,Z1403,Z1403⟩,⟨(R u45 Z2306 45),(R Z6492 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,Z7140,Z3388,Z3388⟩⟩,⟨⟨Z986,Z4734,(R (R Z7666 u31 31) u64 64),Z986⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5420 u87 87) u93 93),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2549 113),Z6786,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,(R Z7257 u31 31),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,Z7281,(R u1 Z8 1)⟩,⟨Z992,(R Z4740 u93 93),(R Z7677 u64 64),Z992⟩,⟨Z1656,(R Z5426 u87 87),Z1656,Z1656⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z177,Z3884,(R (R Z7360 u16 16) u80 80),Z177⟩,⟨Z1101,Z4868,Z7784,Z1101⟩,⟨(R Z1888 u108 108),(R (R Z5568 u87 87) u120 120),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2793,(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),Z2793,Z2793⟩⟩,⟨⟨Z365,(R Z4239 u120 120),Z7439,Z365⟩,⟨Z1227,(R Z5004 u93 93),Z1227,Z1227⟩,⟨Z2057,Z5795,Z2057,Z2057⟩,⟨(R u124 Z3093 124),(R (R Z7008 u64 64) u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4500 u120 120),Z7568,(R u45 Z633 45)⟩,⟨Z1410,(R Z5260 u93 93),Z1410,Z1410⟩,⟨(R u45 Z2312 45),(R Z6540 u31 31),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3432,(R Z7157 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7305 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z1008,Z4777,Z7695,Z1008⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5464,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R Z6838 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z193,Z4020,(R (R Z7378 u16 16) u80 80),Z193⟩,⟨Z1121,Z4922,(R Z7812 u31 31),Z1121⟩,⟨Z1955,Z5672,Z1955,Z1955⟩,⟨Z2841,(R Z6941 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4312,Z7459,(R u65 Z434 65)⟩,⟨(R Z1304 u90 90),Z5029,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2080,Z6012,Z2080,Z2080⟩,⟨(R (R u62 Z3180 62) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4538 u93 93) u120 120),Z7593,(R Z746 u16 16)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6722 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3498,(R (R Z7178 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R (R Z7325 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1030,Z4808,(R Z7729 u64 64),Z1030⟩,⟨Z1784,Z5493,Z1784,Z1784⟩,⟨(R u49 Z2682 49),Z6869,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z271 u14 14),Z4084,(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z271 u14 14)⟩,⟨Z1149,Z4947,Z7843,Z1149⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5716 u93 93),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u113 Z2924 113),(R Z6967 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4350,Z7491,(R u43 Z522 43)⟩,⟨(R u26 Z1321 26),Z5201,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R Z6257 u16 16) u80 80),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110)⟩,⟨Z3258,Z7079,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R Z7629 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1521,Z5322,Z1521,Z1521⟩,⟨(R u49 Z2495 49),Z6743,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,Z7200,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z146,Z3831,(R (R (R Z7342 u16 16) u64 64) u80 80),Z146⟩,⟨Z1057,Z4844,(R Z7762 u64 64),Z1057⟩,⟨Z1859,(R (R (R Z5538 u87 87) u93 93) u120 120),Z1859,Z1859⟩,⟨(R u62 Z2748 62),(R Z6898 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z335,Z4196,Z7418,Z335⟩,⟨Z1207,(R Z4970 u87 87),Z1207,Z1207⟩,⟨Z2034,Z5756,Z2034,Z2034⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6988 u70 70),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4402 u87 87),(R Z7530 u64 64),(R Z586 u16 16)⟩,⟨Z1387,(R Z5226 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2237 107),Z6356,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3339,Z7114,Z3339,Z3339⟩⟩,⟨⟨Z941,(R Z4658 u120 120),(R Z7651 u64 64),Z941⟩,⟨(R (R Z1620 u87 87) u93 93),Z5373,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2521 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,(R Z7240 u31 31),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7289 u64 64),(R u65 Z20 65)⟩,⟨Z996,Z4744,Z7682,Z996⟩,⟨Z1664,Z5444,Z1664,Z1664⟩,⟨(R u113 Z2558 113),(R Z6805 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,Z3955,(R (R Z7364 u16 16) u80 80),Z181⟩,⟨Z1105,Z4875,(R Z7790 u64 64),Z1105⟩,⟨(R u45 Z1904 45),(R Z5653 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2802,(R (R (R Z6928 u16 16) u70 70) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z377 u16 16),Z4254,Z7444,(R Z377 u16 16)⟩,⟨Z1244,(R Z5011 u93 93),Z1244,Z1244⟩,⟨Z2061,Z5810,Z2061,Z2061⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7016 u70 70),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4516 u93 93),Z7574,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1414 26),(R Z5267 u93 93),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2325 109),(R Z6572 u31 31),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,(R Z7162 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7310 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1018,Z4784,Z7702,Z1018⟩,⟨(R Z1752 u42 42),(R Z5469 u120 120),(R Z1752 u42 42),(R Z1752 u42 42)⟩,⟨Z2647,(R Z6847 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z4046,(R (R Z7384 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1126,Z4928,(R Z7822 u64 64),Z1126⟩,⟨Z1962,Z5680,Z1962,Z1962⟩,⟨Z2847,(R (R Z6945 u64 64) u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),Z4324,(R (R Z7467 u31 31) u64 64),(R u65 Z449 65)⟩,⟨(R u26 Z1309 26),Z5037,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2088,(R Z6056 u70 70),Z2088,Z2088⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7058 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R Z750 u31 31),(R Z4552 u93 93),Z7598,(R Z750 u31 31)⟩,⟨(R u124 Z1457 124),Z5293,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2435,(R Z6726 u70 70),Z2435,Z2435⟩,⟨Z3506,(R (R Z7183 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R (R Z7329 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1034,(R (R Z4815 u87 87) u93 93),Z7734,Z1034⟩,⟨(R u107 Z1818 107),(R (R Z5521 u87 87) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z6877 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z304,Z4092,Z7401,Z304⟩,⟨Z1155,Z4954,(R Z7850 u64 64),Z1155⟩,⟨Z2006,(R (R Z5721 u93 93) u120 120),Z2006,Z2006⟩,⟨(R Z2942 u105 105),(R Z6971 u70 70),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u107 Z547 107),Z4365,Z7503,(R u107 Z547 107)⟩,⟨(R u26 Z1325 26),(R Z5208 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2212 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3263,Z7090,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,Z7634,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1528 62),(R (R Z5329 u87 87) u93 93),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2508 113),(R (R Z6748 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,Z7216,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z160,Z3868,(R (R Z7346 u16 16) u80 80),Z160⟩,⟨Z1078,(R Z4850 u93 93),(R Z7768 u64 64),Z1078⟩,⟨Z1866,(R Z5544 u87 87),Z1866,Z1866⟩,⟨(R u62 Z2754 62),(R Z6906 u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z348,Z4208,Z7423,Z348⟩,⟨Z1211,(R (R Z4975 u87 87) u120 120),Z1211,Z1211⟩,⟨Z2044,Z5763,Z2044,Z2044⟩,⟨(R u107 Z3037 107),(R Z6994 u70 70),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4418 u87 87),Z7534,(R Z590 u16 16)⟩,⟨Z1391,(R (R Z5231 u87 87) u120 120),Z1391,Z1391⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z6404,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨Z3357,(R Z7120 u31 31),Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z4693 u120 120),Z7655,Z960⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5378 u120 120),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,(R Z7247 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R (R Z7295 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z1000,Z4768,(R Z7687 u64 64),Z1000⟩,⟨Z1673,Z5453,Z1673,Z1673⟩,⟨(R u113 Z2602 113),Z6819,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,(R Z3994 u87 87),(R (R Z7368 u16 16) u80 80),Z185⟩,⟨Z1109,Z4882,(R Z7797 u31 31),Z1109⟩,⟨(R u109 Z1925 109),(R (R Z5659 u93 93) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2827,(R Z6933 u70 70),Z2827,Z2827⟩⟩,⟨⟨Z389,(R Z4271 u93 93),Z7449,Z389⟩,⟨(R (R Z1252 u87 87) u120 120),Z5016,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2065,Z5822,Z2065,Z2065⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7024 u70 70),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4524 u93 93),(R Z7580 u31 31),(R u109 Z659 109)⟩,⟨Z1419,Z5272,Z1419,Z1419⟩,⟨(R u45 Z2331 45),(R Z6697 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,Z7167,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R (R Z7316 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1022,Z4794,(R Z7708 u31 31),Z1022⟩,⟨(R u106 Z1768 106),Z5476,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u124 Z2662 124),Z6851,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4064,(R (R Z7388 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1134,(R Z4933 u120 120),Z7833,Z1134⟩,⟨Z1967,(R Z5689 u120 120),Z1967,Z1967⟩,⟨Z2856,(R (R Z6958 u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u106 Z489 106),Z4330,Z7477,(R u106 Z489 106)⟩,⟨(R u26 Z1313 26),Z5050,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2097,(R Z6140 u31 31),Z2097,Z2097⟩,⟨(R (R Z3236 u31 31) u64 64),(R (R Z7063 u16 16) u80 80),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4560,Z7602,(R Z772 u80 80)⟩,⟨Z1471,(R Z5309 u120 120),Z1471,Z1471⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6732 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3524,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R (R Z7333 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1039,(R Z4821 u87 87),(R Z7740 u64 64),Z1039⟩,⟨(R u107 Z1830 107),(R Z5527 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2719 113),(R Z6886 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z310,Z4104,Z7408,Z310⟩,⟨Z1164,Z4958,Z1164,Z1164⟩,⟨Z2020,(R Z5731 u93 93),Z2020,Z2020⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6976 u70 70),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4376 u87 87),Z7512,(R u107 Z556 107)⟩,⟨(R u26 Z1330 26),Z5213,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2217 43),Z6308,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7101,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z906,(R Z4608 u120 120),(R Z7642 u64 64),Z906⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z5339 u87 87),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u113 Z2512 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z165,Z3876,(R (R (R Z7352 u16 16) u64 64) u80 80),Z165⟩,⟨(R Z1093 u93 93),(R (R Z4855 u93 93) u120 120),(R Z7774 u31 31),(R Z1093 u93 93)⟩,⟨Z1873,(R Z5552 u87 87),Z1873,Z1873⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6916 u64 64) u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4216,Z7429,(R Z352 u87 87)⟩,⟨Z1217,Z4993,Z1217,Z1217⟩,⟨Z2049,(R Z5770 u120 120),Z2049,Z2049⟩,⟨(R u107 Z3045 107),(R Z6999 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z605,Z4474,Z7552,Z605⟩,⟨Z1395,Z5249,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z6460,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,(R Z7137 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R Z983 u87 87),Z4706,(R Z7662 u31 31),(R Z983 u87 87)⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z5408 u120 120),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u49 Z2529 49),Z6783,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3619,Z7253,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R (R (R Z7299 u16 16) u31 31) u80 80),(R u65 Z28 65)⟩,⟨Z1004,(R Z4773 u93 93),Z7691,Z1004⟩,⟨(R Z1677 u80 80),(R Z5457 u93 93),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2613 113),(R Z6828 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,(R Z4008 u93 93),(R (R (R Z7373 u16 16) u31 31) u80 80),Z189⟩,⟨Z1113,(R Z4894 u120 120),(R (R Z7807 u31 31) u64 64),Z1113⟩,⟨Z1939,Z5665,Z1939,Z1939⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6937 u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z402 u70 70),Z4286,Z7455,(R Z402 u70 70)⟩,⟨(R u26 Z1257 26),Z5022,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2069,(R Z5849 u120 120),Z2069,Z2069⟩,⟨(R u109 Z3145 109),(R Z7032 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z4528 u93 93),Z7588,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u26 Z1427 26),Z5278,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6716 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3488,(R (R Z7173 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R (R Z7321 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1026,Z4803,Z7721,Z1026⟩,⟨(R u106 Z1772 106),(R Z5484 u120 120),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u124 Z2669 124),(R Z6858 u31 31),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z263,Z4076,(R (R Z7392 u16 16) u80 80),Z263⟩,⟨(R Z1144 u70 70),Z4940,Z7838,(R Z1144 u70 70)⟩,⟨Z1975,(R Z5709 u93 93),Z1975,Z1975⟩,⟨(R Z2864 u64 64),(R Z6962 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u106 Z500 106),Z4336,Z7484,(R u106 Z500 106)⟩,⟨(R u26 Z1317 26),Z5196,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2101 u120 120),(R (R Z6248 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3242,Z7070,Z3242,Z3242⟩⟩,⟨⟨Z776,Z4572,(R Z7617 u64 64),Z776⟩,⟨(R Z1489 u31 31),Z5317,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),Z6736,(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3536,Z7193,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R (R Z7338 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1044,Z4839,(R Z7753 u64 64),Z1044⟩,⟨Z1850,(R (R Z5533 u87 87) u93 93),Z1850,Z1850⟩,⟨Z2731,(R (R Z6893 u31 31) u70 70),Z2731,Z2731⟩⟩,⟨⟨Z328,Z4118,Z7413,Z328⟩,⟨Z1203,Z4965,Z1203,Z1203⟩,⟨Z2025,(R Z5746 u93 93),Z2025,Z2025⟩,⟨(R u43 Z3015 43),(R Z6980 u70 70),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z565,(R Z4384 u87 87),(R Z7521 u64 64),Z565⟩,⟨(R Z1381 u31 31),(R Z5218 u120 120),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2223 43),Z6333,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3325,Z7109,Z3325,Z3325⟩⟩,⟨⟨Z932,(R Z4636 u120 120),Z7646,Z932⟩,⟨Z1605,(R Z5359 u120 120),Z1605,Z1605⟩,⟨(R u113 Z2516 113),(R (R Z6770 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,Z7236,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3880,(R (R Z7356 u16 16) u80 80),Z173⟩,⟨Z1097,Z4861,Z7779,Z1097⟩,⟨Z1882,(R Z5559 u87 87),Z1882,Z1882⟩,⟨(R Z2785 u126 126),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z357,Z4234,Z7434,Z357⟩,⟨Z1221,(R Z4998 u120 120),Z1221,Z1221⟩,⟨Z2053,(R Z5785 u120 120),Z2053,Z2053⟩,⟨(R u124 Z3085 124),(R Z7003 u70 70),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4488,(R Z7563 u64 64),(R (R Z616 u80 80) u108 108)⟩,⟨Z1404,(R Z5254 u120 120),Z1404,Z1404⟩,⟨(R u45 Z2307 45),Z6496,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3392,Z7142,Z3392,Z3392⟩⟩,⟨⟨(R Z988 u87 87),Z4735,(R Z7672 u64 64),(R Z988 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5421 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),Z6788,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z7263,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R Z7282 u64 64),(R u1 Z11 1)⟩,⟨Z993,Z4741,Z7678,Z993⟩,⟨Z1658,(R (R Z5427 u87 87) u120 120),Z1658,Z1658⟩,⟨(R u113 Z2555 113),Z6797,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,Z3885,(R (R (R Z7361 u16 16) u64 64) u80 80),Z178⟩,⟨Z1102,Z4869,Z7785,Z1102⟩,⟨(R Z1889 u108 108),(R (R Z5577 u87 87) u120 120),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2795,(R (R (R Z6925 u16 16) u70 70) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z366,(R Z4240 u120 120),Z7440,Z366⟩,⟨Z1238,(R Z5005 u93 93),Z1238,Z1238⟩,⟨Z2058,Z5797,Z2058,Z2058⟩,⟨(R u124 Z3096 124),(R (R Z7010 u31 31) u70 70),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4510,Z7569,(R u45 Z634 45)⟩,⟨Z1411,(R Z5261 u93 93),Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6556,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,Z7158,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z1009,Z4779,(R Z7696 u64 64),Z1009⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5465,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z6839,Z2628,Z2628⟩⟩,⟨⟨Z194,Z4032,(R (R Z7379 u16 16) u80 80),Z194⟩,⟨Z1122,(R Z4923 u87 87),(R (R Z7814 u31 31) u64 64),Z1122⟩,⟨Z1956,Z5675,Z1956,Z1956⟩,⟨Z2843,(R Z6942 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z437 65),(R Z4314 u87 87),(R Z7460 u64 64),(R u65 Z437 65)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5031,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2082,(R Z6028 u64 64),Z2082,Z2082⟩,⟨(R (R u62 Z3181 62) u64 64),(R (R Z7054 u16 16) u80 80),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4539 u93 93) u120 120),Z7595,(R (R Z747 u16 16) u31 31)⟩,⟨(R u124 Z1448 124),Z5287,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6723 u31 31) u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3500,(R (R Z7179 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R (R Z7326 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1031,(R Z4809 u120 120),(R Z7731 u64 64),Z1031⟩,⟨(R u43 Z1789 43),(R Z5499 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),(R Z6873 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4086,(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z272 u14 14)⟩,⟨Z1151,(R Z4948 u120 120),(R Z7845 u64 64),Z1151⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5717 u93 93),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u113 Z2928 113),(R Z6968 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4352,(R Z7500 u64 64),(R u43 Z531 43)⟩,⟨(R u26 Z1322 26),Z5203,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R Z6260 u16 16) u80 80),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨Z3260,(R Z7081 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4592,(R Z7631 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 Z1523 62),(R Z5323 u120 120),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u49 Z2505 49),Z6744,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3550,(R Z7201 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z152,Z3854,(R (R Z7343 u16 16) u80 80),Z152⟩,⟨Z1063,(R Z4845 u120 120),Z7763,Z1063⟩,⟨Z1862,(R (R Z5541 u87 87) u93 93),Z1862,Z1862⟩,⟨(R u62 Z2749 62),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z341,(R Z4198 u87 87),Z7419,Z341⟩,⟨Z1208,(R Z4971 u87 87),Z1208,Z1208⟩,⟨Z2035,(R Z5757 u120 120),Z2035,Z2035⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6990 u70 70),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4404 u87 87),(R Z7531 u31 31),(R Z587 u16 16)⟩,⟨Z1388,(R Z5227 u87 87),Z1388,Z1388⟩,⟨(R u107 Z2238 107),Z6384,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3351,Z7115,Z3351,Z3351⟩⟩,⟨⟨Z957,(R Z4660 u120 120),(R Z7652 u31 31),Z957⟩,⟨(R Z1621 u93 93),Z5374,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2522,(R (R Z6775 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3596,Z7242,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R Z7292 u64 64),(R u65 Z21 65)⟩,⟨Z997,Z4746,Z7683,Z997⟩,⟨Z1666,Z5445,Z1666,Z1666⟩,⟨(R u49 Z2576 49),Z6808,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,Z3974,(R (R Z7365 u16 16) u80 80),Z182⟩,⟨Z1106,Z4876,(R Z7793 u64 64),Z1106⟩,⟨Z1913,(R Z5654 u93 93),Z1913,Z1913⟩,⟨Z2807,(R (R (R Z6929 u16 16) u70 70) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R Z378 u16 16),Z4256,(R Z7445 u31 31),(R Z378 u16 16)⟩,⟨(R Z1248 u87 87),Z5012,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2062,(R Z5813 u120 120),Z2062,Z2062⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7021 u64 64) u70 70),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4518 u93 93),Z7576,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1415 26),Z5268,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2326 109),Z6580,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3439,Z7163,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7311 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1019,Z4787,Z7703,Z1019⟩,⟨Z1754,Z5472,Z1754,Z1754⟩,⟨(R Z2650 u60 60),(R Z6848 u31 31),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4054,(R (R Z7385 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1128,Z4929,(R Z7826 u64 64),Z1128⟩,⟨Z1963,Z5682,Z1963,Z1963⟩,⟨Z2850,(R Z6949 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R Z455 u105 105),(R Z4326 u93 93),(R Z7473 u64 64),(R Z455 u105 105)⟩,⟨(R u26 Z1310 26),(R Z5038 u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2090,(R Z6064 u70 70),Z2090,Z2090⟩,⟨Z3211,(R (R Z7059 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z761,Z4554,Z7599,Z761⟩,⟨(R u124 Z1458 124),(R Z5294 u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2456 u64 64),(R Z6727 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3517,(R (R Z7184 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R (R Z7330 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1036,(R Z4816 u87 87),Z7735,Z1036⟩,⟨(R u107 Z1819 107),(R Z5522 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R Z6880 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,Z4094,Z7402,Z305⟩,⟨Z1158,(R Z4955 u93 93),(R Z7851 u64 64),Z1158⟩,⟨Z2009,(R Z5724 u93 93),Z2009,Z2009⟩,⟨Z2946,(R Z6972 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z548 107),Z4366,Z7506,(R u107 Z548 107)⟩,⟨(R u26 Z1326 26),Z5210,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2213 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3296 124),Z7097,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4605 u120 120),(R Z7635 u31 31),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1530 26),(R Z5330 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2509 113),(R Z6763 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3566,Z7217,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z161,Z3873,(R (R Z7347 u16 16) u80 80),Z161⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4851 u93 93),(R Z7769 u31 31),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1867,(R Z5546 u87 87),Z1867,Z1867⟩,⟨Z2757,(R Z6907 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R Z349 u87 87),(R Z4210 u93 93),Z7424,(R Z349 u87 87)⟩,⟨Z1212,(R Z4978 u87 87),Z1212,Z1212⟩,⟨Z2046,(R Z5764 u120 120),Z2046,Z2046⟩,⟨(R u107 Z3041 107),(R Z6996 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4420 u87 87),Z7537,(R Z591 u16 16)⟩,⟨Z1392,(R Z5234 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2247 43),Z6416,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩,⟨⟨Z970,(R Z4694 u120 120),Z7656,Z970⟩,⟨Z1625,Z5381,Z1625,Z1625⟩,⟨(R u49 Z2526 49),Z6779,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,Z7248,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R (R Z7296 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1001,Z4769,Z7688,Z1001⟩,⟨(R Z1674 u80 80),(R Z5454 u93 93),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2603 113),Z6820,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z186,(R Z3996 u87 87),(R (R (R Z7369 u16 16) u64 64) u80 80),Z186⟩,⟨Z1110,Z4884,(R Z7798 u31 31),Z1110⟩,⟨(R u109 Z1930 109),(R Z5662 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2830,(R Z6934 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z398,(R Z4272 u93 93),Z7451,Z398⟩,⟨(R Z1253 u120 120),(R Z5017 u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2066,(R Z5828 u120 120),Z2066,Z2066⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7026 u64 64) u70 70),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4525 u93 93),Z7584,(R u78 Z703 78)⟩,⟨Z1421,(R Z5273 u120 120),Z1421,Z1421⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6708 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,(R Z7169 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R (R Z7317 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1023,(R Z4799 u87 87),(R Z7709 u31 31),Z1023⟩,⟨Z1769,(R Z5477 u120 120),Z1769,Z1769⟩,⟨(R u124 Z2663 124),(R Z6855 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4066 u87 87),(R (R Z7389 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1136,Z4936,Z7834,Z1136⟩,⟨Z1969,(R Z5698 u120 120),Z1969,Z1969⟩,⟨Z2859,(R Z6959 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4331,(R Z7478 u64 64),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u26 Z1314 26),(R Z5053 u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2098 u120 120),(R Z6232 u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3237 u31 31),(R (R Z7064 u16 16) u80 80),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z773 u80 80),Z4562,(R Z7604 u64 64),(R Z773 u80 80)⟩,⟨Z1483,(R Z5313 u87 87),Z1483,Z1483⟩,⟨(R (R Z2460 u16 16) u64 64),Z6733,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3525,Z7190,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R (R Z7334 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1040,(R (R Z4822 u87 87) u120 120),(R Z7742 u31 31),Z1040⟩,⟨Z1833,(R (R Z5528 u87 87) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R Z6889 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,(R Z4106 u120 120),(R Z7410 u64 64),Z320⟩,⟨Z1167,Z4959,Z1167,Z1167⟩,⟨Z2021,(R (R Z5734 u93 93) u120 120),Z2021,Z2021⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z6977 u70 70),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4378 u87 87) u93 93),Z7513,(R u107 Z557 107)⟩,⟨(R u26 Z1333 26),Z5214,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2218 43),Z6312,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3317,Z7102,Z3317,Z3317⟩⟩,⟨⟨Z921,Z4624,Z7643,Z921⟩,⟨(R u78 Z1559 78),(R Z5352 u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2513 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7228,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z166,Z3877,(R (R Z7353 u16 16) u80 80),Z166⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4858 u93 93),(R (R Z7775 u31 31) u64 64),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1875,(R Z5554 u87 87),Z1875,Z1875⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z6917 u16 16) u70 70) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z353,Z4218,Z7430,Z353⟩,⟨Z1218,Z4994,Z1218,Z1218⟩,⟨Z2050,Z5773,Z2050,Z2050⟩,⟨(R u124 Z3079 124),(R (R Z7000 u64 64) u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4476,(R Z7556 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨Z1397,Z5250,Z1397,Z1397⟩,⟨(R u45 Z2300 45),Z6476,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3378,Z7138,Z3378,Z3378⟩⟩,⟨⟨(R Z984 u87 87),Z4708,(R Z7663 u31 31),(R Z984 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),Z5411,(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2530 49),Z6784,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,Z7255,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R (R Z7301 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1005,Z4774,Z7692,Z1005⟩,⟨Z1678,(R Z5459 u93 93),Z1678,Z1678⟩,⟨(R u113 Z2614 113),Z6829,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z4010,(R (R (R Z7374 u16 16) u31 31) u80 80),Z190⟩,⟨Z1114,Z4897,(R Z7808 u31 31),Z1114⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z6938 u31 31) u70 70),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4294,Z7456,(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1258 26),Z5024,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2076,(R Z5865 u120 120),Z2076,Z2076⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R Z7033 u64 64) u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4534 u93 93),(R Z7589 u31 31),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1430,Z5280,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6718 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3491,(R (R Z7175 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R (R Z7322 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1027,Z4804,(R Z7722 u64 64),Z1027⟩,⟨(R u106 Z1774 106),Z5487,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2670,(R Z6860 u31 31),Z2670,Z2670⟩⟩,⟨⟨(R Z268 u14 14),(R Z4078 u93 93),(R (R Z7393 u16 16) u80 80),(R Z268 u14 14)⟩,⟨(R Z1145 u70 70),(R Z4941 u93 93),(R Z7839 u64 64),(R Z1145 u70 70)⟩,⟨Z1981,(R Z5710 u93 93),Z1981,Z1981⟩,⟨(R Z2865 u64 64),(R (R Z6963 u31 31) u70 70),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4340,(R Z7485 u64 64),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u26 Z1318 26),(R Z5197 u93 93),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u106 Z2201 106),(R (R Z6252 u16 16) u80 80),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z3246,Z7073,Z3246,Z3246⟩⟩,⟨⟨Z830,(R Z4574 u120 120),(R Z7622 u64 64),Z830⟩,⟨(R Z1490 u31 31),Z5318,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6739,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3540,(R Z7194 u31 31),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R (R Z7339 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1045,Z4840,Z7757,Z1045⟩,⟨Z1853,(R (R Z5534 u87 87) u93 93),Z1853,Z1853⟩,⟨Z2734,(R Z6895 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z330,Z4119,Z7414,Z330⟩,⟨Z1204,(R Z4967 u87 87),Z1204,Z1204⟩,⟨Z2026,(R (R Z5749 u93 93) u120 120),Z2026,Z2026⟩,⟨(R u43 Z3016 43),(R (R Z6981 u64 64) u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z567,(R Z4388 u87 87),Z7525,Z567⟩,⟨(R Z1382 u31 31),Z5221,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2224 43),Z6336,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3327,Z7111,Z3327,Z3327⟩⟩,⟨⟨(R Z933 u90 90),Z4646,Z7647,(R Z933 u90 90)⟩,⟨Z1608,(R Z5363 u93 93),Z1608,Z1608⟩,⟨(R u113 Z2517 113),(R (R (R Z6771 u16 16) u31 31) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R Z7237 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z174,Z3881,(R (R Z7357 u16 16) u80 80),Z174⟩,⟨Z1098,Z4863,(R Z7781 u64 64),Z1098⟩,⟨(R Z1884 u108 108),(R Z5561 u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z6921 u16 16) u70 70) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z359,Z4236,Z7435,Z359⟩,⟨Z1222,Z5001,Z1222,Z1222⟩,⟨Z2054,Z5789,Z2054,Z2054⟩,⟨(R u124 Z3087 124),(R Z7004 u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4494,(R Z7565 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨Z1407,Z5257,Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R Z6504 u31 31),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3395,(R Z7146 u31 31),Z3395,Z3395⟩⟩,⟨⟨Z989,Z4736,Z7673,Z989⟩,⟨Z1652,(R Z5422 u87 87),Z1652,Z1652⟩,⟨(R u113 Z2551 113),Z6790,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,(R Z7264 u64 64),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36136 ok36136)
