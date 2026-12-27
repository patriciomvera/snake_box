import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s35280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 129757942218856) (lf 57349)) (node (lf 97318390292621) (lf 136353267253326) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 1062965521677123622) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 103364025614356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812045835) (lf 3178861) (lf 1812045835) (lf 1812045835)) (node (lf 1089970077883973778) (lf 1144050653250650140) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353737) (lf 1062977069569114216) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 936852087324147772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563942549) (lf 16912769148) (lf 14563942549) (lf 14563942549)) (node (lf 1515701) (lf 9150593965840568942644) (lf 1515701) (lf 1515701)) (node (lf 2040025) (lf 1062937482385784844) (lf 2040025) (lf 2040025)) (node (lf 9298276040563618513076) (lf 97867675353126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12148056197) (lf 1135043453861691427) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 950373879980359692) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 792721504877281294) (lf 942183) (lf 942183)) (node (lf 1139544861982818492) (lf 107763951239216) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 950363986925699122) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 936838893184614436) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3449251) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 720652915320127496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 15973220462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671579283) (lf 810737553727979550) (lf 10671579283) (lf 10671579283)) (node (lf 12819259563) (lf 9371954901322555981888) (lf 12819259563) (lf 12819259563)) (node (lf 1826971) (lf 6567806579146423091212) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 7231916403891613597738) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15637880999) (lf 17046683676) (lf 15637880999) (lf 15637880999)) (node (lf 106115691389105) (lf 950362884998135822) (lf 106115691389105) (lf 106115691389105)) (node (lf 1597603) (lf 8781505941087655018510) (lf 1597603) (lf 1597603)) (node (lf 3227907) (lf 8560172053591711318066) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 10000375941) (lf 10000375941)) (node (lf 7449600049) (lf 1116987273641295900) (lf 7449600049) (lf 7449600049)) (node (lf 61028331806735) (lf 950363987596787772) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 828755800662409258) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 9298113863140357341214) (lf 103916265447589) (lf 103916265447589)) (node (lf 581655) (lf 103363220307976) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 96768029491236) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399822) (lf 878307492533633076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311901) (lf 9371954912317672259668) (lf 68723839311901) (lf 68723839311901)) (node (lf 761885) (lf 96766418878476) (lf 761885) (lf 761885)) (node (lf 2056315) (lf 8560226092389193351210) (lf 2056315) (lf 2056315))) (node (node (lf 1044936280432230536) (lf 123156845821996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1630403) (lf 1062965520469164052) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6272631656766815633428) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 8560172056890246201400) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 7583703085) (lf 1008919572671741980) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 1098994320306765886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 11812470832) (lf 8523735119) (lf 8523735119))) (node (node (lf 14295670933) (lf 13087801408) (lf 14295670933) (lf 14295670933)) (node (lf 3825623079) (lf 9150485875051465343020) (lf 3825623079) (lf 3825623079)) (node (lf 1777753) (lf 6567707499954620760076) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 7674728330355460833316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 303139) (lf 1008916280780783688) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 950360685572194312) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738600517712) (lf 8707718963693170966540) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329366077) (lf 9002812845468741419056) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 59926403964965) (lf 116561118134336) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 950363985986175012) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 7010555462912068419604) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 129754989428796) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 131955623329876) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 14966636582) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 114359142055956) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 7822194193255813709854) (lf 31339638579221) (lf 31339638579221)) (node (lf 131956429430990) (lf 1099005866588143720) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695761) (lf 1098981673909780540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416458889) (lf 107212987154460) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 9298239976024551850036) (lf 16711688377) (lf 16711688377)) (node (lf 1007699) (lf 6567779557548658819084) (lf 1007699) (lf 1007699)) (node (lf 9298276040562678857908) (lf 103365233573926) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412526040113556504708) (lf 1144052856904466556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260913) (lf 14966423564) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 9003074054247129382960) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 954849988058529820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7315480645) (lf 1062972119552196658) (lf 7315480645) (lf 7315480645)) (node (lf 16040943787) (lf 765703206855852070) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567463469188) (lf 3219847) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325524299797) (lf 9298023791147809767454) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 738678308946083848) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856689) (lf 6567806592340562624548) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 1269899) (lf 1269899)) (node (lf 855787295240175770) (lf 9372062987713613070400) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056395) (lf 7674611223571009454092) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 8560090984400371990570) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15637815461) (lf 109961766567966) (lf 15637815461) (lf 15637815461)) (node (lf 106115557171361) (lf 1062965520066510862) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 130851414065166) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 8781695112063214223410) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 7449436199) (lf 1080962874132037660) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644900102929432590) (lf 1062965523153518652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 1062942981286101034) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403094675) (lf 1597468) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 9371954882630858309662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827033) (lf 129751499767816) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 8707664933691781955620) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282383) (lf 1008913530995081268) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570745373) (lf 9298240000213807661152) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 9002812825677532119052) (lf 16980353237) (lf 16980353237)) (node (lf 8523833459) (lf 8781695107665167712298) (lf 8523833459) (lf 8523833459))) (node (node (lf 10994736873683535806474) (lf 139649520484396) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 97926681115941660810297348) (lf 14161182740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 6936714443421567451156) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 8707800052675719594040) (lf 3391773) (lf 3391773)))) (node (node (node (lf 145136138895364) (lf 3490145) (lf 145136138895364) (lf 145136138895364)) (node (lf 12953460909) (lf 1008922871206674460) (lf 12953460909) (lf 12953460909)) (node (lf 5436465225) (lf 1044951125180874820) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 1044932980823097394) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237139) (lf 14228414548) (lf 1237139) (lf 1237139)) (node (lf 11437512784544570687510) (lf 9371954890327439704108) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510288969) (lf 9002677717688710758412) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 127554355527716) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 1071979315988381704) (lf 4362592287) (lf 4362592287)) (node (lf 123709890961617) (lf 114358605185036) (lf 123709890961617) (lf 123709890961617)) (node (lf 14020088513050138345532) (lf 8560118009296671146032) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 33538393350181) (lf 138551351017536) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 1071972720797663268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 6789203541226405904404) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 129755123646526) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3244349) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 131956428636256) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 1004403883784994864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016073) (lf 134150351650836) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299827) (lf 9371720695450234617886) (lf 64325524299827) (lf 64325524299827)) (node (lf 1745107) (lf 1099008065611399276) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 13154648132) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 972865490509791368) (lf 116561319460892) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819341483) (lf 8855337980866691924032) (lf 12819341483) (lf 12819341483)) (node (lf 1007643) (lf 8707601870102859120652) (lf 1007643) (lf 1007643)) (node (lf 1040503) (lf 114360350015526) (lf 1040503) (lf 1040503))) (node (node (lf 11879637157) (lf 12885426204) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 950350790370050062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876163) (lf 6936768483318561112078) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 6936804531906789441586) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3408201) (lf 4630618117) (lf 4630618117)) (node (lf 3288686631) (lf 1134993975837704220) (lf 3288686631) (lf 3288686631)) (node (lf 7315529741) (lf 950363987328352312) (lf 7315529741) (lf 7315529741)) (node (lf 8389533805) (lf 846768000148668454) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716973740181) (lf 9298059819944828796958) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1044923083607834632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 8707628904894762926116) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478164980977407000588) (lf 1134996726899245086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126003272882405530) (lf 8855392028460266979400) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321749) (lf 93467883945996) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 8707691958588081111082) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416589961) (lf 131951999451166) (lf 12416589961) (lf 12416589961)) (node (lf 869299194305118384) (lf 14966439950) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 765699907515662356) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 130853829984306) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 4228177935) (lf 1080969471201902620) (lf 4228177935) (lf 4228177935)) (node (lf 131405666967751) (lf 12617146428) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930598572) (lf 828759099197292592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9298275992726942973982) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728711) (lf 6272532573176966791180) (lf 1728711) (lf 1728711)) (node (lf 68727597867093) (lf 7674674287159932289060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104910) (lf 1144021519816441908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559213) (lf 9298276037806919712880) (lf 12953559213) (lf 12953559213)) (node (lf 1040479) (lf 8560117989505461846028) (lf 1040479) (lf 1040479)) (node (lf 16980599019) (lf 129753781469226) (lf 16980599019) (lf 16980599019))) (node (node (lf 1053936882281627786) (lf 116560312827956) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1026937276696404162) (lf 130856044986478) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 90169885884436) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 129754720993336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 145140366778372) (lf 3195235) (lf 145140366778372) (lf 145140366778372)) (node (lf 131954281685164) (lf 1080987063388209180) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192783) (lf 1098994320709419076) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 846777895753318456) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 9298023803242437673012) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 765699906978791436) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205973) (lf 134151425392676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773132750418740527108) (lf 1144030866671910996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 69823350956063) (lf 950350790235832332) (lf 69823350956063) (lf 69823350956063)) (node (lf 8302034753247350751392) (lf 129751768203276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664527069) (lf 7010609521500759752752) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 59927477755949) (lf 123158724870216) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 1004396186532397094) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 9002812830075578630164) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 127556503011396) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 136355548954736) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769480) (lf 1071979318672736304) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 801730904363253796) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 8264952079822667284510) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 1099009165123027054) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 15570567272) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 972878685320413320) (lf 136352529055772) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685041819) (lf 9298113881832055013440) (lf 12685041819) (lf 12685041819)) (node (lf 2056413) (lf 6494001588452941152268) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 134151559610406) (lf 17114783987) (lf 17114783987))) (node (node (lf 12416589991) (lf 15033171996) (lf 12416589991) (lf 12416589991)) (node (lf 1441187618913452080) (lf 950357387439915022) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990891) (lf 101164599672846) (lf 1990891) (lf 1990891)) (node (lf 1148555359906676926) (lf 101167015591986) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 4228259879) (lf 927836086473162780) (lf 4228259879) (lf 4228259879)) (node (lf 12249124497688330010636) (lf 1071972722139840568) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 110016824881924623630630956) (lf 1098969579281874982) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113259295359110) (lf 3383707) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702859460787) (lf 9298086841542593069086) (lf 134702859460787) (lf 134702859460787)) (node (lf 974937) (lf 8707628889501600137224) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 6936768495413189017636) (lf 1990771) (lf 1990771))) (node (node (lf 10478164998020038557708) (lf 1008900880973979692) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738221977629) (lf 8855446074954330406990) (lf 35738221977629) (lf 35738221977629)) (node (lf 761941) (lf 7010555458514021908492) (lf 761941) (lf 761941)) (node (lf 1121531563521802424) (lf 104465013653546) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 828759099600830600) (lf 98967589650476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1597507) (lf 950360686377500692) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 846764700808478740) (lf 6778560549) (lf 6778560549)) (node (lf 3195149) (lf 8707709980683172020280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567661961254) (lf 1008916274136809500) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131405532717199) (lf 950367286265937982) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523751535) (lf 1044931881311469616) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295408787) (lf 13087703092) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2023623) (lf 9002650696090946486284) (lf 2023623) (lf 2023623)) (node (lf 68727329169461) (lf 8707709969688055742500) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15100813471) (lf 1080971125838446656) (lf 15100813471) (lf 15100813471)) (node (lf 16980091053) (lf 1004379691844468744) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 7231970430594467725324) (lf 2089183) (lf 2089183)) (node (lf 2089211) (lf 6936777509209513541680) (lf 2089211) (lf 2089211))) (node (node (lf 26941055131661) (lf 138550545711156) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276495052932) (lf 950350791846445092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 93468420816916) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 8707746011679214305340) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122437) (lf 3211625) (lf 1122437) (lf 1122437)) (node (lf 11289920812058490978322) (lf 1117024657037197340) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62128917192777) (lf 1071979320820219984) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374734) (lf 1062950677867495480) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10805764233) (lf 16107462768) (lf 10805764233) (lf 10805764233)) (node (lf 66524816023605) (lf 8265096207105371308084) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950553) (lf 846764700271607820) (lf 16711950553) (lf 16711950553)) (node (lf 139104664461493) (lf 6936768496512700645414) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044026257412) (lf 1135030264486920288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 950362884863918092) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 81373390077966) (lf 843877) (lf 843877)) (node (lf 1139548161054703804) (lf 8707718983484380266544) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 59926403915789) (lf 139651399532616) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 950362886608748582) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 8707691946493453205524) (lf 16175145191) (lf 16175145191)) (node (lf 3244337) (lf 127557308317776) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 134155988795496) (lf 90119)) (node (lf 130304007577771) (lf 138552290541646) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 1071972720931880998) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 104463537258516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 1144052852273938460) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670280) (lf 1062977070374420584) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 1044938478381236284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416360585) (lf 16913031292) (lf 12416360585) (lf 12416360585)) (node (lf 16711622837) (lf 9298167918430513791028) (lf 16711622837) (lf 16711622837)) (node (lf 761931) (lf 10738565132) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 8707691956389057855526) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15369412773) (lf 1135043453861691459) (lf 15369412773) (lf 15369412773)) (node (lf 139650863194270) (lf 1062965519932293132) (lf 139650863194270) (lf 139650863194270)) (node (lf 942187) (lf 846764700405825550) (lf 942187) (lf 942187)) (node (lf 2089087) (lf 8560226095687728234544) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 130304812884109) (lf 139654889193596) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 950367285460631602) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 1062939682751217700) (lf 15906726059) (lf 15906726059))) (node (node (lf 9463480452) (lf 3506553) (lf 9463480452) (lf 9463480452)) (node (lf 64325255864341) (lf 7822284265248361283614) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 6789032397843495747592) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074417) (lf 16375873652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579275) (lf 878300893987373086) (lf 10671579275) (lf 10671579275)) (node (lf 12819259547) (lf 9298239982621621616704) (lf 12819259547) (lf 12819259547)) (node (lf 1728715) (lf 6789167508031340363788) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 8707655929791062081578) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15637733513) (lf 94568603549726) (lf 15637733513) (lf 15637733513)) (node (lf 106115691389089) (lf 950363984509779982) (lf 106115691389089) (lf 106115691389089)) (node (lf 8929278100447367282850) (lf 9002866869972572291086) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 107764085456946) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 11074117765) (lf 11074117765)) (node (lf 7449485327) (lf 864790088797028380) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465414) (lf 950367286131720252) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 846770199171924010) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 9371900839435329765406) (lf 103916265447573) (lf 103916265447573)) (node (lf 974871) (lf 107761266884616) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 6789203550022498926628) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777367054) (lf 900827139937992756) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33538661785629) (lf 9372026969911710318676) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389369885) (lf 6789203536828359393292) (lf 8389369885) (lf 8389369885)) (node (lf 8523849851) (lf 8707800044979138199594) (lf 8523849851) (lf 8523849851))) (node (node (lf 1044936280432214152) (lf 131952938975276) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663171) (lf 1062972117538930708) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6493992585651732906004) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 8707746009480191049784) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 7583834161) (lf 1080977167783411740) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125265038) (lf 14161526846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834702) (lf 828760198708920370) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954862087049461892) (lf 13423370312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228325415) (lf 9150539918246993887276) (lf 4228325415) (lf 4228325415)) (node (lf 6510288981) (lf 6789068428839538032652) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320629) (lf 107763145932836) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 352291) (lf 1117002671837872200) (lf 352291) (lf 352291)) (node (lf 1135012671898681516) (lf 950362884595482632) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348696) (lf 104463000387596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 97868346441776) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 33538124898317) (lf 123158187999296) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512007) (lf 950373881590972452) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 8707655917696434176020) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 130854501072956) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 136353669906516) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595131529) (lf 1071979318270083114) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 9003074038853966594068) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476770955) (lf 3375473) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 8264916051025648255006) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898670280) (lf 15570985064) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 12617777212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563942537) (lf 107215269134364) (lf 14563942537) (lf 14563942537)) (node (lf 16711688377) (lf 9372026952319524274228) (lf 16711688377) (lf 16711688377)) (node (lf 679963) (lf 6789140486433576091660) (lf 679963) (lf 679963)) (node (lf 2023543) (lf 104464745218086) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 10603446300) (lf 1368103) (lf 1368103)) (node (lf 35738356228145) (lf 950340894765252622) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (node (lf 14093884494345342271550) (lf 129754184122416) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 1008893184392282140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7315480589) (lf 14161428530) (lf 7315480589) (lf 7315480589)) (node (lf 15772246187) (lf 792724804620124198) (lf 15772246187) (lf 15772246187))) (node (node (lf 11543879812) (lf 3375485) (lf 11543879812) (lf 11543879812)) (node (lf 64324987297813) (lf 9371810767442782191646) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 747685508200841224) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 6789167521225479897124) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025429) (lf 1080953531370700830) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004373065187498) (lf 9372081002112122585152) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056347) (lf 8560054939110678544396) (lf 2056347) (lf 2056347)) (node (lf 13872496542763149099064) (lf 8707664936990316838954) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416491657) (lf 113260301500446) (lf 12416491657) (lf 12416491657)) (node (lf 106115557105825) (lf 1071979316391034894) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258181) (lf 134149948997646) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 127555295051826) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 4228210703) (lf 1135006070465789980) (lf 4228210703) (lf 4228210703)) (node (lf 100949364644899552838074382) (lf 1062972120223285308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 1098971778305130538) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9150666011339979096094) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777863) (lf 130851011411976) (lf 1777863) (lf 1777863)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 105014031999119) (lf 1116999922052169780) (lf 105014031999119) (lf 105014031999119)) (node (lf 11658630518499183001628) (lf 9372026976508780085344) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 138553499295956) (lf 97865930522636) (lf 138553499295956) (lf 138553499295956)) (node (lf 8523833451) (lf 9003056036550084984874) (lf 8523833451) (lf 8523833451))) (node (node (lf 11611234443) (lf 105565196386356) (lf 11611234443) (lf 11611234443)) (node (lf 125908377215173) (lf 14966489108) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 7674584206371291693076) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 114361557975096) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3514795) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174686381) (lf 1117009263874179100) (lf 16174686381) (lf 16174686381)) (node (lf 6510223439) (lf 1062965523690389572) (lf 6510223439) (lf 6510223439)) (node (lf 132507192058063) (lf 1062947379332612146) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302679) (lf 14227767363) (lf 1302679) (lf 1302679)) (node (lf 11437512781245633052694) (lf 9372062976718496792620) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 8120967257) (lf 81373255860236) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 9003074047650059616292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 950337596096102412) (lf 8523358271) (lf 8523358271)) (node (lf 123709890896033) (lf 8707908114877520871436) (lf 123709890896033) (lf 123709890896033)) (node (lf 114852565098911132447113276) (lf 8707691961886615994416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 1098994318561935396) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044900) (lf 6936777493816350752788) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 134153170223166) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 136354475212896) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 950362887279837232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 747687708834709540) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 7084360459103108497438) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 1099008066416705644) (lf 1728707) (lf 1728707)) (node (lf 111225344864161882050265136) (lf 13959954512) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 972878685320429716) (lf 123156241842204) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819341467) (lf 9371846814931498893376) (lf 12819341467) (lf 12819341467)) (node (lf 104576584825608356753915930) (lf 9002749775282748817420) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130803) (lf 9003056034351061729318) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416508069) (lf 13422362652) (lf 12416508069) (lf 12416508069)) (node (lf 1441187619047702584) (lf 1004393985898496014) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 96766553096206) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 7674674294856513683506) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 4228259883) (lf 1144001175226662940) (lf 4228259883) (lf 4228259883)) (node (lf 7315431437) (lf 950367285863284792) (lf 7315431437) (lf 7315431437)) (node (lf 68727060930605) (lf 882796797167697958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702591025331) (lf 9371846796239801221150) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 1062937482117349384) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 93469494558756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164998020038606868) (lf 1135014319085289502) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004372394033306) (lf 8855446071655795523656) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 794717) (lf 6567833600744187363340) (lf 794717) (lf 794717)) (node (lf 136905641107641) (lf 101166478721066) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15637881009) (lf 136350046027806) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118368) (lf 950349691261059092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693605) (lf 792721505279934484) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 134152364916786) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 7449600039) (lf 1116998268757737500) (lf 7449600039) (lf 7449600039)) (node (lf 114912858267791) (lf 14161510460) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399366828) (lf 846773497706807344) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46732801187861) (lf 12080021539) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 9372062969021915398174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023635) (lf 6493893502061884063756) (lf 2023635) (lf 2023635)) (node (lf 68727597867061) (lf 8707691955289546227748) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140627843072142) (lf 900827140743299136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980123837) (lf 9372063014101892137072) (lf 16980123837) (lf 16980123837)) (node (lf 778271) (lf 8707691942095406694412) (lf 778271) (lf 778271)) (node (lf 2072827) (lf 130853293113386) (lf 2072827) (lf 2072827))) (node (node (lf 1417261) (lf 123157382692916) (lf 1417261) (lf 1417261)) (node (lf 954873085387358340) (lf 130856850292846) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 91269397528596) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 130854232637496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122439) (lf 3228003) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 1117015860944044060) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 14161576004) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 855785095008075832) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805764245) (lf 15033172035) (lf 10805764245) (lf 10805764245)) (node (lf 4362543157) (lf 9371810779537410097204) (lf 4362543157) (lf 4362543157)) (node (lf 16711885013) (lf 792721504743063564) (lf 16711885013) (lf 16711885013)) (node (lf 136905641205941) (lf 6494019617145101828134) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10773348927599370608674) (lf 1080987068958376032) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516127) (lf 1004393985764278284) (lf 516127) (lf 516127)) (node (lf 1013431976714764448) (lf 130851279847436) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527037) (lf 8560136023695180660784) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 59926672416781) (lf 131954818023496) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 1004399485067329574) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 97866467393556) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457327) (lf 129755526299716) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 138554572243056) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443753096) (lf 14161412144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 828752502127525924) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 8855247890182446678046) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 15973638254) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 1071986464424575084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 138551552344092) (lf 1269787) (lf 1269787)) (node (lf 16845873331) (lf 9371900858127027437632) (lf 16845873331) (lf 16845873331)) (node (lf 1810587) (lf 8560036924712169029644) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 6567833617236861780010) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879637129) (lf 16107044892) (lf 11879637129) (lf 11879637129)) (node (lf 106115691421881) (lf 1004400582968360974) (lf 106115691421881) (lf 106115691421881)) (node (lf 1925315) (lf 103363622961166) (lf 1925315) (lf 1925315)) (node (lf 1148553160883421374) (lf 9002857882564526833714) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 3288653839) (lf 954857684640038940) (lf 3288653839) (lf 3288653839)) (node (lf 12249124504285802479628) (lf 1098994319904112696) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104396091627) (lf 11141382182) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113260302033034) (lf 3408255) (lf 113260302033034) (lf 113260302033034)) (node (lf 99517816152213) (lf 8265096195010743402526) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 93467615510536) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 7010555471708161441828) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 1080971124496269356) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 8855446078252865290324) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 7231916387398939181068) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 8560172049193664806954) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1044936280432230564) (lf 105564659515436) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 565315) (lf 950362885400789012) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1062937482922655764) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 9002857885863061717048) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567661961230) (lf 1080973869248479260) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 131405532684431) (lf 950373883335802942) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 1062946279820984368) (lf 7584211023) (lf 7584211023))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 9150395803058917769260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1630359) (lf 78074720927756) (lf 1630359) (lf 1630359)) (node (lf 112434676557187077582389300) (lf 9002857874867945439268) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 123708011454623) (lf 1116999922857476160) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138605) (lf 1004380791356112904) (lf 106115557138605) (lf 106115557138605)) (node (lf 1826975) (lf 8707709956493916209164) (lf 1826975) (lf 1826975)) (node (lf 2056435) (lf 7010564485504485965872) (lf 2056435) (lf 2056435))) (node (node (lf 59926672416811) (lf 139650057355316) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 950356289404665892) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 6567833605142233874452) (lf 16577847527) (lf 16577847527)) (node (lf 3490079) (lf 107764756545596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1646729) (lf 3228009) (lf 1646729) (lf 1646729)) (node (lf 12148170899) (lf 1135039055815114780) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 1098994321514725456) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 1098979474886524984) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12416458903) (lf 16107724912) (lf 12416458903) (lf 12416458903)) (node (lf 12953526453) (lf 8855392017465150701620) (lf 12953526453) (lf 12953526453)) (node (lf 1843417) (lf 882793497290637324) (lf 1843417) (lf 1843417)) (node (lf 139104664330421) (lf 8707655927592038826022) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12148121765) (lf 1144037463741677664) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 950363984375562252) (lf 12953575583) (lf 12953575583)) (node (lf 876645) (lf 738678309348737038) (lf 876645) (lf 876645)) (node (lf 1139548161054572732) (lf 9002866888664269963312) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 59927477723149) (lf 116562057658446) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527527676485877828) (lf 950363986120392742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 9002839851673342902292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260721) (lf 129756331606096) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 134156257230956) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 139651802185806) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614601) (lf 1098994318696153126) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 107762072190996) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885804043) (lf 3342701) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286643) (lf 6641602572536254922782) (lf 33538930286643) (lf 33538930286643)) (node (lf 123159329751240) (lf 1071984268823871592) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856913489) (lf 1062952876890751036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563844233) (lf 17046986878) (lf 14563844233) (lf 14563844233)) (node (lf 16711622837) (lf 9371954894725486215220) (lf 16711622837) (lf 16711622837)) (node (lf 1007709) (lf 6272631652368769122316) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 101166210285606) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517413499013) (lf 1135043458626453624) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1071979316256817164) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 1071944681774759950) (lf 876611) (lf 876611)) (node (lf 14093884496544902529118) (lf 114361021104176) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 774706000279355420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 950373882530496562) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 1098968479770247204) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567463469188) (lf 3539321) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538661720085) (lf 8265006123018195828766) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 76974940848136) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507191877809) (lf 91270471270436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1302683) (lf 1302683)) (node (lf 12819194011) (lf 9372026958916594040896) (lf 12819194011) (lf 12819194011)) (node (lf 2056403) (lf 6936741460621285212172) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 9002803834970951778346) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416589989) (lf 98966650126366) (lf 12416589989) (lf 12416589989)) (node (lf 106115691323553) (lf 1004407180038225934) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 104463134605326) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8560226096787239862322) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 13221601413) (lf 13221601413)) (node (lf 4228210727) (lf 954862082686615580) (lf 4228210727) (lf 4228210727)) (node (lf 100948774286038799349235726) (lf 950373883201585212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 882798996190953514) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3422740499) (lf 139651063988259) (lf 3422740499) (lf 3422740499)) (node (lf 134702859493557) (lf 9150593953745941037086) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038938879508502) (lf 8707800026287440527368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 6936777502612443775012) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572064459407374) (lf 954870335466537012) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 9372062998708729348180) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305045) (lf 8560090967907697573900) (lf 15101305045) (lf 15101305045)) (node (lf 8389615731) (lf 114360618450986) (lf 8389615731) (lf 8389615731))) (node (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1071972719723921428) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6567779561946705330196) (lf 15906676933) (lf 15906676933)) (node (lf 3293467) (lf 107764488110136) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446957) (lf 1117005965339246620) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092016033906830) (lf 14966833214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 846774597218435122) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 11437260579666500304918) (lf 8855446056262632734764) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 5973385289) (lf 6936642381429482881036) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 8707800041680603316260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 417827) (lf 1135017070347386952) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 1062965519663857672) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 107761535320076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 6936804530807277813808) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 59927477723179) (lf 131954281152576) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 1004417077119418404) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 9002803822876323872788) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 134153036005436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 130304812884139) (lf 138552693194836) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668971721) (lf 14161362986) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712081641) (lf 129752305074196) (lf 16712081641) (lf 16712081641))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 8855211861385427648542) (lf 33538661834789) (lf 33538661834789)) (node (lf 131956429430984) (lf 1071986467847127148) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722499121) (lf 12751994942) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14564139169) (lf 109964249595932) (lf 14564139169) (lf 14564139169)) (node (lf 2039993) (lf 9298276004821570879540) (lf 2039993) (lf 2039993)) (node (lf 1007691) (lf 6936714439023520940044) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 8560172046994641551398) (lf 8523817079) (lf 8523817079))) (node (node (lf 15503515783) (lf 11543085084) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010417) (lf 122606285078542) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 6494019603950962294798) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 130853695766576) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 1080950779503951900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315529797) (lf 14966734898) (lf 7315529797) (lf 7315529797)) (node (lf 9224444023324234301610) (lf 801732003874881574) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 103916265447603) (lf 8855337962174994251806) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002018649834406084) (lf 765699906710355976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 6936741473815424745508) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537050976269) (lf 1080971123556745246) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004373065187482) (lf 8265069196502723313736) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 9224371956932425629850) (lf 8707628891700623392780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 97867943788586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637880997) (lf 116558836432926) (lf 15637880997) (lf 15637880997)) (node (lf 106115288670369) (lf 1098994317085540366) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258149) (lf 738678309751390228) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 9003074055346641010738) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600043) (lf 1144013269854748700) (lf 7449600043) (lf 7449600043)) (node (lf 131405666967755) (lf 1071972722408276028) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994218402152620) (lf 11409817642) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 9298239963929923944478) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023641) (lf 134149546344456) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 97867541135396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8191075032088930599054) (lf 1135014320561684532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900734476825231388) (lf 9298276029010826690656) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 794719) (lf 6936804511016068513804) (lf 794719) (lf 794719)) (node (lf 17114833147) (lf 127554758180906) (lf 17114833147) (lf 17114833147))) (node (node (lf 15772000427) (lf 109963242962996) (lf 15772000427) (lf 15772000427)) (node (lf 117111478853765) (lf 122606687879206) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8707601874500905631764) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 8781695115361749106744) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188989884648439812) (lf 3539297) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 132504104607917) (lf 1135023662652096540) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965263) (lf 1062972120760156228) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 1098976176351641650) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (node (lf 11437512784544570589206) (lf 7822284277342989189172) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8120901705) (lf 738678309214519308) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 129753378816036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1466531) (lf 1117009268907638868) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 1004380791624548364) (lf 4362592287) (lf 4362592287)) (node (lf 123709622460577) (lf 127552744914956) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088509751603462204) (lf 9002839867066505691184) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 59926672416805) (lf 113263120072776) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 14161313828) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 7674647256766074994708) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244331) (lf 8707800059272789360708) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3309885) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 138553498501216) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 1004406082808283184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 765702107344224292) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 7379508364282998194206) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 15839420524) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 1062977066146562152) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 972878684649324680) (lf 123158389325852) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16845889725) (lf 8855365002464456196160) (lf 16845889725) (lf 16845889725)) (node (lf 1810643) (lf 90169349013516) (lf 1810643) (lf 1810643)) (node (lf 17114800375) (lf 127554489745446) (lf 17114800375) (lf 17114800375))) (node (node (lf 11208532105) (lf 13825064988) (lf 11208532105) (lf 11208532105)) (node (lf 1441187619047702576) (lf 1004396184921784334) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 97866064740366) (lf 1990887) (lf 1990887)) (node (lf 1148555360443678942) (lf 8707691962986127622194) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 3288686607) (lf 810742494416699420) (lf 3288686607) (lf 3288686607)) (node (lf 12249124504285802479684) (lf 950373882933149752) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584194605) (lf 1044926383753330726) (lf 7584194605) (lf 7584194605))) (node (node (lf 86871016292486) (lf 3539325) (lf 86871016292486) (lf 86871016292486)) (node (lf 103915996995749) (lf 8855364983772758523934) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002017000365523092) (lf 10738532360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 6567833613938326896676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478164998020038606860) (lf 1144021518340046878) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 9150666034429723279432) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 6789194529629104635916) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 8707709972986590625834) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15637815433) (lf 138549069316126) (lf 15637815433) (lf 15637815433)) (node (lf 869299194036617376) (lf 950350790772703252) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 801728704534691860) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 7010609525898806263864) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 7449403407) (lf 1135012667535654940) (lf 7449403407) (lf 7449403407)) (node (lf 131405666967695) (lf 12617244732) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 855780696961564720) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 12080930868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 9372080983420424912926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728663) (lf 6936615359831718608908) (lf 1728663) (lf 1728663)) (node (lf 66528306045013) (lf 9002839860469435924516) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 9372081028500401651824) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 9002839847275296391180) (lf 1843423) (lf 1843423)) (node (lf 17114816755) (lf 134151828045866) (lf 17114816755) (lf 17114816755))) (node (node (lf 26941055131685) (lf 131953475846196) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026930679425286276) (lf 1728672) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 6494019607249497178132) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 134152767569976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 3557187603) (lf 1135030259721961500) (lf 3557187603) (lf 3557187603)) (node (lf 7583965257) (lf 1044951125986181200) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374758) (lf 936849888300892216) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10134659209) (lf 15033983072) (lf 10134659209) (lf 10134659209)) (node (lf 8120639541) (lf 9150485879449511854132) (lf 8120639541) (lf 8120639541)) (node (lf 1777877) (lf 801728703997820940) (lf 1777877) (lf 1777877)) (node (lf 136905641074869) (lf 8707628905994274553894) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10773348923200854310916) (lf 1117015863829921888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1040447) (lf 950356287794053132) (lf 1040447) (lf 1040447)) (node (lf 1013431976714698912) (lf 134149814779916) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664395965) (lf 8707709976285125509168) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33538124849165) (lf 136352864600136) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 950357389050527782) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 6936804515414115024916) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522863) (lf 130855037943876) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 139654083887216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 14966718512) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 846766900637040676) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020136461) (lf 3408249) (lf 3020136461) (lf 3020136461)) (node (lf 64325524332597) (lf 9150395795362336374814) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632900) (lf 15973736558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1099008062188847212) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080612379) (lf 139651063988252) (lf 2080612379) (lf 2080612379)) (node (lf 12684976283) (lf 8855446067257749012544) (lf 12684976283) (lf 12684976283)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (node (lf 1144050661371822310) (lf 6789194546121779052586) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 15637815463) (lf 16643981340) (lf 15637815463) (lf 15637815463)) (node (lf 106115691421873) (lf 950360685974847502) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 7231979438893234110478) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 103366038880306) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 7449485351) (lf 1008900880973791260) (lf 7449485351) (lf 7449485351)) (node (lf 12249124504285802430476) (lf 14161477688) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 132507057873069) (lf 792727003643379754) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113260302033030) (lf 3441023) (lf 113260302033030) (lf 113260302033030)) (node (lf 134702322573477) (lf 8855392005370522796062) (lf 134702322573477) (lf 134702322573477)) (node (lf 778263) (lf 8707691939896383438856) (lf 778263) (lf 778263)) (node (lf 16577896691) (lf 8707655926492527198244) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960965571011592206) (lf 1116987273641484332) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738221912093) (lf 9150593983432754987092) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820701) (lf 8707655913298387664908) (lf 6241820701) (lf 6241820701)) (node (lf 1121531562716496056) (lf 8707746001783609655338) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1044931881714614408) (lf 109962706092076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 581699) (lf 950363984912433172) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1098966279941685268) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 103366441533496) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 1117002666804314140) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1071972722542493758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735147) (lf 1071953479075741744) (lf 8523735147) (lf 8523735147))) (node (node (lf 12147925125) (lf 12886237248) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023575) (lf 6272559594774731063308) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 103365099356196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15101075617) (lf 1135014321366990912) (lf 15101075617) (lf 15101075617)) (node (lf 139101174472885) (lf 1004393985495842824) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 9002857861673805905932) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 8560090987698906873904) (lf 2056427) (lf 2056427))) (node (node (lf 33538124898341) (lf 109964048269376) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 950360687451242532) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 6789194534027151147028) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 114361826410556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 1144046255204073500) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595529) (lf 14161674320) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 12349341752) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805747849) (lf 16644333688) (lf 10805747849) (lf 10805747849)) (node (lf 12953526453) (lf 9298113875234985246772) (lf 12953526453) (lf 12953526453)) (node (lf 16711885001) (lf 936836692819181580) (lf 16711885001) (lf 16711885001)) (node (lf 134705544077493) (lf 96768163708966) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11611185285) (lf 1117024662070427760) (lf 11611185285) (lf 11611185285)) (node (lf 17114341567) (lf 1004407179904008204) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 747685508603494414) (lf 942181) (lf 942181)) (node (lf 1139548160517701820) (lf 104465416306736) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 97318390292645) (lf 123159127523406) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 950367284655325222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712016103) (lf 101165002326036) (lf 16712016103) (lf 16712016103)) (node (lf 3309873) (lf 130855843250256) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 1106053) (lf 3326259) (lf 134156391448686) (lf 1106053)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 14161330214) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 8707800032884510294036) (lf 16712016101) (lf 16712016101))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 7379472335485979164702) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422773448) (lf 1071984269629177960) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856913457) (lf 1071960076145508412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14564139157) (lf 17047249022) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 9150666023434607001652) (lf 1581241) (lf 1581241)) (node (lf 761883) (lf 6493992581253686394892) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 8781496947082539794470) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 1144050657881211000) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260921) (lf 14161117196) (lf 35738356260921) (lf 35738356260921)) (node (lf 942147) (lf 10738581518) (lf 942147) (lf 942147)) (node (lf 14093884496544902398014) (lf 127555160834096) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 810734797835190300) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053955576127045770) (lf 1062965522482430002) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 11007164452) (lf 16040943819) (lf 16040943819))) (node (node (lf 11543879818) (lf 3187075) (lf 11543879818) (lf 11543879818)) (node (lf 64325524299813) (lf 9150449838557864919070) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 720654014831771656) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 6494019616045590200356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 16845889707) (lf 9298276011418640646208) (lf 16845889707) (lf 16845889707)) (node (lf 1728667) (lf 7010528436916257636364) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 96768432144426) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879620745) (lf 105563719991326) (lf 11879620745) (lf 11879620745)) (node (lf 106115557171377) (lf 950367283044712462) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315726437) (lf 114358739402766) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 114361155321906) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 11074183301) (lf 11074183301)) (node (lf 2886000655) (lf 1008905279020367900) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644900102929465358) (lf 1044951124644003900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1044928582776586282) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 1335324) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 114358336749576) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 7674647265562168016932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88521357615247) (lf 1008905283517022260) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 9150666047623862812768) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980386013) (lf 8707664920497642422284) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 8707908131370195288106) (lf 8389615723) (lf 8389615723))) (node (node (lf 7181017131) (lf 138550008840236) (lf 7181017131) (lf 7181017131)) (node (lf 5704851525) (lf 1098994317488193556) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 6789140490831622602772) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 8560226100085774745656) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154988) (lf 1144027563506122780) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1712209) (lf 950373883738456132) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 936846589766008882) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253975) (lf 14227767331) (lf 253975) (lf 253975)) (node (lf 11437512784544570687526) (lf 9150593961442522431532) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 8120901717) (lf 8707529812508821061644) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576181) (lf 114360215797796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 1144024269602144328) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 1062972116733624328) (lf 532543) (lf 532543)) (node (lf 1585320401457315920) (lf 8707800028486463782924) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 7010591507102250238000) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 59926403964941) (lf 136352327729216) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893165191) (lf 1062965521542905892) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 96766955749396) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 107764890763326) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 139652204838996) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 14966669354) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145161) (lf 130851816718356) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 33538661834773) (lf 9150359766565317345310) (lf 33538661834773) (lf 33538661834773)) (node (lf 696403) (lf 1071986468652433516) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 1062957274937262148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 828750302433935496) (lf 116559171977244) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819341491) (lf 9372080995515052818484) (lf 12819341491) (lf 12819341491)) (node (lf 614427) (lf 7674584201973245181964) (lf 614427) (lf 614427)) (node (lf 991351) (lf 8707800042780114944038) (lf 991351) (lf 991351))) (node (node (lf 126455045701766) (lf 12080021532) (lf 126455045701766) (lf 126455045701766)) (node (lf 11806208975238779568176) (lf 950349690858405902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 6936741461720796839950) (lf 1990885) (lf 1990885)) (node (lf 140204578889919) (lf 134152230699056) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 1116979577059786780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436383245) (lf 950362887816708152) (lf 5436383245) (lf 5436383245)) (node (lf 1941613) (lf 828753601639153702) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 3416479) (lf 5301854223) (lf 5301854223)) (node (lf 101716973740197) (lf 9150485867354883948574) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 792721504474628104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 7674611236765148987428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10478020865789331144716) (lf 1116999920575774750) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004373065121946) (lf 8855365006862502707272) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810525) (lf 9002776796880513089548) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 8560118005998136262698) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15637717129) (lf 123155906297886) (lf 15637717129) (lf 15637717129)) (node (lf 7121298999747529801888) (lf 14161133582) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852630117) (lf 747685509006147604) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 129754318340146) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 7449436175) (lf 1008911876090232860) (lf 7449436175) (lf 7449436175)) (node (lf 114912858300559) (lf 1098994320172548156) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399415980) (lf 801737501433020464) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7748434236364146507923) (lf 11543085091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 9372026940224896368670) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777815) (lf 6051171644292049518604) (lf 1777815) (lf 1777815)) (node (lf 66528306159669) (lf 6936804524210208047140) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8191210140627843104918) (lf 1144013272338382900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559221) (lf 9372063005305799114848) (lf 12953559221) (lf 12953559221)) (node (lf 778319) (lf 7231952416195958210572) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 9003074050948594499626) (lf 16980599027) (lf 16980599027))) (node (node (lf 15771984011) (lf 113261777895476) (lf 15771984011) (lf 15771984011)) (node (lf 125908377182341) (lf 122607358967856) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 9002749779680795328532) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 9003074058645175894072) (lf 3490077) (lf 3490077)))) (node (node (node (lf 145140366778374) (lf 3162467) (lf 145140366778374) (lf 145140366778374)) (node (lf 16174817457) (lf 1144030862041055260) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412361) (lf 1071972722945146948) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 11946688562) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546515) (lf 15033172003) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544167936022) (lf 9150449850652492824628) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 15101272277) (lf 747685508469276684) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028021) (lf 130852890460196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 950349690724188172) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764496) (lf 9003074034455920082956) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067245757) (lf 101166881374256) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33538393350157) (lf 116561655005256) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259986953) (lf 14966620196) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 8707664924895688933396) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260715) (lf 114362363281476) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 139653010145376) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 1062965522348212272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 792723705108496420) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 7822230222052832739358) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728659) (lf 15839518828) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 1071984265401319528) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 972878685320429704) (lf 131954482479132) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685041835) (lf 9150539929242110165056) (lf 12685041835) (lf 12685041835)) (node (lf 1810635) (lf 6272640659568023879692) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 129753513033766) (lf 16712130791) (lf 16712130791))) (node (node (lf 15637733541) (lf 14227767324) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047669808) (lf 1004399483456716814) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892547) (lf 7010591488410552565774) (lf 1892547) (lf 1892547)) (node (lf 1148555360443547838) (lf 9002839868166017318962) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 7449485355) (lf 900814488306286620) (lf 7449485355) (lf 7449485355)) (node (lf 12249052440094292082700) (lf 1062965522885083192) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389500973) (lf 1062940782262845478) (lf 8389500973) (lf 8389500973))) (node (node (lf 927828394254614662) (lf 3359103) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995733) (lf 9150512888952648220702) (lf 103915996995733) (lf 103915996995733)) (node (lf 729159) (lf 6789167505832317108232) (lf 729159) (lf 729159)) (node (lf 1085497268139327664) (lf 6789194542823244169252) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85837127663780156267462668) (lf 1008900880973791267) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977645) (lf 8855392031758801862734) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321693) (lf 6936768482219049484300) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933496) (lf 103365502009386) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637880969) (lf 139648580960286) (lf 15637880969) (lf 15637880969)) (node (lf 869298094524989600) (lf 1004399483859370004) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7852564517) (lf 828750302298963988) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 7231970454783723536440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 7449600015) (lf 954873077803057180) (lf 7449600015) (lf 7449600015)) (node (lf 113813078204559) (lf 14966816828) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 882802294725836848) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925139) (lf 12080144436) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023647) (lf 8707502790911056789516) (lf 2023647) (lf 2023647)) (node (lf 66528305913909) (lf 101166076067876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12953329823) (lf 1008913531800387648) (lf 12953329823) (lf 12953329823)) (node (lf 16980091061) (lf 9372081032898448162936) (lf 16980091061) (lf 16980091061)) (node (lf 1827023) (lf 101164465455116) (lf 1827023) (lf 1827023)) (node (lf 17114816747) (lf 6789203556619568693296) (lf 17114816747) (lf 17114816747))) (node (node (lf 33538393350187) (lf 136351522422836) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670170696942895236) (lf 1826976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 8707628896098669903892) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 104466221613116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490004103) (lf 3342691) (lf 13490004103) (lf 13490004103)) (node (lf 7717953587) (lf 1144037459110920220) (lf 7717953587) (lf 7717953587)) (node (lf 7584096337) (lf 1062965524495695952) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796814) (lf 1044936279357980728) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416376981) (lf 16107044899) (lf 12416376981) (lf 12416376981)) (node (lf 8120705081) (lf 9371846808334429126708) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 828750301762093068) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461525) (lf 93469628776486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348927598900822020) (lf 1117015865977405536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341855) (lf 846753701330124812) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976446263456) (lf 7010429358823966933006) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054703836) (lf 103365904662576) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 59927477723173) (lf 138551887888456) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 950360687585460262) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 7674674278363839266836) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211569) (lf 134153572876356) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 138555109113976) (lf 130304812884133) (lf 130304812884133)) (node (lf 647243) (lf 950362887414054962) (lf 647243) (lf 647243)) (node (lf 16846266603) (lf 882795697656070180) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 16376291444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 15839002732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404098780955983101962) (lf 878296495940796446) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16845873323) (lf 9150593972437638709312) (lf 16845873323) (lf 16845873323)) (node (lf 2056415) (lf 6494019602851450667020) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 6936768498711723900970) (lf 2039929) (lf 2039929))) (node (node (lf 12416508041) (lf 16912449564) (lf 12416508041) (lf 12416508041)) (node (lf 106115691421857) (lf 1004403881503293454) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990851) (lf 8707718964792682594318) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 104465550524466) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 4228259855) (lf 1080958476085461020) (lf 4228259855) (lf 4228259855)) (node (lf 1695823) (lf 14966784056) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 801734202898137130) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394254614662) (lf 3473791) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 9150539910550412492830) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 101164197019656) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 9002803831672416895012) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399830) (lf 1135014320024813612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311917) (lf 9298167936022699835476) (lf 68723839311917) (lf 68723839311917)) (node (lf 1024093) (lf 9002803818478277361676) (lf 1024093) (lf 1024093)) (node (lf 1121530463204868280) (lf 107763548586026) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1044936279761125512) (lf 116559775957036) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1614019) (lf 950367283447365652) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 10738630676) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 104465953177656) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 1144024264971190300) (lf 4362477613) (lf 4362477613)) (node (lf 8191291231262545068174) (lf 1071979319612260414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 1098975076840013872) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295408773) (lf 12885450816) (lf 14295408773) (lf 14295408773)) (node (lf 4228325427) (lf 9371756731943835041836) (lf 4228325427) (lf 4228325427)) (node (lf 9076798002143725928598) (lf 6493920523659648335884) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 104464611000356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 123158188531870) (lf 1144021520621748288) (lf 123158188531870) (lf 123158188531870)) (node (lf 139101174472877) (lf 1004399483054063624) (lf 139101174472877) (lf 139101174472877)) (node (lf 12986944728738600517712) (lf 103363488743436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 8707664940288851722288) (lf 2072701) (lf 2072701))) (node (node (lf 24741897609229) (lf 113262583201856) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181639) (lf 950362886474530852) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 6936768486617095995412) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 127555966140476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 1135043453861691420) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353743) (lf 14966980688) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 882808891795603516) (lf 1974385) (lf 1974385))) (node (node (lf 12416458901) (lf 16644595832) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184565) (lf 8855446060660679245876) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777865) (lf 1044923083876270092) (lf 1777865) (lf 1777865)) (node (lf 9298276040563618513108) (lf 8560090982201348735014) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15369347237) (lf 1135039060579942512) (lf 15369347237) (lf 15369347237)) (node (lf 140200686117023) (lf 950367282910494732) (lf 140200686117023) (lf 140200686117023)) (node (lf 876647) (lf 765699907113009166) (lf 876647) (lf 876647)) (node (lf 9335178535360133824700) (lf 8707746005082144538672) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103915728511147) (lf 131955220676686) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135754527527676485861384) (lf 1044951123167608870) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 9002857866071852417044) (lf 15638257865) (lf 15638257865)) (node (lf 3162419) (lf 134154378182736) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p35280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133c8b051638c761d443bb51618ab645828a8c74322a2404a8b0c37b203944b62a484b090d3206441088b910d61f4c434912d027d457e1b885510cb2098c1ca881911721f4c45b813f09861e2a84ac49121291f7641287dca2bb0dd43c3515b8a561dea8acc2a71d99455e3eb82e91017228440551558c6240128a9c7170e26168a8a8c32b220542fe85f813ea29f22bc4568768a29b1d0c1a090fca297151c8a4c7530ef5451e40c8821117221ac3e98869027e141c2b150fd86d643f488450bba17622da8a2c66d08b9450e2ac837f029e14ac3cb511fa23e1f4a8a0c4550ced1d563ab87550b4544fe24a87550d8d44f63ed9119072944ee2ac875907021e7289cc49109613956739838d1ca944de24884aca26b21ac43451338a7a42d2898c0f107c6137a897c5470ef5434630090d0a25b12ec2b1512b8dc61bcc2d1512984c60e5a893c7150ab21b7c375874d224d1f2e24787caa24f1e54892c6650cd2168a891c54d202a218445c87d3202544862808112a1bb154486e511f9172218286ec56310c222e43e988b721b943e62a890f8a1bf150c86f51018aaa440288ed0150726446e434911990d6208288bc0d105a5445627e860b0e794386870884aa2272184888c8b9116d443e30586b6a21b0d0485b510b8e8644262a8871106d61e1a883c0d321d144164309014a207154438883770f0d437e1b890dea20313cc2a28572a1ff1e1c87ec8b7117220641c950fb8cb21e2287cc535216e439445684b9115e218c2b150f78e220dac87250f58e22439286ac55521a943ce1318394a1e30f7c20c50ef915e22b2876c8b1109a1282875c863202920c6428886b11661d9a1ffc3ff109622bc418484d91422132874c53d21cf123c27184a10be64052872c5510e8642dc3c390e3915a438645788baa1bf15443a190b7115a22bc3ea88bb21bb04fc2618786a1b71f4c45c88610ac543663ac871521af15641be8796a1ab13e486447cb8942213445087cb0265434e2e98794a0731d9c2b190391159434638a85590bea168c3ab86650f29433e31285a2a19b1b7c37585a2a19721ac3ed47c9915e1f22864c5470ae5431e26e8738a18b1c9c861c86910d6228a860c369204242fe1c990bd8fa642ee45c8818a173156438a8796a16f1d0c3b350b5823a408409990b38fa622e43e350b181d64072857c129084b109429650ad8e2a1bd4855c4f30e7105d601b8174a153022c32945e18bc6178426f50a78c5219d2852c0410151428e04580a0a1431f043ef509f8b9212ac384509d8b761932442c8850fc141ee2ec907aa1371dcc2e186508157170c3bd40a7814e002405550638bbe18a4831818ea133137408a48898b921c022b6c4cb099a15b2409c8891025425e2e98674a12b1514258509389fa184439d509181220742847c007016920b642f882ca11b1dcc1b1508b8ba217ba841c68121051e063408780a1130eec24d83c8a10f04b4840508582c216dc1538172a107185c31c508180fe027a83fc4f109bd410e02484ab01c51cfe02490428e6f1cdc266873e90f7226443d507d8252049c010507b80ba063a3dcc8a90f711e7e3cf8004a0f301740e88593031d41de093832ca0eb171c325414b829602d244bc5cf11031a1c2f5482b912a22a443c47ff82ce011c16581888f83229c3ff47a98f52225a3c0c6170b9e18e42c48881114e21ba3bcc7790a321e021ecc3bf07b11e96060882b0f4a1f0406a488591521fda3d5c7ab110941ce2c487ab10ed41c61e0805f08b617741f4506f8c9241b630f86210a5941ae0b385cb0d8206240058280a0d31b0438050678c460742401c7a5100541961df804b0b9a0f523e1c3bf009617341eb47a98f521f0a3f5c8a70fd5418e00881d08f7f217c3df487391061f8e44c87e28f471e8c43985888ca718a40e8464f8c9e1634329506191721f4a82fc5c50eed02f626287d71142216205dc0bb002202f282ec6c1057a1c1282dd05b08ea11a44ff505b93e611b44f6505993ae282c36c8a1e997f32fc1fa8ff6a0af400c8028681200d415630981a90b7608b2829c0970a59333636085bd0dfd32fe65f8721199941462ef861d0cf9413e1cb904d913e228440e456d8aaa15b43ca852908b920d64478834a097155424884ef09bd41262aa84f90ae540be2ab902ea08f022c10080a0a08b18a433b475b8eba1d6c2d1441ba04e05540918020882b106c2658414a0870efc25585c907b1189631386250a59410627f8114a07f13fc08b45f390c617c6457884a8af317cc2bc85f0a07b213445087caa0771f2481cc8af10c540de20f84369caf108c2324e1f9c3e069472b503599da069467948458ab2137c3c7852c8f5b1eb4422502d89ee155423d902d0a2e15ba818c4f708f60f7c8169031083210842e9860f0ce940ce18080e1022912f626184bd0f0d40c62aa847b205f0f7c231502d87be155423d845ea0571d643cc467b8ea61dfa33cc67b0b2619e2814c78706571f6c43588c0823318ac296410f8232133c0874329865614ac194502781de04840aa50258cde02e2811c5bd0c2540862a9811d2031407e31f86470b454076092814ea0371364266807b082d40661b49012a02f0c0408a50158a9a138c2988562a027039c09f501181120234296500f8b3a16340238188a01b032c140500b82c205d2804c0410145) (ReplayFast.packedGroup 6 0x48ba44ac47d228905d62dc8174911f150c88648878a9a45f243fc55b226121d60b5907890e3169c841486f82d6418a435c4f5206505062a981408acf15342b3427982ca09e20e4c16303910f261dd83c882e705840b9417982c205e2222c54f0889128624784a0893b123c24e45658a9a15923c3c5510f0d05162a98144827b154c09e41438aa6050a3c4c5510f111e162a887848f1b15443c6444b8a9e112a224c54f0891110e2a78442888f153c223417782c205da0b8c16102e11f3e43587ce800b226400247b391321eca42bc8a910ad217e4548894905322a441447e191521f8241dc88f1075131645084c490bb228444f47c5915e1f1241cc8af1071144e45c85128fe322e43f84817902e21fa417c817105d047e42f811e8f6b217c3da4589914e16223cfc8a70f3d216e45388868b1321bc2c4485990ea162242bc8710b11144e42d85128f8b217428944c590b213123d0c8570989047e3e2811e800b1e84002455f8a9a157a91fc0e7027f154c09f45618a9a158291ec0eb029d1e2e2a8878aa033154c80c51cb8a92472a869c55921a543262ac90c8a0f705a483d509182d64242854c16b215141762e5905ca0d70af4835523b8bbe4112815c5592055395e2ab8e568313059c0c443d1877e0f421ebc3bf07ad1b1e24a86c6819f125c067418f82d2063a2bac5550ae915ce2aa85728ae315542b8456f8aaa15ba25ac491096912be24884ae8967124425944278786109a1e9c3bf07a50f561df83d488bf155c22f45778aaa15da1f4c3c107d107460b581d088c3155c230445d8aae1172231c55708c511962ab84648f3b15643ce47958ab21e523ccc5590f310a060b68280a01b05b480641538ab6054a0a6c55b0299053e2ad814e82a3156c0a847978ab21e5a3cdc5590f3548e63a690b8a27f1c6489f50278ab6409a8b3c7390e6e4734389916682ab156c0aa523787c2137a91ac4fd0c161cd28cbd1970e4d472e24886f72395434e38d90d2a4671bdc37291248c7718ec8ca52318aae0f7c26f522f85460aac76750ed8db243b2916c55509fa12042bb52278db2489a41ec8b310d620f2876c48f0a860d1c876484b90a222ca2b1c4e50a9a158c43188af10964662876c76701a643b2915c715060a48a639c873d0dc64342913c543068e47ca912c54d0ac5488e08e917ea4431c3c393521f86f240a290ec1590225486e3188762a43304748a850b18aaa0564858521786ea45ea90ac4790d2d484e85d8396a4230344089520fa1760e42905c819072947a63a8874f0b4520ce4508832a23347a439b48258c82482a3edc7db22320e3a3e8c8250fa1483619a877aa41718ec2d152098a8e463a903c2c5059e044a902c729113622de45c8551116e1e1a901c5552191200644c8800a1f7154487d50dda1ba12ec25c9028a4031bbc8ffc3050e6d45c627a9170a3fb026c21d449f891e127a256c4ad079619328d4c553235147ee3e4881aa3f318748ca51f7821210628fac0d1225b13cc89647cb8a7a1f2a8f9c0d30f95436e29b811d21b547c638a8738a1b7154c86d9018a3df034c09951ed852e0a4409947a7800a217c3d351eb90c21f4e45c87d3204145c637d91708ca705ac32944b18922152425851e98d361de2809c55306ee404a8f3c48f01a212828f0c537023a154c8f091e590c2478e45c87d322ff154c8bf51e189d6158a8a2c3df228921464358850907f22e441f51df8ea60d5c377877aa0cf05ac83351dd8a8e468e2aa81592345476e888888aa3b31cd489f90d0a3af14442828132a25b124489651d5897612e417651d3891e139c06986d70a7a12828e8c86d239f208c1cc51b98a9a45f488d91b8911b223c44650c7899e431a8e6c7170bea1cd28c9c54d2325472e1e584aca3930cb4197816d0ab204941c080eb02aa02440e88629205521de18286ef0ef221dc39c512d8dda44b28b8c4910a9245c243bc6410c76454a3fac8250fe903162c480c510ee205c40351c788fa40ba8c9d19322f91fce44787f2a17f154c85f51c5892245c28d9c70d0e860dbc87f48ad8e4e46cc45651c3a1de206a814c551205147068cf8726a1ff154487f51bf8d921dea8dec6e50b45431627590150dae43128ddc36f22f546e617c91b786720e4a8bdc54d0a6a1d0c8bd51b581a614f436b87caa36722bc44e51b18f9e21ac4595029a05204fa8d7c4f5022546262ac9188a35b146428d832ca357123c36884a0a35304fc85e8396a34f15548d151a588aa02ea8d1c4fb0ae5468685d8394a33f17c444e519d8dae1c9a8cdc70d21c940e62a684eb0a6a40e28ccc48f078e1272404c8b91011465e888889a90ab22e442a84c4a32b1c6438d85a2901f203c1a65193a2360e5a8c8c511220512c627a84b0a31f155424084f70add46361468e1a90472094411518b917e210e4478842a3131d343cb51878df615243bd518586ce0e4a8c1c11d2303154c8c051518aa60ddc8a851818a6e158c43088b90fa645fe1b99012a2fb13ac29b8562a2f71e1c8898562a2f3156c858517781d640728bac0eb22c145ce2d4858910ee205c403823d018b0b9c17680c504f140762ad8381203945c607084b0a2df13b42f48728a2db15441bc90fa8abf13a423c855ea2d712542964bd38cf22f4a8b4c7432205459e30091630b4545261a99148a2bb1544388915ca2cb)) (q (ReplayFast.packedGroup 6 0x1dec9a4877c81df03c4077437f86fe15cc26684cf22850dfe28d851906fe4acc1bf8796a7b71b4475153d98c8a1de29ebc3c71d214f562cc864ca4d314e41e39268906320c425053d39ffe3e9c14a8ee6a7a31f8c3dd53cf8c6e1da29e6c6d30da22be29e5c645045d4f169e293cd27963c7c0fa8d1ea79b07540f581e91a494f2e0ee81df1a6d4f169e28eb91a0e078c75353c5a78a34140f78eaca79307540f681e91e694f1e0ee81e11ee94f160ec81d71a194f0e02393c18b9606229dfc645044d4ef602483d8a777141491251138f16103688985608807103420184de8baf175c2ea84dea77314c4250537d8b7a4df29d1c1dd03d23c9a8acd3a3277245647ce53b985220a5476e53a39de24e8c7f2538da71a15829dbc5c7044206229cec70d2739470636b853923814ed642590b6a7671b5c4ec53b18da6465e3a191970f0d4ebe39390c30ac14eb6361900ca75722c43b553a988fe15d29d3c20f20cd4e96283850520514e8e1468fb2a74309a4117539f839a168a9cec4e70da214ec8e0539b89ee15ca9ccc3df08fa106281dc53709d640ea9cbc36901ce229c1c95395a6d610429c9c7970f321c6497d912527231be43bc538f8f9204d29c6c8b710c117ce2f991d2a717447c9b0538986f60ec29c3c5d9031d487e08e921ea70b404c86588c106ee1c44925526b89ca49aa9c1d0ef0ecd4e0690c8a8ea6ff02440104875812221d29bec5bb0ef14dee2e78588a6f31d0c87650758c4641d29bbc5170add4dd60c581c0a6e7022c0e85371a02a4dbe94c8860a6db1aa439b536b807e0f629b4c3c30a594d9e17d81c0a6cb0d941d85363a26a40529b0c5310ac14d7e88f9014a6bb0cac3c5535b8c0e1cda90bc711242d4d662e98754a2bb1d0c8ae535789ba05529aac5d30b7a168a9a9c7550f294d46315809703a12036406880b2196464645e9190a69f010c0c4534d8e1a1c9a9a5c5ff0c12168a9a4c5c30e094d1e2e193458c3a168a9a1c75906594d06308873ca67f20bc3f4533d8ce219bc2d1533ba27244dc3bb80df21054cbe3ca87970caa0d949978448a6730084091c12301620532809c11d20254cde08e813ea66b0fa426f5269893a49a421e50378a7240dc934849ca66712748cfd19f0e454cc61e38cfaa65f211c3ee8140a65b039c8b48711098a22f2995c54723bd4ca62de9023264f165438053258b920f42991c60f09021062990c7dd11494c7e980903ba076489298ec8a3263744d491253198d7e1c0298bc64107a94bbe2a486ed25dd4c5642e8726a627034408a531188ce4c3e26c8418a61b0f7c22e530b80e603b4088530990ca4c1e42e930585ea488292fc7c921de497a981c50d08754c0608e8132a5ff44d42b252fd80e603b496852fb8c8218ea97cc41f0a254bde02283d2a5eb140418692eb25e7137408952f18c1a4802977c501061a459a976c3dd23e54bae280860d25d30c3439e48918a62138c23983c711214b9e306830d0e6d49be93784a0a5cb01740c74e798e4239e2971c75306ae1dfa914c71524514b8688f8560a5bf1d3496ec7150f294b6e1e3849ea5b3132c26d8114a5af1c4493152d5a59a4b42969c6070b454b46280830d02291c261ee8708a59f17341ec52cd81d6057a666c2d3199a0b72965c4dd022d4b264218866a58f03ac08b52c588d647ca961c18100414b061ef8488a57f187432650e789de439a95ec4f7090215da95dc3c50d9244da95cc60d0e6d4ade2e9867687ff0f1c29c83ff093d47068e084a0a56b01141ea52b389ba053a958c6110c0e0f52957c381255b1d643cb52ab8f2e1e541b286550286111c954c8430fb14a9e3a9852ca3cf1b248f352a589861c9a951c3810f2d4a862a3856ea53f15043e488390262143c21b529da3a61b5c8e0529b8a221e1a94cd061222246468c89012a52f1b2489c52958842199c22e52938e861c343c247a1891e106420a83db078a1e842f8849ca5230244329527b86ee49ec881528f8e1a1e1a946c6610f154a2e3128459084d4a268e691e90ef54a1e1e39270a50b1c348bd528387ba1112940c5eb10af215c43c527f807e0f4a93ec087015149ee46090cb028549e627c856ea4ef063c0de5275824a0552939c7430ec549c629886d1202a17cc24e413d90c2418409e526f8be2218c912526da316110a935c3c7093e10d4934c83b109d499e224918b0f11224624f85f110c615823d6c7ad1121497692e879c81df03bc01052658e1a498e3a18786a4c304940a6525fa3ae1d9a92ec655089145f627e861122fa105a92dc5e70e7549662e483d4a4af151c2ba47098cb61122381c7090b1e1c0a92ac4f90aed2216805888504cd494e2b085f30941494607780cea49f177c0c7524d8e9a1e6242cc7a710b1492e32c878aa49316fc1ea5241a4821c8a923c54509de15ba90fc70d0e86487a922c41f0889490e02585cd0311490625f83faa46719b4917c74d0f2948ae9198794a3e7107c221517d89b21cea8b6c04907a9451e32c83750f1545163a1916ca26316fc1e8510d87be1042873c5450ae5437e01f90838b8a0f5283cc03b007e12ba02cc05909bd418e06884b2a06711b431888b9886a110c41f8836895b124425648af8a0248aa454c53d23e5229e2a6914690d3153443447a585161e9220dc55b0835228629890e6913f0d0486f48998552) (q (ReplayFast.packedGroup 6 0x2eac11f8c5f16ba099c33f868b0d1a321c63c840f09152d762ac855b070a0e0a5adc08b0aae156ca4d8b9b16ba08ec05d8b5a9737526c60c8c09047608e45d28321173615642ad82e107060bf45cf4c198aae156c205c055017d05ce0b9840b0b66312a608cc1104ad102e0b0817502e205cc84280330b5a16cc2054c118aae156c12180bb1761303e2ab855b01752fce2d686870b9e50040b94bd38d0e2e5e2e785ec96cf12ac9de440b8816320a12bcc1d04ae08045c44257983a095c63285570ab2156c5b3826d074a02ec5e98c0f049e2ec25b3c5590ab60e0a12bc17b0a42147c1b2832f16ce15642ad837506e60d9c55582fb18220b8c5f9949729362e5c12b8c1896cf080c10085590ab60dd41b9836727422aaa205cb671786324c63684ab0815528e2ab85590d3619e2a50c17b17dd526e2ab85590c52526aa4fc5570ab218a42e9867ca6c3138c9b0549d8e22138c8bd549b8bbe19f25f8c23b17e152660178170a92f155c2ad809100ba02faa4ac5010e790b9e14d829f1db50b9617384c305c9524e014900aa923188c1019090a91f173c2d694012861450630e85df0d3a4502a18c02f20153e4e20490649bd33e4c6f482a51d853e4e147828d1b8d3b463308788888f196c2388446966b13ac2748b349d8f137492787949bef1b041404dcb9b9637dc76882931f2537b601c94309b97372c6f6829f1d8d372e14382891b955236a46829f05123b22a46ced305263e52597c46b08e62cbaa45c61d0c9152266df8e27053e39f2a43ce091dce0a7c7e5548589e615243769136a90719ac1f2845c8817102c2df803f07ad49a62729268a90316ec2e18734a8ff03240478020a83313a4a0c547d89d2159a3c0c5a70f0151ee02e9422a8f312dc2608561223e04fa221d4710f0a12e425f85612592110aa38c8bf1182210c89a8443096e1582a2fc4e908f24e328c4cd371d7207e47ba51438c0e1cea74dc03f0b7e102c1ea4e978c46171c104864c9cbb3a6c72e868b1d2d02a610380430151243648b85e912193bae8c4871924720d4ca2f877928e23bac2c8874d0efa1524382859b003a51848a1545fa8e23bac2cd859106a6517c326826928b551de4468866a8eb15241ec5473801a006c050547182d60d4c0b68328a8df17142e487789dd70d4c775945aa8db51b47bb8ec103ea3502a36d46d1dba07ac6af546d83d207bc68a508f8116423c051541b8016028a9eec66d26fb121435b4eeb84d23baa8a1c1d1281d3bae77593dd06a64df4a079142a6fb1d341a9946c9dd73bac9ee874d23120d4c9be858d0e32506c0e88019060e0a041d986f903060b74a35c0fd037d515ea2b8eb31a6207d479b5457a8ae078c0ee8d14a8af515c76e53dd86a646243a6879927ba46528fcd46b23f234940f08d0ca3f3079c8fc546b9ab63b640ef8f34a8cf519c0f181f51d61519e69681dd1a213bae1a9874d0f323bac9eec61d0c52503c3be4eeb86a6462438d87190e9a4654775901f0efa1de428d86f927b93bae3a69189099a3bac3cc835328ce21bca1183070336001c009946b28db1be4a07877aa8d7462426e84cd28d3038c08a546786a6516a0a3c147011e02d2a32c01d001e02a2a31d1ad0ef9518617d82690761494e2719252a8bf0d4ca2ec26f28b70c1c1d8545982ae053a9c5c4e32715515e6af81df1e6d51560ae9202a3f307e4756514386a64624266874d0f3248e48a1877d1dd647e29c7d38f0fa950fe30e85c7287e062282fcf631ede0a2c14482871f1e379c9e18ec09dd7152437b905f226d344e6898eeb03e63afaa29c2951c2151467608d1503e63bb2a27ce9f03ce3932a26c2871c4d512e03c944980e60082a23c537023a478e98091e30f8d3aa675494471ebe0754764544783b6078475a54458032038a754cf2b1e3607b47545443a022501c0504f979f2e510c76582a31b89510e150829f1be13e5e7cb8de905563b0a8dac4e72369510602080e2a87f00340079194a5cb150404e81368273177c972412f825e141c09c543d89d64892a1dc5490c821bdc3bb5439888e140c2b053998c1e4e62a1bc53308ee1582a1ac0b301620082a19c0452863021c051542f8116028a42bc8570bd950b60b48167037950ae3878a9ca853011c02584aea84f165c2cd8676a84b163433b5423831e1c6c2ef879ca84302bc0a153a581ce1c3c2758377274a507e9b79224a4571df4915877a95bb18c431a8adca83b13c49cc541b86520cb409481d0a83314d42b0541782da05ac19454158d82504e2e18700a823407c3be540f8a32146c197535d86ee4d74809540d800e028aa05c5e1031d50262788418a4db0dd4936540780820114257526d8cc20f7420f926d0f1948ae3a692fb245550162dd81bca76f010c9db5403810e02e286bc75921ad50062f693ff902e1fa29fec11d27f7479480a535f81ce04741bb935f027d05460928150a7f3418491144db899e136c20b53f78b92105a9fac6d71d454fce2cc8704a7e31c448bd53ef8db22282937c53124dd494614882e88243048492853ed89c614dc3ea90610f9217c44308131093e10bc2b053eb8bda4fa603593e78f6a21f29f2c45509114f8e01c80a2a7c311ac9efc41f088d4f760c7801305020cb294ec4e725394d26322877ca62b4c543eb532389ee4c8a959c1270501450e8c4874d0e32) (ReplayFast.packedGroup 6 0x5ac11244398872140c21e55479eca0a3c7ab5023838606e42ec9022aa8355042e2852d0eba1922924c407249155162e687feaa87032c1588280a357139c8d555418b8a1884324553f8c461922a9ec5930c9154ee13683b680ef0f8c03b8416aa7316342cc8700aa6f54b4a0954b38e8652caa9ac58d0b321bfaa99c2150c9d54160dd9505038554c62e4804507b152cea599264aa5f132429655098d825422a96c58f0b321922a38c41f08d61984a38878aaa5711ac2b353b185ea4ec2a94c5c70311549e0e5832eaa4b18dc1a28764a7631c349d8552386e63692a90c5c30dfd46463eb9190aa3f3cdc79381e91d650e8e1d18e8aaa3b1d343be551b8aae0f7c83f551986fa40aaa8bc8ab222245a2a8ac26d0761544e31e85a2a7bb4f74358551186fa0ecaa87d4df1e8d543623589faa6071df43179302aa170df41d853bd88d62c52960c41725821052214c5c5277901c687785f10a7e139c368849d085201c2a84c5cb0e01541e230846507be1232214c4290ec5541602b818ea7e716349f9550382ce0b4aa80c47313e512b627884aca9ff18bc364877ea9fb223440f54fb86760e4c85f881b0a2243bca7cc33b0da61d9a8e1c39123861d925d8c2630e1a19641b78bb0a9ef196c9ef54f5a3860e52a79c007001202d2a78c4f708f643c2a77d2a9088953b61b890bf0a2243faa75c7692607141498148b78e1a0dc41cb91a91032144445b54e98da6539e3188764a9cb3af49e38f22a9c7538c36986d115d9538e57886d71631538660b8c810d0e3232a6fcf310e423d3aa6ec3c10926137aa6dc6350d292986234847314c153667c386a71f15535e7e28fd10866355a067c27b019d3dfe69f849b19bd3c8679081f303b23cf2790cf7f03ce3c82067c0e9019d4bce26692f2a33b106420985bf07b1244627f807b0221243e273919c8f8b11dc23689fc80e3123c29c87c480df243c4888020800301bc00080708e4b1c9425c872aa9ab1c3429f86d306764392499c6570f16462c9ef4931926224cc01051dba3b61a52a69c07b29a30c0408754cf8e1a0dc487254cd8e320a02a65c4f708f615c2a4dc6310c6e2a3296dc53925b54a1e2749286a4f7039c93d43ff89ca0ffaa30c309293544ce3119132a21b0bec886435b86b651828a3c711228d494e2989252965f11dc59742e785460b9a9e3c1d5278d49c62719270a60314dc980489f823a227a7dbc5591f6d53261ae94b487af17241eb545981d65162763c0611d8d02a604580a8912b13e48f846c58ab222520bac16102e91b0e36185990b2a19dc362879ca2c303ac8b04c8389de320aa2ac4fb28a90dfe0ad837ea7870b449e154c78a8e49e28e5c4f1239553161ab9186a98709f489f54c185ee4302a5fc4e721d94c7e069931ea1bb1d0c1b890dca97b44f40a054bb82ba439a8b0c15722c152e638d87190eaa44943cc507f892241fa945c52d01264a2a456c70d115a42da45cc41f117140ce20f853f206552de16e82d30d821bfa876d2270a2243b298fc53109c64c7a7dbc4930782140438a84de9cab39541c383891ca135367dc8d4d08663edaa5ac6ef0ef124fe49d893f0c6a25fa4a2d4b5128a1b444a654b58dae1b4c4b748318db220c249dc6310c6e24eaa59c8bb21de1d8aa58c8bb21de42daa57c4ef0a8a44daa56c35b076d52ae1df859f0b2213d4257913701c21c02a54cf971bf60a1c6e754a78cea1192295c52b0ef952961df83c109fe105aa51c4db207d52863c3949f898604faa4dc26f0c1a0702a4bc26f076d50060b791f903ee519a192c3250a594f469d38f3103da3c729d3c1d503c23daa9c5c7d1026d4dbe3a9877c9a6b34d46a981db1a454b4e27984aea3a34e2c09f50c986724322899c2030c9944360bd8269038543260699132a10f36d414a8daca10b1bbc280830523e141461e38954993b259c1e38970992f0d54649c17b05a9323ea4586490c3e1e52643c47d2219320e2a284ae87af12ac1eb4c798bfa4b4a3b6c4e709411d963b285050ed931b627d90c898cb14dca0f4c5f823a4372205c11d0815312e9b7856498331f74461928c982b0114608c5c507b1303e15d832c9817063c0df4c09874a0e0a5f8c16d02d60cc25dbc08b274d2ec61cb90bb0f152eae8e890148fef2f5c1c287f6974b1aec13c4b9f83f2325a5c2cb8502f12e6e3da87e6972b164c3264b938b6e05e406086bb170b1f7c3e08278950729fc5188a75274a2a0a5bec02d210d2dce4c5899d13424e944cc4b6996b205e25afc2bb06612d763f387b500d105ce5ae835502e6026c0e9828302f64e8413482fb044a2da45b98bb116be090c64e4b5f97de52643f387b50fca204c0178c1516fa2db45af4b7d870a0d2c0968bcf01fa2eda5b9d497012230640dc4b6d80a201a25b4d4a3293606ea5aec7f717ad2d6e35d86da96b34f4404f47f78aaa156c0af448b8f7e027a205c74321b905ce1aa817284af2dcc11c8b7c82e7095c608817302f6102c033825d0916526ca4f81bc8917304464e440b84ba102a0b9cc1104ae09740bd81730817089c60785570ab2102c828848b172a08c45c9448b846a2fc2205cc0b046a2eaa0b9cc1104ae05cc1078b8516b2155c2ac855b20a22dcc11d8b6d0122102a0b9cc1104ae0974a50817b03a60a0c2ab8555045e022c0b987e10fee2d6c5b48c8f1832)))) (q (q (ReplayFast.packedGroup 6 0x183c26d45f78c0617da26dc4ff09b60452b27c17b05a517de2fb85a2ac9b11c44fd536989264da2b25c1e31e4d592612f8394ac8f03f40e05643ac862772b22ceb31dda079c68a564388f2279265fccbf2005590629a90b6ac7f1254382550382da540ab1ec9e922e22782b1dc075208158e6298849cac6f01ec820426d84da542ab1ac0af140558ce4148878a2d7168c3ad916aa8731f64830884310c250e28f2c11d0a6e47942b0519fa33e1282aecc3012bb158c617a962f8e1e4a72b16c11d01ce0ddc7dd562b86864b922f9c5f32029470627380d305ea4702a38c53328e14b2623593df25921582b14d13f22494b2e26692caa30313ac8c0562789d63192b12c3612aa1588e0968438ac431d34a1d94b8ac3f44e425a84f120c952e6a5c87968feb096c3fa886cac3b0784721531d8e1e0bdc98e561ba1fe58241c956198196585e02380e287af01241eb561584ca0e52b09c1f91cb5577623c8566a643226caee88a2901f1f04407531da0424c848b752158bd24852257c4af24b244e2962c3dd28fa218441f92c4a6374c6c41052058e1a48143948505263948163869204819f035c067560d89d65832b08c0e72c1f0da40a1404d89fe037c026560d90322084aeed111226a5772b05c301037d582640d87c923ad581e17b8bb08df71bec84a56058d924252b01c2632bad5806a3783d8abff04749fa55cd866e5732afec36d225157ee19e95d4abf30de40a0484b9096474aafbc60f0f4157d63ca94c3224957ce1a394e8abe317142e19136abdf13ac8f29592abdb1b4c98247ad87ba02bc3d655eb8caa4bb28d8c543069218dcaea91b10ed157a62c9864aabcf579c45150e1a4ca43848d555e7a26a5712418c53b106157963178d3503ce07cc78e55cb868a572aaf1c6d1106947ee1ca91fb026939ce1c18e72abc300a40bb55df941a0f1c4fb55dda7764a3a067c127019d576e1318a1aabb301e406e810eabaf0da407391a89127162444955d58a82027409a55d3a3d6221a522ca45072557462d68178ab9f0e0c74647cb8f960bdc1808e7c8afb09e42be81788f5b196c3d655cd84ca0e62ae5c6330ec9572602e80b4ab13501c05143cd886a56243b1404d879a41e4a0394290099571e131913da27a04fa9d4d3a90cda11fc28b851908ba13643ca54eb8f9a1f4441d88b529d54bb623492ecab8b13acac951ab8a7646aaae1c86921e5570613189d4ab7f41341c955938a6a48929d7c4eb275d1eb634b87ad08914fd61b682632351473e8e788a4a54b141c85f4a4b89764a92522d3f5217d114622884de911312bc44491388f97564cadf87cb148e292c29f84eb14891f2e87387caab7f56ec52555b78a7e1da42868434ab27292cab9c36d29f70cec36982f929f60e4c9fac81d0976564a525d3f509d614cc912886120c255cc8108a4aaae74fd429984eb244a2184404886510ba0be4275870f2b6d4fd63e593f521ce2c0a9fac7cb21ce4fd21fdc5e909da21741fd84bf22dd4fd6adf8a74a7b713ac2998a45a44a218443690611012208c17b95728f971f2c38f870327b656ecae18a44a7b757043e5c71f0e064f6c3e5483588ea20d23e5c71f0e064fd44ec84e70dae1f2a9fad3f51495570e3698ea2ab832bf453695bf86725302adec63114e156ee1a094c0a62b408438782f726291f2e08e80d306721f2aab9c70f06d2039cab9524588d64912adbc36901ce0ba4adb95b989d60bdc9cb55b785221c9aadac3c72b5556ce17a89caa7671b449d948358a720f1c2f48834ab630c04aa855af867653a2ad6c17b045d56ae273853909390f8e07683e2ab530f2c20853cd80f64e6259fcb3f279a2c0a45bc0e7116d4fde27f807b060205ec96c94b705ba33349fb55a78b8a0f4241ac4ed106911160578444ab4b14fc19f93ce9f3f3e7c70182931dbd2cfe14193cd0dae2cfaad1c6c9209d568637c86e70b45567e2109194ab3b11fc923533389ce4ccaacdc26529b556662f386c90e45490627b847b0add47f611382250c5e47f2427c25f072120d624e884f0be220d444e9240a09f413c39355978c56109aacac37124c9564e42e92a4a12b13bc84a559189ee0f7c23d8412ab1f18bc3b2558da552277a9cac2711f154aee23d83df09ee4e54a78472b8f721ec21fdc85d10661cac95d83faa75319b423f93a90ada15baac5d1250f2956261e286c9295d561e1e28434ab0b075476e55838e1e0bdc393558185ee039c85f557f85ba170ca5b557d8da21d9aabdc53f067e18dcabcc393217e453e40d8511229d55de1c1832eaaeb0de4932557382860bb411d8396aae31bdc89c54fb8a7e53eaab7c6f70c8e1dfaab6c5e908ea1a5a993c74d26914aa623680af29ed3eee23680af028a4aa4a7b4f918b164c9a767cfbb054a3b526f4cde91d9e3e441498df4aad7063c1f285df08c954f62c5953ca9bb165c2cf871d29b955a62eb8612aacf06e483d81c2a94f165c1e0859b0786529aab2c0872ac1558e0c585e700f60702ab0c05501692f2e5f78bcb052630b2aafc30704d20eda967c04b259d55761e983d120ca00fc2df81c2aab71a743ca5559a8de0f42aabc80d06ee0ba2aaac70d2495554e0239528aaa305ec16e554f810e02d2aa6c3e709bd552e277909524b2320a1eac40920f20f52aa4d111228d0f8e1f1907ea7ab163c9ea443d82ce) (ReplayFast.packedGroup 6 0x56ec4cb43db8f1a21043ac8a0d2cde26b427c8715255a59fc1b2865501ce571c504866d13f602bc20f96b525561f642338469108627bc225860b222a0f6c8fb55c7acde26b407382632ab7265c5bbc11d068244f23c6c841141a59bc4d687cb14161c54956967f132e0d9408e90210682039c3ec88430f1a571c504478d89f215dc916878d0d3a1a84af548418a8e2ddcb3789ad01ce210450495ff132d2dde17b82f31416477c4e84847aab6531a420d66f16ee26b20a2c5531082211c26287dd028959beb3791dd141959be4cb966f14160bdc2a1834109f603ac0ac96d7141e0dac885874329aa22ec461926113a243bc41195a50ed20e444df862f04ba0d54180817b022e37b411756d994160d048c2c2f723095b5e1c090b0ad9b0bdc894568182b213ecb669680acdf5b4450791dd141a1d0c27c96d7141205642bb92bd08ce11fc4f7966f13f55b5e8ee8a0d2536265cb688a0f06d6477450696d5a5ae22ec87785430c62595ab69c71106d6586ab68c715255d556e3a687152ab6449c3bb55ebabd627ba1c7c367071e42f4b5a56cf8e2a59faaf5d5eb0d6d5b36a3f814ea623140412e853511da23a4308807b038605ec4df8265141222bc50792d721ee2304364913521264c442b256cba1b22784179899706721c5486096c9a55e26b2b63c86d104644a2b62c30d21255b0e1829120a5370d044cb44bd903212f4434911109724a6a2eac77b0e6e1ce42ea91e880eb03b403a903ead833f8476e81e11e6d57ae23f86b12bd627eab5fc5472d7b1914981c75306b21df25bbc9970a8e154c08e84fb0ade119c23f89fb083e4c0c4e883392d7e2ddcb5e56bfad7e0d644df56bf883e48244f783dd132e0474afd84458f8e20fc2225303883e265c08e85532d7d2dde0e9809d2606029c5bb56bf932e151c3a98357269226fc053833d013a2ddc98156bd937e1d4c9a45303813a1504aea87c70f9a144c41d874126055aee4df8997014e0cf4b5cc09d1abd482e1b893bb24151f6e17987db247d4a8e24889bf132e0cf495189ad28cf04741b4923f0faa1f24aea52a38a4a134c9515079a26a221a80bc4d5098e405a7cdd079095d3b6e3798ecb8b761cda73dc7150f352e162bd8583170936e673d8db91d120a8c7384e7b9cf636dc14e8dbc9cf70a6c1548e7a9c4b101c1e84df189f615da400c1d30c99186614982971c4915f63f687e3100215f2153c083054b18640e4428f851e0a947cd82a7051a37c2147d467051e3b6c14b8ec4851f0a3c1548ecaa8cf37146e482911b9d3e6e1528deb052a37fa152c2ab054a0a4c7cd51f9a3f2519c0fd81e51a0900ce2db82ab006605da5cdc02b173601aab5bc5ad02ed5ad6057955781ce050a9a9c66d232a4d4a8c5d18b1da14ee606893b8a9df0154a01547982ba469a499c0af06da0504a3c94ee8f531c44aab46dd88da24ca06ac0c109361aec06a87a90db95aceb59829f05263e62b59cdfd050e37cab58cdbf052639bab57ccc107ea3f6ab56c2bf20195aae2de872d0e015aa62108464ad4f004c00c80b8a7174e2c429413d823a04f42b256a5823a448ab51c3072d452e6e5cd8174ad470d441db56a1860e0edab4fc381024a4ab481584dd25220552b4ec4eb0bd2157c8618722a8ff045c0898055007651faa1dc4970922038a8dec549287646f43bb569b80a25a66012806aa6af169c2e883f70d1217b28c4c009017134368c48d0ca5174a2c9ab5697824a1d6489d9291065d303e1658c0e81e3508ca3d80f102a9471627a91c4ac0b0344b0256378e2e1c4c2d190cd2c6d5a56311861f065d0f9e22e846107ce02d2b49c5010e714b4e38392d30e015a46016812d013d371e6e382971da94626b48918903d207ac6ad5189ad2234f40fa9188ad2307dc0fc81ed1a6d3436b488d0d1a0e07ec8c44d0d83e23432b48cebd1a2207bc76c568f8e9a44bab46c71105d952d61b094b4ad1715243a687769c2338447ea829f1de15a2624884950e0d5a1e1b7924aad0b05640759260ad0701eca78512986ce44a23c6c7152092495428c86a50f29051628581448987050c0a084c10986143c288844b23161e32b40c0eb02b2054ab3fc7590f2959f61049528a5ff4bfc8a34dfb8612525a6facdf51bf60a9c6e3567b81a60d0c6725679861652528a4c5490dda4522b3bc36b2342442ab3ac36901ce047489e56738e2a4baaa1cc623212112de29b922488931f64a1c8843096e1122b38c5350ac953de23694f6a773138c9dc563989c658e296dc4e525b5510e2489442a677152499d50dd8a6a437282fc28320bd59be388926ca65b1544996566d8bf61cd2b35c2bd2cd31b0438356678bbe429a814c0e72051599604895c8ac9b159480a964cacc70bcca76539785e64e5a329c65306654e0e85f83930a224e0c40d549f8c1a1cf29ddd06122221e243c58511293d229e2e58706897b0dc440c8821114e444489a93bb097959863a1833b05e643f2686c1f31a19597e38b873cab971b64ae5511fa23e1592b2ec0470311596e2e18706acb31d8c14e8768acaf1d0c3b45655892e12541405615867e5852449c8930db5583e057960eaca71d0c3c450298e2240a297fd2ff1181594600b801d078202d422f56378c021cda26dc07b09b5561e3179586a64313ac99055ab860258daa7fd5ab29fe10d2301c30100f6)) (q (ReplayFast.packedGroup 6 0x4e32b73c4db1399583617b960d072d465e27386d10e1a465ab72c6830d1632129e7c54306924f3a427c33d109d5b8e2a4912d0dda52143bb8049210549be368926eadc3212441f92ecadbf1c54956483d907a1da2b6ec01101455b6e2a4852ca1bb047486e56d986ca42c2b65c4fb0a8e15bc3769485225a037c9c892490e6d5b26280830502295b1e3859692ad77043c979840f29290ffe39b96930bce0ffab5ac7170e26407ab40c079022959be37a91c4a7ef0d549fb551182ba0bf41a79510a0e305ec838564d89c622a2313c36f28e1109e3138426abff12ecac955eb8b7e1cd2af4c58b0ba61c1c39a55e189fa48c2aebc0e92241571e27e8418aab7115433c553b81d65a02a93c1250eb20e0419746938c621a4aa86c70d0f15532626c84cb060a1cf2a5ac5bb0c914f1e7f18f3727670924784519b8a761b448cd5391a1ce03fc84a531b860240fe03d903ea6234f1411289ba87ff4bcc96580d100ce0ffa8a5c357229547de08e95d6a3e70bdc87e51ef8112028a8a2c2871f59252e8a2894aa3b705b40b58332952b2a541e38a96a30306d4087517581d6053287dd1451539252e87d8a9e928b25144a55173812602e28a2d14515a21b6455f51458da61b5c5605051a0a2254a87dc6d1152d01660768058a1c756cc4f34b6983f216cc5b450cb83ce3a9a82cc58b2bd13b6682c93b306b93b3ea718b27162e1b645774eb98b6e57824a5c96d12961b644c2490f8e1a243a756cead27924f1c78f4ead9d723b640ed8eac9beb3f943908fde913337d444c8ece9dd70df4775507184d244340dd805728453fb6010907d2a4d3b8632093909db7199c9864a0f8c12060c0df4a0d8672282e17990c0941314f48f74a078a021c54075855b02b2469c28a85190a36137c96e9071029927ee0ac8df093df1404186934093c30ce429b90b493a3052405d49bf804e16a41fa849b079258cc2f749ad821a03ec26f49978b6607e4a1848ed91da3b942d88ee091db16e42d98fec908f151c4234785907e44448f984bf0f090f6e386969c86bb17544e8835d14160f6c4f088ed141e0df47758a0d0da60bd438183071fa923b62ea89d106ba282c1ed89e111da0cd41a98a0d132e1d0c36985430ece22ac8b091112aea26b2476c5d513a20d7450589ef11da0d7450583db13c2151c4cb8a0709d6458463289ac91db0f6c4f089bf11d927be50687030da63f941a38996937f0f6ca3c89e091db281c8b089ad06ba4e9450545d587b627848b089ad05fa0d3c476837d141e26fc1db826f141217548a349bf87b627841be8a0f22c226b41ae8a0b02ba4e9450348ed87b627848b089ad05fa0d3c1ae8a0b0766265c0ae811d2302281a475d127244923a623b85648bab23048659013132d0d761ed89e122c226b44cb835d140e14dc28090d9141e319494c84e910c227bc2b2846700f6184498796788ae71c1c39d435d87b627840ae83db13c20d748ba89ac86bb0f6c4f0830b07b627844cb84f906ba274486a8a0d068e436450787430ae60d442ea89be8f971c4c80645738ae6265c1a387430a5e1f2c5048631228a3ef4871965886bb13e41ed89e121b2283c47688e9069e0bfc1ae8a0d0e8623ac50489fb0aee0edc1d9846704ba0dec4d691030c6219648ed49fb91d223b41ed89e106ba283486c8a0f132e056c90c89ac91d70f6c4f088e911da0d7450682ff069e13e40ae87ca91cf0d24aea47cb932e0f6c4f085772a760edc4df80a70d5602743b5c3490c6e356a2eac0a70c6e027468089bf132e13e404e86370aee119c2a1875f0c9e11fc35389fb0e6e107c364843b107a1daa1aec4f905fe151c1ae94c90dde3b6c2ea478d8e8643ea1edc7cb07b6281c47388eb0f1a283c388836b132e4c6c50491f710c2219443688092222217441191090f161d243a591b713a20d5c8b98a0b26225aea8b9c65f06d61c4427582f70e4e48148b9919290ef140443b51b785e646da8fbd31b14121f2c1ed878d141e0dac4cb871123ee281c912888709d2282c4f7860b2402274417983392c36430406889ad01d601ec968531b87b61e3450789970e2247dc503968725fe2304233847908e244d44f789fb110e13fc1ef8a0b0c2201ec20c5127aa9221823c6c7cb224e1e3450552c5870248e2893d127141247dc1ed8a0709d60bdcb639224a24f1f2c8fb83db140e23b447491270e2a4bec50584eb244a2194436885d1046560c364877924670cd48c251278f961d348fb83db140e48cc3cb89fb06ca449c50584eb244a218483096b52d91449e3e5923313f648bc32a83db140e23b44749127246a27bca8692c4a6231914a5a52a38e1a5a1a8fbc3db140e14dc4cb47cba3ee1f2a942c4eb25094a6e98d8394a3ef4a6c50647cb941a1f2c507874307b6281c388910b2cc243f417b836b22f6230c4e882f1141613a441189ef26220e523e5c7cb14122834131836723ee26b4073955aa3ef0f6c5038535070203ac4cb8341072a208489a95932b8a157cb2684e1141627bc38a96cb24622744620835525451f2e3e589ad2da2282c1ed8a07132e221c43688232db22832225c4bf08951f2e1ed8385027647dc505815f0f9547de1ed813b070a5b3c33680bb13f62106057815f1b0d1e3684296cb13a10f6e4208a0d07b6283cb3789ad2432265a1edc841141a59bc4d683db1416) (q (ReplayFast.packedGroup 6 0x69c709482f83a6385c6798d81007a49f23cfc02703ce076c3d782470f3e20ac73081a71c4d20ae0e98ca91942329c3d2c04324f91e7e02993e90b62587236dc02703ca3a2a2d2c7210b6218dc31a86db105615e2013c7af1c2a169472080271c8607c40d28e3c804f169472080271c8a16c43d78e150c5e074c16081ab034a06b465696fd1c7a391c417933915ea38da2d2c7af1c2a18bc3d28e4303e238f40c88e290b4a3a3c3cf45a58f5e38543d28e4303e238f40d48e47032238a42e880271c8a069c65685a505e218bc725917d053a217c3b087210ef22c323d2c0271c8a16c42d283eb0f5e385431781d30f4a1edc3cf81a9034e06447258e47195a38a439085d12c3e17bc4df8cf115eb21e46d8804310511ede3179700806b00d484447a58f4a0b2c01a8db0804f1ebc70a81d30b9a012c0c487b71c82009c65681a7032a38f471481f115ea390a013c7b71c821ebc70a804b03a617340c480271c965bfc15e8e431c7e07c471e81912e2d1ede3d78e150096074c2e68189034a0b0471e81f11c85009e3d78e150096074c2e685a507d618bc3db8e290322065cb7e8e3d1c8e4ce40f8868b0e42390c2bc87ff10fa36c43da802719f51ede2d787af1c2a012c0e985cd031216941f5805316b636c4013806d0f6e205c1708e3f056a390c0f88e3d0352391c390908a96b71ebc70a81d3009617345ad81888b4b1ebc70a85a51b752d6e15d8b5a95eb0ad45ad45a59cf21ebc70a81a91c8e064471485d1196632b42d381a51c8218bc2d28e4315ea217c7258e8f857a2d6e1708e3e90bf0a0c1fa85a70e421d844df85ef1b6221e415d885f16b638fa57ac62f0f5e38546598e79034a06a472385a7032238a42e885a51c8632b41fa8e410f3e392c14e87210e6e2bd22d2ccad07ea00ac1e28e4103a61e943cf8e4b021e1c8402385a50bde33c443c882990523a3a3d2c2cb059a36c47259089059a392c24d82b5058238fc3d28e409cf3074c3d78e150c5e5bf499c80431c7a07c472196ff1c9616bc6598cad1cf21ffc16585c10b9a391c72283f50d163a3c416887d1c6e5c742bc4e8f80560fd41e4849901c600648524e798f5e38546598cad1b6220bc6ddd0651c8920be01381d30f5e385431796fd2672010c71e81f11c865bfc72585af093636ec416882f10fa1edc71b8e410f4a33ec71f83f5056a391c735c5c1269d38de0c981ad1c52391c2e883f50d1617b26ddc02703a61ebc70a862f2dfa4ce40218e3d03e2390cb7f8e4b0b5e42241fa86371c8e17040c48283056a035471f4cb38f5e385431781d3007a36ecb7e8e3d26720654714823b196536ee3d781a71c2935fe00880a0974b03045d24cfb80da0144659d27d1afd1ebe0f08e4c8f3f074c9e185cb27824d3c011804b007a33ecb7e8cb30352064473c8e491b763a3c9b68e3702c6020c1dd805300da1ebc3cf80c120d639aa67dd3391a0233ec65081a9032216c467f8cef07ea58ce2e8805300da1edc40b961d8c6a17b284ece151c46079470e4e839d0607dcb0e4e839c9207747424e658d5242721cec39d1cc939e60f38e82996732cc0f38cac873b0e74b8481a719690e761ce8e659c9a077c713439dae12074c1ce81e31cc939c62cc87068b4b074c2d2439d873a4b3cb8481d31ce258cc2d2d3c30ffe16942e38e78ac6739c41ce92cf1c8a00940e98db12e3258cc9698e4aae334b3cb0f4e71ae120694b8d970903a639c4a2795530576064471f971785c238a2a27c067021d3996a2785c72e2e1ffcaa982bb058e06447328e7105c238c2b8bc067034a043a73cc1a9004a39e40c8961f03ce3a549b68e370ba2014c9f485eeac3f3924741c4331c890e76741839d289e172c0e9961f059a5512b0fce4d03c63a2a1cec5cb2e12074c37a84f30dda062400594290a32146c1ce906b06610e761b1839d1bee0ccaaa2c7732a721942741d70903a65c5c741971b2e2213ccaa284b300964ac40d28736aa8b554c16381a90e6d3a0eb8b8e832e214db674a83f51d1d3a0eb8481d309e63a0c2a481d3289e193c0d2936c9d07587caa291369cf3074cb8c8e792e36554c16381a91ce23a0c3908e4b03c63a22741ce4703c63a0a738ce4103c639c273cc7ff0b82171c0d28e78ae33074c0f397191c961ffc2e08e47034a5c72b8bd7172e115c763908e409cf33a7473c8e94ae375c6472481e31d095c660fd81e71c855c5e0d281a92e2b3a8c74c87211cf95c4e4c786d3133d5c4604e899cac67171c16687730c9e194433f85992a721c1c38f860d093258cc723570fae06340ab86c1d91c855c2e67c81d719e15c26b8197079a0639840ec8e4cac6716ac1fa83c92c6615e2b82c5990ca14b4e24d835c89471ffc16696ff0e0e4b4c2519428ae07074c053570183a65bf40539338adff0b349e056fdadfa07cc0f38e3cadfb39240ec8e5aa67333cc68081db19e1044e1ac8fd681af03acaec83012636045c089848700e6035c99c56fb8c160f7c643951b252a5be61e59152a09b4134ac156f782b2439ab7ac0e121294eee1b893baade713dc23d937726194cfe2dc83c9267e05d2b78c05d01715b86b7092daaddf0d7c9a456ed82be03ac93a56eb81de137ab74c71523e21d3496f86df0e7a1df430e8c78a71b14049c652678cc2499a9c6c30d022d476638a91d88a0713ac386850d0a06) (ReplayFast.packedGroup 6 0x36841c18d9d26da32726d0c8ff0b36165c8ef4d7791fe4c342cd85971aee36848efc7152cfe4bac33b4da1803a005c05f88e50b36165c33e83831b4226226bbc0170b2e007498680bf098623fc47283bf001e166c00f94850a8e477c07193870cfa0e0c6d08d7726c6034c4a8538791fe1c5497593868987130c47a536b86764daa986c4c3261a23d2a38c00f003a028a261c4c311fd110e3308533083e110a499c4331ad1130e49991611266239423590d9120e2334224c0af0cc20de422484c2926723944709471119a11ac299841f11920474499547191ca5b444838e1f11c1518e27493f0a51b0dac946544f815e57e26d0c66106ea3682a14c4ff077e0f0403d8412a84f1b440ae8ea292d31b444b44da9815e36a24bfc9710da226224b5c96b0da225faa06c47111f550067768d7103be3d429f4cf371eee076c7f053bb8da225529c7cc83278652ba7cbc4fd06124d0276ac0b902a9371e76a8f9705160a546e35387a84e4b7a8fcd40123f14db603d861129494b869709336a6b30a7c7315331a66224542a1853d26b14cc629a9330a6d71b6487b53318a6e14c49984fb781d63eda9b4c7c92bf54d8e1df8971290a26229acc3bf12f252144b45331877e003c00f801d002e01bca42891aa63b1d4c944530d82b203ac00e801701724982980c6f51c554a262ad812526d149be275926ea13b1514a554e2b89ea38aa76acf9729520a241498ed49d073a0c84e522b89ca1b64454440b86f2102a8f9c5250a3e137a439c6170b6618e443994929a47342c69181e11aa514ae28d852aa35f1d4ca3151a18a9244da8c4c35306a2193a8b2c6432a253ae61508eb8806b16a41fa8034a20b13e439a503387ba0f1c8194e059fb638140968d64a167172cb35508b87620edc844c1492ac140d63468266a033021ca0694029f9b038c00391889d1f44d4b384e7b81c246ba414c829077e521273cd5930972498a414c4f3105139dea468df88d871b0c1404e6b846e3f32734c1b9270e070a6bdc2631af5397e3888e5186ea51c2727d3631181392e45f884325d9391e4e391dd0ba926f63a996e28bab271ca2a89c7134626344dd8547141a26e48b885d51c8e270c4de91df138926f650689b9060240843eb880b10ba0da4073931d0e1e0bdc70984e7137a0bb412e95630e51391e50689b922e2175418090210faa17c490492f1137a271405382f729824b6c0968d569c871bb43bd4e4189f6480a71fc82b266138e61388f6e912716d44494e3784e23dc271ac15b21cd38be07095aa9c5b0d9c8db4e2b81c212ca714d1611375387e38886269c2b4eec8824e1385ee47da406c0e7101a5a326ddc4f9293d36ce03d938c9b631d0c8f9400189f6480c4de80a721ce4af46f88d030c9e3a7c2198e91259e101c2048e271d3232d42d694310fce1ed40004daf86d2039c5bb4d81a3360d726bec6c9238935ee8d0878899ff45949014cf189f2463c240860b222a151439b84d919e133ee42a88492b6920ae415927f021d2a36a1493c0950f2a3454785e9150d33de0b48167037533d608e938f203133c620895c70b924daa677d247212a52bc02492489963182c6584cb3823a4c04859813e99631404a4a84d90e6e104420c86ed0dd64daa657c40f091932b626b84d30c4a14b435784211952121208cc1190665217e29d885e99571b04b5645f58e2e17d439e4ca989ba406c03d873f2081329e35b93470d6932860d482d496b7152427986ed22cd2bd6332862c937f13743a6969f024a0e0493a95270f320ccc1ab866d2d4e533242fc4e5094120be38a8e7b26b21e5a415c04907a520a6a4286ed0a9251bc94447b788fa4c323d7c5490e9a48aa3d2c481248d1e7e28c92dc8db716ec34d864a8b9b187434f864c81ab0f9c05d40698f6601a2025c5bf2569009e344872107ee15e2011c7af1c4e008c74886db01aa009c0ed8e610096074c2e68189056a079c0c880a719ee33d41708cee81ab008c01381e703b607943d7862f03a6035484e81a51ca50356713903505824d3c2e68e1e8047009c0f381db0f5e074c36d802301aa389c16081a519e639ac72c40d58f5e389c3cf80230db6009c0ed81d301aa396473b944f0ffe0b2c2c781911c6a40341708e6881ab1e7c36d802703ce076c31780d503524ce206ac1d30b821ffc01585b100864d3cb7f81a905060ad46d98e5f1c9e18dc06a479f8046009c0f381db15ea1e7c65781a919611e7e0d7970319fd169627a913680471ebc0118e268b034bcca4a402380460fd401381e70c5e074cb8081a7014e3282011c02703ce1ebc0e98581004600ac2d2885f0f3e33b493e82471af51e7e2d2885f03ce069c123882a8b4b079c0ed8e17195e065441782471c55160636d802703ce076c3d781d30f3e16042e887b71c2e33cc715804303265bfc7288e5f0b4a0a0c151828b269e36cc3d28e4e8f6f1e7c2e885810db6009c0f381d315ea06940c88e2f19de010cb7f8e390b4a0a0c151828b269e36bc71687a58b1e40323cfc6db0b62009c0f381db0f5e074c3db879f0f4a385c679882f1c56010c41581932dfe394472f8721137e17bc6d98879059620a23d2c7b70f3e009c0f381d315ea064467787a51af92bd63d78e268f6f009c0f387af03a6091c3db8af50322029c6764af5814e33ba42fc85f19560644654485f8336))))) (q (q (q (ReplayFast.packedGroup 6 0x3b647fb442388463fec2178d70884710b4499431582923022047c3a513a20524047815f27520e0a173c899108a0b9c6e482a11bfd023e2f38149209653cc1d289d104ba0d940568271036a06cc0d4808f0432085c187831506b20d54189815f09f6108c28b856b0a8a038c96c811508ba4674072865507a61a4c6e58d4f08ea264c1ae89a9219227726a7c9e505e639dc218842d1a9d1a4e82a89d50d262a547f7469382861f64446869313b141564ea84751399412e00980190169108e1d2814907060e940a4815f09f627442ab938726da14b42b68423016915b602d805f0ada175a422c89905ce0a6414e8dce8baf2114227856e811f0e940d481b3036a09c44e8814902be13ec047811509aa016c0a380b5010e0244049822d0b764d8c9b5408f874a05240af84fb035209c44e885d7010e02440478093045a16ec9b1936b0a4a4e1cabb45d7874a0524079815f09f6274482580e10bae4e1c1c145d7829202d402f83a502be13ec0da827129e627442ab84df0bae0c9c9fa85170ad6028c22e919d0f26429c82a53f5864e09c4a7993f4a09702d402f801304e253cc2ab80e32876412c2a285d7064e4fd62b78557089e11ec19280a320a94e1e29284d30a2a0e940a4815f09f61e549b6d1a50add4dae0af855726d614642b5854708ba13646479576a6d714b43a9906ea6c716ec8d2856f26b3151ca4543278e2a0e0a192c32706494d261318a109eff3dfc69d5343824a4d0a99fc3d1264a57aa99dd33d25bd103629a84eb081a4a4a986c09d1ac94bb636895b491f7238413188fa87930fd41e452e1810e1154b7852c98d4a4f9225ec37109792da60178b68a5130e04b4b413d8a6e04f2902c4eb24092db60128b6ca11302448444af58eae2bd201bc037267d49ae0f594308ac714cc2b15075841241d267fc15b19fd441638a9104974b0a5c5d246db8c3a1b6a76dc4211db546c635e96aa9ce30f0c738519fa94e02fa84ec0972b2d40e629c94fea03b1d64afa4ed589ce467a74ec4f526751ea607387a89d2b14e49354e71aca202fa72ec4e92bb939662a393489ca306ec08481bc9b531a5ca3b93609b0b1c5c2ec949499f714dc9704ce981ce32ca671c03924f933860228c152812420a666c1ed03e633b264ec293052e3bc24c4c623213525fe2c68e7092e7514c6e8497188d627fa4b4cce319d20a2c67049678b66524a4b2ce5d12ca1a0c3438e9492cb396c3408e58929b35a47fd81f91dcd250e1499358922f407426e913a8f1b0dbc3c644c3867a0e52222c4331fb50ee60bd8301037102fe26183b9017e232422288e12b76240a472c6c90da238ac1ae444589862324222888710c2418491183b8888b111447a48e38e8646c2339c96912f111260bd8ccc888b167c05f859109861c7c222909d0dfd111605f8903098602fc22284490da236142cd859102ba192474e85d58c6223ea224c3bf295e0d72222c3bf295e0ee4464811d017e003c00f815d088a25bc8a889712a22435c071830725e5111646488e509860ee405f854f091e139c22283dd08921c3c0738855098a21243eb91d320262534a8889888893509c261444589ce04744b29227128654448a889668237139c247854f07ba33ea05fc0bf11c20ee4472811b08d63bac2248906823723d405f945511c102fe339875f077204ec47280bf1b42482408d88c91082119cb5f85d511c6107cafd83dd0889210627d92a0817f00741dc813b002e02fc472838502762102339c4c3077219cc48b897311f60bdc6d0811b2c0525ce4b98915023a258607382f727e919ce33988e0922f0ee4261867312c22564ae9891692c319cc1dc84c309d6239423893db23ca242a339c67307723bac4b088e48ce7166c2cb8eeb0ce632744bf945512f53276a2a897292ff239432b83b90276007400b80b71b512586483940d089123163558576877323342ad84c30e3e03ac46283b909f653721dcc8c5119a458407583b90ab6130c38f88e512ae25ec38694dd09fe4a343308e4b12c1231676a88cc877323348b083b88f330bc490843b9919a1e641dc84c30ab61c7c07584f529b9189e2a4931c8773130c4bf83b90b3e1c7c2c8931d0dfe1e64462895512ba1b4431348c589861c344728c9d118a246a64ec4c306de4a124bfc3b925121d04261931d0f32257c4c4897f20722472313c8e50b36165c31343b98aba0ee42a548c5910e2184888928c8c4f19f4330900687731e6426188e50772257c3868e5087734b242978799098623941dc84c30e1a189c47243b98ebe13ac1dc88c512e2247420f846b2a5621844318865107e20e442e870f05ee560c39486cd09fe32744b38437086a4bb404e8780a5931e64261855b0e3e03aca6e4151adda054276ac381024a007400b80eb1da91e663ac92890a5e0e0409284c309d62394957879909ba19540aa80ad2591110e2358442a0730d0481c52a786a61de28efc36f233543de3688d6e9b0b057495e44c3a61a130c4664d77868243da261cd7711c223fc86c890723be36140ae84c29b0b007400b930d016e1e0c472866111ca4a9c0578d84a54f166c2cb867ca3bf35dc4704da18aaa0f0c2498547254d050608e81409b3b14ec9b54d7791922394057801d261a005c05f8369070a130c47f83bf023a40843ea87dd0f92230c6bb85430682442c09980d11906) (ReplayFast.packedGroup 6 0xbc0ec8083050616cc0bc91ef0fbd17665fc81391741161615687ee854f00141418585056a17645f681d929321f7c3f58c9503b20a9a30ac02f005a2eca2ecc0050b0a0ab415c82b502da160c78c8bc90c2a31ec24885d925a6319a2ecc49109a2131c2ec461582da3c6424884d1098e185421785d918d1185630a82330fdf0c3c61846158c2a08cc3f78721100649ac1878be090071a3c24887e9102e15e42f5842f07d6174411a95a7174e04e45fe47ef861e318230ac5ad0b522faa2c2c5851791176660895a7007e10622c2c6150bb216146228431189116160e285d9000a0a0c24885850fde0abc15e92cf011e31d45af8c7a811f10bc04747ef805a076404187ef08625a445f387bb0fc605c23f7cc7716d22f8a2c2c28303b2026c28a81c504ba176411580050a4a16143f7880305661dfc4e3880718ee1d8463d4807805a076404184312d222f9c3dd87e32ba1200e61b843118691fbe2f3858304ba0bc43f6c1bb03861e9e02b924e8b0b179c2488a3b09a2134c26382af057a4b3c39d84110b0a290451b8721078e31c22ecc0050b06176430ac12d18a51766041802d03b2027c3dd87e302da3c6404d828309a6131c2ec86152ba22fb415782bd187a1cf48cc8c9e8c2b05b478c8c8a8bb305b430e81c504ba12542498225030e168c2ef85878462301a002c0051855161661d849b1865160e11b8c9a8aff173c3908880800b0714293852504e6001419a83308afb2ed411b8235178a04e45c54279892a124c9a340c18c5e18744034005800a09e4060857d1a9e0b041188bf88afb08c45ec40c1800a0764041828302de00bc2be80c10afe2ee213cc00503b2020c14182790b062ee45ee802d018215f22c1c27903b2020c141857f005a03042be8235171e04e411b8be88afb2e142be81c88aff0764041828317762ecc162802f178e16dc0bc87df0afe4d1213cc00504f22ee41608bba84f300140ec8083038a058c04d802d0182160c40288030fde08dc0e485850f4e013c13c81931871160e5d2819302f6060461796ff187515ee5b082c116c509e60b485270a46124c24b813901324b0a002c27303b2020c0b1828305e215ec2bf87df2932176401680c10c2a2e9413c85870b060b840e487ed000a013c927936a8c2b200c3f782a5039218541188c07100f125424981690bbe168c0c182d90b862f9a2ecc5d90af51f062ef85a28bb30b845da8139046a2e2a2bfc7eb0f82072411a8583046209e40608b8b02722ed22bdc23703b2020c1418bc5189a03042bd8be929321f7c3f587c10392160c13c457b83b2020c24a849302ce0b3464c8ba5100e200c40b87ef054a07245e88c8d0c2a15ec2bf82310466171c10f85a3180631742ec839f190a26ec39082630bd54dae5fc8c05059a2f629b1c4d502294c4e26a84c70229353e1188bf696bf06bc5af84d5098e4c4c60685c1032e05ec0ec86c90a4a14541188c01176a1ffc3bf8d4f17f12d7e0d7816709aa131c78c9313032e30345af82cb178a09245da4b5f981a08dc293852516be2f129a2c237178947be3f582a4a3331c8452051458922125c26a84c728d1439624884972c2d41561f587c29fe300fc6084f6b8b5a17442f64f1f8d424f9278cc5d31e312b8e36c86d315c52b5e56d86d115ad3c6624a84930b764d1273bc69f1bff187433b4dcb80a201aa020c04128750c563b983149a9f1d844e34d35898e54ba0bbc029053e2d740bb4d1183ae356a682c1d303e2076c69287ff19b932fe65f8d051a3e079469b4d0583f6079c78f4cbf9a7a3c8c0f18f7498d7579469a81d91e613026af28f6a957f2afc0f581f303b23ac255fc9d11a22075469649d183b607b4682493383d607cc5f345d7854245122b6c34121c9113e2198c66862b170cb44428f8b16163433a408f886231aa00ac14913a2155c1d28315234a113c1c187592cfe134c00a81470a5a15ac0af401582920e940af805500ba00540a483a507060c548d2967f0e321c6c2698759051e1c7c4e8844f0f1e023ca79855708fe15ac23d856d04e20c948f78313157e08b40df901f01fe0c04aa587031db2175a3c7c017003a02d22ebd00706473d541248f18851f0c540478149074a057c27d832712660e0c0a483a513a2155c229815f0ad6134c27d844f09ba0c9423f827108f6469404794f30bae1c6c38c878f028e0c8c8f78313002a005c02e8073157e06fc11680ff0602407c25789d70e060a3a55fc21502fe18b48ca493382920c548d283a52cfe0e0a41ac2e7061e371a349c4e523310c560a483a507060c54047814929e627442ab83a502be21049c393a9248e13ec138856f064e108c1e985170a3222643ca845b135a137c09c80f9037e05ec767870313ba32fc4f3442389fe01ec8784315906a0c54047814929e627442ab83a502be21049c393a9248e13ec138856f2d06145c28c83d3064e22643ca845b09be04e407c89ad037e084c10a84230d25226626c879308b90c9e18683270e7920d618a808f029253cc1d289d104ba0d94056815f10824ea492383012d060f4c41a8327292920d64998c09113220d423a8fef1ff217a41e38abe9133287c2f495df1fe120d644c835d133a239441a4c09932626a444c89f69267286c4cd89b111330d0408e94bc908b108c6b28fef08623fca22bc55709a2115c29646938e06)) (q (ReplayFast.packedGroup 6 0x56407596c2926740f496d488187024d0a41ec05508aa02e604880b8902b16b480548138f665a62408c05300d5203e2c58b94900f1b7c363414b8046340472481df1c45016e26f805b029520167a18d6703be3b92401c5c7043e1ffa3fdc50f0a2220f421d47ef8dfa44e23f2c2371c991f061fa80368f7b49f400394028cd73ddc6cd823b1e11185676b82891d99176627192268b6f0f0405f878f0cda11922c3c7d522fd161627586d32bce4c122bfc861096d15eea7a876889271c5427c88950b7a1cf2227c2891c010e363818fe487131bc484a434b89ea22220a7c0eb02b2053a16dc05d28150b6609c8f08853b091c1278f0682f3171ca0241718b8e170c173416f853a0a6c450408f811e113c63b40c18292057a016c30322850016002802d0506030430a816f02f21494269879502e21f9c3df87e51026314c5e4812d21022ebc1a5838507122f546318149070500160608005181a0b6c106831713120c0416c42db805a03040b78179192a0b6c12e82830922322c64d8bf308660fac63983d107a649fc2c5800724ed0b6e2488c95086631cc21885bf1c4a31f20bcc0c117d905be0f580c1000a303449981d3005a2fa4a1c816e818300b40028c0d05b605ec06081ef071a124c62640c182f60b6c0168005181a05e462680c1092750e41218ba082f305e40168005181a13442698493006a17940ca9016892705e4016825d09265b94a70449382f605e4016849304ba1ac451f4493825a2f042198491259e2efa1c6c1ef069b07cc62442db85b60b041668005181a0c5c1028179005a0d346408c8d184e324461b85a90afe21f43da82e1180221d40ca8ba916da2d921a6c183000a3034102862306ae194216dc491259e07cc2638179059a134c160873b000a303418b8205005a10cc16d8c6f18d2308c6388c330c2e173c2d381650d761c8449e928085b710cc3418c6e82f306bc80b416f84862e3a060cc49054e10cc621403582d6125424986230b8e168a016cbc9000a303401a802d25220d54629402d806a04e40968c07047200b40028c0d2522074c14180c10ebe0d3440887e329322fb2060c0c1005a18540028c0d2522074c12e809b06aa08bc0b58f190272301c1418bed0a2a131c0b887e9102e54f433f869d0cd6322c2b78c7d14c23daa060c005181a05ac12e9291005a026c1aa822f0c52125424985a322ca09e42e2904505b611541908c5b085e316201ac035025a161c0f78335005a18540028c0d0c5205ac12e809b0506125424980c121021eec3de87e3102652645ec85df10de168c11785c306960b6c1c4832117c1030619a862902d60974141849509262e3c5c881710bbe21bc3f285a3045e204c2e1834b05b60e241908ba2806b161c0b7802d0c2a03040028c0d04ba026c1aa81d30c5205ac1418495092630bc5ef8bf9045e177c78c85a304f2311c0bc85c5189e1f9c621882d006a067c5b1416f805a18540608005181a0e342db82830af60ab4162886f180a2fd40b78bd88af721bc5fb438d805a18540608c3d0506220415682c504762e3c5cc8bad02df07ac5c9402d81820014606816f055e0b241608193071a307c6278bbb17f22204016816b0c52176462384930922125c0489291030a00845d2804f00aa20142bd882d0f6a00d4035905518850e360028c0d071a16142c3c23b175d16160bd9290871b07bc0b78193000a303416482af050630145da8bf5025a0e34948820918022e943b0880e871b04b40f7802d180a2fd45c88ba521021efc402416f800a3034060816f185e0814948886f173a08ec5fb416f818205bc6188bb9000a30340f7812d131a05ac31484950926061c2d185df04722fda0b7c005181a03040bd83110c5205ac24a849325222e74190823b05ae2fdc2e587c08183001460682f10b0a05bc1c681d303de07cc948858706220c846248ba1018208ec5fc4587800a30341c681d325221fbc2c345d9892a124c2e985c10b4516de4378bf88b0f21bc603438d8b0a0014606838d040a0c5c4378005181a0c441a789bb07162fec1708c20871b16140028c0d0c5205ac24a8493071a177c2c3438d8b0a0014606862902d61254249838d0b0f060c2d1438d8b0a001460682830ba6161c5fc8bb517fe17641c6812d005a205440987bf0ff642045c892910412300434582668b0f16140028c0d0b0e4a4411c823b05c22e8c1908b988b0f0014606816b0506124c24b8185039600842c38055098e0bc49b14587900e22042db88150f7e08e42c383211005220611d8ba0900f08ec5c5480385c208ec5cc47ef847208ec5d1458798822ef45be8ba28b0b0bc40028c0d02d6097404d858503a6161c16e822f04f2177c17882d3000a303414183210fde52645ec82e317c11fbe3f288130bb208e462085b7177917665fc8bb50b6f0e34096834a8b0f0d542c2c2f1000a3034314816b0b0a0c5c16c886f0b060bc412e81ba8b0b0014606862902d6097416e886f0376160e24a849326a9001626a84c70b06001417885870f4e04522bec35513750a9e24892ce800b00141538c3d055e2fb2153c2a70afa30f40b781c504ba026c1838263262105e6ae881790b6e32222bec005055a30f2153c005054e08cc2c242a78fde05bc1538583038a097404d82251006076451f8583046208d42ec812d0af9200e34e8c948fdf) (q (ReplayFast.packedGroup 6 0x26bc86489d2956b3d947b882e31df124aeb689349210a28546d789ae88df0c3491c836525be140429e91f10d921b7c375846f023a408407387d523a21f242f88135085e58e2237c715125624b454d933d01a62ad4929846f13de2ab286dc4e321b643b2867c4e30a7a4894436882310c24184810920b24a130f696e87150ab21ce439e8fbd187a1b7c37590d30eea0c4c86751c38db20d9c179863123854aae1b480e722794a2e06993eea4ef166433b52678682494292fc3552b594976436882324a3098c91ac3670729489e1b49122a1b7138c86d50ed959a43b454d520b86720d0454f51ef86720d045815199883e02bc99784c12555463637783031129377623b86948d230e54318881b103e43bc44694e71bba1a422bdc2630c6215ea8bfc2631b5d45ce31886908247048c059802095eb46540e68af4a2bb1d7cb5f8e46a2870d5c9c9513990da208cb665137ab32070a881c38102a1432e08e960296db1d4c2a38b6ca187115c26f509786aa593a83bc4210c59415631b8d86876705741d9503d86a2545280bc47323c9402e89394369fab2af47858ac2966311dc2398b309f9b0d44aaf4f6d860e0ed27acc60d02f654127abc37d28b93d0e03d8e689e6b50bc1134f2581da045a78ec46b08da2cea471c11d11c53c6600396dc991f1c54a408c8e9e1711dc97f4f07aa0e1222769d11122b93b2623b967091cf43bc3e488e70a224f3a761c4651d7f145c294877a9d7b0c1ca4b4eb78e6e1c4c3834eb58ba61cf2758cf77074a3f5a5d3c07b174d3ab607e82dc9d57430cac14ea786020d540bd826b0772394407e8448937f26fc9574b37966e18442114afb941a2bea73cc33d2c912bf619c834115f939d60af8e8a9ccf2edc64642a985360aa49a64e6388ca02fa72bd127110d102e29b840a8f3b1c543ce44cf89ba133c181860d0e752c66560902116313926aa488aa898709942614e2586ce3efa708d69f2a4d378e3ac8b6c9bbf0df41ad4b6d824a156c1c092af16da40aa6eec6c90bce44126e6c65904c6482a6e1c35710ed22de17b88b68f130dbc3c44dc1845e0894af8953e9b7f42741924d878e861c440738377220622ec45e90ef10161d8c3b4965924a11e161bc80af24cd0f3632b87430a7e18c420f8785106e22ac1e64d4f863e34f618e8d25a13a14b2571c4fb02b203ac088445780be1344296845722e52b5e5718ad69a4711cca3e4d139abe3f840f38f369a2343343bc4cbd83ce32f2684cddd1eda0a5c7ab4b7d96fa3cc469181df1da5341e610944099cf13d4a21471d8d7a1c722ebcd0719ce07b42eb4d07850e0a2c6894b95972a3e6476682a11f65339e6848eb503e63b22227cce7050a113a673cf9d053637ca670cea3055636fa5cacb951dae0a547ea46418c8252148a98049246a420a66fcd6f052e351a666cce1082932fe02985d127d5327e38285f50b45326e3a98330993331bc7bb964b1a8131be6378f3703de34c2648cc911e1608cc77b4c91846208e479c4c8daa3e3234ac28f76991b4e8c0eb8ec088bb0f041e1845d017d322e7568c8b191a075c0f88eb0991b3af40f28ea699173ab49e481f729c909ee13d907699131174642d29126a2117a532ca2f28422992640c6e50b4531f6358886f037531ee29c86928dcb15243a786e50ef531de1a9936e98eb11ac5324c7198ea31c46ee4c75aa8e31c6638829b05123d62638cddf050a376a637c1d903ae357a635ccbf18d631bc0ec8d1098df31ac79a81ef1a5931ae0f881f303b63492634ce4d1cc208d46c34c2f985e370a633c4912db530ce06991d3207a58aa5f5cc3317d5318e28085f5219a58dcb494c618026001c0714c5d81a614f49c591d298b73d5c76181ed1f292fae5f58eb698b313d4546443988ea0f1c21c4ba19742333471181eb1a012e8670b961319e52afe55f8ba0989f00f40d793c10e6d2a362a49243151a468225ac549096931360f98f1a988f3c9469781f31e9d311662281d903ce378a622ccdf03b6339a604cc6b1811310e5469136987707540f58d30983f307c7604c398c3a1a6c84b4ba1974230e40fc90ca9873341c0f08d1e98674f446194c3784663b7a619ceab03b63b4a617cbe903b6373230ad6b30c2a3742611c07b0c22070a610c0190016028260fcf2703be3502603cf8b180b07e46a04c0380125112600cd151d8207647594bff853e3b7a5fec1f31da52fee7088bfb05420a8c6e84bfb9bfa0aac76b4bf985423b7a5fbc5c10ffd2fd62e5934e97e707846f14beba74e3c725f4cdd71baa07b46e04be784ba51440f681eb1ae12f8674f83ab1f152f76387969c97b304941974bd59bee2f4600c941a978f439c0714bc5a31a398a5dfc0b11cad2ef62a194b09777388473a82871ccd2ee6a2c851b23452ed6076963a97670dd49424baf8eb252e25d6d6a71f992ea6183944b021d2e9e18692d1259a043a5d1c75906652e8655f8ebd1e46077c69e4b9d872a20644108b99a22244d473c4b95850e0a2c7784b9383a24d44094852c972304748da4b8fadfa4ce25c2c60920352df669181e703f23aaa5b6c4d325152da65b48b6d1ec20a1c75f4b6d85420a2c75a4b699eda3adc14a8f5696cb1524ab84b6386025a0225fc70b097e49725b0c4d30c4a454a5afc30918f21cda530c54324bd28eea57916d212928de23f9254927b) (ReplayFast.packedGroup 6 0x451c85d9250a6d32b3c8648b0aa67318444f7830d195138169b487d48d271d4c2a3853d24b6381419a83390ef6269436491910e224d7442686570d26273c92089cc9c0b4dac2a3875f0a7a12644d2871121824d7485a811d253259d4178865701a21f1c12e8265139e04d4723924101360d64aae89cd078e381292dc9db219226da8f3cb0521922b220c2c0dd030940ce3a9871304fa201a0c2c361030a0b72649c361192527ce8eb9108897727cc50d89f30976096c511903313b211be069846ea067288c81993851369470e0bd8c9723ce0b4a819c0cf12062404511968501d6056449e80ad01ba451c09188bf1406210ca7b49f3a066096c25d8a1d13e636744ea49f3943a27cc90c89b093e70c1450e84f902b224f496380d1221622ec2f892db00f627ca819d3390976096c1a090332386276a819d03322fe26da819c0cf060a241c48284f92d0a03ac0ac893d022e03740918a050cb640cc03d89f888df0ce42374699a4b61a62530c17b06aa43bc3e48a6123ae04bc36487690136325c3178321045931b60698c6c8977096c25d938b1435224e80a88630be2138c449538b84b612ec9d1938a91272284449849ea74f057cae753a3942a4e4e8939014a717096c51184bb868212ec8859677118244d480a9348a4bb49746ce89d2a70f49749b6d219135d12ee25d8a1c9c5b40844db44bb868238b450b432b86e212ec25c813f06565a1a237c26306de11bcb04839489434ed425040bd8e22154480980e701794dae06992278672489a99cc743068211ba913c2f32da5470e13191c2a24704749138371224645445815227a44e2c126bdc65906de1d0c6bd525d86d652728e3c36f2535452e1aa89c69c5b497480a446f8cb20dbc6bd425b84b6432471696d708de26ca72cc35927b138b612d846f1426405443688231c59096e237825b13ad31b636c8a6091fb1b645a64767856a2afa373c66d238d096e12d876709f64a84636815908de4ce48a186e70e9a0d5c72c8a188dcf096c3b3846f18da13ec95081592672450c3a6854706ae1df48a586f90dce23f447f89b3259a04740738369267a3eec50053398e9a151c1ab877d26724d8cb5f86ab266a3dda9b1cacb268e59d299cc9b3023a098c955476788de1d9c993c341143d1d9e99393390ece0d54237934504b54d561358f76a68b26cc50c93a9017628040578d9a8ecf4ce499382632cea494440d87c921de0d9c1aa846f15a214f424c830102f61d9c28891d723f6034404d82d32afe4d123b3c17b06020d543b487670c5e1b2464b82dd01a204bc04d9345845a0c847eb5339adae096a993c25b08de5b5c8a193352cea26ca8a1c33d0682391a57ac6e706c21d342db93270c8a3b8428b852b224a2bd4b3f5117a1da52da12dc46f04b614f48a19344826308bc113809b0642445c09846e78dce530a8a1c4e3244a2184830902113653a9e11793cb2afd38de562946715cd1fc68108a8e84b738dc7538361268a138c29e922510c21fc4237838124ee505c0e281cb0d224d1c075838124ea02b406788ff14320d9c12d86550cb61e6c99c8a008d23450c348924ca68f098c50c4ea79d4e11bc50f534588de284a99cc0b3099a48d65b180209c6f3a9c237853d1c6e138c91a833d138948d699a92349c6f0e144ba8977169a2b9c1b3833d04be0e048a183571c6d43b62c586052a090e2e7eb838b1f793a9e29e846f068212643af917721da0e04092875901e23a9c99c53438702499cb4f866d0f7a358c69882451a394ce650984e324693a9e753933584be27125b1c0dd16c543b62378a19070a03ac1c0927524ce1954056834104c643b41b381c51efa49dc138501d86aa3f5a31dcee10ef218ec80e51438eb2450a997c35926a14c468138280a197432c89d52d398de3dda966d22f0c7e465293bc3552a4d499e1c0902aa1b74abc865c38109ba49d277cc381024a0cca237d67308dd14ae2958bf0940f0424745479f802603a499a46c38d4e1a6c3cf92788b6f0f0c2db46918cda02fa237c46f0d22126436190db09321b0c18289b1112a1c54364853d20421f542f889ef0d2627ca348c69108dd222e31793028fa7520477c46918fa60bc486586908fa71a4438a8a070eb21e5432a85010e7a179c8bf9267298e119c13186970fa6222a933d0c913b13be62a386eb0eed1a465038499061a1a4261ec59524ed1a4636196df0eb2140434888cd134a232c19c82f318791a463618690940f12643618305112a1b8c24990852dbe0d9438a967f0d22047407382631b5e240c480933d1f76280a348c7152cfe1954b6f8365136a0d0413186908d87140438a855901d6281c0ac89fb234611ec28a851b09be100c0a6840529922eb4571446f8d863be4933846ea1b726c486489d488df5b4486d846f06722752933c6c31df25b4493352c38eaa4b72933d08509c614f49339225246a21841a0906120422b3291ad22510da208c91a5267abb6564c4309061204226c2867c30d23e13be636196d11df2138c29e922510da208c4309061219e48e41b291d1a04246dc4d24ef989c614f4912886120c221b441190852042499c4da492b86720d044ec46c3942224ac77c80eb26920e142808715024a0e04962913b02a2195405686c3174607148f790ed86ce494412d87f3103d1b0e2ac965509be116cb5386c29df3)))) (q (q (ReplayFast.packedGroup 6 0x1b2431888930ed124ce22f80be912756dc8eb83c520c50f2e1e584b28fef18c46ee456d9d0e38c412a8d828987446c8db418589be018c0dc413189860614098936b13ad04c62618131030a15b41a09143143e5afc50c865923ba09644d9456d898604c40c2853d0ada04748af8a19023a4a6490c87c7143e04d4b5f9711138915b609881851366056407584fb098614f48bc9203143e59dc8a6910b266a0bc445d921114c1153e2a792f8826304c42b681850bc70ce44eb456d8ada04c4261836f223a061417989d684b7146c8ad4131898615b409887f7070a096c1c185e3126609ac180815f1ca91fde80a88612222138c0c28c65228e2b2a098c4c30bc615b44c08335112624cc80a88630f92218488887f7030a096c29e91090a220c0432280eb019e1d4c0928bf102f609ac0988227279645e40aa81cb2ace042c01c805529ba00824c0c4c30ada40544309111030a451c50c4933867a06144e24893a02a21848888341066a0a0c0c2853d0932127c4c089830e220dac884878b0e961d248a3865f16a2224c180817b04d6034488b413182f609ac09847f382f609ac64982d32b4203742fc802100e6070a349c10b0bc1178e2b684c3202a218c3e488612222138c0c2853d09320dac884929b223a14448eb825d05e204d4068809b268e4cd41aa817b1d4d15b60c28a12899f13fc9e644c384b628840c2c1850bc61a4c267856d0986432426187f30ebe22a6b5f8e472286519a3f9c4c320421f74461910b13b1130e4d287f324121d7cb5f833901a6391c4d4809d09851fce4d28d9d136915b6349825b030a178c267856d0fe622a434947f38ada43244a489470fe615b41b8811d0a0212641c287112042039c3ea87d70f92202c4998335067a2b6432296bd1cb21bac36f8383235e503c13981cd05d20bc464f49338a7a0e1409980d102be4bd23f9c7f30ad922a61b896a48fe74324891456d870a0c3497592b90d92057c97980d121d22a641b582f31ce5133e34985e3030a133c2b69219060a14042fa92f11882271c08e8e05204115b697889b50a7a0c146dd92b90e161b241b7856c899f1a4c0c285e3099e4bc49c3935f1429133e9788305070a133c1a087f2899f0dbc9788305070a133c3f9cac7202a218c2f889b8899f0c1429e84cf09c643e48bd86c92d8d133e978838506d62b1c96b83411aee22ecb3b86c90f9243bc12e84cf1266595c068862f025e026c0f9925f15151a4e2f1818504b60c343f992f10ebe14f445492092d7e391c8a1809d19ea2a843498ab291531fcc97891e709c626dc454833906d2039c67d846708e632c457b48a98fe64bc48f389b7023a138c97592b911b21b24454901715ed1fce3f9830524b51fce92d89b714460d0428085f518821fccb3a49b9a5d64ae426e86c9277224ce0af96c292031c5c389916490ef0d548e145e384b6061443b85e291b318346544877920221dc186812523ba14042fa87530c1a4bac95c86c9126619141ac826b19522fc435886b7090a199c68888d9220e23d2499d2b90d9214f424c893309c6228406989b904be0cf48e34933a5d61c4c95c860d0a0217d447a88f113a658dc412833905e632b43ba80a7195255646a6490190ee47744ed80d3061a285c30692eb25721b249298ca908e627e2447c1f919f121de90083050dde1d4c092835722321de45f886a708ba21da2f1c1850932178c447814d81d605648d1851b029a27ec23f8bad25e9223e0ac8501060a24f42fa92b9059e3a2c62091428bc7096c2f1888f24ba4dac4ec488f942e288c94589da8bc7061412d8933111e4da40c2901510c24444431910b0f92442428880cf01d614045b183051202240c2f195fb138d178e306817b04d606ec7ac85e3031a177c5df8020911f4da480a886122220c14280860d111e280c388928c911f405443190ef09c6223c364873b0e1646ea9b4c53d142a0d0430683050a0235dcb3b86c904ba1cec38b8f5904be2702499ca17060a03ac2808a2309c6156c29e83411266138cac9886321de17c43068365253609743f983551eb205ec8e1871706421cec113935d8d92563a499c367126545f638b8c4184d63d62499c60d253609743f9835502f63d6462085e1037523de113832123851fce12f89c88d2f13949bc469381a6130e499812e8977182c27e8c86893f0cf41a089c6830b096c25d81850986127c995936926d62752261c4bb030a096c24f932b0d25127e25d91dd030b096c0c28a1d26d6275418284bb0dde096c0c28a1d09864054430911106de1c443c5865f22121d243a5936b10c61f24271853d0fe60cf434b901510c617c4271875f0a7a127c1dd88f711251fce94d91d704be1a5e06896251385130e0c28a1088df0dbc1318696830b0614261939308dd1a5e8a382f3241d11be23789d28987061412d8a17202a21b4411825b06ce46dc4ed4185830a40544309111228e12ec0c2901510da208c12d853d0986405443185f109c60c14377962501a2127c44883c513f201ec8be44c386ce130c4e442598e224d720c2c4bb04b6285c9c5833d0cb20dbc18286ef228e22ec45f87f3111a06140689625138106161ab85f104c60c1437789c1030a0c14280849902f64b6c4f88611212601ec0df84d9233a062c2338259038a1a5434b862f0bce08b439d81bf01461c5c008818ea717) (ReplayFast.packedGroup 6 0xf0c73143898c020e24158889f0c020e243b488f90a6e0bcc474912891f314dc1588b5b1539227e5658a0d160d1da61588b01141a2b12300c2b114320e043ac812523b603ac93a83890ab204c41ae84f5092218042a486270a5a115c26f87190de253348068bbf16ca567a378c7591df24cbc440460185620cac1c4813106ba13d4300833906822c32300c2b11306287a1c4c13105620d748b8832b071218045a8834126c5180609882b106ba45c4993853722e2180408e8c9e8c0313d4158898315a10e2629b813105620d74070917101d64d1c1c48b5106820d9c94d95ab16690e2609882b106ba45c499382b102620d7493390db268e04e41c080e1070a180413883891ef91806957871b21b6499c075927706aa411422a8fdd2b5611e44fa4389ad3e09c479382451df90cae1588a12864f1c5430086e10ed10ac609882b106560e241ae87db0d9223e43788371113e1f6c376924708fe13e41c2860d064e02ecb1a8da48de32c643ed86ed248e11fc05f86f10dc227ca47cc8f9248e11fc58c83852ce60c341b380bb0706276c50282f3015e365a4f9cddd11961da24f0c7592b1523e6b3989b68fb733bc9c887368ed34494b67438986561dfc15887690fb60e24b658a1a87131f6c81087dd11861514b37910b0712283458543898fb62784068909519060efc1c490210fb2210c38a87590f2a491c23386550dc223e499e89ff015e4f7a3edd17f0fb65b2c2a2966f13e51f6e8bf811d0a8a59bc55d95db0fb60ce44ec47db86d21f6c4ec476993621da450596cb0a8a59bc56a920b2715282e3b485452cde1d7c6ee4769957626d492384670a8a59bcb6f83651576482c27c85430ed2282a54bc9ef090d282e3ea881b23a127ce81087dd118628348a38b0e93c30d046bb494fa1de539a4a3c71509f252049ac432b94160cac4a3877e8c83521437683bf09e647342a491630c8244b24a3c6ed25cd1906320875323791dfe098835c89870dbc879432b8562282c0988afd152e251c26187530efe44b406889e113aa319408e832a8eff2aec29b912d290a01241df80d10dda152427989e1216a253c19a833d0efe2af456f44c3a25a034426189f3244e2a6a4f9c753225a521402483bf01a21bb42a484f3244e24844f98335067a1dfc5428abdabe218fc84191532d8927ce89680d1244e24841b587110ea6521402483bf0dda152427989f32c3609941788a8506b24ac43bf873b2be22cc2261c53715762a84567847706ce130a4a3cabb225a034455e8753157634441b4912d290a0efc06886ed0a9213cc1868ac3066a0ce419e877f128e2b64af8863f22da454c8494ac3823a42d42829028957b2a649138ac895771bb427990ce952f2bf455d8c870a6e2af4561836b152d2aee57e923906ca2aec54b8537157b2d6c57d4a978a6e2af454b847709852aee57e923906ca2be459d8abb067204745d64afda2e22bf2598c63f22a52bf657e90850a6e2d046208b431896119c78e8b3716612d0629b8fd495fb45c48428b3b15764e145a04a0b8562367457e8a0b174e59cc50689db21ba2762505cba723de32a4b39936d14152e9eb398ddc95fb04c41588d9d15fa36ec702892b0a6e0e148108a0d216a41844ea80d110c22e9c72e89cc9c0b3674158813115fa36ec8f793492ce937764db89b52cc226926ddcdbb241614044d88983136936ee1c2815f15320bcc1868e7c9b3b0ac41c2815f02620d744dcc3050a021bd40709301021e4bcc4dc4a0b94162c126bbc543216934465068b048c0313cc37886010e6933ee234928299eb239c43149838a6e260a261c4c30ac932c619492b3065d23a6410913511d132b690c8b04995328345814c9f86da570a5d6c2630fb52c6637a8305218e2eb257ecafd193e2c6457d4c9f95fa2c6455e4c879576283457c4c418a6e2d6e23b911f20412c661b38263072a20644109061226a0e14b3a8b191d922aea158c13116b60ac25dfd6a7204d2d6e0ac910106b90ac61588131177e1d4c1ae86270a921bb406d920d225a0344913836b0e22586c4f982f104ba57045ad860d19ed27ce1b589f307292efe158813106ba3104643836b0a6e0e145df89d9244e46dc0688821226a48942748ba713ed321e1b587110a6e0d048859677229a59848bd88c105e213a489a856508ce13cc5df95c1139a183403d930f222931061ae8bbf142a59844e94bbf81d62eb637a80e126020c14b648e9b0e6d26e674d873a856304c41ae82b113712ace19c89da8563189c9628905056126e6098835d13720cd419c8341093e5b4458786f501c20c14aa84a6180be116c05c49b982620d745308ab301d61504b688a23175a0d9c4dc4bad920e241427992250aca13a4233846b13f25bec50249b989e6218c43688e7104627248db89db0dea26e257bd51b2df2321a559d6d1142d2986098835d09e65b4450b85411446260c50e49f39032206c88887c913e5036e31380da937b19847258ed090ff1244af8906e856344b437685490922156c0928753137a1dec3bb835920da190425640db8ea604941ab8bf10ab6152409284910ea614b4896948500921bb4279835720664b8c06d908320da57c48a985a310fe17ec010873b012e0ac464d49b98c1a0c0c8be873a930711dc2b288630ed31f2441c90ef0ed126061238f369127091c7844769a9ce)) (q (ReplayFast.packedGroup 6 0x280450689db2dae269206bc36708960d640988aad09ce280c55e85472d7e13ec4db8907120a056406b8570957b5a3c364870f05ee413a501c44b06b204c455684e7141a0ac44ed96d72d1e50ac17b95a294031d7c7238877813a0d5c0538d5e889721dc44f844a8fe3139c36884a08897112c55e887702621fc4b038acc8fe321dc5068159026228045d88e7d06022c22225cabd136a0494225833510ee1e0cb4284fb02b20ac42aa80eb29ba04c43868a0d0fe2280c23f85710a322fc44ec80cf2bb2048a3f8c9d90fe24c6c4fb444b940242c409888772d0a13ec0ac8aad09ce02b41b7870d095e0e4cb0d90ff10322074068850d107e444442e8ae30896543439380550caa126c501847f0ae2145c3db948324fe063c73f8e330622092472244c3ad0e42ec2614abd90ee0d04257813123be0d7243bc131157a32a4556853d09ce28344ec836d0e1e0bdc810884f93c21f5483082730be22064180884f10ee391a654cabd14465b5c4da4c9fa5b2104a55ec3411579321e38782f717592af655e8aac988313ec07581591d463a2c9038702957b2af40984bada39e1c9a55ec6d109ce2af2556c4af06b9283609882f9095e58bc1ae488ba34626c240fc2632d0e0dbc90744af903e2ab433f84af22e2222c505d5c11415222e506881fadee12bc8b8881f0672269240fc131095e5bdc17b8aad0ebe13bc2a2856f08ce098c928881d103e0fec44689a9248226ac32d959b0d2a222c7234aad895e2ab4904917102620bdc62084af155a4824b7b89b0955b04c417b8bad095e45c45568c41941a57048fb4aad895e1d4c74e86c9175a5bdc8b8836715592eb6257875322e21d7c277854509221554ace96bf1d3a391c8a18a8d19ce02743a98d5f1a2a1dcc6b881e11a7a34c25d3c25f071d2ab60988a9b155a46dc276904c974b4e7c1974b7786de53525adc1f3206920361bb880c969b4d1c4f3494b929643ea5a2c2f72b6500b6379802c8a571d4c29549d183e627421e4c5ab07912d0ea6081309683464c0984b3b8eb23be240ac0291029201e3898806931308344c44b37857a542259ac5ad24d52cc68dc8130961f01149244b0d88fa3b6a585c88702610ac638f82b0960f19a4332866d017e168a57ec2fb20e12bee29f94ea95f302448454ae1868e48aa251c5cb09452b3e2e195449417384c098494b8e3e252a257c4af21cd22968e282c51cf512be4528159136a12bc44fc13105ee227a257c4af114a288a4bad0112b11229625781591415227e1b88974895f12bc44f87a52752056445281309587210c1c548a5936a280c4fb836d2c6a1c3c07383dd09da05141c544af913e22942a291c50dfa4ea405f86e909de1e9407084af001a44947cd8ac30682124400393a90aaa36fcb3f84dd0e3604540c782c5278d2b0e9d480bf0f4a13bc2a287ef095e00345d748a5914a56ec09848a5913e1e940ac8131134a26a436984ed2b06226c452906110460d9c8e84a059b3608ec7bb489f82b2227c5618acd140a04c2561c131113e56ec0ac89b0957b560c45288232309282e1a081312b7636c44db489f82b2227c09889b5140b576c7094a0185ee04c24facbb102611dfe921938e826304c43bf49e181ce455c81048ffa4265a1a3f8c6611c964a32098c7f12dee04c23f8c8ff22e21fc247fc131056223fc33f89b3143e1fc490c83411b5e288499a8355268923fe15888ff143245fc50f4975901a47dc11e825891ff04c41588acb15a2227e1b38341113d23e616182c521291bee06886fa82671f2487781332c0a1d9244fc2630a8615ec1ca851110361f2487781332c0a539a2fbc1cd0c590e2633381cd20ed0cae2a0809d04be47ea098c5f70efe13d4158813107120dac1958537113e46dc40c8821222244d491284e90e2227d494693cd1401227e15889d68bef17dc09887f18562227a2fbc2b114421dfc27a813107120cac15889d711fe16dc29b81250eb20e048ed83670fe246dc3368821227644d426c87190aca119c239929513ea46542fb95a88fe30ac44eb8a01143e46dc2358e8f104116de09287590702476c31396208aff218cb38438b883e33ea098c2b102620e2c3c1877f22e21da42bf90dd143d15fe15889b2871723e409883850efe0e2c2bf835502be0e242db80e1060205ec13592f32a0643b4169827d13c115fe0709171070a127c2bf815f29a515fe29b82b10afe097c1b3839525362064274906120422aba2bfc2b10fe22b8483084e90afd178e274959287171dfc1588b4f02620ac4562811d22e22d342a185e320421f543e48135013643bc073836901c22ddc860825d05e238dc1aa817b05ba4d74117413182621dfc158917112ea03841c4932706aa3a2c9aa8355060205ec1c582d302920c844f9cd9b130708d479b4975856245c499a849f056259dc50f4131856204c44ba834113062d148b88b5693070d04092838905621d641c091db0d22287a4bac2b106ce28841c0901d07020e24092875923b61a441589335072a206c4e288e7143d112e330844b2519178e158897512ee0e2419a83410f5e2d32160cf671ee20b1416082ad05863dec75d8f5b1bc22e94850803287130e241588a1887130e2415888f91306178c9c5498382620ac41ae88f922e24c9c9c548f98562288244fc9b3141a275a3b4cb4f158a48645a646018782) (q (ReplayFast.packedGroup 6 0x19ee8b089ae8c770cf42d4c0c513c50ee6062870f15e6470458d433d87320cf406283b915522aac5498aa70e22150c1ba9263117643bc63690b715461b243ed449fa31653da1dcc3b92162115c1b280c513d25b544f24457818a27aa1dcc0c513ce05360ac90e702990cf619e839986a20574745433d8e3e031419e815921ce538c620433d818a2aa4555833d15250d062a186d321e90cf62a186d306ea43d216cc17f21d90ac67f1813185b2366a089c70f05ee1ca206bc6c90da247141ae40c582262c2c8f580d706ce044c585886d104604c406282f7072e098c4d840d7856203141b7878301ae0e149d342b186ce0ac41808113161621b4411886510ba2184404813109d603141a083570e1e0bdcac1872907260e5c36485e7067a097467b83b91522247c31d4341818a0e641a089b48733044c585886d1046213c0984339a82a1852158c11316162184830902107320cf419c8113161621b4411886510ba04c427580c505620bdc905942b150a1c9c3648e592d9a2a6a1ccc9e10227044c44f813101ae044c08e839912c228421ccc4570e8a035c24f8399067a031457a89c0893f0d0406b8a1488af2d0c08942c19ec60a4c7604113818a035c4d740c58226031416043b982f6324c0dd827305cb062c17240c582620bdc22b81311616219442e84eb269a1b2438687290b520ee4436882310c24444404836f14025434947865d0cbe08f43a48283093e234446780c4893f0c0464b827305c9115e1b78b40877304c417b81311616219442e84eb269a1c3439485a910da208c430911110120dbc59883972a1a4a3c46988d70b9e1d2c4fa432b86b2191433d42c182260b0409882f706de0cf419542c1822604c406b82f711ea27041b783b9229a2ec450a82c114210ee606b89c101ae0dbc1dc89d3067204c406b82f70e1a586c1c98819103a2024888885d2a1a08f44e982e505da0a5c52543b9877204c417b836f06b204c406b8bb1072e206440d91110f92543494785110a0a1d2422b833913a5115e09a809b0ebe23bc4798a110c8a09ac1178f651eea06b43c08f728773035c8f7813105ee46cc50a42c186c204943a98bf1019e05ec18080eb0ab609ac87693bf039607343f9827d0642168c8bc9275186217e4ab38693126d044e08989070772044c12f8745067a074c09883850702115c13882c088af1d14089812507021d640e9809d070a035c88180f126850b0617b836705810ee63a2811301ae0cf412f838503a60ee413891030de245dc09882f708ae042407f810d093d1bc60e9888125125334610809d1a6d127e1c081250eb203c41c280d703a6127c88191db04e2097c2ad9267255e5a7c269871916760a0400f8bbf18424cf422c8b6502f214b41ae8abf013a1dd49218f7e893f0d8c708445783a638e21dcc1d3070a1d6409289bf07020d8c8e44113824a044c454917707021d6407883b908ae2c2c436882302620bdc24f91291385127e0988b0b10ca217438784eb05ee1ca42f383671682097449b4457893e0e1406b91031616219442e88630be204c42758b4508ae0d748e995c106ce2d0222bc759024a03ac2ad849109ea152422b852d09be1bc438587190e4e403494b449f961621b44118131230a0d04b668a1a877304943ac838123b60ee44df924d0d220d6433692af11022efca6643b98eb20e0409280f122ee2c2c432885d026213ac49589e1066a127cac1830104d60ee40bd86c91d5924e613583b8926f05ec728492b961621b4411813112564612478c0ff2c8d22a60898b0b10da208c09888a92d9a2872454c93711e22c2c432885d026213ac075855b13920d9c387864505ee560c3948b410d92179c12e92e311520c040bd81bb2a0a070c28a81050bc124de55989e091e327841a08a2291530c04b1248578cda2efc6fb411382620bdc089874507020e643a3c3011c490e6619c80d713a5044e09882f701ae044c9a48399103a217440c88090e8a0d9c06b838122ee4d247df830101fe274c1c081310e1e3df470181a51f3e3b7c13982ab14960ba23a2c0d7142d044e06b811306820ce450b88f113a6241450a4113915204c417b8a030cfe035c098811315d224dc49c89bf06ce271c2a1874515b20c047df411386ce044c1b38747026219fc06b8a1511de23cc4e985430e891d1e1aa83011f691d1640e885d103643bc40c88090da653e4af687650e4a1d1c3a284ed23aa169c2e888569407035c1c08a1694030dbc73c432b84be0e4440c9111251e144419549f5847a1d2406249e1961621b441188a8920f2c2c4368823067a22a68c281309117100c309487788663f82427c2f70725112e03d903081af035c44f844a895f11fc420444b826212bc1ae84e70896035c427835710ee5a3c3649315026121de4278131095e0d7427380d70276112c3878e2d0fae0bdc1b489e11686217413991432b061b241808c92909f213c33f80d7141a282a427c13105ee12bc1ae853d0262139c06b844b0ebe21dc387902106d2213a43bc0d708961d7c50688a913a9035e09882f710ee27d406b4877920e26c4483844b0ebe283425796bf1c8e450c43b9209152a222a483d1dd0895222e90485470ebe1d4cb5f8e47014e02746b293252b4e1dda06bc44b01ae241cb5f854704c6222a483c75f04be391a482c3810d21035e06b91430896) (ReplayFast.packedGroup 6 0x8b44b387df0fd60a9403e80850146366c00380452b22500a531d2411402378c33c89ed1fc6298c3308a7c95eb282c1f58fe103a607f41008edd1abe265c3f387e90f6a205c2198fdb16063304b4d8d9b160a10c457a4b0589ee0fac920856f140202e42038de300ba06fc4f68a0896070fac0da819b08123f7c7848fdd0d123daa505ca0b1336283457acfdd0ad63a2a505cfe1160623bc57a8a0b13352c0e1099065159711146af4a0b95fe330479b8fe103a63b74116896714161f7c7f187eb054a01f404280a31b36011422a8aca95ff3cdc0d3819b045a3c246f68afb848e366a57ac1d303fa072c1008edd1abe00bc4cb87e70f7e468c27d91a70ade42046cd91a52b9200547f18f0915c3094c7eb4acb9fba2b1e2168fda9127224c6cd48d7886210bc46b4ac1a922366a55ec71129d92ace22a9044956300547454aad84d6029a550c0a30116260a544c6a715112a6e0e980a4952b08f47844a9384aa3f8a544d6af1fbd299e2a3951c94bf098c4c84a4b9fb621dc6af4a0d88ea264a4f6c6791fc619644f64a0b84363f843408fdf033a4eca236c46d08ea2cb2504c1b3036206940cc8fdf19823b7478485ad29264ffc7b540af934e02bc4ef4a0388fe28064c580bb1b3627e6057899493eb53f41ca49ed94fa196c53349e1878e297a4b0c1df1abd0ac61188235046e0ac2454d2cf1fb610cc4548fe09257294c368835c923f12347ee49078c9e233c7f048f395620f1c56048efa0b6121c7ee48d79fc2569c7ed48d38a7e595a468c6591341233e4678a3f0c6e29ea467c6310c6a391a45ad5bd14e922a674b85c71e6e522c429c2371fc51f462c785990c9507566178be903aa2fca09bc53d2356214c42687d1116204dc288957c913f13ec447c0eb2439217e0f58e1c909f3a144478e1c9063074c138482b813a356a3fdc4a920d91bc618b905e8d2707ac5fe43418b1e5c1219eceb11d1505360a68693067a074c053809d0de105361a0814d10561fec50a482b86821a4c4159161158d20ae0a68743067a4f3c76988aa8ff704ec9b647db89ea1e1e9218c428d270d042d443b986f23064a274341829a0cf41a0945507721e1c34988e313b11a4e0ae925508ce44041ae90490a5e0c2c069811d03a6029c349864f0fb61fce04e86351ae11f6e50d809d0c6e2becb15469383a6029c51b92bd10561a4caef930c8d27123c3a193790d261394455854f13d91e1ea5d81d3014e1c0c76c809d1ae90ee6a2a83b88de30d4c6af43b983a652ec1dc86f10cfe2b74327809d014e35c2378c15d03a61bc4185916115364af404e8a95014e20ac6b243b9a9760d740e980d3077219fc327809d0c6a35c46838e0c877352ec1ae815d03a60ee4378830b22c22b3495e809d014e38fc55846f183a61c0c8b0894b013a029c6ba43b9a9760d74069853d02ba1d0c9bc86930fe212e427288ab116644443e7878706ca1bc492a8467013a18dc1dc46f182ba2ee456592bd155d0d060a6833d0682047432bc541013a0e663ed813486830cf406283990cae0d0486a465783a60d8c0e980a72d7118ee06289a687330cf431d83991c8118ee31d81d3018a0d8c76787031d1203140ac8a93154e2aa4a5f8aa28c77439c1ccc0c5068305644d3414d867a053450b84570682276c0ae945503a60e6432781d31446027405386371ae10e6692a846722020d749168a23013a27e436c863724d10d064ed945529760d7408e80d30de230cc9728b570fa222d4a92414d818a053457991611541053619e80c5029a2b248b08b2082a751fc0a9414d829a51541cc8543068252ec1ae80d302ba4954233809d0c6e2bec1dcc7fb25c90d060a6945507320d041ae80d322c22b4c27388310a2230ca1ccd16115a90d06a5d814d818a2aac0ac80eb018a0d040a690d5164a2cac8738b1b2b961b6406988b310a2217c6d98b12868305640628b2921ce0ee219ec39913a618ec1a08399067a195c50b4781a4322d2232bc7810cae0d723c0c13b22921da69b68a14868318ec1cc833d0ed22ba45738ad906ee0bd41a089c706a60e8e1d18fbc8ed31da41ae8399067a1e045808657169d1e065c889d28ed318ec19e83990fe60d443b485490ea65bbc3c0938515fd1e061bc83a31f7a0bd49c28b4687470e8c7eb47698fe60d4409d87690f0232b4581478185ea1e0412c880d0f52034411e827304d20c1c63847f3969e2c1417a8351060e3ef23c0c11d0e964a643e391d68c7716a41ccc33d0732515431d474b86ee40a231dc75f0c76391a392c49112e918ee22b80c50c76272c08e92992d961f1c504835c8c7703144e5863b08ad195e08e87db141118ee08e80c513ce2d141bb87112532096481487a911361f1c28296bf23da2794392865722de179c4ef968313b90e6619e874b0f02057431d830b24aa4404233835d0732271c00083ff22d21b245de463b867a52ec1cc89c715ae545c31d47dba5321f1a3c0c33d0e961e041cc8ade8f030cf43a594bb06ba057408e8399138e2b84000474b88ae0474062915113d11d2611a8d9a8d2f1d6c5d243cd88da0f3233dc8bd228d0cf619e86970cf60cf42d48697a3ba0314a2a89a6867b031419e89bb0d2e1d168b08a8a8d2f0cf44e380c513760574a5d800122c22a14548869715111bc636c86d716ad1a4e36c863b8a8642da19ec63b067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac784847d1b3616fe02e80b880db2a847f0807d014e080457f8027814e084c76e82011e6e074c2ae8cc1004e00a47ee89670fce1ed42df8d9b00a2093c7f186a5091a0fac03645bf814e074c1098edd12ce1fa440b85b304023cdca1992c91fb63f8c2df8249091a3c241f5819d15823f7a550cacb1bda366c01c8aa11eed2b2e7bb8b030152010c5658f3690a7214c7bb4acb9596028a581ccc11fc23ddc76e81ed12ce1fa440b87e70f6a00a403e855d014e089c04580a3008a3f6c2168fdd16063f8c5828fdf0d165abc7b58dcb1e124b846cd4b058d423c7c2468d9b07d6372a581ccc103da259c3f488170b6608f41218f091b3641ec7ef96af15812bd61188f08841f3ddc01c820f2146029479b8acb810e1d22107c55d041e3cdc11b8fe30d3a4f943a4491f8d4e32ba43dc69d257d21e62d680290fce1fa43da88171b96247a1f9cedd0b5a33047bb8029091a1a747f183f31fb65abc5e9887910fa1f843da81751b96074c64694391b350e3676e8f770b761a9c43d81d3071921ee5878fdb0b721574353848d07d600a4a4987e70f6a372c6cd887b1fc608dc5db8f36958f1ab46574ac18d022e5a2dfc67f0d5a1a947ef8fe307ea2e5a013cedd085a3f6c2338cc10052259c3f387e90f6a205c56085bf0b923f7c7f283f70d12009c5048fbc9583011466092b507b20fac278806b009e01440298d9b1e1206748789402940308c45004003804a000a395c02521021cac6e548119abe33042e283eb10222a2676e8cc103a6077c2e68f371fc6188ca4891331cca366c33f8fdf0b5a173cb4d93e70bd920466af807f1dba009404f87bb0fc61ecc40a8fdf033a20447844a63998200941f58edd03f2259c3f380038f7e1ed404f800300d5280e79b8a031417366c43d8852940708ec500c1951e1127d62898d5e8917122c79b49f383fa4a424f6cb350fce1fa43df88172102247e5e98d9b1fc621ee34e93e490e709240cd8f0890b74b240cd88928cc721ec3d98bd300d6372c7f180531b364504784448b8462065c78440319abe00c476e946d02ea2e6c3f380030915144e2178fdc887f01fc04f87bb0fc6524a215c1751db90fbe6af807d0aba22a448f411f846e3cdc31183f50b562f4c43c887d0fc21ed459a969b1dba366c1049090818711dca8040818cfe01f42ae84311fba1ab43528fe3010210fc24240818c2e3f7c2e785a7198201f46288c5508663f6c8328edd03f2259c439948f0fbe1f9c3f485330856506427483ef10b6205c43088650cc617ac888870d0e8655d426285130186020408f407f810601fc5608f36920f1574246814687e7171495a404b87ee0fcc7ef804b1fb523be10482b091af090c7f148a9886210bc7f090df1fb5182683296ae881310bc7ed438d8c9a188c6464085a11209047eb407d933201f47bb8085071a029c6af898d25a651b40f9803d1fc259f474b86230b8e1944904931722e2241a1c6c08500fa3ddc1c68409231e12042a28fdd0c12357c6f68ac713e518260e4842f1fc23fc47ed4409871a02142048d5f1bda27d4b428a02881310241c6c08500fa3ddc1c68f370c12357c6f687488c130e344cd88d709ee01f47bb809b044a182423d8a012a4e27b2304d247254222a21c6c99b1416235c03e8f77039a3a5c5318a5f0a8e54f4a5a83072a09021603e8f77071a029c6af898d25a651b40f98fe10b8e3a5c31186512412264c042906515110e3603e8f770c12357c1c688ef09023f7456382b185623cda563c1cb041e028c7f08045158d282e7f08631133e151c98148ef8c12357c4cd838d00fa3ddc5318a5f0a8e15144cf955f0c62056c7f08a01182a56421c6c9f5071a11fc4778d9b00fa3ddc6298c57046a08fc7458f371fae15ac6df48ef871a27d423f9018871b01f47bb89f5071a23ba4fad24725ee241e7ed87eb93260f1c1ae460980fa182420484f709023f742188fe10c7a4c8c307939909b20f8435a8a01255e19f2204c07d054a021423f869d14023f8c93384088c1301f47bb809b1336297c3f588d714c6151c2a288a9060e08bc0e1860926b1235e03e8f77133623bc5068fdd071b266c52f87eb08aa0e344f947eb9fc65464468438d88aa366c11d823f1e123f5c2ef837d214d0a9604d8fe1049608ba03ec07d054a26640538d5f11ae1fac8c7854524120fac33f860f0362069c0cd8fdf1f7a33c476e8f09005e3dac43c87e12d6e0a0c150838c91af0a940538d5f133201f43f584f709023f742188fe10d3e1aa47f196f308321364b3f84088fd70a940538d5f133201f43f58fe10d5602123f5c2a5014e357c4cc807d08623f7423f86a51fc628047088409932a19844d042a584d601f64cc807d120e151ca3c82708497419422241c988663f6c204814788623f7203ec1d304d201f4101821b042a3cdc6af8edd0106051c53185470a8a54f403d81c91822171400393591fc609240c78f0883933f6cac881751cee1f7c7f187eb0c3607220a3cf370c5e09746298c5711de0a947ed90832b4e001c873924708ce092c2a281471b35092e125899a828f00540a3832f0ea65502125c24f13221a5412589f4854b00bc04181750fbe1f9c3f587bf0392420430d8d9b085e3f8c22a8fdc810b491c46b8fdc80fb3f845058af514c6151403e8213259e2b2a03ecaff19823cdc7f081d31dba) (ReplayFast.packedGroup 6 0x1cac3dc8d9b0f7e3f743d58fe304a61f8e7eb80c11d151efeb4c847913c51ee64cb87e70f6a10c43a48fdc83931ee433f81c90f773cdc100827083933c240e4820f841e366a3dcc1b51fc22ab40138512841f083c549448b83562be21fcc37b06fa122c508899b197e26c423383f923c91d263a4969a8f57174c559479580522d744b3474987d61232395c99b0d9703144f246af847208ec7eb8d9b06f65592331cab31541187e11e8fe28bd7014cb4c45b9813a26ea245d3510cf2429c948848a8acf18dc4154533890a1aba289cb1d018a29c2245c5dd08bd111621f8ec50512372221fc287053e37aa215c5d10b5a17ac9ff9430883318a495b44159f2e11f405f9152880f042c07c84de880b297c4cd44018dc242aa1fec92b14a90fce2ca95e887df156cb7540ef81de05521dec4d30a4a1e52002c00516f10e369678407248d0ac630e869f04062e4c3a98759051e192a14ec2470392366a110c9811b35086e35291a51566556c2ed92ae841f051c79b8afb028e3cdc0e4ce8b002a09147eb41478c52047a098c2551b3652449e3411f84024dca04fcab11fad021610390a8810308e403fcfd706420b847ce407d847a3f8c9488aa080cf21d46cd403384623cda018caf51e6d000e0018031034e00c4033804b1abe3b740198fdd00fa01fc04081df1e6e52446cd842f1fb617142e68fe3205e11044ca4081931a01fe0198fdd1dba019c00180310096357c017807f03a6027c3dd87e3085e3f6c74d8fdf0b5a50c203ec067000600c402588a91abd00ce76e8067000600c40258d5f04ba01f42ae84670d56123424484050066193c4cd898d03be3cdca4891330b86472c1ae936110ce2234a6d86551d8500ce001807d0aba00c403382031e6e216c4398fe28063000c03e8f7701023f7c0428fdd0d1e00c408f89f51fb61004019898d133631bc23586b5190a2652019c0330006019c7bb820914023cda08fc0311abe02147ee88a900050216001803300ce171c7bb811f10f602147f1411f800600cc0338f7700fa15741048a02810b065454a4081806606bc00140339eee000c0338edd00663f740188d5f28da00bc2178fdb1d36437c7ef83eb0d1e2cd4a4787e70fd23f8c3df881721023dac09840339dba3ddc001806700fa15741078d5f28da00bc01983eb081e3f7c2d689ec80673b7403e800300ce083c6af802f28da3ddc86f8fdb08560fbc3f3869d0f7e3f8c8408d9b046e3cdc0428e8a8007019c00180330b8e08542e68fe30392357c08f8fdd08ba051c2898fdb259e13c40d4819108323c241f082490102188c79b411f80ce000c01985c7042a1aaca99864d0c3e047c96791872485047e00180670d5600cc2e382150b9a01f42ae811f2a6606a47f192c1099a48bc468899a8393171c10a85cd0152010c79b927d03220a746cd40338006019c03e80331fba07246af82211fbe086c4088408844333040198fdd0392357c001806700fe3b741fb842f00da3f6c2e28a8884371aa406141c98006012c033403399823b74014800300ce1aac0258d5f023e0fac4088fdb0b7210fc0e981df15124f5479b85c30b7652447f28fdf1b365a6c3d887e12d6e00cc1419159201a380208fc00300ce1aac03e855d091901b60148b591029012e10d80a68007019c03e8f770006012c6af811f1fba051c0e48415077e4b3c27890f108320f84110808100da188c637422191de019a0e4c0030096357c08f8fdd028e01f423b860f1335051e8328408823f33047bb80030096357c0a381c91fbe0fac03385c70442263443d8c6f1fc6188c08f86511fb64b3c8b892428443019c03e855d03a608243958a0b1e6d07260338f770d4e3a5c245414799823ddc0258d5f004a019c00185c720ca3f6c0a38fdf2d5e16ac33187bb039221ec08f8fe28393074c104809f01063cda0a3cf7700ce01f42ae86a71d2e120c79b82371fc611540cb88928103171c0b38c810ca101b62358a3880973ddc00180a91e6e019c110804324fa1d22018cf7700ce2edc158400399823ddc76e806700fa15740258d5f28da263404083eb00623f6c0368fdd000611dc3f3899b166a183c7ef406d87d6101c036408180fa14cc033862f0aba264c23984e91fba158424688630d4e191441c90ef1fbe267c1fa95b680973304033807d014e074c02583eb01023f742358477132a266c1ef860f1999020676e8f770aba0e34036cfdf10f22052025ccc100ce01f40368fdd0096264a036ccc10aba0e341f98fde80cf3f840368d5f028e01b46af8fe10102019c76e8f930889019e03e8877010201b46af8fe1039215745638fdf08ce123433f86a51fc6173c30b81f902c2169c0338997291e10cc3ef87e909d23f6c3d588170ace00fc92c88710bd621947f288330d960ff41de85888103298c0368d5f198221dc7f0808107d62b046cd84331fb6101c7ef85a7004a5a6c3d881910f723c24b199080958321dc03e855d25923f8c531887703223a2c784801515c1020643b806d1abe3f8403e855d01021232531c06d1abe21dc7f0807d14c602044834a6380da357c5318fe0954308ec6cd487780da357c7f08147154233040368d5f158208bc7c988771fb52b060368d5f1fc23ddc0f9898c954301b46af8fe11eee07cc0128431131a3f7421982a504563f6c1f584071fbe1a2c2d38cbf1336)) (q (ReplayFast.packedGroup 6 0x314013869d1fba0fdc11d8d9b02f2099c11887f91e6e1ecc5db84548403009c34d861e826304c47f1417983a64a44646820118dd01f62d38179004e524403e8f3688ab5a646af417999823c240298003018a009c7bb817908aa3f7411e8fe30c8e1a047ef81bd0d1e0fdc10082671abe204c3fc46819eee009c61c82390c9b0df47eb4647804e18260e992be88ab009c0bc8f770b4e3c24304942d03820bc430f80270c3a115405f955b232a1d643cb8365074518267bb80270b67187c30e8455256d10267ee80270b9a029c2e284091abd169e6cd8f090b4e2a4a042c0850c9d169e784866b04d2169c01382690b9a171c18381be8b4f366c0138a930b761732245c20928710fe62c583f888db25c450843f98b2619421e4c02b07910a768a990cd05390cf65978b3308d22ce2152c55906490a768f486c7203d095623b846c84a316b43d5424b89e61b8439a422187820f0c499421b8c46086a0f5cbdf182607ac5bc421b8ea62e4a107c75318cd00160028c1284034d9c9db41c999ca356424d8d5c815707646c740859e0e021428b85290155021632686211e0d020697d922e809f170c76540318c8e4b32013c03100063f840628027009e06447bb8197032a3f7c660868b010202146af81f304ce1fe43d981391b3621bcb4d83eb054902060278031004e06447bb81931fc607241db83b1048602046cd41c9809e00c40cb8fdf1fc206443588f770d161b2c001406784863dda027c0270062080402780670bbe0724853837d28b507261078edc80cf013c1008f7700623f8c03393a10482090c7eb8d9b0392557a033c2010062009c7bb8fe30486019a027cedd1fc208047bb81ed0062086c927804f00ae1e54660420f9fc23ddc0f685b30006031433f87a7041d086e1008003018a3b747f08f7703da26ec11780311fc609041218fd71b360724745420f8f563302100cedd004e00c4100820f04d221ba107cfe1004e08040a38d5f0062066c660824b04350806018819d1fbe3f847f186810402083c1348220840300c40ce8fdf1fc23f8c3408027000603141258b1d0402357c0fc948f07d6241a100c201014d092e00180c504d6029c0fe89ba8443029c0fec1f91abd009e7f0803103fa009c1108f770d16065c7ef4221804e0644018402783fa3f8401880271eee1a2c7ef866320f6366a013cedd03fa19fc7f08031033a066c7ef8cc10d023f8c0138269014e357c10dc7b90435009e76e803103363cdc7f081e1000603144dd822d004e278a0fecf371fc200c40fe82210322064c7bb83b70762198c6cd81490392357c11b8fe3086246947ee422183fa3f8479b80311dba07841078f77046e3f8c331821b8272366a107c26904de270a103c24d1d6107f679b8003018a00c40fe8191032e4fa44dd86630456366c42992e10d6e27920fecfe11e6e000c06280311dba07844dd822d044e066c13580271639072602e81492a9d02060a4966480ff318497e406993fe198450e4039800e35fa018cfe11e1200e40348f77006201fc6af81c91fbe169c345823b1b360204245820683933f847bb8d5f0476366c04081ad076208f47f185d306fa429c307824a81033ddc117808080ff3ddc784807f0476366c0e48f771e121abc0de407f9eee3f8403f867f0d061a347f18fdd0ba62acc50241b783a6074203fcf770476366c0548edd0f7e33040db8af8806301a40188f7680d300e47848fe104ba01a47ef807d1e6e01fc34086891fc63f7410d8d9b04a20cf203fc269014e357c2d3826f04ba01fc76e81a703fa27cc7f18253067907f66af8cc1004a366c12a82511fc60fe47eb407f83f2270a03ecf0904ba091419e4069807209a41378f091fc206a40da81b31dba33047de829d1e6e029c6af87b91b364a447f1825300fd00e600180c51e123f840348fdf0b4e00e47bb868b00fa357c0f9823b1376366c117822b040e07f4395420799820094110407d80723ddc784807d041e20441038ce31541083e03e80690072281c0dd41fd8d6e20f4358407d80d200e47bb8f09037a2044103807c80733f840348fdf1e12000c06280391abe07f40d381b11dba3ef40fc89bb04d608b439586810d123f8c7ee883d1b36094403f41fd8072357c78480691fbe3f84660820f0c1219fc34086891fc63f740fe8f37048e366c8d295272ab507f633f81fd04e1182666080250b4e088665f83eb0c11083e01c8d5f00d23f7c00180c51e123f8476e81f9132e26ec3f4826b045a205c3dc93571b363f7410d8fe30d021caa01cc069000603147f0820f034e00e48238edd1e6e078457f89ba841f3c241108213008649f410742219fbe3c2476e81bf0f761a043448fe31fba051c96482208f772ab43dd81e1048e28246cd94332d5d198e4c18f768393081c040d2910c3d01a600180c51e123f840e48f770102357c0f989bb045608f47f185d300d21fe45ad82671fba19fc3314069800603140e48f771e123f840408d5f03e626ec11781af198200940298068810307247bb8f091fc2020433f86830d1a3f8c7ee85d30476366c559803281033c2404080a9102300cc7bb40819fc23c247bb8003018a3b740f689bb044e1efc66081b701023ef23dfc5b303da000c06287ab805222120e4cf09000603147f081a9036a3b7466080530392357c0fc899713761f9c135822d0f6a) (q (ReplayFast.packedGroup 6 0x37b416782cb00d247fc0da8355062226ec3278abe88b3031404e857c82f326844c8845902f20cd439591dd1b9a16ca323c84918f5153e6398c9508662e1a22cc9a1004e05e4a63847f017e151c27c83351322231c8ee84590b66263c38880e72cc51166377830522cd05e619a8179133e26444d08d7b0e5505e60138335133e26444d08179132a28dc23f854f02b2491c2d385b306ba11644c783710e860cd41aa8085131905e64cf8743066a05e423384810b4e0f7432387850b65191e2d390b106ca26f20bcc7431322491c4fd85b302f233c417890fc82f30d7424785a707ba05e22a7c47f146e13e4678860b021243c222cc53f08b10666356873680d30c1444f82cf2571009e013868100d1009e013806900a303144f3402780d2157419a814d06ae157419a8069029a0d3c2ae833500d20534062854113d627a4386802706ba491c2a280510e560f340cc89df116211ec42e85a709da17a406b872280a3491c23387430e1a11fc24089df24da169a013c0c513d21d0c47088dd091e1264abe80270da2014445588b305e20d9488888512a764a4c63d85b30caa277408e96f30a9e277a034c069133912761ee88b888b30f1c27286d9276a1272034c06906a601a4a5d80690c8e0d744d08459133d01a632383350cd6262c4d08991131e0dc4386806905f2267c2a3884108ce1adc87f839306ba1d4c28885050a1a206c52288390d9252bcac387768cd7191c4d08991131e47744cf96d929a9191e4ce834f0dc2191c19a866b0a8a262c4d089910a7e35f4a67466b8dc2191c19a898b13422644335835c8c8f191c370833521620d946c089a08dc30d5c4cf44598da251e429784fb066a009c3f890b705e20344455888f222255d422c46cb929623cc81b8ab88d8f54d484d46b785f20dc4adf890e8d5f29fc0628b268d1f2c8c0628a7a8d1b2aa40628a308d131c5427c9105058a1cf2343c8f921591a1619a855d02991a062ae8335069e053233ac383066519ae1b8919a8cc70d6472341338a8604ca326c9cb109653a2323c0eb02b21514452461f8a8a59ba30ccaa3018a28a22d9c9a7018a262a2d3c9dd018a264a250d0930c221cfca5142c3826a04bc29e82c2891713ec963445985ea289a220c6191cda0aac70c440986ee2aa21fbc9e706ba1b5c4e542d5866a012c8e289a70d921d949fc88aa85871bec1ae424f86d2039c127429daae6263a133d5fd217a583a127c63304ca5854127913c84a359844c7424f8a0e453a120c2630a7e0db42bd85112279081e4c78d871341080641c90ef2b6d066631888d282f31394996404b82b2012a098c27f0665027e1bb93b0810b569412f94f480d7139c368853b094101a6062898b131e0dc4a7d40519b0227a2019c0331945012e27d8ae305864b1a019ccbd196d00a629d957c804f14ec36884e71159000e019806700060314013802929223cdc02589e513c611dc7ee91411fc6093404f404b9e12012c7ee80670006031403e404b8066009c01494911e6e4b241248fe2805300cc0338cc1000603146cd80691e1206747ef80291fc6012c7ee868507ee1104588902f1629012e014803300d23c240ce8fdf03223b742d68d9b004e012c79b8203010900a601980691e1206747ef81911dba16b4660802903323ef46cd8051004e04c479b804b1fba0fdc03587b10fc25adc75c829f050e3f947008cab1f3904c6101886e809700cc0258cc080d3366c5498d9b0066019c00180c5004e091c79b8203028e5ae44dd403380d200cc7ee8f771fbe1a3c0338003018a330458e93bd1fba3ddc7ef868f000603141fb8423162101a6034907b004e16ec01980691eee019c00180c518ae314c784823d1fc6174c32389bb04623cdc10490450372116c22c8c3904723f5c44c89ad1d1500ce0348027006645047f18f7700ce09043f1403380d23ddc0138f09026206f4245803282633c2401380690b663dda034cf7700ce000c06280691fbe04c47ee868f13c904c67bb8d9b11ae19ac0348fdf1eee33046cd80270cc62edc4378d5f04123b740988b3480d3366c7bb88d71b36019c00180c5140a3c240cb81a100d23f7403ec9e508ee278a034cfbd1dba05a42e980270c3a16ec7bb8003018a315c62986632cce48ec437844d047e3f5c19082a50f221e4c7ce8ec7050e522c4458771053a0b544a0406780ce09bc033825d00fa009c03494911e6e04e47f182071d1501a66cd807d00ce06747ef826902f23f8c1278f3726a254640428fdd08c21a140344085810a009a0bccd9b00ce01f40ce8fdf03223b742d68269198221bc79b84090097009c0258d5f03be50c4098c7e70f6a1d22033c1791fc604c4033867f1eee330400180c5004e08041288fde82f304c409c807c8263019c7bb807d1982366c46b8d9b1eee04c47ef867f00060314013869d1fba0fdc0bc8f37176e357cb4d87b50ffa099c22ac1d310dd05e66cd82351eed04c6013869b02f1019e03e81311982019c7ef8f77004e04e47f1868700060314128c2371e6e50e424581d304a23b72098cf771b36235c7bb8d9b00fa009c30e85df047e193433a406780fa04c4033820180fa065c0d0956680cf3f8c0338d9a82f3019c7f14131804e06841d8837d187101f60138f0900fa05e434f813082f33c247bb861f1e12330403e8f7704023f7c33f80530006) (ReplayFast.packedGroup 6 0x9c0a2804b00a213e43ac87150fa6531c96e96df081e0d641898311061e029c138887b1b42201c55f816726762a5a028c04b02f2009c0bb8759066a05141ff854709f601440998e9d0ee61554392840f0fe61caa099c04b0a8e490419a8179028a04cc395811d0a8213ec9508467018a103c04e86352baa1f3441d843b083e277a099c3ff0b650146062835d0c76047402891b51395012e013817902ee1d640a28555066a04cc27c87152dbe4b74189804b0922491c87385450a5a189422684870cee17ec1f089ad0e79012e2a0872b05aa0d7406289cb13d2277436c80d30c6211d4025413382f205dc0a2833507fe014431d811d058601a439586310266161a161c0c506ba01a4326872a82ef0d5c27d82c3028a05e4013833500a21c543448687060a225437182cd059e0b5499f835d112a1b2439584930a8203140bb88dd11c227a44ee933d0c6231ec96e884d0e824eaa0bbc4fb191e1c542aa848720b649542b788ed0a2a146496e90d325fa0fa42038069249e18c47878fc91dca381c662805302ed0b5638a89ee85870b0c1ae9171028a05e4161835d0a8a13bc92380c501c2320c3f783d500d21cac31882d4858705e41c7811d028a031419a853d09f60e6c3af854706c24a847238467013a0b0c3e6883b0e5618d421c843b083e277c92089dc873705e403486d102f20e3c0a283350e5618c43b288b30f9e047406283352baa15f21c7c5b306ae05e4062857d028a009c0e980a70c9e5a7c13887671675051622c814507360e3c1a889c4871f05140ae92bd02f252ec1ae80270c8e116429f93a9066a186408e91b506ba276436889cf071e273230cc145004e11641bf835113450e6e0a2802709f21c54b6f839b2d9d05160bc8027028a59cc028414587fe009c0bc861906ba1e942d993a9018a02bc4ef89dd09da0f741c580e70e1e051230cc64707fe05e419a8619172218ea323c34f08b205e429cc0c50af91166013853921b214e422c81d3004e05e419a809d0cc65464323866b297605743818df1014e287c34e86371db235ba335c11d2a3202740e994bb02ba0d743818df1014e317434e89d90c6e43da323c539004e11640bc86632a3219541bf93a90c8e2a7455b94bb02ba0d7495e80d32dc22aba331c3530a71191e0bc809d004e14e41bf845903a64ea4a8c94bb02ba0d74381894b257a37c405384e708ce1a7436586371add14e60bc802708b2074c9d480bf018a0d8c29c88dd108d14e60bc805102f20cd4013845903a60d8c2a38de3013a14e408e92090eb24ea406285550c32317427d80a706ba02bc05d84911d3a2a343b98ccf19ae07846a78cd08c3303144e545398a8e378c2d94459869e11640bc809d03a6009c9d480c506ae5b5c05380bb015e01a431b8cd700a21b0c344445982f202740e980272752031422c813b014e14e222cc35708b2009c3ac8179013a074c9d480c50aaa5b5c30c84fb0a8a510c29cc0bb015e336a22cc0270e3e05e404e81d32752031424c8459027601a431b86d1014e02ec0578cd70d8e336224ec1b10e790e3e38780e7023505e6013838f093a14e40bc439b873e0e6c92a86a10e7914e61a890d9148105e61c7840f093a05e4013899f133a26444c784f905e659cc3958c8f0c620c347e8449d871e127429c853f8ebe0d7c723453982f2009c24e837f0e3e0e3c1a8837d146a391c36982f50a72193c46790051fa21c0c1d490e68a7328949d489f90176548a24ec38f02f2009c207899f1322263cab98459adae16ca207c75f0cc50ffeb6b8026871f009c1c7840f08b10e3e20783ff03a605e40138759066a0d8c2a38de31192231c4c5899d1322263c27c87152dbe081c17987d3061e201c1c7933b1329103e0bc8027081e0ffc0e98eeb2312233c4c782f5060e3f42207c3ff03a605e4013833506c6151c6f1898b13221cac17b82070e1e039c1b4839110322074830885d22de264c92089f902850ffe1ff8027081e116686c899c881f009c1ff81d302f20d8c9d480bf118e211c4ce43ff8e3e009c9d481d302f20ffc1bf837d1dd602ec4c5899f2e2627e431b83731b3e2b3c6d143ff87fe26420a2c37302890ffe01393a903a605e419a838506c6151c6f182f713162e9c4ca4399878e14e424e417986ae05e2103c265133505e61a7817906aa193c4678405272905e601393a9017e13ec1038689118e05e2103c207066a0d3c1aa899f13220db41cc839507260bdc99a4399903643bc4ce898d2b4a1444ac042c59d2210cc74f4207840e262c8bb8026855b393471d82311cc1081e0ac898a82f348a486882c5055a44fa025d2db1d2a213428693aa804f0e644d08399004e11640258353133e262c4cd81790a7e081a013c40f0aa21164013804b1326262ca5d815d06160d7492a8a37091e139423389950e22039c1ff83dd10aa1b24323440f804e012c27c855d066a19ac3409255029a0bfc207466b8cd6012c22c802709f2262c4cd945528f20574185899f0a5e495420782078c62081a207d6bb059e47fc39c840f25951a060ae804a8cd7012c01392bd075233c222cd16100950e662ae833502f20532165d32522621cda0bcc34f009705e4013804b26561a12025c179018a27ac0bc855d066a05340bc804b0a820cd422c863b023a0e62034c0c513d1012e0bc80c5004e42c4b42804b127a)))) (q (q (ReplayFast.packedGroup 6 0x50d40df956713be179c12e838e8a07115c2ae843722c20fdc062872b13ce221c18080cf10c220fc4709103015a0f2c4ee96430cd61b2438489df286a04ae06e812a88af45840428456886f02148b080c5086e4b144f54437ada2178a15ac2b513dd021621b808522c2031472f84cf13bd10de8b08537018a3c2c4f240b382ee1914059432b861a318a042c78322c214dc062855f11c223744ee8085086e13a4977917113ce272c239856110c6219442e93050d9215240628503065616e22f1d161018a178a2afd161018a27742af89e48bc72374042450389ea12c48d080d1078a4a7a21bc4370a060fde8b080c506ba272c1fb91068a0710dc8b08537018a140c1ae89cb09c6178c38883750c72279423e860b084518e623b86592225178e06991611122169a281c0c522c2397c4ef4437810a1d7c8b080eb0a6e03142f180cf0cc223844f3963d086e277427f83df0a060374a1a926101fa4674233847d25fe2792281c0eb2b5510de38684eb22c203141ba88db11be1d7c29b855f0ac611cc1e386cd0daa4d84889850310c6197c32e88390f4610d421b8883013a18e2330c0850bc6458406289e713be1c343af963d06ea1984727878a8bc702143af9161018a2384b1e8dc3272627922afc537224e157a042d161010a03144f59161018a279c5d989e8888727bc15a92e6810b458406289eb018a45844708687010a1404075853708861a244e589e906ba0d1c3a1871106ea498c45d88c121de44d4b2b93cf0c5e26ec1c485e313ba182c57b4689a2c2031427189cb26f227a2221c0c522c227a44ef8743088502ce0bd826b11ed02c605980b1246902168b080c50d0e14dc4f489eb139627941a380848d0f03148b08b1906ba27a409989ea8d0b038418286f52602419416e4681818a169c1ae928713d110ee068843b2a0919ae29b8bdd0b4d198e79a822e8cb7007c1df948501c5194ea268e6e8c9b39f473782e11c75191e38b92368c6b133438c88888c334ae4306826f2a0a172c0c48c4f000e17ee0c7946080e316144e34029910e218c87780710051021631880848baf13ac44386c9261104beb388431025d16a61718d1c8b0f35b46ab87211ae915f66fa8fbc8257060416e4071ab8a218c2a6926f025601c22bdc34904c22ad2161c1f3058511a60bb908c87330c346114207818a081a19ec4690731095612a833c887f0a6421f454182ee05321c6c38d20c90e263ae83888a7f05dcad843b3804e0eca29cc177159d122e0ac848a84971c4c1254505a2e23162200c713080113c60bb8ee085af05dc16b42dd82ee0b72169c17705a50d8e0bb8362862b05dc18a404182ee010225ec0272d1d11c60bb950288b309bc4dd444984ba175a21dc177089110e60bb8ca0881f05dcabb4357892e1e7a08cc75d02310d3e26b8b60858734144e8402d805a52da15ac30d11b1093e7bb8e8b075a000c7de8eb103360b8c784417786ae00b20a8c37102a100b60168177018a267a0bbc177005b093c013802d05860ad412782c3005a009c1a78b20849f0d3c161824f004e103c20dc0c51331103e0138a4f06ea4b5c47388ba82a703ac0a9923c87ff2454062895686ab28cc0628aaa858700b4161835507ab03144d04355869e0b0c01689ea85870cd41ea8355018a26341b782c287ab14d419a8355069e26ec31b965706ea0b321cdd45117ce30145f0436197ce301ca2842d5983e30ec60042cd91562e6445942c384be2e7215bcd3103f23aca15ac0c514ed09c655280c51455093e29c82d482a3206425e90612222141c28294a08267138c90b40859c92595a016c0850266009c166802c826704cc042802d02a203140138913122a22ba0a8c151005a031404282d5070a009c19a8513049e28aa0a8c02d018a021416a81d302661c541c28027070244ec280830501d6054494882710569099618186f326b502160999673056e00b40628385066a0d540428a31138e1a3c132836925560e5415cc50711d10216062833505720db41618a3f01ce097c89e851101090b0e29a8263072a21a4288857a8573031419a8a2d24a2208489a8ec8856f5b44099c02d018a04cc1618355148100b61a7802d2ce60d82016c36106aa00b4013815f04e226ecb6f83112e110ad659d82b705720ad4b64873b19c61b6c55f42cf9a3e34e41228d18805b0d8428080eb16c61c547db8305005a1cec16782b925fa04841c0839b167500b61b083810796140438a802d1f6e20ba1e5c16d02d62cea1cdc16b26fe106a1c7c4710cb636a21b0c1330af90b56013838e85870b540138361018a1c7c161838f86aa28f21b0c71f0586452cae2886d104648cc16ac71f069e0b0c2be42cd818a29d2099c34f02661abc161c2c30266097c16684eb018a0cd417b8c8706ce4474364929b14da14bc8e242cd82660b0c062802714e90b0e0998177869e27a2099c177026626720bcc02702bd05de0bb83352b8a21b44119185069e04cc4c8417782660d3c0138177149e0e0417b874682ef04cc1a78027149e28ac17b836901ce55ea099c34f018a279c099834f004e16a20a2c1d91ea1014637e8050826733d4ae2405189e20f2a025cd571ede07cc7e84027804e0d44025402780a2012c0ae802706fa3db4013804b21ae1c64a8c837d02ba51e428d851929760e9c9798c03201a194a028c34f0097) (ReplayFast.packedGroup 6 0x52ac20e83e304ff1c648ca81cd196109961968265065e0734a0b8559232a1e6c13f85df0bba101c0e0427f865e0cb4a0b8697208a09fc20e80ed2a990ad62ac95690c2613741fb409f865a027c132c01f0b3e0a0204fc32f039a0cb4a0b85590b46465413f83e30839011627a804480af09a418382ed075e027c0bb817b056a183495c8265221a06ec37a86e300ae0d74927830725721b24134860d0376157c35886b50c5e18f4233841507b224546c2916487b314ec9b088630be243bcb1c927313c10ad61d7899922c2178a04fc2ed0cb20ebc176809f060e4ae481e836525d60ad43858999134245ec2748992813f0ebc1768269060e19745158a7714e6291c8b48377013e0bd445e84ed101629648ea860f07b119761d7899d0a6a16142758a4d283e289a2f1c98b13424e944ce43af84da0bb61768269071f0c1c1a8938885db262c1c78269060e0ebc4d083790e8626644cd853501ce1c4496b945f117622f44c990ef101601ec1cc861102f607044c7818b05da0bbc14285e2875f0e3c4d083790e86267494788c1226a57144cc438fa1b226741348759079e0df41a88307133213acae2870f0b0a21944c7885d15fa05ec1c785e70e460ebc4724659860e0dec81e41cf86fa0c1c0e7426d86a209b2323c4fd0c8d10de21b814c8c7f1da450b4639934a102c4ed460381a200b2136c30704d917ce1ba83731591178e14596408b73009c1db4541866a15021e7c35106fa1d641e745b7959200a4519457b8c7e407c8a9966c8a9b13ac2a693048abf006c00680a308790f861f083e5090d153683c88a28a07465495644ff8aaa532c69244f19ae21d846ba4437868e10dc54c4471a4322b12223c347029910de1a38cac87db11dc53c43cf803a00440048019083901161f683cf00890fb6ac48dc0879f46b4a078df70396002c05186630b860fb2022c4f5235a011425980df201a54b43314045875e0f3c02283ec875f028c33185c507d9093e3c7919e839f0d441d8412b823a00a40bb82fd02562c64137950b086d04ae0148177023a15742788b19088e04ac0e783492bde27120e7c25d049d04ae3ac837d0ab20bf458c80e108e213d40bb8491075e04ac37e81cf00f201cc07c807b284655a47288b37235a0cb4a55907c839f04ac3ac8559163205dc248886b09ba03b43cd8e69166e0ca48d68629172504ae3ac80e11c560b7409583bf20ca2ed403d9423039e0702278c2690052111c3ac837d163205cc17e80e109ea05dc24883b702de14fc0bd8afd20461bf407c9568888f00a458c811d086f102caf78a20883b505c7f643f78ba61e6a0e7c27b02ee505c010907d065a0cbc13e81cf26950fb6112822f039a19221ecc07b26e908063b286c91072034425983c52c46080215fce190512386a0b7c2fd02f609a45da8f4281675a4cb5a877880530d7401480b302de0afc1ec8eeb09c617cc1fb43d986ba00a4059816f1dd60afc1e5c9d7274a276a15fc085134a17cc4d9416f816600a41ae8ed9220e0d7401480b31db205bc271848f0a9a27644eb92712b8a49bc1e2886110ca034442e80e70e1e215439187270bce0fb417896e682df02144d2928b136902ce059802906ba14dc15f80d3263e22840b786c905220c2cb498dfd0f963e6215fd0d909c6507c4ed425ba83e288a059c08506ba00a44d290d9136e4a2c4da80b301a6232c4668891061626a46318b0d1cbe26aa059c35d005202144d280d321b226dc46588cd09c614dc4d89379136a0d4c280830b0e2202cc45086c90ef2096c39c9695009e454a059c4e306ca18e2014c3cb02ee3d5c1ae93fd06ba0afc1e58085136626dc3868029136a397c1ba89ab2642133c4d483c704de0d742718537010a0f2c15f89b302ee489443185f109e20bf41d880b3071e268c05383d926190fde6328a2080531d0c01443cb86ba4ff41ae82bf07960bf404289b706fa1d6477590eb0be202144d889b30a6e1c3c4da86d12d3a26a40bb91ab2c7203441e28bb5284601ec50793f709b600b44d181a90af50f2e1ae84e3010a14dc3c183cb071626c21e5c35d09c614dc475438f830201e489b812a84f705dc13d42bf86ba0afc27193fd21b2021446688cb136e485c6e189b48717507c50e42bf86ba4ff486c84e3010a26c480589b6856711dc8f240b182ee3a2a042c2bf056602c421b808522c203144f585b713d2279c2c289ca857f0acc05891710bc60afc3369266857f458415991710bc6157488181772a4e024407580cf079602fc27a886b16c65122159c0b105660afc1c5874d024a26fc1c092671cb20d6442b832c87170afc21b808522c203145948b1b0be62bca15fc0c522c2021405882b313d60f2c48242b3a2c202c421b80c513ce0d741fb89e924e249bc1e280d10c061a020dfc2bf05662ed2058c45701d61d648b0855d2206049406283cb086e156c4f3872b11c2221c430883f037e124427a80b11c5e272c1c591cb18ce0e3c4ef959f24610e3e3ac81250ab6319c20e80ad088d0e2e4f3858513d102c60df84f508ae157421b9161018a279c443886510c643bc430883f0e56440c05683cb13ba590c1c589df0162272caf989e90a922d141fd40b191c203ac06780b0837f115c075855d086e458406288e10e561d648818381024a0f2c1ae83f7019e0c0428184ff2b5601ec5b180f1181e)) (q (ReplayFast.packedGroup 6 0xa48a489c721b20bf41a3837319d22ffc7df4437931a03144dd8071163200a21bfc071131a03144dd90d906fe10764c680c51376000421f4415800201c44c68a8b24321c441bb9013138e1f7497888c324962b921bfc071163201c4a42898d061202144e489a3131a0474038948522a2271a17ec08505f90c264e38001131a111c56c42fd950a486456f4001931a03144dd94bb00010a364c680c5137643640384001931a03141ae841d051a4f5c000428d931a031420e800107d601c44dd8309059501c64c682fd00e20dfc14689c7082a111c56d84ab15bd105614682fd131a10dc20a80c5138e10743818ad71d4510de038837f131a0bf406289bb06e62b6457382f506fa0c1c7df428d931a03144dd8eeb00e20bf43af8e4715b22b9c1bf898d018a26ec0a68ae92c620d742a487db05ea0a321bfc07105fa263406289bb08b214ac1bf847115cd0dfe22c898d018a26ec17e80710a560dfcb188437089e2a2a1bfcad906fe2a12295c9c7018a26ec223916115091166038898d018a26ec3af8e470e8901c617e898d018a26ec0428029138a116454280710a921d4c1a991bf0a9911664c691e113890a363d4828d060e3b5a17ec2fd131a03144dd8459138e45c421f4459931a03144dd82fd0ebe45844e0812b134510fe01489c085fb05dc4c680c5137610fc20e82fd076e157c22c852a8abf263406289bb2a222722295c70f018a10dc20e80011c8e1b44273854313761d0c255852b0e463b5444e80d121de227ca4d87628a570fac8b08a868957039c90f443f887e2632238c37f151d113e0628e28887f391c06289bb2a2245849c08aea88771b243b08698886f0d7420ad0e7082a10760ae89ba882b03144c64407a7d2075c0f88f5087ef03141c2868f067629221f1d6c107c63bb40f28eb287c707740fb8f5087b31524ab743cf82d64e7a105c20b26e50ee65e68bcf04762e321d7c4eb17590e8e042814c871f40ecaea438b97de2e7c5c4435f86be07dc0fa8d0086bf33b40fd8e2286b70d6c0f481f71cb50d6e70b81f11c450d460fd8f8a865f33cc67c81e919d90cb61508ea285db2a142058ade85cb079c79342b58cf218b2159d1891d3d0aa67138e9f03f2340a14dc2311e090a4649089230041030e06189f108ea284213fcde9087e0a6c1428dc484db1c5c75a42698a8e495c9cd848684b72474014897a82df00a44c740b38f1e1802016cfcd02ae00b4a2a816f04b602cc4d7425b82de00b48a4835d0ea643641af830704da1914b5e852b0a2e096c134802911ea096463186550bed09b61ae825b04d200a49c28a1084d34dc44cc4265a3d250420e7c99d010a284a0b7c16f039e3f340ab802d28aa26ba0e7c16f005a5154509870f1f9a073c08e826d02ae05bc01694550be6039c09f87dd11861f542f88a1704ca0ee4b5e8e5913fa152436484cf06ba31ec4f842659426285caaa8a10839f05bc0169455133105be7e68157005a05bc136826500521524b5e81ce82df3f340ab802d28aa09b413280290a925af40b7426584da3f340ab85e2839f26cc4d8898b1cae26da0b7cb730a6e05bc0e78a18816700b41af8307119a232c4c580b30dda00a212dc9a10052285a0e7c4eb071505be0b781cf027613ac15985e2839f285c9c2899882df28849c2899c80af10b4a594045967e2c0447e8b3c805b09a4183816f00ae011413f817b04d20e643428029005a285202bc057008a0c1c13494ad02ae00b40e78a1f142a26d49d28a22808b0c1c022826d005a099450a827f060e458401680290a6e0a444da825b09d227da148c61113de01ec80d873709ba12ac968427f805a267a132c02d142a00b48b0826d150609a4183835107620d941db853704ca2b545688a9f09d60bd4990943d1f7a4814154930510c2179c6fe829110120b94478426d84d2073a132c25b09d6287a0b9c5950bfa1c5c2b9416f82ba16e2093c5fd2cbd03e675b873c805b0c1c022802c813f01cc7924057860e0116013826902ba0eda016c269071e011401690d90c7e015a022c02d00ae00a458c8057005a0114183802909e6183495c82690bea54141a88dfb207a0d9486c80850c720d1c1d18f7700ce03f40ca844f1e1237dc11d904b1b3501160168057008a43641a880850a8618e41a383a3013e1d0c1668c5f2cae18c44d8409f868e02144db8a1d244633a43ea82a3129d01161a88269060e4d92016c269071e027c0228057024e099413f8057008a027c09382b504ca0d940bd81770a8609a4183802d05b203e4070853f05a61b2419082270c5e52cc50b40f98c0609b2016c04502f605cc1348307005a124427a80e10a7e05bc37e902300e603e4a059569126d00b6022817b00ae09a4183802d04da162c21d426586ca00a409580e102de09945699463155d0ad602281772abd00b601680d104da09fe2388b4e84db0d7487091ab0b6e4fe44244265a50a26da093c35b0089027e6ef8045808a015c04f9161086d027e0228057013e02144ed92191349027e0428585144248644d9404584da09a41a8830706fa5a8c1e78057013e01141ae89d32c62284a04fc269060e00a41a896a304da0df41e7804589ea505c24887590ab201140bf817d013e0ad4132851b024e52ac20e807301da0704031827f09bd027e27a849105da027c2ff826485db505c2ac851b024e) (q (ReplayFast.packedGroup 6 0xefc2d286c922e2043c29b808506123bac03780a1001e007c00e8017126a24b4148870d05ea0f6c9d7892708ce50a209bc10f2c4e0282087c057016645c405983091dd651540168001129202fe1a1814c814b4c74484406f826e01bc0bb80b3014a003c00e80a3017e015cace8591021e00040c4862706a6057c0a5413780de02cc02b80bf0aae0f0c18e820e80df00742cd806f03a2043e02b80b30a925af2037c00f003a02cc051806f0c8a09ac115406f801e00740518001021e01bc64c410f801e007405980a300ae141411640b3861202cc01680010b3616443289465021e25e448a81338c6e02746b8410f80ae0efc013938f06e902ce05084eb001e007c00e80170166246c0429183126102ce464802d28ca00b40008349001e166c2c88651016606240bb8566816700b41ba80b1805a00041cd83ab0551028605880a1021e25da050c437005a02cc02b83bf001e166c00e8591004e4e3c05081a2821f10dc01680b1123202cc4c280570b36167c00f801d010a24bc09592190502261c1be94ab0a36101a059c0b1016625dca2a8436816702c448c8437010a14dc775892f130e312c12c84670caa1172052c0570a920efc3b985a480df16442e6824e80af029403780c50b3e02c42c8810f0dfe165c20a891900ae184c486900280af015c05f847b285101be087806f12ba00b402b8027017e0f0c2cd83c10b2202cc23f8c890ca25194137822a816701bc087895d005a166c2c8864b127e04da037c06f016602940168001026618cc2cd8591021e192c0168137a8ca0dea059c06f01624eec4ad40a580ae02fc23f89fb1ce101be2c8810f0b3601bc32480570b3e02c437f80bf077e02cc4ac80a50c62564495d88fb036a3e22059c591021e166c324859f01621bfc016893b20090296058895b12aa254caf1895880df01bc05f805708fe167c0588591021e1bfc1df859b1fee3ffc21690050ca200b4828406f817e015c23f845d04420efc2c89591257637b434d884480af043c05880bf078602941ff805712ba256c4aa86d10ac6254c03786c506fd01be08780a500ae2574058895b12aa1b442cf85910dfe166c324915512b1015e062810f123602cc0628057082a0ffc21884eb08ba119c755856080af01bc05f866d021e02c432a80b3018a0ffc218859f0b221bfc1df8415123a3fdc206836f00ad01be062810f123602c408780b30b22166c32480c50b3e1bfc007801f003a005c03786d10baa4012059c3ff0162043c4b6898509c604dc4be943704c621844339111111a1e343fb89870caa499c059413787fe02c44b684e3021e26142cf85910dfe02fc1e181372b262184888843f0f6e258c2b18891128a034429f443f816202fc32a866d130e1d0c3c441378162043c4c2859b0b2200043288637067e04dc4a281771fc110de0588919018a256a218c10f0a6214d44b74415821e02c4007801f003a005c48d89190da201ba1ffc0a507fd093e355845c826f02c4087859f0b221bfc80240a5826e029448a4133821e02c44b5897c814b04cc016859b0b22043c325801d001e0294127893b06f700b4000859f0162164408786ff0b3600746b89005128a05dc7f081e303a23d42099c24f026e167c2c885a102662c1ca8c413386ba04cc48e424f826e043c48d4137805a0004087802912f20d2405889770ce60d742cf85910dfe003c00f824f02ee038c4a4818923a6034c4268dcf026e22c40fc8764849f00b4000810f005225e41a480b112ee19cc2cf85910dfe3f92087c30906f61054016800f0b360074050810f049d10767938f8d049a3df21bdc309005a00742cd83530ea60dea20aceeb0611043e0e8810e86f707441bd8bd8821f02fc1e183c1021d101e0e88ba2873700b41cd800086ff257c485895d010a102c492410f9ce21e3c087846484b70eac0a5410f8d3a1a9408741a38ca20dd2087c02d0002003c2c8822b157e05dc0c440b186124584184837f0616096c0588335292e3bac12740b184b602c4184837f0616096c007859f003e0a0432d92f3021e59e40d1864c86ff240c184802d000223241a4825b1d160c24016800104b651c4007859b003a16440bb818903a219440a5425b84b605640ab83ff010a232212dc30902ba4cc41df90d906fe52141ae825b082a23d21bfc30902ba51c41bf9331077e4c041ae825b080e105601484e3283e2422203c929122a48644bc437f8b2200b42cd86510002003c0c4837507560e6a1bac59b003a074411643099192031447042fd8a024264a4a422b98d608ac00042ed880e4fa479381e51f1508b611691f900010b361b49382851b13ac75595c482a31d34721412f82a20dc41c94071ad62389a000c001025e0a34574807115b2263406289bb22c21052038c12f051a263403880c513760a0c1849149083904be038898d018a26ec185837f086e490c4c680c5137601c40149149138e436429b8085059a0d941768347025e047467480d1247e20d43ea90610d921f2487788610eca04d42189670825f263406289bb00e200a48a489c721b2021421b82cd05da0d1c1b2837f248614dc54892d7117623043e490ef226a5904b2b86c9106a034409742cd931a03144dd8071005245244e38437010a0bf4542834721b22a441bf924306ea0b347df8bf92c810bf61bf84372486263406289bb00e2) (ReplayFast.packedGroup 6 0x86610c80008423084400042238446000210ec21d00010d661ac80008427084c0004217842e0002106c20d000108261048000840b08140004203840600020e6c1cd000107fe0ff800082f705ec00045b98c7a0002135c26b000116de0e9864e8af7074c328422f845e0002114c229000105fe0bf8000895b190c0004187830e0002112c22500010d8e0e983628397072c00040498a8a13bc013912d0dda521437285b704b21de40248751210615ec256400f801e00022dbc02728de1bdca5745a5804e1bb4a42946f1475168e39585139336284428994551435144e8b0802d0002287447189b0814f00b405343f78a261a3c4ea8a5107ee294429a871501ce0bcc9cb82cd09d21b24b628a5a8b43039c1a18cb306ee28722cfcb1906ba167c01484e30a62507c53e459f94e21e045a5459d80aa5a121adccf303e23402044c08922e907b61ad8e851c3a07b472941d1805a546433281d084cb18a419c400f801e09921e7c00f079d15ee007857a8b37003ca1a4503801e140a195c00f0655054e00781528103003c04043ef801e0fba077c00f01dd165e00792c2864f003c1934591801e2402018c00f0061048e00781228ae7003cb144567801e318a2b0c00f22a5157e0078b5e8a9b003c5d4434f801e0d3a2a5c00f175d14fe007933a8a57003c8b244db801e209225bc00f105d12ae0078ca6894f003c3d7449b801e5ba2244c00f23b111c600791bc88db003c9a9445d801e45aa22cc00f2b15113e0078c788893003c83e4445801e4d2a21fc00f267910f600791e8886f003c8954431801e433220ac00f2329103600787548783003c3ad43a7801e407a19cc00f0b4500860078020856f5004b2281e1056d0ace1a4814c849700b4a368000817f0a0c05f41058496041427982b2820b0e9c082802306c6087c0bb83388567009c011810506c6087c15983c102be52221e0c0eb022a009c10f84070782136a203c48d0186521a1e0c91f290e184406142b38046009c0828363043e185418c83a70496124425382b32a810afe1e08943057d0f066da8db7050e36b21d3c10500460d8c10f8bfa849704140118363043e05dc5fd8615030b170cb34410580460d8c10f8219030a092c08281c28497092c0c2802306c6087c0bb83a70782013c07c43c182ee1c0c9d68b94874f008c1b1821f0432092c0bb81850e7a1c0c5ca80cb01c600ec0e1424b801e101c279818500460d8c10f820d043205dc00b87370496013c39e84d722a6403430e83c1074d101e0118363043e05dca969537078740345ca43c187860c4c1e043ff82be0efc73e43dbac86278a1e1cec11ede0a1c7b143c187823efc1198f3287830e7c1438fb1046e3cb21dfc15f0ca50616a968184873f3acc11b8eee830b003c0bb900d0b76008c1b1821f041a086400b953d0eb60e7c1998b952826596c396872f001e148429380df20fa03b402c8184873f05dc806802306c6087c189839e874f05dc18a87fb2cb50e7e0bb8b952826596c39784a910fe0e6e61f8bef050e30b21bccec11ede0a847c7432d9cfa0cb4713404582ee009c022435f94ee0de451542df9de23b8c24d8dd0841f0eac016820f00010ace2ab848904c631fa0fec00f20b2192c2ce861d258507760fe81dd12c107f676e81e31a2907de0fb8edd1a2a07ec77641f783ee07f47f041f783ee07d46b842a986be213a011c2a905660b7c183802d00020ed4188802285530aa41cf817701520e6c1d3802d03521cdc0d382df2486009c000971529465c4406183a1891a33f21cfc2df005a000401182b285870e7c1d08289058637521d0cc4d1a410e7e62281db03ce0a24699439b801e0b7c154802d27865bfc0048177002e002c5d4437f98120dd4144837e86f70dec1cd8f95052e3f3a1cdc37b05460a247d643759ebe351c0ec8f2a85670acc16fc375055246240bb802d07520b7c5f08fd1073638349e187ff200a163c145900d1f5d0e6e0bb802d00020a8c14490051f5e2fd418b81451ae10b7e01683ab07520e7c1ba80010742029c16f839a874300b400081e703e61bc479342df9a82358c0ed82df1a620c5c6a5439b9aae07cc7b7437f988a375a1bdce0b1bde0a2c6fc4375805a05dc00089d523120984016817706a62b745f043098952152a154c02d014e4624058425b805a000412d8abe85332f8c5f2852c85230ea45d04285874e2e5213fcb690892316c3498d55052a342a131c7c508d90966013912e849f3bcc0f98d16844f3ccc7e881e71aad029618680a484431914000420f9c9a389c0ef8d028347389c73782951d45005e00b80c5118d005e00b88dc82d3028c116414b8ab614b20a1cc9d12e504de13f8444821f05ac0b3843d278a0002050c2271916000200bc017014200b4a398167005a00040b582d4814b18340dd40a1874e0eac0b4816d0c99005ea0b88d502d6059c0b680a50742028400b80b385320a1476640a5805a00040b5816719190286016800102d6059c0b68edd1f3a323414383a11f7901be2c5942480af20644109061226a57fc0a1401f801e05ac9bf401d9ede3ccc0ed8fd0802f00b40008ed71f7a0774799400f80ae02cc2a4800f014a003c18480b328aa2454775891d274a0282007c057016615241848eeb01420efc08784eb22e21694364800f096e04dc432930712a1003e02b80b30a92))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6627a89ad01f63944031940a8dab164497546d3979600a2365c029004e057c15f4139843e00b4013815f025d041e10f8143005104163698139020e041410f82190052009c01686cb0daa1b1420280c5010a278a36ac1770ee6170cb6890688d9700a40bb83350746101436586c48da704e4083820d043e08640148177066a00b459d83a3080a0b02366c0290d8a122411984779d6637641558f54864f0c9c2468e928273041c106821f043200a423b82c10da61b346ec8237046208d47078dd3027235e2369c0290432087c08382c1041a3acc11b8231046a3bbc75281391b111b360148219043e041c160820d05263cb411b8231046a3ec478081391b2911de082817708ee1b2e3b985c3061a41a2362cec11bce0aac7c74477805a009c0af8107043e11da193c02707b6015c1938270888311048438dbc8caf39341198e60820f041408380ff01ee083410c8657062a31a47268bd71cc20b6c1188e3a8caf041407f83590cae1b0e10f83928caf54b4aa143238cae0c8c14a8f2d04923c0232bcfb1052a401a082c02906b204122e2c6bd282515fe1248ea488a3155c2284565850e3f2a274c15f09d10b061608de689d31f9475044e181fe068a25ccf3b16ce3d2a1c9c1a30051050e0a18ecd07263eca244cfeb1dbe0aac70144778052102e6708e2687ef1a9c07c43ed9dce38241498fa687270aac6f94327935211e44d8413b804e26bc02b89e2825f01c4014405780520bcc1b4813b070a009c19a8057025e56e42bf830d02be39ca166c07f031d04be02b802905e6039c0628027066a2af453b40b181b2008202bc0b1018a00a4013812f00ae29ccab9835914e9015e0588359066a56e4097802905e60da406283850d5e14d41c993971042015c2749135015a29742b283ed0dce31d2097c1770eb202c401482f301ce0da40628017004e0cd485f850706b204bc53a9579059a1b2436c8a6909e622d436290b8825f0da401482f30162039c1ac83350726208489a8819101242fc283856507ee05dc00b833500524e5c270836901ce0bcc25c82e904e60c9c1c280c5004e04ba1fbc36901ce00a4179833507262064404939709720ba413984e1104244d485f85070aca44740588359018a0e140bb8017004e29b416686c9091204be23b83f6816300a41798369018a0e1419a80b1081604bc38a836315764e5c88e84e913de295a097c33500520bcc058812f0816039c1b480c5070a05dc00b8363217e0e4c88e8507104229bc89a86410aca11dc095440b80520bcc05883352b72102c2bfc0c5066a04bc540440b88160cd405895b900520bcc0738369027603149cb839309d220648309611015a29743738a6488170cd405895b9018a29e42058335016256e401482f3018a5734410913507da1592205c33500520bcc073836925490cf632a833c8163031401389988053009c014817713a500a60bb86cb0052102c57780b1010a4784361440b82ee00a4365857f15e602c404286c308161b2c01481770afe2bcc05880850d86047419a865706b115feb6f802902ee1b2c05885c515da021436180e70a02005c19a8365061e32cc2bf8327864e12222e2c0b1010a4ff4361457f805202c40bb8abb0d962bc4279833513aa11dc2bf8201a1de11dc31882008817102c57840b18d9a00a60bb898f22c21b0c01486d306fa43640168177002e0cd4b81802321ae152c26680b10a72171425980d1288d02c60118177002e152c0168027016219342e0826f170a4f72369c177131e4584361835302ee04744ed915113b11b36365817714851b2e0bb86c7818a263a362c30f09111b0e0bb89a48c8717040d486490455175e32195268b433de477d82451e45046608c865e8007000c0d38f768b3f311c7c481e71a7d0dd678d837503ce34ca098c2050261115e2d583f5197d0f666a58ceb052e35d21a0ccab193504ae4cd872b0a2600b4014845702560d0c1a489d5068245c456643418e5600b4095834313aa0d24289802922e22d5458c85a082570f641a089d50e56144c014855d22e204ac2cf8b550b434e945a844b1813a00b21a0c72b0a26115c4d88341143a486450d43418e5604741a0802d0cae1cac2898029225a2d4c2eb84b087b31cac289845713610d06395851301a2115c4d8872b0a26168401641d383a60d020fec1d303f900061ec8000879f0f3c00046b783a61e1a16cc2d90001198e33180008d6b24e4000402d805a00021fcc1d307f118660e986188073074c01c421b83a6086a352c1d30fa11a860e9965c8d33074c3ed450583a6141234bc1d310f50e261c480008d27074c3bf468fa12e00022c8c59100011a2672c8000806300c4000468783a6419a342c1d31a0d1a060e98c7c8cf3074c642467383a6203a335c1d317ed19860e98bf48cbf074c5c9465d83a6313a32dc1d3184119660e987bc8a5714ac000465183a65bfa251c1d30945193e0e989be88d3074c234453983a614e22e6c1d30b9919360e992428c9747f4000464983a64d3a322d3030001190e0e9969e8c7f074c9a8463da7ee000231cc1d32a5118ce0e995528c5b325c000462783a650fa309c1d32521180e0e9905e8c03074c93e45ff83a64f0a2fbc1d3214917ce0e990a88bc7074c83543a7874e00022eac1d3201d087e10f8000842b0854000417d82fa00020c4c1d30311) (ReplayFast.packedGroup 6 0x4660be811903e62dc411c8b7a82fb07cc12b414582f207cc0a241799a62076c6b8417380960ea40bb8661027a340c74f81f31cc1012e0bb8661009604f60b98651007a001c09e41738ee616da09ec7730a7211a41fc85fa8243146c090877303a6128a090c121063a05dc3308c0907522e3a098c1db049e08e4693412182ee198418e8125004e057c5c741058ba60992072c9e3010a264206cc44d084d02de18e8118814b1ddc2a4868481333a0467e81f51c41024e014802d0b0a279a046c177020a023418681791bee32acaeb408d820a00a4186808d01d244840658175011a0c3408280e922420364064938d207e0064b398501013e09ac090802f02ee172c0ca8093016e026445381730d7a0ee41ab409982ee005c3ba92eb069e1ac2049c02f02ee005c04985670cce1ac2049c177005a229c35f838302610236082812101ca02340498501061a027c135802f02ee005c04c408d84d61404186809f043a02940e18ded27c60234ab540e584d60484017802701ca08741cc937c81cb0414280830d013e09ac090802f02ee005c0498099838608a403c81cb0041024e0be830d02ee37dc0828501013e05dc00b8021005a05e40c281cb089259cc135812105b20e0c04c8333015a024c1e087170176520c1f2846723e6039409e899100ae16ca09ec541027a18ea0c2c0170c82300c97a409984d60b64280809f02ee005c01496890892072c199851f0a52026410e80a5057e070c07a940a82f30484082802f02f208442e5817d0a02027c2c0818512ca5b3c09541858a0205dc00b83590892525407c84a9069d05e60828175005104863068611020a04820bac6531cf90486013802d064d041e2ac862525b904160168178819b172c07c40638a020c340bb80170c8217d4166402f804e00b4031815f005e05d40bb8df7019a005c0828221282a1c7c360852b030a13cc18a81070cfe087c1118d031d32389c5eb842b0bc238ea031c105044200bc0ba86c102ee005c09094150a560614031831502ee005c27986c1262237dc00c800b07de0f94b5341758242041c017820d043e08643668177201a1654a8280ff0246063c02e8c6882c308cc2444121861e00ba083c02f061e041c0d08219041a041434d8c910839041e10f8105005e05dc00b81070a5600b410c820d0d3600a4360837902ee005c013830f063232440c7907b09d2001c00880ee820f17e4082406d8212102a017c10502c2088c10f802f0d3a041c03680610e7e05d2036c06d020e088c10f81050b7212b40178121031a08dc106839e846f05dc00b80290d361a742ef85730cfa34549e9819f085e3b8c214941d22d906360178107020a087c111873f02c21a740bacd151dc610bc7734161824200bc106821f073d04e61ae83c713b90486017821f04323b0207bc4152cfd01b6017820d043e08647528eb304623b02017c06d020e03fc01786c280db087c0178061972a00a2017c177020a041c39f80610b5a0584110820d0446086401780f70fbe0634a0986b900da3c9c7c08f8d0c360eec9bd406d82ee041411082190e7e063438184990d3a01b401b8f8080db3e041f88f84805f04140ba8139020e1cfc030867f041a088c01482371fea1a742d681211e7e35940cf8083005e330c44280c500d908de11b8f3e82eb04e40bb810500c216b40b08221041a00a41dd81750fd2205c11e85cf112e2f4c38f83f528261ae4839861b19763cb4143819f1e6508f60ba87e7105a04e40bb8105020e1cfc0308221044600a4124871f0e06126401b83c9047909260ba87e9102e04e408281070e7e018433f8223005215e41fa823d87e208f434e8121033e331a11ec0291f62332c143819f1fa50636082817700c64baa09cc21f00c2179c10c81bb020e087c03085e70432048e08181bc81ef05d4a188d3a80c303dc0918061005204e414a9002827303dc0918faa80c303dc0918107020a0834111821900521cfc030818d050e3d7479481390d3a08dc7d4418d9ed23f046a88f2f085e3f1c34e8e6a82733e946a2842f1f41018e11080170b221712030c31501ee041c0828221041a05dc00b802d027208f40318061031a14ac35e84df0e661294381423d805a083407b8139062a08f426684dd281508f607b8105044205dc0c792eb1f2104e62ad85590a3e148433a4123843e00a409181a11729048e08286a7020e088c014873f0342048612485651f4d03de0838105041a088c014812102461a6c09c823d0e7e03dc124c249050e352c2178fa284933f142178d5681ef0414110817723620c54016869b020e12b4106873126321c0c25484a5004e03dc07f84e90ab6498409290c2847b0c8c0144139820a1a6c10682191e4e3bf41248f8c8247048c10c8f868247048408382230052048c77f8d1b052a3c4c39f842f1e19048e0908107020a12b41068029024610bc1188f29052a12e2091c2231ad9048609081050d4e3c44082869b0d4e08347fe82491e89048608282190c5e0484a6c8f8282433c54082820d046208f47a0869d1e91041e0bb8105002e1b5408341118c2a00a2083c139020e0c540828221041a087c10c8177005a3e44a0987030d7a04442ad81770052009c19a8b3b0746185436c86a70c1e0fb44cc84730b4d0446090855b02ee03ac27a930b0222137c075801724c2244403c812307d1)) (q (ReplayFast.packedGroup 6 0x59f4183816b05b23bac053801109622dca008c321032e025c0088b89170e355c6a583250ee20b5c079810128160b8468e424b834609bc053824a83d32dd40f48b6e8347029c74b824b0c4600b42db8eeb1002170c2dd8e970ce6026405383ad29220d5413481a32e22429c78382631ad1068e2be858703ea3b5c77887211dd10616a368029062e2e5204cc3830c4600b404c857b0b86171c0c28029062e068a0c2c3830c4600b404c857b0b8e029c0c2802d013209bc2db42698616013a04cc3830712008c04c82692d4102661c1802d07123a5c01180a728da0e24011802d06aa0e0c7758e97014e5244147809884d35244011802d06aa155492b92030ad209a426384cb0562119204cc2631e0e02621c4c30706a6525a1c3c47313250e0e01680a7073a340a16ec2dd05ce056a1afc0270a820d7a147c28f0c110dfe6b587211add098e2338263205e030a1b8c3711a5607ec7a3437183ca078c6b54357813a267a1aac5b70c423afc2e1880086a3009c2a3936e866f05740138ebc864715f419181fb03c6543a199c1d32a410cbe31185c70af50c9e0138237846e491a191cd31062b07946b841dd83ba34c2101c6c714850536101814c85671b1c57882b31485035606a847f0175065e311819685fb14042fa416f82de3232176c687001259f2166cf7706a2350201fc4bb0c1611f427e90f1007e20a4b00416f85da4edc64c415b8d8e00a44e5802d02de26941668e3502b6263cb81835d257a02744e683c719fe276431b83491ab6569c6ac42cd82de26944e98085131d05be36389cb059a276477582cd13b21b1c4e5816f28aa274a0b7c2cd13b21b1c4e58029002e0f2c414816e8493164c12442d98616159a166c6c7139600b4014898f2e060d24b5c42cb811606da124c59904910b0e96f91f104da19bc21841078eae041a15fc26b05b10a7638a8634852b00ac22b425b84b608b2132c1ab0cb90946234802e820b05ac082423d8b720e220a8c54902a1086655f8228832f06dc016416d82da1b0419c40b58bb60fca035c0c5016a11fc4ca83850902169c1ee806b032e0c144c78219047359844cf42198b4e47742d285b306ba039c2728238832f0314463806b09f2009c2fa8197133e151c12b86df0dd609220cbc385016a12042d380c508fe265403580270e86065c4c7861f06ba0b2c1e38fc51fb60e1c4de4197804e0cec1798fbc816b03140358783070a009c9239279298e0d7428c851b133e1d0c1b781970b4e0f1c4de8995016a27ec18682cb1fb60cec207898e832f01ac06294c7133e33c4182825080d701ac06283850b66267427d91dd234642c40758159133e15141b2819706b901ae062822306e2009c2aa806b131e08644cf8547095e21048ae87532e060cdc3be8c531fae1aac11e406b844603141b8838504ca267caca88bd10ba01ac2a296f5231e1b242d384ed2b0501ae062899f00d60d72132c0270aaa151c9049171095e2104aac915d0ea6169c1ae97030efa0f1c3558fe718e608f212bc4f9004e09643bc91cd0e9e136a127c6ab1f01092626d843d0ef908f66df8c98847308e428585090e9508e62a88711098a464211bc6ab03ed08be686822e84430f04212833880d71d0c93288bb21de56942f8838500d64bb4068863d0b4d087e27d815901d642c41b28196843303145bb898e80d743840358387273905ce2d9817313210826606820903ae079460b42099826076c6244203818a0d241a18af083830a0c22341a1845618cc9e2418d804e3a0a0b9c9eb243227a205ac47f041a080c0e0817308fe063404880b500be4a540db94f30342009c28b83e70d46198c1c68208840707040b9818d012253ccab081a129e2080c2a283d3041311fc422420382e602440c681c108fe02d402f9295036e0e1425794f3018a009c93c82030cc605ec111899f053a16ca101c47f02e602440c680b500be4a540db826a838305cc048847f031a02d402f9295036e5994ab082030412070410c80d483834ea461c81bc834305cc0c6908e82e74ea41ea93a9031a070410f83df034211fc11081730caa543445d85f1248e03144cf899325da0d72110c221044703144ce4221843e1364975421f88fe117c10cc517041b13ec2b741c1870a0db41b78354834311fc9508173099619e48ae4197a32e1e64870418d88fe27ea0c2c185065e07bc42f4185865e394c0fa8e1682fb1ba4b7a417388c611842659376828b1124198404b82420d8c011813d0bfe012c1788651007a18340e082f1032e0bf2090c12100960bc40bb8661005217fc3b981450bc618fc1bf41458eea1dbc3b98121009605dc33085ff0bc60bc4014837f028a0c742968c2905122f0a0a2cc2705122f0209ec121009605dc33086510bfe04f459b95390a720bc40048029036e0dfa09ec04b0052009c19a86c902e60d4c1798b1f027a294c5538505023a593458b4121824205120b9c04b05ea00a20a2c62f009605dc33080290bfe172c2f182c2827b294c0428b1e82430c5c02581770cc217fc014812103e60462090c2f10c0600a208ccd4b051233aa025c17306c604f40bb86610242012c0c9876f0eea04647c581770cc204f4090804b03261dbc3ba81191a82079c79381770cc2048409e804b03261dbc3ba8119183a306c31f852c8233051418b8145062204647f482391e2d) (q (ReplayFast.packedGroup 6 0x22c54d401b86fa0eca00accd319aa075c668400fa00a1c84800400da1b20c3427c8715001e016c00680150eb24b74337801b0ce210dc0f5802709261cf421f816d0c22100499f80a3036601bc60190091089028e38a84f9001a003cb39875925ba0054249843f08021cf4308933f003619bc338843703d60544b44816d00b6009c22880a30366009c0378c03201202cc09c899105e63532059c0b31789028e07981b300df04dc6f4405b834a055a00ac00d09f2009c00a8547061a126a00ac0150e2a59cc00784f904ba5b4418689ef0e7a179c82d872b0b4e16cc3d68994802b1c54b39801b001e1d6496e806f187a016c85c8015018a5b4405789ef090e416c6d3405b89f2439c2bb8707090e0c0c9a04043836a1272007c01b001a59cc27c8027001e054402185190a36151485c92dd00b61b8c379843f014608bc050808b0642402418282d281471c5485982c90e7a1064198405b89f21c5405180430a8a4b3c00781510a324b7405a90b90a2a4364b3980270ab20364115904500b640b40828139818a04e44f44169835e092a09cc0c50e56272c09c8631068e3f62082c00f02a259cc86c82032da2264439585b3133e039c19d824081f70cec4cf405b88b6024402d40d98086151400781510036028c85985190a36009c05483308147003c0a880430a324b742a284f9016a006c013822f0142022c9f18f19031e06f439881b88087003c27c80270ade0414021822f0142022cb6780d90429010eb6784f90e2a010c39e81050ade412405180fb08a1028e27c871500861cf400d82c9001e009cb398151020a028c11585cb0ab230f438387590e49028e84e82148087006c2e5810509f215bc007800d2ce6009c2ac84b70bfa165c20681690456010c80880a282d3106422682a4820b003c0a8801b001a009c24a83bd02d216f42c181052d1207a4104817a82d313e438a92e882a3009c533400f83d6054427c967303ea15bc2438c8f0e9a009c0b4800d00361b7c38a9481001e434c1f080492a62105c82492df021209b20f5c4f90e2a520400d800d2ce6323c36f853e82a313e40fa967303d6009c0b4815103fa089210ac2a52dbd07f62ac8c8f1b7e48e20a8c75903ea054427c87150e7a59cc96e90d31bfd07d6b398519128e4b720a8c4f92ce6009c0fa8151191d07d627c856f003605a40069673191e06ac39892df0dbe0e9c96784870bba105a0f5c3bd09f2006c0068279061a09b20b4c4f90e2a5204b3981fd0c124b7a04cc09903d607bc0fa8bda80372254882800d004e05a40d685fd0c0e165c00d81e98c521874050401b801a441430384b7112a06b40b484bd2ce613e4013844f227e0c8400d41b38d8e272a0b4c8950366441200dcc8f0141003600b918d2ce613e4013816b02ce003400d8c8f02d1077605780c513f104d61b7960c826703141b5966127e24a1436384e3133a2c641ae408f811e00a419a81dd03d202140998215026a16cc4f4931f06ee0d748fa8ce8826b023c0f48133010a14dc19a802d06a626d494c811d0f8e0d5c09a4215811e07a40998085042a0d4c4da93a5143d085604781dd03d202142d98213a74a279a099c08f03d204cc108c085243216ca099c02d03d20044b81813283d307740478029132200b41a99161133e262c29a905483bb0314014823900520314179836b0e220d640478385066a1e0c12f846f072204ac40c8821222244d494689951a46133c2d341d38446279a047c0270f0615044cc407799e212041d6910e80830c2c17e802d1632186201ac1a7006a010c0d29313228a0aec0204035806a01dc24887c30a9d01960478b7f04c62e0a01ac035034a069c989403589a6085431982bb032206a42ff88030a4e14942688515066200d42f2869f0ef641d2020c2130086059c2938525092e134426a8041066206440458021034e180403241a382ee19341084185abb627a203bc2a7047605ec11d81dd05760b4416384d1098e01dc21c81e880ef134c263823b03ba074c2688411082e05dcb818185181a011c24b818300ee065400f81a3049a09a401a424d849a0d34609424d83de07ec60b41d3847605dcb818185181a134426381af082609340e942698d2e1792131c42d170109363538e96800b05dc002424b83561cf211dc07b21ca135482084c709a206b420b41e9834e105a0eec4d1098e01ec20b81ad2625074e64a8c5303e2306a0d1cb7516e208ec5b54185830a2de40eb8b74830b078c0ec8c1282af06a439e410184c20a5204cc1e903d5004604c815d0132055c1d28101005a029c00883ab030a078ca2b8f390b8e17340c88f5304a63bda0c2c02d00ce069ca2b4157805a04040d18027023202641a983570752008c014818502ae1614b8841a383ba00b20abc04b2571046604e89988203026405381a30752355c080802d02ae068c0bb818900160d4c0e988030052029c1408118834700b40538011193209bc0d141dd8022029c64c41a3805a008c0088099014e068c1d28c98834700b40ab86090022029c6988d73049a358a080c0110132029c0168101030b029c00882d50059055e2e38011014e00b416a802d0b8e004404c80a702030eac0ee40118132055c008815d013100463118099014e00b400883a906a626241d5857b0b8e0612008c24b0346188c01685c70af60264a2e81970012) (ReplayFast.packedGroup 6 0x3f12030c1b302ee005c01485590eb2434c0da8061172a16f484f87032a7246c499487010952129428180f7187a0c4ca8d83df08ba03d4226841280c306cc0bb8759036a00bc016801700c216f4b4495392362152c07b92af06221a8c0d1822880c306cc3ac8061036b05dc065830f299a1e5a0d9c02917f616f40178177022241a43ba8644835b0bcc05e405f80be100c22983e8816b023c06280b480af015c0144095a022025411441a38eb215640bb870309ea1b2c254897480af16cc02b80bc83330bcc17a8a5282f3009c0628057145e09c4146868c82c7009c58f80930d5d04c61bd813103e6058c6844157809600a4604802502ad04c6098896882e729ac0628b1682db00a4013815f177505960bb8685042d04065f380d902f235c40b281f11ae6357c309831119b608fc6b140d984ba07cc0f781d91fc23d44014804b200a0404023831701b104060f981ef1fc205dc3268ff304ba012c802802903b23d440c485c1062e40047d7828b1fa206ac0c98cc902023c5a0b2cbe704ba05e46b886830c2e07c46af81770052012c3268d751aca16bc1dd816d0312170418b8d6d1a96173c0b2828b0d76355c940858903561b5c41383c9194905b60148047062e0f620b5c06b1341058e0b182a305123d820b1cde50516376a0abc59f0546054e6228dd4826304c46a482891aa904c615182971a8500960258029004a04c462281db19be0c3c1198d608263012c01280291a5a311c66e829705463484604830f032604c2012c02903b207cc012413f80460d8a019c805027e07e401940b387ea174405985ee804b0a0c7a781571bae1a842c7864d1e7a16d43358f4702a60094145900d1e55054e32681531e79055e141864d1e7a16d41518f3102a706ac65c81ad032606947a38ef51e460fd42e880b304c217b209fcd0f1ace0784694413b8c9e20c204ac09520a5023e04789a0810702d402b8082824f389c7488cb50f823a6208dcbfb005102de3a98311062e02da072c501061a049a06ec16702d6028205fc0bd0052007c73a40bd817a27a44c8801f068e269c08e80dd13c617642c2835d13ce039405f84f313c627a44f2922304021f52072c9e3003e269ca23899081bb007c4d380e71322047405e89e9068e150c06980dd01a2478a06ec07d001a0a0c4f48991003e269c4f38347023a46d41ae829d0eb2083403e800d13ce04741a38467255a0d9499b91990faa277c87793a929d22792069c07d001a279c38780e70a8a0d740b1811b13b902feb39807c817b264400f89a7023a02f44f3828321c602fc1ae80d3066a04ec1c7835881a7152400f89a713ce039c4c8807d0e9a237425389e501a64cdc3eb87d910ba210c3bd86c901ba13b427589dd13c64904ac640dda442279a069c01f06e6269a05fc0bd13ce2644387828321c64a7205ec07d001a48e44f1836515760d744c8801f01a6269c08e80e727da04fa03ec04913c627ac00f89a70426007c4d3804913c6264429b80bd06ba27ac05a88dd0422312c4f4882900f902f602489e309c614c44f5941f02ad01260a980b511ba02f41ae80bf1052012205ec991003e269c4f580bd02e6277c06e89dd241258b44f240dd82da02f6247801f134e26444f589e709ce02f406e89dd07ba277c25780e513c903764c8801f134e482406e89e482e712bc024835d0a8e49044ee816d803e269c4c889eb2532212499592db01a6272a024c8dd009202fa0abc01f134d03769c289ea817f15744c8815322e2272c05f80b50ea645742a284fb13ce27ac106877b02ae438c06e4153803e05ca072c475004e264400f89a7023a578c1e389e90a8e1d2c94c850d0e8220dc424903881bb27ac23389e513ba0fec33d401f803e4774072401f836627ac4c881a306ba14f40728027010a23744f481c11396087c4f384f902da03acb4289fb2162033c182893d2346045c23383650b3a037428c92d70b36007c0a281531176277c65582bb083e279441c8199191a192a0d9d6d701c9068eb7b80e482a719fc3c1815282db0564072415393ca264404281c1139603941ae89eb0e86056410f80cf13ce0c1427d89eb11ba122c0a9889f01d6498401d8365015a166c24f89de82c713dc368870f0a76039c2a98991023a05b44f2963113960c040b1807b0ad611ec96589df255a0d947dd416d8da213dc273870f0a76039c2a9848100f657da08dc00d13ce151c4f486d12bc6046c4f293a913bd058e273807b0f42179c76a933301a20f1464f415789de15144c8815713ca482424089e90ae2056490c89a682af13bc2a2899102ae15c40ac9385134d055e2a280270922264423d89df079a27a43a9962d134e04940ac80eb09fe0d044884139813a264209bc409165501be0ad8df700dd03ce1b8813701e604e40fd81e329bd04e61bf81e51a5d04de39083fd06921aba099cfd103f6355a082c99f02662682079c6af0692294a06ccfaf052e383205ac08f13d5020e04789b680a73bbc7a981df1ae500ce75781e71a1d00966048b7d1e62354c0f180831f7200a40d381a300663f0c01283bb0b5602d47e781911e06014c2e88163038e178c7ca827504ee216205ac1e31f72068c7e185ab07ea078c7dc80290776058c0c88f030ba202cc2f786d70d9e0f2441381c70b1102ce1fa887d0f6a17aa051c07b2c15006e183801a80b7)))) (q (q (ReplayFast.packedGroup 6 0x1dd402d9407099202da061c363011f004404740a982ee005c281408f8066023c09e8361011e05dc1a995390415023e04683170052023c148827e811f023418b8029011e022c2fb408f9b8e0ea4220408d80760c1c01d802d06a60c5c1888029011a0ed409f80a9026219ac358845511e1023601d807f84de008a01dc03302ee00ec102807f0baa03d41b1407f807608140bb82ed00fe03643268363013a00a40138335096a04e41ae811903322eaa03fc03b062e00a405483d880770c5c014803b028501e6314850280e703fc02bd17700ad01be0148c2b17da0a4c5e4404f88f6169a023c351009e188c023806f0dd62002037c75304b1013e023800b1062009c0b74047804e011c00b82570dd6151c124832a808f5c0c03c8073004e08dc0238073004e4b9c186897f00de013c00c81b70459011e023807900e60c9a023c60d00e60c3403f82fd008e063ca35407980e6009cb81946c80e713e4349830d0c1a03e42e592b880cb01f406288d0808f440403c8073004e011c046815b02e20192046d0d5001a002c013855d0d4a596c17382b2808f01e402384f90016009c60185f703422314418407980e6011c0c64073808e435427c80270d2601cc32180cd0e6d01ce34990d5001a002c013855d0b8e18cc03286a5114e05346dc820280cb435427c83f724a9011e86a806500e6011c013815680e7011c01381ed21aa0196311804f809e15ea023c00b21aa13e401388312092495495c86ad0a8a25fc07c81b70b960064601806e80170574023802d002e019435081890012002c2a640658022009c0ae802d014e0aa2023c15d00ca01cc1838047004e2f1c1db80c7034e13ec08b40738036157419b851300e6009c03285cb0b8e1704016864d0d26162c1ae9703060e1de403c89d70b0e15f41ab8349131d01e63bc80790dae0c8c853905680f35c440e4967b068a29fa039c0650b96163c2c680170abd0196008858d005a009c03282cb07c50196016802703ed018e355924680870404166404182360b7201dc4e1172900ce2808029061a00cc01d8737218e04540d78bfa807700cc186817700760104021806300f60194017808d2da204ac03981110d820c5c18793111bda0862039c027035e12340618ffb1ff21a2c7c2406582ee0d8c13287732e060d82031c04300660c34014817725a203ac074808d1bee012c30a4043808200cc013806325aa010428080430e2a02d2031c30d23021602020c023007700cc186802902ee4bd4975860d0e2600ec01683530756012c020965b0d0208645f581d50cb60a241408ea8807700cc975871309ae134c221860d25ea03941868177002e009c0af803b0956018c03282bf0ac10196013823d0909018e072844325d6134c26b8033004e4bd40af803b0c1a0c341b1812100c606ea01dc60d02ee005c1358363024a1dd421887730ede14b4312842100f100ce039803b00660194137836304d5019601d8033061a14040bb833500ca1cf438a802306c602341d1808e813f03f40ba4065804600ec0198363011a037c05a403b80e60c3401481772d261cdc38981a9078500ce0bb80270dda318401980c90632038c023803b267201949758023020e123404f410780661bb40bb80c918c2038c023803b00ca4bac99c80270185027e186812502d90196072830d0e5a302a019c0730eea0c34376876f02ca05dc63086eb0ee6039400b84310052009c39f9339013e06a4306872d00ca0fa42418255029600cc14c90b9020e0c3c6128287186901962ab84210a5a1234032414ba67201cc072802707d2120c12a8033129a07fc15a40338a0205dc291851d0c56137c01980eb0119027e99c80730eea0c3437685010ede0594375877301ca05dc00b8431004e1cf426984d7069e14b4315842100f2120c12a835900671a840194079804e14ca039c14b00e61c541a980b480e7052c3898177201a135c26980e5061a005c0b480fd00f201cc22481a30e5a541445385cb0952088404f41a3861a00a439b81af172905a60a5871503464b9c09f816883470c340a587150e5a070c2ff8169805a02d20a5c30d0a024bac39c814b027e00b404692af0169052e4f78501061a1ce41eb8177290a300c8048501061a1ce43b7877301ca05dc00b84310eea27bc1eb948525d6009c0d1807902d21234a1d80e30432008c06180c9019618ac0a5816c834705dc4f78501061a1ce41eb948518c20d640908e68833b00546c681e31b21064e0c9819d03de078c71e419dae1a394a0c9d70b19e5055e054815382a63a1472d81ef1a01054e0a981fb06b5054e72981f319f102c615d9618813f02c427a809e816716ac0594129804e440a07bc5bf037900960bb864d01ee00940ab830f0326168416784331e4103de01480250b3e0dd414b815281eb06dc2828c0280ef01dc95e40df82ee0d648d892ae812f04a4808852d012e0ada04ac4912c7d01861ac8037804e00b40308029006e2e54187831702ee0cd404a83a303323ccc7df80df033a091478240df805208cc1bc409582be0cb201bc061036605dc2de909f2d124c6438190690952025401b40b181be02c204ac029073606cc017802d02ee009c19a826b012a03d4017900929ad00de03081770b7a41a40d987030932427c99483eb006e00a40bb8027066a00b407ac19907460efa01bced7006e) (q (ReplayFast.packedGroup 6 0x2daa01ec0071062151ca8e85590436326201dc9e9069202fa01bc0c5134201ac2ae85a302b200ec45f888d06de1014032803721aa151c4ce85750e1a55b402789952d0a02b436e4037818a26840358125006d00ee062878d2546267c86a899c806f05648ba80ad029e0d9406289a1133e1d0c3958065080a594c45f888d0c62127c8b98695132a179c2338423141900ce00385ff28da001c2ff8e66805f011c04a402981da016408a4027800e057c0f64019ae060062012c63f0122184c06a4023800e1de200ecd1d03f63c5a00cc00703ed005e00b8f5103f634c200bc1e30629004e0038042801f33247f990011ae23c5c00780b2800f00740118007005a0eac008803a800f02d4011802702be00740038177002e00a4012812916764abc93394cd00260064812817f082900960bb8759000e0d8c59d92af24ce193c2f181b50c4e20c401240298046009c0af801d006e00a409d83628053007401b825d005e008c013815f006600a419a801f039e06b4062870f133243142c283af06ba267c364968a8047007401180570169008e003802d00fe5c1a00ec045007a008c019801d005205dcb8183590e061264025807100a61cfc98c85bd024d014e0bb80330e0613d401e80230052009c5eb807106121c92025c17717aa011601e8023000e5c0c10b8045061e195c7464045807a008c1c9403dae060872011cbd10046029c013815f000e05dc01e8df7167500f605380b480475c0c10b8033003a008c07f80610385008e011803d00522fec086814317a25c0c053802702be03ac0198177066a0c641408359061e163c2cc8155015250cc1d184b305be01140b9858514d9008e01e80292e06085c362800708ee029c013815f055608d40118d78807b00a4b8182170d8a001c23b80a7004e057c11a8dab004705240b0401d80b603f400e804b00520cb400e804b007a016c07e8029004e008c02983fe8047008c02d80fd00ba021c044405d8046402402dc029003a012c30a805d00b6012c01182171ede001c799830f04663efa02ec029003a012c30a802300b6085c003805d1d663b041878c3680bb008c02d821700520a7c6f380071bb200740258615061e08cc701405bae06008a00ec0230096001c0bb821d034e4edc00e8023043a05dc9db81a70cc2016c0d7800700520a8c036805f00ba076c7a6405f82ee008c9db81a7043a198401e804b0052379c02f860280db00a4011821d02ee4edc0d3866100b60a8c145803d1c1a3ebc02fc3630636029202ec029004608740bb93b7034e198402d82a3051619242c6858b007a001c00b81db0d1637647968363063602c4b4584710255008e01180071a6201740d38d410462065468e405d8046012c6ab80291a2a0a7c67580fd1a0500f600380a7007a004412d403d814e00b40d3803d00bd016e0038f55200a076c7c7404b8212001c0d8819f055900de00382d500b5008e003809b004600bc01b8229036200dc014804b013e1852025c023004e012c07e8007013600bc01b8229005209ac03d84068097012c011802f006e05dc02e80cb20860b1202ed4890051014e0148cab2911012e01b80290096040c036404b806e00a45fd80fd0659008e01b809b000e0b541078037000e026c15b8251013600dc00382d503360adc011869f00a6012c0ef857e804700dc003809b056e0b5401481b1004609440258bfb03be03f4713405b805e08a2025c0071d6600a47aa84770542040c79940378136069c00380290356012c02d8e4d01fa376415182891eaa3cb407e8033021601ec82e8037166d016e0d3809b032a00f402f805d1dfa091c6c982451efa016c730405f82ee18e401d405d846207640ca8007046a32446c58e3b00b700b401380c08097001c7b78f3303b200bc1148195053500ee00381011f160b946a040378a923e6a003c04b06b20c440258033062e0814014805b006e3e7c00380eb00b900de188804b005a016c01b80ff22f2020a003c1770622012c016803300761c0c27a8f9100b61c74003806f09220c5c102802f03fe00a419a8f9f05821b4c26f805d24ea0e8c530805f0d66101202ec02d06ce0d7c0498136800f05dc188804b005a00cc01d8f9100b6072c18e8017031e001c02e80ef010501be0258037040a07fc0918e5100dd00de0bb804b005a00ec0198f91040a07fc01b950480b705dc025802d00760c4410281ff255a40ac8d887ed009600b401d817706224ab48d880330d920c7c18e820503fe01cc0378e5100b603c40bc406f80960c5c102812e80b7012c0e68311205600b401d817700663e4402d86770e064ab438c8205092213748d884f503fe01cc1a5852f0a2e00a418b8f9f05e21c2c26c85590d920c7c18e80271ca2058c16d80f108be119c9d7837304e1016e0bb804b005a00ec18892ad236207fc0e680170a0617245c2802f004e4f72025c04b00b611a401d404b809600a418b806f00760234142406f863e0c740bb863f00de19442e58009036e166401987010e0a1dd469a86b680df18fc18f831d009605dc0478775006634d4037808b023e4fcca038a9a80df023c01987750c7e0c7c18e831702ee0e2c63393f3036e300c0148bcb00de025a047c36300b7008c137804b816e023c23480b70096016c1b040b7811e00ea02dc08f0076016c0bb803327e6082a02dc4910186) (ReplayFast.packedGroup 6 0x13c0628999133e003c46384eb286e218c87795af0d8e001c0708050806b4aa401a40259cba4054005907f06b9000e0018024806f000c01b40058006001202dc0030179016600180d280af000c03e405580060772029c0030b65013e001872a8093000c20240438006057a020c00311b900f600189e28077000c4d34039800627a201ac00313bd00ce0018990805b000c4e54015800601f4062801480530c34250401f8a921bb4022401d8446000c4f34017838603f4020400f802e2db400e800f002f00640628017133d003e00c800f001613b40628027133617a423c947d003e2192013c3810092012c1c086910c9e493442b8688802f005cb6b801c803f2174089401d88360066001801e802f005c0018085070240ac20286550016003cae28867111a485439540178006007c001855d22060e04024804b0056005c933866d0c262efc9578007299a12b40c38026802f006400180c50676080c3ac838100921e6c13d90cb099a137438d801716c6166a00cc6690cda0e0402480178006031419d8203067e00ac025827d079e061c1c08759024a03c42ae852b002600a435a40138006440a008c3670fe9003eb6896d7039d002e00185a68013000c07d807c800f499c1c080790055000e0088003003200b2001c0a70006001c00481a7006600d41d2802d1a0607ec0f18e9f00b23932003c00900060e948738011259e069c00780068013004401c4003805a000c137803b05f65c0c00440038016029c029802d05f600ec12e8003032200d4009804320ea007400b400b80160bec1d94035802200e402981810306069c019801118ee51d4007401380a60af40098011254d007601a82e30039005e099803c802700440168013034e004401680170642004c0c8804f00a60abc019803502660d5c2d4404f80aa015c02982af057a013c016819100b2069c0198035026613c40fd82e31e2d0166137907480ab01540164057805a0c8402ac011002d013e016803b0642013a029c009005a069c019864d001d001e0038a4a807f001c01f4003800e000a000c0070001013e0038c988097001c4404049800e505a023c0072ab10116003877a8087001c194403d800e3ef201dc00707610026003802d007218e4004819702dd00e600380430059005e00380171a2500d67f481fb1ac500ae0039526801f00b40d48191034a0044099802b03f63c5c00782e10bc63eba015cd651ae235b46528d1d0b620fd4015963280370cdc01c93a9003648240a885a70076031401a869d108100ee003862f118e26542538081067a0d7200dc01b007600b40058011007a26744cf807705fe4ae437a86f30c6e0f443f58ff2807b006c01d802d2e060044005803d00ee0bfc95c86f50de60f4402283492bbe0d5c6b24045800e0044525403d800e5c0c50f97110ed500ee01c800d03a5006e19b801b007301f4062816a80370cdc9d48039018a267c00d833b02b60bdcb6b85b3017607741808d9880730cdc4f4801f134e4ea44ef8991015e034c1b98141231e1f6456185a6806b0cdc02488dd01020542019c00700cd00a600394ef00aa02e41164027800e00a400d8033006a03740508027005a00e401d8665017600f41c086050a0500ee00391031ce900e6003801b005200d4013802d014200cc01d803d219600e201ed4ef01ed00ee00380350142006c014802701ba1814019802d0072073420a913a8073001c05d815f1b063a1c1218e52804f001c050808b0be607449338026806b001c0198029003609bc1358035028e047c2c980390cb2063c933815f0ad900d600383e304d500ce0148aad000e006c01980dd0dce19b401a84d90e361c64b5483390c0a4f7201ac66d2cfd00ce003866d0052021c019826b01ba028411e80352ac244ec48b841502120afa01ac03b04d600d40de403b8eb251ec1c09664806b08f42fc860508d900ce01480870cda499ca798a9a8053001c11781f704d5006e00d800702b23a2a00dc0072752006c05d8d9b03ba16ca012c25f003d00560828998800b001c06287590ab200140178033001a5c0c014803b002a00d411780990c46197c2a28139066635740128d36806b001c0628005005e00ccb81802900760054197809d1ab618dc0344025800e0034062809d007a4ea40128034807b0d740c286d116990056003822b007a02ec05780150156067201ed3a90b6d00ee00280c5007900a6b818033005e00140628029007600f61a489e88077001c06288312752009409c8035815e3352014c0072e0600cc0148035045a018c41840358a8a1a64070817d007900a60039703007608b40d281a9044e00140628033001a13ec01a802901e604e46af403d830606940d3816709f61d6408a84dd08b220c2014c00702ce1d642ac95350e06172c59b85ff030210540148144807700cc00680050666031401d80bd139500ee18097030066003406288310d5204e42c389e680670014062803a805f001c2eb4005ae06001c2eb8007005e00140af8033007a0c0403d8075106239a40c98e9702a500f6003800502be031409c8cf90686272a019c0c507b604e41d0402f800a0314327813902be5c3a002c0070eb213ecb6b854725425474b8180050d3a1aac0878080800b001c12c85472a3a20c401985c325420314087803d092a0ef40178005234a10fc0578b8b025a))) (q (ReplayFast.packedGroup 5 0x39c91187d7101609cc177818b000e09f442e80cf0eb201042aa805901ae1c8c27384ed06ba002c24896f501461114857804d037e0082003c5e70bd2028c0054003800e031400187111341001e0048001000e031400d804f103e2684b6b800e801300240038001018a268400d84c3009d0026000800d05ee0072003c003000200dc062800313420dac38880010036013c02980090022001c36340118002006c027929911361c449959171003a0d7445b82f722de139c103880d00161ca40bd818b0bce028a004c0c500062684000801b009e014c94c8819106e267c004874322a21b1c93d85070a1e02b44fc844b2d9a007430f8631141a1fac21a40038006003e029836d018a000400d804f001a007438796cd05ee039c40c881d04ce418442e89952aae45bc056902d0015000eb6b800180020054001800100ae0314463800f009e19041ae89a11332387c4ca803f0016011c1c387eb0ac63fbc36486890046097c127400f80061d4c0008057018a26844cc800f00a6234470a801f06b9003e0008057018a2684001800f0d8e266406d939306b9003e0008057018a2684388836b000f0bcc33f8057018a268402488fe800700740008057000e1b1c17c8003009e03145d889a0800f0004001804f00ae031400e875313325314013835c80070074007800100ae03144d0836f133213ac46393db05ee014c0038995002204d4990920504ba000cac185e7060205ec3648016802303ac06792612bb2166a007c01d0002015c36382f9018a2684386899909d61d4c1b79321218a4d341ae86c90a920112003c00100ae03144d08e1f13310006000804300a6001c01e8033023a003c02d802d13724fec1ae400f803a001c01e80330002221c43090612446014a003c00100a603144cc80072ce64f6c00e4007818a266446380010086014c0278007001611e472e886110c621b4433906121de208c44693db06d248fcb08801d0a0e144438a8501061a012402a800f0586267a007c369072a1404186843b2435001e1b480e7009e031402480070d8e0bcc1cb82b92351001e9ed801d0e2a01ec01494d08003156400c80c51332003c02780130eb20e0401580eb015a071400087150f3a1954530802500920042000c019018a26640078759009e231c00e804b06ba01443638585005e001c000899e80a30064007917100a1012e00c8027a2724052007c019018a26640078013004e02b44cf805d2da2012c00e405d80320314267899480975714430883f1012012c13983810eb2006423593e1248a12fc26082f705d6094c1744051801e156424880eb00a2007438a86472bc200ac822913a80a3) (q (ReplayFast.packedGroup 2 0xb4180800100ae003400e8033003200ec00292230faa17c4003862d0d1e1b2406880e106ba14f43b64007800600cc00c803b00ae001402d802d24461f6442180410002006c027827d000e00e425e81510df200c421f8034800f000400d804f0006015c006801d00b600b4019800502f6006401d83730e1e) (ReplayFast.packedGroup 0 0x300b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35280 : (runProg 6 (evenMask 217) (s35280,get4 s35280 0) p35280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h38 h64 h72 h76 h78 h84 h87 h93 h102 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R (R Z7845 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1124,(R (R Z4886 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1867,Z6386,Z1867,Z1867⟩,⟨Z2665,(R (R Z7264 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z199 1),Z3810,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1304 u91 91),(R Z5191 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2092,Z6674,Z2092,Z2092⟩,⟨Z2841,(R Z7364 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4042 u8 8) u72 72),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5644,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6928 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2994,(R (R Z7521 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z923 84),Z4721,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1614 93),Z6078,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2496 49),(R Z7056 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3210 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4902 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u109 Z1930 109),Z6502,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z7301 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3861,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨Z2178,(R Z6715 u16 16),Z2178,Z2178⟩,⟨Z2872,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u109 Z657 109),Z4202,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1503 93),Z5782,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2321 109),Z6960,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z7571,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1656,Z6134,Z1656,Z1656⟩,⟨(R u113 Z2520 113),Z7149,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3321,Z7713,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1157 23),(R Z5099 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2006,Z6570,Z2006,Z2006⟩,⟨Z2771,(R Z7322 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5301,Z1344,Z1344⟩,⟨(R u43 Z2223 43),(R (R Z6855 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4432,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1535,Z5856,Z1535,Z1535⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3105,Z7618,Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6218,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7189,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,Z7749,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1205 23),(R Z5173 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2046,Z6622,Z2046,Z2046⟩,⟨(R u23 Z2807 23),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4012 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u27 Z1362 27),Z5478,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,⟨Z2975,Z7468,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1563,Z5990,Z1563,Z1563⟩,⟨(R Z2457 u16 16),Z7012,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3176,Z7641,Z3176,Z3176⟩⟩,⟨⟨Z1102,(R (R Z4862 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z6318,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),Z7230,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,(R (R Z7793 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R Z4890 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1876,(R (R Z6400 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u84 Z2670 84),(R (R Z7282 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1310,Z5216,Z1310,Z1310⟩,⟨(R (R Z2099 u72 72) u102 102),Z6682,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2852,(R Z7368 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z608 76),(R Z4124 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u84 Z1457 84),Z5648,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2307 45),Z6935,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2998,(R (R Z7538 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z934,Z4732,Z934,Z934⟩,⟨Z1627,(R (R Z6100 u64 64) u128 128),Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),Z7683,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1144,(R Z5067 u78 78),Z1144,Z1144⟩,⟨(R u38 Z1949 38),Z6520,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2720 113),(R Z7307 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3868,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1326,Z5275,Z1326,Z1326⟩,⟨Z2200,(R Z6764 u16 16),Z2200,Z2200⟩,⟨Z2879,Z7412,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4236,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1513 93),Z5787,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2325 109),Z6965,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),Z7583,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4775 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1663,Z6154,Z1663,Z1663⟩,⟨(R u49 Z2524 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7724,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1161 23),(R Z5123 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2021,Z6586,Z2021,Z2021⟩,⟨(R Z2781 u102 102),(R Z7328 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z3980 u8 8) u72 72) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,Z5306,Z1348,Z1348⟩,⟨(R u107 Z2227 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,Z7440,Z2946,Z2946⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨Z1539,Z5864,Z1539,Z1539⟩,⟨(R u109 Z2361 109),Z6990,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3117 45),Z7624,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z1067 u29 29),(R (R Z4812 u8 8) u72 72),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1755,(R (R Z6230 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7193,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,Z7755,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3762,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1238 84),(R Z5178 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u38 Z2050 38),Z6634,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2818,(R Z7348 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4026 u8 8) u72 72),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u27 Z1383 27),Z5502,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2247 43),Z6915,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2982,(R (R Z7482 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u27 Z1578 27),Z6020,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨Z2472,(R (R Z7026 u64 64) u128 128),Z2472,Z2472⟩,⟨(R Z3182 u64 64),Z7647,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1106,(R (R Z4866 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1833,Z6338,Z1833,Z1833⟩,⟨Z2645,Z7238,Z2645,Z2645⟩,⟨Z3496,(R (R Z7814 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3601,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,(R (R Z4894 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1884,Z6456,Z1884,Z1884⟩,⟨(R u84 Z2674 84),(R (R Z7292 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1314,Z5221,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2862 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4168 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u93 Z1494 93),Z5757,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2311 45),Z6942,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7556 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z4758 u8 8) u72 72) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1647 u64 64),Z6114,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2509 113),Z7109,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,Z7688,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3653,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1149 23),(R Z5071 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u38 Z1959 38),Z6538,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u38 Z2748 38),(R Z7311 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2204,(R Z6774 u16 16),Z2204,Z2204⟩,⟨(R Z2888 u128 128),Z7419,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4246,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1517 93),Z5803,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2330 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3093,Z7593,Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4780 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1673 u128 128),(R (R Z6168 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2528 49),(R Z7175 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,(R (R Z7731 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1165 23),(R Z5153 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2028,(R (R Z6597 u64 64) u128 128),Z2028,Z2028⟩,⟨(R Z2785 u102 102),(R Z7333 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z459,(R (R Z3991 u8 8) u72 72),Z459,Z459⟩,⟨Z1353,Z5310,Z1353,Z1353⟩,⟨(R u107 Z2232 107),Z6888,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2958,Z7447,Z2958,Z2958⟩⟩,⟨⟨Z774,Z4468,Z774,Z774⟩,⟨(R u93 Z1547 93),Z5869,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6996,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3139 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4832 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1778 u102 102),(R Z6282 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R (R Z7765 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3767,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5183 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2057,Z6646,Z2057,Z2057⟩,⟨Z2830,(R Z7353 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4030 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,Z5615,Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R Z6919 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2986,(R (R Z7488 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R Z904 u20 20),Z4692,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1582,Z6046,Z1582,Z1582⟩,⟨Z2483,(R (R Z7033 u64 64) u128 128),Z2483,Z2483⟩,⟨Z3201,Z7652,Z3201,Z3201⟩⟩,⟨⟨Z1110,(R (R Z4871 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1849,Z6352,Z1849,Z1849⟩,⟨(R Z2653 u20 20),Z7246,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3536,(R (R Z7826 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1136,(R (R Z4898 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1888,Z6484,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7296 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1318,Z5242,Z1318,Z1318⟩,⟨Z2155,Z6702,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4180 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u93 Z1498 93),Z5777,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3037 107),(R (R Z7566 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6126,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3261 u128 128),(R (R Z7696 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1153 23),(R Z5095 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u38 Z1966 38),Z6558,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨Z2756,(R Z7318 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3881,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1340,Z5296,Z1340,Z1340⟩,⟨(R u43 Z2213 43),Z6814,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,Z7425,Z2893,Z2893⟩⟩,⟨⟨(R Z697 u16 16),Z4351,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1531,Z5843,Z1531,Z1531⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6974,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R Z3101 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4800 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1678,Z6194,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R Z7179 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3373,Z7737,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1170 23),(R Z5160 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2038,Z6602,Z2038,Z2038⟩,⟨(R u23 Z2796 23),(R Z7338 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4000 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨(R u107 Z2238 107),Z6899,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2965,Z7457,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z810 76),Z4576,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u93 Z1554 93),Z5956,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7002,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7634,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1098,(R (R Z4836 u8 8) u72 72),Z1098,Z1098⟩,⟨(R Z1782 u102 102),Z6294,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,Z7778,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3794,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1279 u29 29),(R Z5187 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2066,Z6664,Z2066,Z2066⟩,⟨(R Z2837 u87 87),(R Z7358 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4034 u8 8) u72 72),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1426,Z5638,Z1426,Z1426⟩,⟨(R u107 Z2274 107),(R Z6923 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2990,Z7503,Z2990,Z2990⟩⟩,⟨⟨Z908,Z4704,Z908,Z908⟩,⟨(R u23 Z1592 23),Z6066,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2490 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3206 u128 128),Z7663,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1114,(R (R Z4875 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1857,Z6366,Z1857,Z1857⟩,⟨(R u84 Z2661 84),Z7253,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3547,(R (R Z7836 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R (R Z7848 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1125,(R (R Z4887 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1869,Z6390,Z1869,Z1869⟩,⟨Z2666,(R (R Z7271 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1307,(R Z5192 u78 78),Z1307,Z1307⟩,⟨(R Z2096 u102 102),Z6676,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2844,(R Z7365 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4044 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u84 Z1454 84),Z5645,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2299 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,Z7527,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z924 84),Z4723,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1623 u87 87) u91 91),Z6086,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2499 49),(R Z7059 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3211,Z7673,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z1141,(R (R Z4903 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u109 Z1931 109),Z6506,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z7303 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3863,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1323,Z5271,Z1323,Z1323⟩,⟨Z2195,Z6721,Z2195,Z2195⟩,⟨Z2873,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z659 109),Z4204,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1504 93),Z5784,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2322 109),Z6961,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z7574,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4769 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1657,Z6138,Z1657,Z1657⟩,⟨(R u113 Z2521 113),Z7150,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3322,(R (R Z7717 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1158 23),(R Z5117 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2017,Z6574,Z2017,Z2017⟩,⟨Z2773,(R Z7323 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z417 1),Z3886,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1345,Z5302,Z1345,Z1345⟩,⟨(R u43 Z2224 43),(R (R Z6868 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),Z7434,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4436,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1536,Z5859,Z1536,Z1536⟩,⟨(R u45 Z2339 45),Z6982,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3108 45),Z7619,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4809 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6220,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z7190,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,Z7750,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1210 23),(R Z5174 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2047,(R (R Z6626 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2808,(R Z7343 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4016 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1365 27),Z5496,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2243 43),Z6907,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2976,(R (R Z7473 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4612,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1571 u78 78),Z5994,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7015 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7642 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1103,(R (R Z4863 u8 8) u72 72),Z1103,Z1103⟩,⟨(R u107 Z1819 107),Z6326,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),Z7234,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3491,(R (R Z7795 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z4891 u8 8) u72 72),Z1129,Z1129⟩,⟨Z1879,Z6440,Z1879,Z1879⟩,⟨Z2671,Z7288,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,Z5217,Z1311,Z1311⟩,⟨(R Z2100 u72 72),(R (R Z6686 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2853,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z609 76),(R Z4152 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u76 Z1458 76),Z5649,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2308 45),Z6936,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2999,(R (R Z7545 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z936,(R (R (R Z4751 u8 8) u72 72) u78 78),Z936,Z936⟩,⟨Z1630,Z6102,Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3236 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1145,(R Z5068 u78 78),Z1145,Z1145⟩,⟨(R u38 Z1953 38),(R (R Z6530 u64 64) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u113 Z2726 113),(R Z7308 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3873,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1327,Z5276,Z1327,Z1327⟩,⟨Z2201,(R Z6765 u16 16),Z2201,Z2201⟩,⟨Z2882,Z7413,Z2882,Z2882⟩⟩,⟨⟨Z677,Z4238,Z677,Z677⟩,⟨(R u93 Z1514 93),Z5788,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2327 109),Z6966,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3078 u64 64),Z7584,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4777 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1665,Z6160,Z1665,Z1665⟩,⟨(R u49 Z2525 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R (R Z7726 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1162 23),(R Z5125 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2022,Z6588,Z2022,Z2022⟩,⟨Z2782,(R Z7330 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3982 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5307,Z1350,Z1350⟩,⟨(R u107 Z2228 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2947,Z7442,Z2947,Z2947⟩⟩,⟨⟨Z767,Z4460,Z767,Z767⟩,⟨(R Z1540 u29 29),Z5865,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6991 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u45 Z3119 45),Z7625,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1771,(R (R Z6232 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z7196,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R (R Z7758 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3763,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1240 84),(R Z5180 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u38 Z2051 38),Z6638,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2819,(R Z7349 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4027 u8 8) u72 72),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u27 Z1384 27),Z5507,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2248 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,Z7484,Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u27 Z1579 27),Z6030,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2476,Z7027,Z2476,Z2476⟩,⟨Z3183,Z7648,Z3183,Z3183⟩⟩,⟨⟨Z1107,(R (R Z4867 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1837,Z6342,Z1837,Z1837⟩,⟨(R Z2650 u20 20),Z7239,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3517,(R (R Z7817 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,(R (R Z4895 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1885,Z6458,Z1885,Z1885⟩,⟨Z2675,(R Z7293 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,Z5237,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6696,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2863,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z614 76),(R Z4170 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u93 Z1495 93),Z5760,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z6944,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3028 107),Z7559,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6116,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,Z7691,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1150 23),(R Z5072 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u38 Z1962 38),Z6542,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2749,(R Z7313 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨Z1337,Z5284,Z1337,Z1337⟩,⟨Z2205,(R Z6775 u16 16),Z2205,Z2205⟩,⟨(R Z2890 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4248,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1518 93),Z5807,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6971,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3094,(R (R Z7596 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4781 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1674 u128 128),Z6174,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2529 49),(R Z7176 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3353,(R (R Z7732 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1166 23),(R Z5154 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2029,(R (R Z6598 u64 64) u128 128),Z2029,Z2029⟩,⟨(R Z2786 u102 102),(R Z7334 u16 16),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z478,(R (R Z3997 u8 8) u72 72),Z478,Z478⟩,⟨Z1354,Z5311,Z1354,Z1354⟩,⟨(R u107 Z2233 107),Z6889,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2959,Z7449,Z2959,Z2959⟩⟩,⟨⟨Z775,Z4556,Z775,Z775⟩,⟨(R u93 Z1549 93),Z5870,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6997,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7631 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1095,(R (R Z4833 u8 8) u72 72),Z1095,Z1095⟩,⟨(R Z1779 u102 102),(R Z6284 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R (R Z7767 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3769,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1254,(R Z5184 u78 78),Z1254,Z1254⟩,⟨(R u38 Z2060 38),(R (R Z6650 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2834,(R Z7354 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4031 u8 8) u72 72),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u27 Z1414 27),Z5616,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2271 107),(R Z6920 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2987,Z7489,Z2987,Z2987⟩⟩,⟨⟨(R Z905 u20 20),Z4696,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6048,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R Z2484 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3202,Z7655,Z3202,Z3202⟩⟩,⟨⟨Z1111,(R (R Z4872 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1850,Z6356,Z1850,Z1850⟩,⟨(R Z2654 u20 20),(R (R Z7247 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3540,(R (R Z7829 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,(R (R Z4899 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1889,(R (R Z6490 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z7297 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1319,Z5243,Z1319,Z1319⟩,⟨Z2175,(R (R Z6706 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2867,(R Z7392 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z618,(R Z4184 u78 78),Z618,Z618⟩,⟨(R u93 Z1499 93),Z5778,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3042 107),Z7567,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4764 u8 8) u72 72) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1652,Z6128,Z1652,Z1652⟩,⟨(R u113 Z2516 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3262 u128 128),Z7703,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1154 23),(R Z5096 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u38 Z1967 38),Z6562,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2762,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3882,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R u43 Z2214 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),Z7426,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,Z4356,Z724,Z724⟩,⟨Z1532,Z5853,Z1532,Z1532⟩,⟨(R u45 Z2335 45),Z6975,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,Z7613,Z3102,Z3102⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4803 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6198,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7184 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3375,Z7739,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1172 23),(R Z5161 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2041,Z6606,Z2041,Z2041⟩,⟨(R u23 Z2797 23),(R Z7339 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z495,(R (R Z4009 u8 8) u72 72),Z495,Z495⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨(R u107 Z2239 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2968,Z7459,Z2968,Z2968⟩⟩,⟨⟨Z813,Z4580,Z813,Z813⟩,⟨Z1556,Z5960,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7005,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7635,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1099,(R (R Z4837 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1784,Z6302,Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z7227,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3465,(R (R Z7781 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3795,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1286 93),(R Z5188 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2080,Z6666,Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R Z7360 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4036 u8 8) u72 72),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u84 Z1450 84),Z5639,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6925 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2991,Z7508,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z920 84),Z4708,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1601 93),Z6070,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2491 49),(R Z7053 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3207 u128 128),Z7665,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1115,(R (R Z4883 u8 8) u72 72),Z1115,Z1115⟩,⟨Z1858,Z6370,Z1858,Z1858⟩,⟨Z2662,Z7255,Z2662,Z2662⟩,⟨Z3548,(R (R Z7839 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R (R Z7851 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1126,(R (R Z4888 u8 8) u72 72),Z1126,Z1126⟩,⟨Z1870,Z6394,Z1870,Z1870⟩,⟨(R u84 Z2667 84),(R (R Z7277 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1308,Z5209,Z1308,Z1308⟩,⟨(R (R Z2097 u72 72) u102 102),Z6678,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2846,(R Z7366 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4046 u8 8) u72 72),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1455 76),Z5646,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2300 45),Z6933,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,(R (R Z7530 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z926,Z4724,Z926,Z926⟩,⟨Z1625,Z6092,Z1625,Z1625⟩,⟨(R u49 Z2500 49),(R Z7065 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3232 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1142,(R Z5058 u78 78),Z1142,Z1142⟩,⟨(R u109 Z1936 109),Z6510,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R Z7305 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3864,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1324,Z5272,Z1324,Z1324⟩,⟨Z2197,(R (R Z6730 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2876,(R (R Z7410 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4216,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1506 93),Z5785,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2323 109),Z6962,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),Z7576,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4771 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1659,Z6140,Z1659,Z1659⟩,⟨Z2522,(R (R Z7151 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3324,Z7718,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1159 23),(R Z5121 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2018,Z6578,Z2018,Z2018⟩,⟨Z2775,(R Z7325 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z420 1),Z3970,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1346,Z5304,Z1346,Z1346⟩,⟨(R u43 Z2225 43),Z6870,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),Z7435,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z750,Z4448,Z750,Z750⟩,⟨Z1537,Z5861,Z1537,Z1537⟩,⟨(R u109 Z2356 109),Z6987,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3111 45),(R (R Z7622 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1042,(R (R Z4810 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1731,Z6222,Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z7191,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3447,(R (R Z7753 u64 64) u128 128),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨Z1216,(R Z5175 u78 78),Z1216,Z1216⟩,⟨Z2048,(R (R Z6628 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2815,(R Z7344 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z512,(R (R Z4024 u8 8) u72 72),Z512,Z512⟩,⟨(R u27 Z1381 27),Z5499,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u43 Z2244 43),Z6908,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2978,Z7475,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4616,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,Z6014,Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7643,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1104,(R (R Z4864 u8 8) u72 72),Z1104,Z1104⟩,⟨(R u107 Z1827 107),Z6328,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z7236,Z2626,Z2626⟩,⟨Z3493,(R (R Z7796 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1130,(R (R Z4892 u8 8) u72 72),Z1130,Z1130⟩,⟨Z1880,(R (R Z6446 u64 64) u128 128),Z1880,Z1880⟩,⟨(R u84 Z2672 84),(R (R Z7289 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1312,Z5218,Z1312,Z1312⟩,⟨(R (R Z2101 u72 72) u102 102),Z6690,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2856,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z610 76),(R Z4156 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5650,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 Z2309 45),Z6937,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),Z7547,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1636,(R Z6108 u16 16),Z1636,Z1636⟩,⟨(R u113 Z2507 113),Z7095,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R (R Z7686 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R Z5069 u78 78),Z1146,Z1146⟩,⟨(R u38 Z1955 38),(R (R Z6532 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2731,(R Z7309 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1334,Z5281,Z1334,Z1334⟩,⟨Z2202,(R Z6766 u16 16),Z2202,Z2202⟩,⟨Z2885,Z7414,Z2885,Z2885⟩⟩,⟨⟨Z688,Z4240,Z688,Z688⟩,⟨(R u93 Z1515 93),Z5797,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2328 109),Z6967,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,(R (R Z7587 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1668,Z6162,Z1668,Z1668⟩,⟨(R u49 Z2526 49),(R Z7173 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7728,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R u23 Z1163 23),(R Z5126 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2025,Z6590,Z2025,Z2025⟩,⟨(R Z2783 u102 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3984 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,Z5308,Z1351,Z1351⟩,⟨(R u107 Z2229 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,(R (R Z7443 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z772,Z4464,Z772,Z772⟩,⟨(R Z1544 u29 29),Z5866,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6992,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7626 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1772,(R Z6240 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z7198,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z7760,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3764,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1242,(R Z5181 u78 78),Z1242,Z1242⟩,⟨(R u38 Z2052 38),Z6640,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2821,(R Z7351 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4028 u8 8) u72 72),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u27 Z1385 27),Z5611,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2250 43),(R Z6917 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R (R Z7485 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4684,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1580 23),Z6032,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2479,(R (R Z7030 u64 64) u128 128),Z2479,Z2479⟩,⟨(R Z3184 u64 64),Z7650,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1108,(R (R Z4869 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1840,(R (R Z6346 u64 64) u128 128),Z1840,Z1840⟩,⟨(R Z2651 u20 20),Z7242,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3521,Z7819,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3603,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,(R (R Z4896 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1886,Z6460,Z1886,Z1886⟩,⟨Z2681,(R Z7294 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1316,Z5238,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6698 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7388 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4172 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1496 93),Z5770,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3031 107),(R (R Z7560 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6120,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3258 u128 128),Z7693,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1151 23),(R Z5089 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u38 Z1964 38),Z6546,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u38 Z2750 38),(R Z7315 u16 16),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3879,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1338,Z5294,Z1338,Z1338⟩,⟨Z2206,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2206,Z2206⟩,⟨(R Z2891 u128 128),Z7423,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4252,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1519,Z5811,Z1519,Z1519⟩,⟨(R u45 Z2332 45),Z6972,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3099 u128 128),Z7601,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4782 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1676 u128 128),Z6178,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2530 49),(R Z7177 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,Z7733,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1167 23),(R Z5155 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2032,(R (R Z6599 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2787,(R Z7335 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z3998 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨(R u107 Z2234 107),Z6892,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2960,Z7451,Z2960,Z2960⟩⟩,⟨⟨Z776,Z4568,Z776,Z776⟩,⟨(R u93 Z1550 93),Z5871,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6999,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1096,(R (R Z4834 u8 8) u72 72),Z1096,Z1096⟩,⟨(R Z1780 u102 102),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2603 113),Z7215,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R (R Z7768 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3773,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u27 Z1257 27),(R Z5185 u78 78),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u38 Z2061 38),Z6654,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R Z2835 u87 87),(R Z7356 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4032 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u27 Z1417 27),Z5622,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6921 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2988,Z7497,Z2988,Z2988⟩⟩,⟨⟨(R Z906 u20 20),Z4698,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6054,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R Z2485 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3203,Z7656,Z3203,Z3203⟩⟩,⟨⟨Z1112,(R (R Z4873 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1853,Z6358,Z1853,Z1853⟩,⟨Z2659,Z7248,Z2659,Z2659⟩,⟨Z3543,(R (R Z7831 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R (R Z4900 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1890,(R (R Z6492 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7298 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3859,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1320,Z5244,Z1320,Z1320⟩,⟨Z2176,(R (R Z6708 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2869,(R Z7393 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z622 45),(R Z4188 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1500 93),Z5779,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2319 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u91 91),Z7568,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1653,Z6130,Z1653,Z1653⟩,⟨(R u113 Z2517 113),Z7145,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R (R Z7704 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1155 23),(R Z5097 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z1969 38),(R (R Z6566 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2764,(R Z7320 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3883,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1342,Z5299,Z1342,Z1342⟩,⟨(R u43 Z2221 43),Z6844,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2921 113),Z7430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4359,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1533,Z5854,Z1533,Z1533⟩,⟨(R u45 Z2336 45),Z6978,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3103 u128 128),Z7614,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4804 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6202,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7186 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3376,(R (R Z7740 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z5162 u78 78),Z1201,Z1201⟩,⟨Z2043,Z6618,Z2043,Z2043⟩,⟨(R u23 Z2802 23),(R Z7340 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4010 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R u107 Z2240 107),Z6904,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,(R (R Z7460 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u76 Z822 76),Z4584,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1558,Z5976,Z1558,Z1558⟩,⟨Z2435,Z7007,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7638,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1100,(R (R Z4859 u8 8) u72 72),Z1100,Z1100⟩,⟨(R u43 Z1789 43),Z6310,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z7228,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3467,(R (R Z7786 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z194,Z3799,Z194,Z194⟩,⟨(R u93 Z1287 93),(R Z5189 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2081,(R (R Z6670 u64 64) u128 128),Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4038 u8 8) u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u76 Z1451 76),Z5641,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u107 Z2276 107),(R Z6926 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2992,(R (R Z7511 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u84 Z921 84),Z4712,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1602 93),Z6072,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2492 49),(R Z7054 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3208 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1122,(R (R Z4884 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1859,Z6374,Z1859,Z1859⟩,⟨(R u84 Z2663 84),(R (R Z7256 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3550,(R (R Z7841 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R (R Z7852 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1127,(R (R Z4889 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1875,(R (R Z6398 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u84 Z2669 84),Z7279,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z5213,Z1309,Z1309⟩,⟨(R (R Z2098 u72 72) u102 102),Z6680,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2847,(R Z7367 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4048 u8 8) u72 72),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5647,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2301 45),Z6934,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,Z7536,Z2997,Z2997⟩⟩,⟨⟨Z927,Z4728,Z927,Z927⟩,⟨Z1626,(R (R Z6098 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u49 Z2502 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3234 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1143,(R Z5060 u78 78),Z1143,Z1143⟩,⟨(R Z1939 u102 102),Z6518,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3866,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1325,Z5274,Z1325,Z1325⟩,⟨Z2198,(R Z6732 u16 16),Z2198,Z2198⟩,⟨Z2878,Z7411,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1507 93),Z5786,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2324 109),Z6963,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1662,Z6142,Z1662,Z1662⟩,⟨(R u49 Z2523 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,(R (R Z7722 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1160 23),(R Z5122 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2020,Z6582,Z2020,Z2020⟩,⟨Z2778,(R Z7327 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z3978 u8 8) u72 72) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨(R u107 Z2226 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z7438,Z2942,Z2942⟩⟩,⟨⟨Z752,Z4450,Z752,Z752⟩,⟨Z1538,Z5863,Z1538,Z1538⟩,⟨(R u109 Z2358 109),Z6988,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3113 45),Z7623,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u23 Z1046 23),(R (R Z4811 u8 8) u72 72),(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨(R u38 Z1742 38),Z6226,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2555 113),Z7192,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z7754,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5177 u78 78),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2049,Z6630,Z2049,Z2049⟩,⟨Z2816,(R Z7347 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4025 u8 8) u72 72),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1382 27),Z5500,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2245 43),Z6913,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2979,(R (R Z7478 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6016,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7023,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),Z7644,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1105,(R (R Z4865 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u107 Z1828 107),Z6334,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R (R Z7237 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3495,(R (R Z7802 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,(R (R Z4893 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1882,(R (R Z6448 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u84 Z2673 84),(R (R Z7291 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3830,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1313,Z5219,Z1313,Z1313⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6692,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,(R Z7379 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z612 76),(R Z4166 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u93 Z1493 93),Z5652,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z6940,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7553,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R (R Z4755 u8 8) u72 72) u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z1646 u16 16),Z6110,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2508 113),Z7098,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3250,(R (R Z7687 u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1147,(R Z5070 u78 78),Z1147,Z1147⟩,⟨(R u38 Z1956 38),Z6534,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2734,(R Z7310 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z320 23),Z3875,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1335,Z5282,Z1335,Z1335⟩,⟨Z2203,(R Z6767 u16 16),Z2203,Z2203⟩,⟨(R Z2887 u128 128),Z7417,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4244,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1516 93),Z5798,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2329,Z6969,Z2329,Z2329⟩,⟨Z3092,Z7592,Z3092,Z3092⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4779 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1672,(R (R Z6166 u64 64) u128 128),Z1672,Z1672⟩,⟨(R u49 Z2527 49),(R Z7174 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3351,(R (R Z7729 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u23 Z1164 23),(R Z5152 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2026,Z6594,Z2026,Z2026⟩,⟨(R Z2784 u102 102),(R Z7332 u16 16),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z455,(R (R Z3989 u8 8) u72 72),Z455,Z455⟩,⟨Z1352,Z5309,Z1352,Z1352⟩,⟨(R u107 Z2230 107),Z6886,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2950,Z7444,Z2950,Z2950⟩⟩,⟨⟨Z773,Z4466,Z773,Z773⟩,⟨(R u93 Z1546 93),Z5867,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6994,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3137 109),Z7628,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1777,(R Z6248 u16 16),Z1777,Z1777⟩,⟨(R u49 Z2576 49),Z7200,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3456,Z7764,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3765,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1245 84),(R Z5182 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2054,Z6642,Z2054,Z2054⟩,⟨Z2827,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4029 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1386 27),Z5614,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2269 107),(R Z6918 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2985,(R (R Z7487 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨(R u23 Z1581 23),Z6042,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2482 u128 128),Z7032,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3191,(R (R Z7651 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z1109,(R (R Z4870 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1847,(R (R Z6348 u64 64) u128 128),Z1847,Z1847⟩,⟨(R Z2652 u20 20),Z7244,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3522,(R (R Z7822 u64 64) u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R (R Z4897 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1887,Z6478,Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z7295 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,Z5241,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),(R Z7389 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4176 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u93 Z1497 93),Z5776,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6946,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3033 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6124,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z7129,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3260 u128 128),Z7695,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1152 23),(R Z5093 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u38 Z1965 38),Z6554,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u38 Z2754 38),(R Z7316 u16 16),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R Z348 u72 72),Z3880,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1339,Z5295,Z1339,Z1339⟩,⟨(R u43 Z2212 43),Z6808,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2892 u128 128),Z7424,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z696,Z4349,Z696,Z696⟩,⟨Z1530,Z5839,Z1530,Z1530⟩,⟨(R u45 Z2333 45),Z6973,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3100 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4783 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1677 u128 128),Z6188,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2531 49),(R Z7178 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,Z7734,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1168 23),(R Z5159 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2035,(R (R Z6600 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2795,(R Z7336 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z3999 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1356,Z5437,Z1356,Z1356⟩,⟨(R u107 Z2236 107),Z6897,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2962,(R (R Z7452 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z809 76),Z4572,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u93 Z1552 93),Z5872,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7000 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3145 109),Z7633,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1097,(R (R Z4835 u8 8) u72 72),Z1097,Z1097⟩,⟨Z1781,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z7223,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R (R Z7775 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3774,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u27 Z1258 27),(R Z5186 u78 78),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u38 Z2063 38),Z6658,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2836 u87 87),(R Z7357 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4033 u8 8) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u27 Z1420 27),Z5624,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2273 107),(R Z6922 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2989,(R (R Z7500 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z907 u20 20),Z4700,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u27 Z1591 27),Z6065,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2486 u128 128),Z7045,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3205 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1113,(R (R Z4874 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1856,Z6362,Z1856,Z1856⟩,⟨Z2660,Z7251,Z2660,Z2660⟩,⟨Z3546,(R (R Z7832 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z4901 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6498,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2712 113),(R Z7300 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3860,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨Z2177,(R (R Z6710 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2870,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R Z639 u29 29),Z4196,(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u93 Z1501 93),Z5780,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2320 109),Z6959,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,Z7569,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1654,Z6132,Z1654,Z1654⟩,⟨(R u113 Z2518 113),Z7148,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,(R (R Z7711 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1156 23),(R Z5098 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1996,(R (R Z6568 u64 64) u128 128),Z1996,Z1996⟩,⟨Z2769,(R Z7321 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),Z3884,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,Z5300,Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),Z7432,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4364,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1534,Z5855,Z1534,Z1534⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6980,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R Z3104 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4807 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6206,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3378,(R (R Z7747 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1203 23),(R Z5164 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2044,Z6620,Z2044,Z2044⟩,⟨(R u23 Z2805 23),(R Z7341 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4011 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u27 Z1361 27),Z5442,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2241 107),Z6905,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R (R Z7467 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4588,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1560,Z5984,Z1560,Z1560⟩,⟨(R Z2456 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,Z7639,Z3158,Z3158⟩⟩,⟨⟨Z1101,(R (R Z4861 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u107 Z1815 107),Z6314,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),Z7229,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3488,(R (R Z7790 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R Z5190 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,(R (R Z6672 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2840,(R Z7363 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4040 u8 8) u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1452,Z5643,Z1452,Z1452⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6927 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2993,Z7517,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z922 84),Z4716,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1608,Z6074,Z1608,Z1608⟩,⟨(R u49 Z2495 49),(R Z7055 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3209,Z7669,Z3209,Z3209⟩⟩,⟨⟨Z1123,(R (R Z4885 u8 8) u72 72),Z1123,Z1123⟩,⟨Z1863,Z6382,Z1863,Z1863⟩,⟨(R u84 Z2664 84),Z7263,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3553,(R (R Z7842 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35280 ok35280)
