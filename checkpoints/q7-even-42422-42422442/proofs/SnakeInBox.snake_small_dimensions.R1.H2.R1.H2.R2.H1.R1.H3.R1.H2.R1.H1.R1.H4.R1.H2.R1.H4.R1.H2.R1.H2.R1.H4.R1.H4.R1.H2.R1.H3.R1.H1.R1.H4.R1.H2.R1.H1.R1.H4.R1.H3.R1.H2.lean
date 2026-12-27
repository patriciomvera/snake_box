import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s25281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473788) (lf 57349) (lf 57349)) (node (lf 16040419495) (lf 1062972118612672548) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353741) (lf 1153035864822644772) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913457)) (node (node (lf 10403045515) (lf 11275534460) (lf 10403045515) (lf 10403045515)) (node (lf 138001394393267) (lf 6936741458422261956616) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 1062977062656868400) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 14563877013) (lf 1008906382693105694) (lf 14563877013) (lf 14563877013)) (node (lf 117111478853765) (lf 1098971775351734284) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1153055660998295662) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 1324114368157466630) (lf 109964048695368) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162629) (lf 1153011674492731412) (lf 59928820162629) (lf 59928820162629)) (lf 7181262891) (lf 3342697))) (node (node (node (lf 1335443) (lf 1080971124496269356) (lf 1335443) (lf 1335443)) (node (lf 102816619585683) (lf 134154579509296) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 855777391849898026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856721)) (node (node (lf 13892706439) (lf 113261912719438) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860077) (lf 1153024867827154952) (lf 68723570860077) (lf 68723570860077)) (node (lf 1663131) (lf 1153051258925187122) (lf 1663131) (lf 1663131)) (lf 14093884496544902529118)) (node (node (lf 1269909) (lf 105565599891514) (lf 1269909) (lf 1269909)) (node (lf 13490512007) (lf 1098976173398310924) (lf 13490512007) (lf 13490512007)) (lf 15638241477) (lf 3391803)) (node (node (lf 1044928033423917192) (lf 1144030866470584404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132676) (lf 7010564470111323176980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 882795696851320965) (lf 954873085252239432) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 7852154917) (lf 1098994321514725456) (lf 7852154917) (lf 7852154917)) (node (lf 581655) (lf 8781496949281563050026) (lf 581655) (lf 581655)) (lf 9224480056519836713138)) (node (node (lf 1225023082331226120) (lf 112163072180300) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 17114341567) (lf 747678904554258444) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 1153049060572987452) (lf 778319) (lf 778319)) (lf 9408965512754617893054)) (node (node (lf 10671546511) (lf 1144019870012129324) (lf 10671546511) (lf 10671546511)) (node (lf 114912455614661) (lf 1062963868517138444) (lf 114912455614661) (lf 114912455614661)) (lf 16577847527) (lf 3457357)) (node (node (lf 1417261) (lf 1004417075240370184) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 1153055654958497812) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1080994217999302828) (lf 3408255))) (node (node (node (lf 4899020807) (lf 100066162573342) (lf 4899020807) (lf 4899020807)) (node (lf 1107989974220161190) (lf 5460875831733246869512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 882808885621522480) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 954846693886673028) (lf 1008919576429985870) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 565315) (lf 1044925280483049484) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 8707908152260916215888) (lf 17248821457) (lf 17248821457)) (lf 3350935)) (node (node (lf 1368227) (lf 900825491073204282) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1153024868229808142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108608430249) (lf 3318163)) (node (node (lf 59926672416781) (lf 17181597708) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448841) (lf 6936777502612443775012) (lf 5436448841) (lf 5436448841)) (lf 140203907735759) (lf 12886147107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107215269904414) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819161231) (lf 122606955397162) (lf 12819161231) (lf 12819161231)) (node (lf 1080987069898670280) (lf 1153055656032239652) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 62129722499121)) (node (node (lf 13624500363) (lf 105564660236332) (lf 13624500363) (lf 13624500363)) (node (lf 138001528610987) (lf 882780298319101960) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827037) (lf 1099008059235991600) (lf 1827037) (lf 1827037)) (lf 17114816699)) (node (node (lf 2080595979) (lf 918839887703670814) (lf 2080595979) (lf 2080595979)) (node (lf 8412670172896167502018) (lf 104457765781516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876069) (lf 3211559)) (node (node (lf 100616656707719) (lf 1008918479602712652) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947140) (lf 6936741465019331723284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726059) (lf 3309933))) (node (node (node (lf 2483101701) (lf 1008913531397734458) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376620322978) (lf 1062965522482430002) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 1062942977795948586) (lf 134705007206549) (lf 134705007206549)) (lf 1085498367919587536)) (node (node (lf 3288457229) (lf 12215058556) (lf 3288457229) (lf 3288457229)) (node (lf 12685107373) (lf 8560226073697495678984) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 1153025970828460092) (lf 6510321741) (lf 6510321741)) (lf 141304358985975)) (node (node (lf 1810581) (lf 139650863005822) (lf 1810581) (lf 1810581)) (node (lf 8486430125394151096454) (lf 936852081955274764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676901) (lf 3350935)) (node (node (lf 10994520700901422022666) (lf 131954281250928) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062970472097464516) (lf 1153019371074240532) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507057873101) (lf 3506553))) (node (node (node (lf 2617434119) (lf 1080976073842098252) (lf 2617434119) (lf 2617434119)) (node (lf 958525) (lf 140753864646772) (lf 958525) (lf 958525)) (node (lf 1827033) (lf 8707800044979138199594) (lf 1827033) (lf 1827033)) (lf 8389566565)) (node (node (lf 12013756563) (lf 131954281480304) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 846758097832804364) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 9003083068043453907004) (lf 1827023) (lf 1827023)) (lf 141304291786976)) (node (node (lf 1302681) (lf 1008908583326974010) (lf 1302681) (lf 1302681)) (node (lf 128106595147913) (lf 1099008059235991564) (lf 128106595147913) (lf 128106595147913)) (lf 15503777959) (lf 3440975)) (node (node (lf 59926672416811) (lf 116009482878988) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 7674611236765148987428) (lf 1712209) (lf 1712209)) (lf 69826572574799) (lf 86871619428382))) (node (node (node (lf 92919001325701) (lf 918821195603345438) (lf 92919001325701) (lf 92919001325701)) (node (lf 9076653868811560468630) (lf 6936615357632695353352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1071960072789655600) (lf 6510288969) (lf 6510288969)) (lf 17114783987)) (node (node (lf 10268893331) (lf 1008922874964869204) (lf 10268893331) (lf 10268893331)) (node (lf 1663171) (lf 801731996492808204) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 8781713142954398154832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 10773348923200854310916) (lf 1008911882130292794) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302231115) (lf 1153035863346249742) (lf 5302231115) (lf 5302231115)) (lf 132506789159081) (lf 3473761)) (node (node (lf 59927477723149) (lf 950352989795991572) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192777) (lf 9002812838871671652388) (lf 62128917192777) (lf 62128917192777)) (lf 17114718443) (lf 112160387203107)))) (node (node (node (node (lf 1597573) (lf 107212987924510) (lf 1597573) (lf 1597573)) (node (lf 130854635782310) (lf 1098994318964588586) (lf 130854635782310) (lf 130854635782310)) (node (lf 1745107) (lf 140748628820006) (lf 1745107) (lf 1745107)) (lf 13577312605488242360368)) (node (node (lf 5167751181) (lf 1008900884732313644) (lf 5167751181) (lf 5167751181)) (node (lf 9224227824150620029098) (lf 140746615554056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 7010609522600271380530) (lf 1810587) (lf 1810587)) (lf 68727329366077)) (node (node (lf 1269907) (lf 1080969474289303582) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 129749620228108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852630117) (lf 3195179)) (node (node (lf 15503646887) (lf 954876383585796174) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939107644646129676) (lf 801722100888240148) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16846250155) (lf 3342703))) (node (node (node (lf 4630683653) (lf 116561320345684) (lf 4630683653) (lf 4630683653)) (node (lf 499763) (lf 140752455090226) (lf 499763) (lf 499763)) (node (lf 9003002018649834406036) (lf 6936777505910978658346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1990771)) (node (node (lf 5436219407) (lf 918836588766134330) (lf 5436219407) (lf 5436219407)) (node (lf 69823216705567) (lf 1153035862943596552) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 1153029269363392572) (lf 8389369933) (lf 8389369933)) (lf 141304358887615)) (node (node (lf 1302559) (lf 8855274919476792344620) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 1098981670956531724) (lf 44535120437257) (lf 44535120437257)) (lf 1892455) (lf 3227973)) (node (node (lf 12550774955) (lf 8855365009061525962828) (lf 12550774955) (lf 12550774955)) (node (lf 100948774286038799349235726) (lf 1153024868632461332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507057823917) (lf 3391869))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 4093943829) (lf 74770012012552) (lf 4093943829) (lf 4093943829)) (node (lf 1728711) (lf 1153055656434892842) (lf 1728711) (lf 1728711)) (lf 958549)) (node (node (lf 5704425477) (lf 1008916277895102536) (lf 5704425477) (lf 5704425477)) (node (lf 17114325175) (lf 1098959680723648524) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1153049060707205182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1157564758318907584)) (node (node (lf 1843353) (lf 123158188703840) (lf 1843353) (lf 1843353)) (node (lf 128107668906181) (lf 9002749776382260445198) (lf 128107668906181) (lf 128107668906181)) (lf 7047274569) (lf 3391829)) (node (node (lf 33538124898317) (lf 14160363532) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412361) (lf 801730896981262372) (lf 53331750412361) (lf 53331750412361)) (lf 13503521126143666995278) (lf 13087604888))) (node (node (node (lf 900803497552822404) (lf 86871620157470) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33539064487979) (lf 666607514862911496) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368585) (lf 936856480001851440) (lf 14564368585) (lf 14564368585)) (lf 16577781943)) (node (node (lf 12282159251) (lf 123155503874144) (lf 12282159251) (lf 12282159251)) (node (lf 46734143692805) (lf 801734195516096524) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 1153055658985029712) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 774711505958748292) (lf 8855355991966666555450) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893214411) (lf 6272631656766815633428) (lf 13893214411) (lf 13893214411)) (lf 1049465172316979368) (lf 3162467)) (node (node (lf 130304812884133) (lf 140752454844436) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858317001) (lf 7674692301558441803812) (lf 114912858317001) (lf 114912858317001)) (lf 16040911055) (lf 116558433779779)))) (node (node (node (node (lf 1597575) (lf 105564659540012) (lf 1597575) (lf 1597575)) (node (lf 7583703085) (lf 122608163455024) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 1153049059096592422) (lf 1744981) (lf 1744981)) (lf 141303419363561)) (node (node (lf 10671480971) (lf 102266796441658) (lf 10671480971) (lf 10671480971)) (node (lf 9224227823600260169882) (lf 7674692286165279014920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 9002947954557074407474) (lf 1728715) (lf 1728715)) (lf 14020088513050138345532)) (node (node (lf 10671579275) (lf 954849990743326750) (lf 10671579275) (lf 10671579275)) (node (lf 6912860231) (lf 846774590507466764) (lf 6912860231) (lf 6912860231)) (lf 7852564517) (lf 3211569)) (node (node (lf 128104447402149) (lf 1144027567935701070) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 1062930883168043028) (lf 130305886871749) (lf 130305886871749)) (lf 68726792478797) (lf 3457393))) (node (node (node (lf 13221568645) (lf 131954483134576) (lf 13221568645) (lf 13221568645)) (node (lf 4094058533) (lf 140750105600060) (lf 4094058533) (lf 4094058533)) (node (lf 974937) (lf 7231970447087142141994) (lf 974937) (lf 974937)) (lf 16443662515)) (node (node (lf 5436219401) (lf 1080966175351767098) (lf 5436219401) (lf 5436219401)) (node (lf 12953575611) (lf 855761998686830604) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 9002947960054632546364) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106334)) (node (node (lf 10551960982613777399830) (lf 954868685662224428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135164195684672269221896) (lf 936856480001851404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040927463) (lf 3424585)) (node (node (lf 129205167038635) (lf 8855446074954330406990) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 9003056024455457079316) (lf 114912858300559) (lf 114912858300559)) (lf 1080994218402152620) (lf 3506557))) (node (node (node (lf 11208417415) (lf 131954482577520) (lf 11208417415) (lf 11208417415)) (node (lf 105015642841255) (lf 936823494652559368) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 1062947375842476080) (lf 2023623) (lf 2023623)) (lf 16443654356)) (node (node (lf 14295408787) (lf 1008918476918358092) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744829) (lf 801730896981164044) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 1153035866970128452) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847)) (node (node (lf 319523) (lf 1008922876978135124) (lf 319523) (lf 319523)) (node (lf 128107132035209) (lf 140747018207246) (lf 128107132035209) (lf 128107132035209)) (lf 7584161865) (lf 3359063)) (node (node (lf 26941055082509) (lf 122608163454988) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223439) (lf 1044925280483147812) (lf 6510223439) (lf 6510223439)) (lf 16175194347) (lf 12215058467))) (node (node (node (lf 1006739467) (lf 12886278296) (lf 1006739467) (lf 1006739467)) (node (lf 105016045559987) (lf 7674584199774221926408) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 1044949469739221040) (lf 14564270233) (lf 14564270233)) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 139648178307196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681115943859833552900) (lf 936842186350477324) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1153052362060709992) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 1026915284114751620) (lf 927851487286640712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893197963) (lf 7010501419716539875348) (lf 13893197963) (lf 13893197963)) (lf 7315742763) (lf 3342691)) (node (node (lf 1062952877763674276) (lf 122606552743972) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132505178595529) (lf 1153024869706203172) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946281) (lf 123158389784672))))) (node (node (node (node (node (lf 90119) (lf 139648916717694) (lf 90119) (lf 90119)) (node (lf 12819193999) (lf 1098994318561935396) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 1153049058962374692) (lf 132506252353737) (lf 132506252353737)) (lf 62129856716849)) (node (node (lf 11476787339) (lf 139649252262014) (lf 11476787339) (lf 11476787339)) (node (lf 103916399583387) (lf 7674611221371986198536) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 1071984262045827120) (lf 614427) (lf 614427)) (lf 8523833403)) (node (node (lf 14563877001) (lf 1080963976731164702) (lf 14563877001) (lf 14563877001)) (node (lf 125907571875973) (lf 140748897206284) (lf 125907571875973) (lf 125907571875973)) (lf 1990819) (lf 3309861)) (node (node (lf 12282306727) (lf 1144024269400817736) (lf 12282306727) (lf 12282306727)) (node (lf 44535388872717) (lf 747678905225494548) (lf 44535388872717) (lf 44535388872717)) (lf 16040960235) (lf 3178861))) (node (node (node (lf 1597587) (lf 107213927448620) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 17181597744) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771141) (lf 882798990016774186) (lf 134704738771141) (lf 134704738771141)) (lf 141303419347153)) (node (node (lf 13892837519) (lf 116560447602772) (lf 13892837519) (lf 13892837519)) (node (lf 8389107757) (lf 7674701293364533772296) (lf 8389107757) (lf 8389107757)) (node (lf 2056347) (lf 1153052358436831282) (lf 2056347) (lf 2056347)) (lf 14093884496544902398014)) (node (node (lf 1548443) (lf 116561118822484) (lf 1548443) (lf 1548443)) (node (lf 15503843527) (lf 140749434142732) (lf 15503843527) (lf 15503843527)) (lf 15638241445) (lf 3195197)) (node (node (lf 127554691580040) (lf 1080987068757049440) (lf 127554691580040) (lf 127554691580040)) (node (lf 990906280989769924) (lf 7674647256766074994708) (lf 990906280989769924) (lf 990906280989769924)) (lf 68726792233005) (lf 3408249))) (node (node (node (lf 1105927) (lf 1008916280780783688) (lf 1105927) (lf 1105927)) (node (lf 7852154901) (lf 140752455336016) (lf 7852154901) (lf 7852154901)) (node (lf 974871) (lf 9002857878166480322602) (lf 974871) (lf 974871)) (lf 2007157)) (node (node (lf 1543675923) (lf 113262583808078) (lf 1543675923) (lf 1543675923)) (node (lf 12819325111) (lf 765693303332175884) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 8781713131959281877052) (lf 1040479) (lf 1040479)) (lf 141304358904033)) (node (node (lf 12819095703) (lf 7527172396562072010796) (lf 12819095703) (lf 12819095703)) (node (lf 128106595147973) (lf 140751447654412) (lf 128106595147973) (lf 128106595147973)) (lf 16040911047) (lf 3490125)) (node (node (lf 26941055131685) (lf 140751649439752) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 765702099828031524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1957999) (lf 3441023))) (node (node (node (lf 92919001325703) (lf 837756402310529054) (lf 92919001325703) (lf 92919001325703)) (node (lf 1107989974220161174) (lf 6051171642093026263048) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 936852081955274800) (lf 6510288981) (lf 6510288981)) (lf 974963)) (node (node (lf 1237015) (lf 1080977170468044878) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1062939679260966924) (lf 614467) (lf 614467)) (node (lf 9445746397716005191888) (lf 8781695128555888640080) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178765)) (node (node (lf 1400995) (lf 918839889582719034) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 7674701296663068655630) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789388489) (lf 3375457)) (node (node (lf 33538124849165) (lf 17180647436) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 7010564478907416199204) (lf 62128917192781) (lf 62128917192781)) (lf 17114734831) (lf 12886237336)))) (node (node (node (node (lf 1106053) (lf 927848736225869854) (lf 1106053) (lf 1106053)) (node (lf 16040386703) (lf 950362886877184042) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069898653896) (lf 801731996492890150) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129454063665)) (node (node (lf 909820593553129611) (lf 900814493675225132) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 102816351084699) (lf 936823494652854280) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 140753326932016) (lf 1810643) (lf 1810643)) (lf 16846315707)) (node (node (lf 3959676955) (lf 927847086958428190) (lf 3959676955) (lf 3959676955)) (node (lf 7822338331541218279556) (lf 107756703318028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315726437) (lf 3227943)) (node (node (lf 127005875314855) (lf 1080976073640771660) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344237589254090412032012) (lf 8707628896098669903892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846282987) (lf 3342701))) (node (node (node (lf 4630585349) (lf 109964250579016) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177395601554) (lf 1062972119552196658) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 1071950177184907306) (lf 134704470204565) (lf 134704470204565)) (lf 1153054011731837136)) (node (node (lf 5435940877) (lf 139650191786110) (lf 5435940877) (lf 5435940877)) (node (lf 12953559213) (lf 8707800026287440527368) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 7674728343549600366652) (lf 8389402717) (lf 8389402717)) (lf 141304358985967)) (node (node (lf 1810621) (lf 1008919577503727694) (lf 1810621) (lf 1810621)) (node (lf 1646665) (lf 1044938474622779404) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3547567)) (node (node (lf 10994736881380184383522) (lf 1144046259633373296) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1062970472298815684) (lf 7010609506107596963860) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 9597689991) (lf 112163273277516) (lf 9597689991) (lf 9597689991)) (node (lf 303125) (lf 140753864745076) (lf 303125) (lf 303125)) (node (lf 1777863) (lf 1153035865225297962) (lf 1777863) (lf 1777863)) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 12886147196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 882786895388639244) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 1153052359107919932) (lf 2089183) (lf 2089183)) (lf 141304291786944)) (node (node (lf 1581215) (lf 112163072426060) (lf 1581215) (lf 1581215)) (node (lf 119311039013061) (lf 140753326931980) (lf 119311039013061) (lf 119311039013061)) (lf 9076870068535266164902) (lf 3457359)) (node (node (lf 33538124898341) (lf 122606552645644) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412365) (lf 8707628904894762926116) (lf 53331750412365) (lf 53331750412365)) (lf 69826438324303) (lf 89620802109470))) (node (node (node (lf 110511187370117) (lf 927828394858102814) (lf 110511187370117) (lf 110511187370117)) (node (lf 1531963) (lf 7010402333927667777544) (lf 1531963) (lf 1531963)) (node (lf 794713) (lf 1098981670956531760) (lf 794713) (lf 794713)) (lf 16577880247)) (node (node (lf 10268893319) (lf 116558434107476) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 846767993437601804) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 9003074071839315427408) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 95119098552453) (lf 1080969476168351802) (lf 95119098552453) (lf 95119098552453)) (node (lf 5167996939) (lf 1153049057485979662) (lf 5167996939) (lf 5167996939)) (lf 1080992019110461640) (lf 3490145)) (node (node (lf 103915460059301) (lf 116008409235476) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 1153019372147982372) (lf 6510223433) (lf 6510223433)) (lf 16040943823) (lf 112160387203139)))) (node (node (node (node (lf 1138823) (lf 13087801512) (lf 1138823) (lf 1138823)) (node (lf 130853293572238) (lf 140752455024682) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728707) (lf 8707709970787567370278) (lf 1728707) (lf 1728707)) (lf 13577312604388730732592)) (node (node (lf 9887797121270128132100) (lf 1080958478770372652) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9224227824150620029082) (lf 7674647250169005228040) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827019) (lf 9002857882564526833714) (lf 1827019) (lf 1827019)) (lf 14020088513050675347548)) (node (node (lf 1269899) (lf 105563720482846) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 130849266073612) (lf 1630279) (lf 1630279)) (lf 7315693637) (lf 3244331)) (node (node (lf 15503515783) (lf 1008919579114340430) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114897932) (lf 846758097833033748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15772246187) (lf 3375473))) (node (node (node (lf 4630814725) (lf 123158188548192) (lf 4630814725) (lf 4630814725)) (node (lf 417829) (lf 1062965523153518652) (lf 417829) (lf 417829)) (node (lf 9003002017000365523092) (lf 9002812842170206535722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 111830139851395719213236274)) (node (node (lf 3288440841) (lf 927843788020891706) (lf 3288440841) (lf 3288440841)) (node (lf 174826577149982) (lf 1153055654153191432) (lf 174826577149982) (lf 174826577149982)) (node (lf 15101305045) (lf 8560226102284798001212) (lf 15101305045) (lf 15101305045)) (lf 140204578889919)) (node (node (lf 34636696870935) (lf 900825490133680172) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259970569) (lf 140750105313292) (lf 57729259970569) (lf 57729259970569)) (lf 7449944167) (lf 3293509)) (node (node (lf 11611234443) (lf 8265096220299510841420) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465358) (lf 1153029266679037972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057627309) (lf 3416479))) (node (node (node (lf 10134610055) (lf 116561319788628) (lf 10134610055) (lf 10134610055)) (node (lf 7852236837) (lf 801715503818178568) (lf 7852236837) (lf 7852236837)) (node (lf 2023635) (lf 846774590507466800) (lf 2023635) (lf 2023635)) (lf 8389566549)) (node (node (lf 1243039678052057092) (lf 1080973871933161544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200551833759) (lf 140747420631052) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 1153052359242137662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303352131776)) (node (node (lf 1843393) (lf 131954281726064) (lf 1843393) (lf 1843393)) (node (lf 119310502109321) (lf 1153011674090078222) (lf 119310502109321) (lf 119310502109321)) (lf 7584161893) (lf 3424597)) (node (node (lf 59927477723179) (lf 14965669900) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434569) (lf 846766893926055972) (lf 62127843434569) (lf 62127843434569)) (lf 13503584176538450182222) (lf 94568200896547))) (node (node (node (lf 900812293645844612) (lf 1144001176972279838) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 34638576115755) (lf 7674512142180183867400) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1044942872669356080) (lf 14564368537) (lf 14564368537)) (lf 1144050111280365750)) (node (node (lf 10671546503) (lf 1144037460855996512) (lf 10671546503) (lf 10671546503)) (node (lf 55531042086981) (lf 846770192460890124) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 8781713156148537688168) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 1026915284316102818) (lf 1008908579434659898) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15772262603) (lf 738671705970737172) (lf 15772262603) (lf 15772262603)) (lf 1080992019110232232) (lf 3195235)) (node (node (lf 103365704237220) (lf 950352990869733412) (lf 103365704237220) (lf 103365704237220)) (node (lf 123709085573325) (lf 8560136017098110894116) (lf 123709085573325) (lf 123709085573325)) (lf 17114718415) (lf 123155503644707)))) (node (node (node (node (lf 1204363) (lf 107215270019116) (lf 1204363) (lf 1204363)) (node (lf 167133284016172) (lf 116012436029488) (lf 167133284016172) (lf 167133284016172)) (node (lf 64327135043605) (lf 1153051258119880742) (lf 64327135043605) (lf 64327135043605)) (lf 132507192074449)) (node (node (lf 113810124955787) (lf 12886392984) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548349) (lf 8560136001704948105224) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1153035865762168882) (lf 2056403) (lf 2056403)) (lf 114852565098911132447113276)) (node (node (lf 12550660251) (lf 105564660367404) (lf 12550660251) (lf 12550660251)) (node (lf 5302181895) (lf 882803388063301644) (lf 5302181895) (lf 5302181895)) (lf 6778560549) (lf 3244337)) (node (node (lf 128104447385737) (lf 1008922877649223764) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 1098959680723877908) (lf 130306155323589) (lf 130306155323589)) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 11074183301) (lf 13087801468) (lf 11074183301) (lf 11074183301)) (node (lf 4094058517) (lf 140752455172156) (lf 4094058517) (lf 4094058517)) (node (lf 680007) (lf 7674692304856976687146) (lf 680007) (lf 680007)) (lf 16846348531)) (node (node (lf 1225023080049508360) (lf 102264782946362) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 140200686117051) (lf 936826793187459084) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 1153035866433257532) (lf 1810645) (lf 1810645)) (lf 9445881521099733975230)) (node (node (lf 10551960982613777399822) (lf 1008911881190768684) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135754491495030974873608) (lf 1062957271447273484) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16577798375) (lf 3457353)) (node (node (lf 12550758539) (lf 1008922873085821012) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 1153049057888632852) (lf 114912858267791) (lf 114912858267791)) (lf 8855504637150434525356) (lf 3539325))) (node (node (node (lf 13356032135) (lf 139651063988348) (lf 13356032135) (lf 13356032135)) (node (lf 105015642841239) (lf 1062924286097981448) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 1098976173398310960) (lf 1630359) (lf 1630359)) (lf 134706416615636)) (node (node (lf 10268876933) (lf 1080976070956417100) (lf 10268876933) (lf 10268876933)) (node (lf 17248559295) (lf 846766893925957644) (lf 17248559295) (lf 17248559295)) (node (lf 17248821469) (lf 1153049061109858372) (lf 17248821469) (lf 17248821469)) (lf 3252619)) (node (node (lf 352291) (lf 116560447373396) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 1153019370671587342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13282160193960349040712) (lf 3359067)) (node (node (lf 59926672416805) (lf 129756532932620) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965263) (lf 1062939679261065252) (lf 7583965263) (lf 7583965263)) (lf 140203907735783) (lf 12215058499))) (node (node (node (lf 2885787659) (lf 109962438312008) (lf 2885787659) (lf 2885787659)) (node (lf 105016045559979) (lf 1153011673687425032) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008925627771322520) (lf 1062963868517138480) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 8523849851)) (node (node (lf 10268893333) (lf 105564391850014) (lf 10268893333) (lf 10268893333)) (node (lf 117111747322053) (lf 1044928579017981964) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1153055660595642472) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 161630826807302) (lf 954873085050912840) (lf 161630826807302) (lf 161630826807302)) (node (lf 8634004080183119200394) (lf 7674584206371291693076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449960523) (lf 3178857)) (node (node (lf 129754989961380) (lf 950357388916310052) (lf 129754989961380) (lf 129754989961380)) (node (lf 132506252353743) (lf 1153025969217847332) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946257) (lf 10201563171))))) (node (node (node (node (node (lf 155655) (lf 139651064201342) (lf 155655) (lf 155655)) (node (lf 16040583339) (lf 140752454975524) (lf 16040583339) (lf 16040583339)) (node (lf 1008921229322191048) (lf 9003074047650059616292) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 62129722695761)) (node (node (lf 13624270987) (lf 100067102097452) (lf 13624270987) (lf 13624270987)) (node (lf 138001394393259) (lf 801715503818473480) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 140753058463792) (lf 1007643) (lf 1007643)) (lf 17114816755)) (node (node (lf 972861642219094152) (lf 864793393640194078) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377247941) (lf 97859890708492) (lf 125908377247941) (lf 125908377247941)) (lf 1597603) (lf 3326245)) (node (node (lf 11342766215) (lf 927853686309896268) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162573) (lf 765693303735009300) (lf 59928820162573) (lf 59928820162573)) (lf 16846266603) (lf 3195245))) (node (node (node (lf 7158066364012550996100) (lf 13087801526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945163411) (lf 17181696048) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311307415701) (lf 936842186350526506) (lf 119311307415701) (lf 119311307415701)) (lf 141303419314385)) (node (node (lf 927828394254614662) (lf 123157517369440) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1423205656064114732) (lf 1153025967338799112) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 9224371956932425629850) (lf 1153055656971763762) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544365527102)) (node (node (lf 12684845205) (lf 123158188589152) (lf 12684845205) (lf 12684845205)) (node (lf 13893165191) (lf 855787287454646284) (lf 13893165191) (lf 13893165191)) (lf 16443613413) (lf 3211583)) (node (node (lf 127554691563656) (lf 123158188228704) (lf 127554691563656) (lf 127554691563656)) (node (lf 1062963875027697860) (lf 8707664924895688933396) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 110016824881924623630630956) (lf 3424633))) (node (node (node (lf 2617319431) (lf 109964250021960) (lf 2617319431) (lf 2617319431)) (node (lf 499749) (lf 1099008065611399276) (lf 499749) (lf 499749)) (node (lf 103367511432038938879508502) (lf 1153024870108856362) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389566579)) (node (node (lf 10134659219) (lf 116561118691412) (lf 10134659219) (lf 10134659219)) (node (lf 105015911309471) (lf 81367081844748) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 9003074060844199149628) (lf 778271) (lf 778271)) (lf 141304358904001)) (node (node (lf 12819095695) (lf 8855355984270085161004) (lf 12819095695) (lf 12819095695)) (node (lf 110514274869385) (lf 1062977062656868364) (lf 110514274869385) (lf 110514274869385)) (lf 16040911015) (lf 3359055)) (node (node (lf 33538393350187) (lf 140752454746120) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125265038) (lf 6567806592340562624548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856929871) (lf 3473791))) (node (node (node (lf 110511187370119) (lf 105563720712222) (lf 110511187370119) (lf 110511187370119)) (node (lf 1107986125593821334) (lf 639585917098639368) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 1044938474622779440) (lf 5973385289) (lf 5973385289)) (lf 1040503)) (node (node (lf 2080563219) (lf 113259899224142) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 1098968476816801804) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9003056057440805912656) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 1466531) (lf 927847088837476410) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 1153025967741452302) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789388457) (lf 3408225)) (node (node (lf 59927477723173) (lf 17181696012) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223437) (lf 7674647265562168016932) (lf 6510223437) (lf 6510223437)) (lf 16175194319) (lf 12886147139)))) (node (node (node (node (lf 1138821) (lf 954870333990141982) (lf 1138821) (lf 1138821)) (node (lf 16040583311) (lf 1004406082405629994) (lf 16040583311) (lf 16040583311)) (node (lf 696403) (lf 846767993437683750) (lf 696403) (lf 696403)) (lf 13577312605488510992464)) (node (node (lf 5167489035) (lf 927836091439497260) (lf 5167489035) (lf 5167489035)) (node (lf 138001260109995) (lf 1044909887320358920) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 140753461166128) (lf 1810635) (lf 1810635)) (lf 16846250171)) (node (node (lf 3959644171) (lf 954868684722700318) (lf 3959644171) (lf 3959644171)) (node (lf 8412634141899923931268) (lf 114354578391052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181) (lf 3326247)) (node (node (lf 127004935774343) (lf 112163071950924) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827885064449117683724) (lf 9002776801278559600660) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040943819) (lf 3162479))) (node (node (node (lf 2483134469) (lf 112163273834572) (lf 2483134469) (lf 2483134469)) (node (lf 1089973376418857106) (lf 1098994319501459506) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406084) (lf 1098971775351783466) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731804368)) (node (node (lf 3288457225) (lf 105565599760442) (lf 3288457225) (lf 3288457225)) (node (lf 105565801365676) (lf 8781587002582412951560) (lf 105565801365676) (lf 105565801365676)) (node (lf 6241820749) (lf 8560172059089269456956) (lf 6241820749) (lf 6241820749)) (lf 141304358985919)) (node (node (lf 14832607381) (lf 105565331488812) (lf 14832607381) (lf 14832607381)) (node (lf 57729259987013) (lf 1062952873400696844) (lf 57729259987013) (lf 57729259987013)) (lf 16443547813) (lf 3178821)) (node (node (lf 10994736873683535806474) (lf 139650862661756) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 8707709960891962720276) (lf 1695823) (lf 1695823)) (lf 130307900154029) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1144026468625399884) (lf 10134560903) (lf 10134560903)) (node (lf 958501) (lf 639585914816921608) (lf 958501) (lf 958501)) (node (lf 2023641) (lf 9003074050948594499626) (lf 2023641) (lf 2023641)) (lf 1024117)) (node (node (lf 1220629) (lf 139650862874750) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 1044916484389896204) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 1153055657642852412) (lf 1826975) (lf 1826975)) (lf 141304291655872)) (node (node (lf 1843359) (lf 113262584053838) (lf 1843359) (lf 1843359)) (node (lf 128107132035269) (lf 140753461166092) (lf 128107132035269) (lf 128107132035269)) (lf 1908841) (lf 3539279)) (node (node (lf 24741897609229) (lf 116009885581324) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 9002776810074652622884) (lf 62127843434573) (lf 62127843434573)) (lf 69826438291535) (lf 86871619690526))) (node (node (node (lf 110512261243017) (lf 954849992622374942) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638710399027) (lf 7674485120582419595272) (lf 34638710399027) (lf 34638710399027)) (node (lf 729161) (lf 140750105313328) (lf 729161) (lf 729161)) (lf 17114783975)) (node (node (lf 12282175639) (lf 1144030863786229844) (lf 12282175639) (lf 12282175639)) (node (lf 46734412161093) (lf 140748628738060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1153051260938453072) (lf 1925349) (lf 1925349)) (lf 3490065)) (node (node (lf 125905692598437) (lf 105565599531066) (lf 125905692598437) (lf 125905692598437)) (node (lf 7181295691) (lf 1153051256509267982) (lf 7181295691) (lf 7181295691)) (lf 1080992019110461608) (lf 3514795)) (node (node (lf 130303739125925) (lf 950367283447365652) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965257) (lf 7010609514903689986084) (lf 7583965257) (lf 7583965257)) (lf 140203773452495) (lf 113262785134670)))) (node (node (node (node (lf 1204359) (lf 105564659351587) (lf 1204359) (lf 1204359)) (node (lf 130854635782286) (lf 122607492284464) (lf 130854635782286) (lf 130854635782286)) (node (lf 1990867) (lf 1153024869840420902) (lf 1990867) (lf 1990867)) (lf 141303419363565)) (node (node (lf 1171471) (lf 94568201551916) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 1153019370268934152) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056415) (lf 1153024870645727282) (lf 2056415) (lf 2056415)) (lf 14020088513050675347516)) (node (node (lf 1532059) (lf 1144019869072605214) (lf 1532059) (lf 1532059)) (node (lf 5302198343) (lf 134148203610124) (lf 5302198343) (lf 5302198343)) (lf 7315693605) (lf 3326251)) (node (node (lf 127005875298439) (lf 1080977173152399438) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912724082885) (lf 882786895388868628) (lf 114912724082885) (lf 114912724082885)) (lf 9224444023324234301610) (lf 3408241))) (node (node (node (lf 10000343173) (lf 123158390112352) (lf 10000343173) (lf 10000343173)) (node (lf 417813) (lf 140750105501756) (lf 417813) (lf 417813)) (node (lf 729171) (lf 1153019372550635562) (lf 729171) (lf 729171)) (lf 16577896691)) (node (node (lf 5435924489) (lf 954865385785163834) (lf 5435924489) (lf 5435924489)) (node (lf 174830805049402) (lf 78068546912268) (lf 174830805049402) (lf 174830805049402)) (node (lf 15101305037) (lf 8707800054874742849596) (lf 15101305037) (lf 15101305037)) (lf 140204578824383)) (node (node (lf 34636696838159) (lf 918839888643194924) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729796874249) (lf 936853181466918924) (lf 57729796874249) (lf 57729796874249)) (lf 7047274535) (lf 3342661)) (node (node (lf 15772000427) (lf 8855446073854818779212) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929432590) (lf 9002947938064399990804) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 11208351879) (lf 1080987068958376032) (lf 11208351879) (lf 11208351879)) (node (lf 7852236821) (lf 846751500762972168) (lf 7852236821) (lf 7852236821)) (node (lf 1728663) (lf 882803388063301680) (lf 1728663) (lf 1728663)) (lf 134706416615636)) (node (node (lf 10268876947) (lf 109961364340808) (lf 10268876947) (lf 10268876947)) (node (lf 17114325151) (lf 765702099425329164) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 1153055657777070142) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 123158188507288) (lf 12886392956) (lf 123158188507288) (lf 123158188507288)) (node (lf 128106595131529) (lf 846754799298150414) (lf 128106595131529) (lf 128106595131529)) (lf 62129454227529) (lf 3473749)) (node (node (lf 59926403964941) (lf 116010422517772) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465225) (lf 882795691481890852) (lf 5436465225) (lf 5436465225)) (lf 140203907735787) (lf 94568939978796))) (node (node (node (lf 900812294652502150) (lf 94569275523116) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 94905178124558541550600218) (lf 1153002877594271752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 1062957271447273520) (lf 15101272265) (lf 15101272265)) (lf 958569)) (node (node (lf 12282224791) (lf 131951596896368) (lf 12282224791) (lf 12282224791)) (node (lf 97926681079912863791333380) (lf 855777391849848844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 9003074085033454960744) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 8412490009117514285188) (lf 9371954898024021098554) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 6567779561946705330196) (lf 13758980235) (lf 13758980235)) (lf 1080992018976014504) (lf 3228003)) (node (node (lf 129753983303844) (lf 1004396186398179364) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178595533) (lf 8707709969688055742500) (lf 132505178595533) (lf 132505178595533)) (lf 9372026984762366017742) (lf 123156242301024)))) (node (node (node (node (lf 1335435) (lf 918828887084204067) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 122609505796144) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 801734195516145706) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363537)) (node (node (lf 13892706443) (lf 109963377836104) (lf 13892706443) (lf 13892706443)) (node (lf 4094124077) (lf 8707709954294892953608) (lf 4094124077) (lf 4094124077)) (node (lf 1728667) (lf 1153049059901898802) (lf 1728667) (lf 1728667)) (lf 14020088509751603462204)) (node (node (lf 12550627475) (lf 918828893258481708) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 1044932977064558604) (lf 13893181639) (lf 13893181639)) (lf 15906709733) (lf 3227955)) (node (node (lf 92919873962120) (lf 1080980471687282772) (lf 92919873962120) (lf 92919873962120)) (node (lf 130306960662733) (lf 140747420860436) (lf 130306960662733) (lf 130306960662733)) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 13221666949) (lf 139651064529022) (lf 13221666949) (lf 13221666949)) (node (lf 7852236851) (lf 140751649882174) (lf 7852236851) (lf 7852236851)) (node (lf 679959) (lf 8560136020396645777450) (lf 679959) (lf 679959)) (lf 16577880243)) (node (node (lf 10035389090457404407816) (lf 1144016570135068730) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 12953575607) (lf 140747017928716) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 8707908141265799938108) (lf 1810637) (lf 1810637)) (lf 9445881521099197104318)) (node (node (lf 10551960982613777367054) (lf 1080969475228827692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877768) (lf 140750642249740) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257863) (lf 3391821)) (node (node (lf 15772115115) (lf 950352988990685192) (lf 15772115115) (lf 15772115115)) (node (lf 131405666967695) (lf 9003074038853966594068) (lf 131405666967695) (lf 131405666967695)) (lf 1080994218401956012) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 92369581178910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505322675) (lf 1098953083653816328) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 140749434142768) (lf 2023575) (lf 2023575)) (lf 134706416615636)) (node (node (lf 14295441557) (lf 112160387596364) (lf 14295441557) (lf 14295441557)) (node (lf 17248559293) (lf 882795691481792524) (lf 17248559293) (lf 17248559293)) (node (lf 15101272273) (lf 1153051260133146692) (lf 15101272273) (lf 15101272273)) (lf 3293443)) (node (node (lf 417827) (lf 1080987068085960800) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 7674692289463813898254) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789404873) (lf 3391835)) (node (node (lf 33538393350157) (lf 134154579509260) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395977) (lf 1098968476816900132) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058063) (lf 102264782405667))) (node (node (node (lf 2885804043) (lf 112161461567564) (lf 2885804043) (lf 2885804043)) (node (lf 103916399648939) (lf 6936723444023752441864) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 1071971067906097200) (lf 761931) (lf 761931)) (lf 8389615731)) (node (node (lf 10268893321) (lf 864785697058684958) (lf 10268893321) (lf 10268893321)) (node (lf 125907840344261) (lf 1062942977795899404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1153052362329145452) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 161635054706722) (lf 1008916280579457096) (lf 161635054706722) (lf 161635054706722)) (node (lf 1679437) (lf 8707601874500905631764) (lf 1679437) (lf 1679437)) (lf 7449960491) (lf 3211625)) (node (node (lf 12819194023) (lf 950362886474530852) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556937) (lf 1153029267752779812) (lf 123709085556937) (lf 123709085556937)) (lf 62129856946225) (lf 10939990140))))) (node (node (node (node (node (lf 548871) (lf 105564056305694) (lf 548871) (lf 548871)) (node (lf 16040419471) (lf 116009885630506) (lf 16040419471) (lf 16040419471)) (node (lf 1080987069898670284) (lf 1153051257985663012) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129722695729)) (node (node (lf 11476885643) (lf 837764098891923500) (lf 11476885643) (lf 11476885643)) (node (lf 105015911211163) (lf 846751500763267080) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 1071986461069115440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816747)) (node (node (lf 2080595987) (lf 900825489194156062) (lf 2080595987) (lf 2080595987)) (node (lf 117111747289221) (lf 103358119936012) (lf 117111747289221) (lf 117111747289221)) (lf 8929278100447367282850) (lf 3162407)) (node (node (lf 15503532199) (lf 954875284074168396) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 6567806583544469602324) (lf 59928551661581) (lf 59928551661581)) (lf 15906726091) (lf 3244397))) (node (node (node (lf 1089541) (lf 107215270133818) (lf 1089541) (lf 1089541)) (node (lf 837769598262853778) (lf 950367285460631602) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771093) (lf 1044928579018031146) (lf 134704738771093) (lf 134704738771093)) (lf 1153054011731837160)) (node (node (lf 1006739465) (lf 131953610391664) (lf 1006739465) (lf 1006739465)) (node (lf 12953559227) (lf 7674728314962298044424) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 9002866895261339729980) (lf 6510321749) (lf 6510321749)) (lf 14093884494345342271550)) (node (node (lf 1548437) (lf 12886278268) (lf 1548437) (lf 1548437)) (node (lf 15503777927) (lf 882808885621522444) (lf 15503777927) (lf 15503777927)) (lf 15906676933) (lf 3244351)) (node (node (lf 1400875) (lf 1144037463540351072) (lf 1400875) (lf 1400875)) (node (lf 1062970472298815690) (lf 9002812830075578630164) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 2617368583) (lf 1008918479804039244) (lf 2617368583) (lf 2617368583)) (node (lf 499733) (lf 140753462091886) (lf 499733) (lf 499733)) (node (lf 1777875) (lf 1153025969620500522) (lf 1777875) (lf 1777875)) (lf 958579)) (node (node (lf 12013707411) (lf 123158188458080) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866551) (lf 801722100888010764) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 1153051259596275772) (lf 1843423) (lf 1843423)) (lf 141303419248833)) (node (node (lf 8191210140077751713934) (lf 105565600006202) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 140753058463756) (lf 114912455614601) (lf 114912455614601)) (lf 16577781927) (lf 3408207)) (node (node (lf 26941055131661) (lf 116008409006092) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 6936741473815424745508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856897103) (lf 3506559))) (node (node (node (lf 110512261111943) (lf 900806797093830686) (lf 110512261111943) (lf 110512261111943)) (node (lf 1107989974220062870) (lf 6567680476157833232392) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729173) (lf 1062952873400696880) (lf 729173) (lf 729173)) (lf 974951)) (node (node (lf 2080563207) (lf 1144027565251346510) (lf 2080563207) (lf 2080563207)) (node (lf 1630403) (lf 140748494503948) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1153049061915164752) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 1351717) (lf 954868686601748538) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9002947934765865107470) (lf 1663051) (lf 1663051)) (lf 128108474212521) (lf 3440993)) (node (node (lf 59926403915789) (lf 140751649488910) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 8707664933691781955620) (lf 7583965261) (lf 7583965261)) (lf 140203773485263) (lf 13087801496)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 104465014505614) (lf 1044951123436044330) (lf 104465014505614) (lf 104465014505614)) (node (lf 942163) (lf 1098969576328527910) (lf 942163) (lf 942163)) (lf 13577312605488510795824)) (node (node (lf 5167489029) (lf 954857689203769388) (lf 5167489029) (lf 5167489029)) (node (lf 7010609527555859234970) (lf 1062924286098276360) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 140753863868464) (lf 2056413) (lf 2056413)) (lf 1144052310303654074)) (node (node (lf 1302683) (lf 1008911880251244574) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 127550328537100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258149) (lf 3162411)) (node (node (lf 12282290311) (lf 1144026468424073292) (lf 12282290311) (lf 12282290311)) (node (lf 100344827939109294114947084) (lf 1153014973027663892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943787) (lf 3244399))) (node (node (node (lf 4630618117) (lf 113262583898190) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273685835922) (lf 140751649783858) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 140748897255466) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011597586640)) (node (node (lf 5435940873) (lf 900822190256619578) (lf 5435940873) (lf 5435940873)) (node (lf 1564735) (lf 9002947931467330224136) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 8707746011679214305340) (lf 8389369941) (lf 8389369941)) (lf 141304358953151)) (node (node (lf 120958896783508) (lf 864793394579718188) (lf 120958896783508) (lf 120958896783508)) (node (lf 57729796874309) (lf 1071960072789655564) (lf 57729796874309) (lf 57729796874309)) (lf 15369543845) (lf 3195205)) (node (node (lf 90068884532266470469812234) (lf 8265069198701746569292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 9002857866071852417044) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507057823949) (lf 3375485))) (node (node (node (lf 11208302727) (lf 1008919579315667022) (lf 11208302727) (lf 11208302727)) (node (lf 958485) (lf 666607512983797768) (lf 958485) (lf 958485)) (node (lf 1777815) (lf 1153051258388316202) (lf 1777815) (lf 1777815)) (lf 958565)) (node (node (lf 5704425491) (lf 954873082366558280) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 1062930883167813644) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1153035866567475262) (lf 1843297) (lf 1843297)) (lf 1157564758318907584)) (node (node (lf 1581209) (lf 116561118937172) (lf 1581209) (lf 1581209)) (node (lf 114912455598217) (lf 140753863868428) (lf 114912455598217) (lf 114912455598217)) (lf 7584161895) (lf 3375445)) (node (node (lf 59926403964965) (lf 122606955347980) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465229) (lf 1153014974101405732) (lf 5436465229) (lf 5436465229)) (lf 13503584177088541573222) (lf 107212988153886))) (node (node (node (lf 756688309476966532) (lf 1008893188150919198) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34638710399019) (lf 1152999579059339272) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272277) (lf 140750239547440) (lf 15101272277) (lf 15101272277)) (lf 17114783927)) (node (node (lf 10671546515) (lf 1080987066072694880) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 93461709930508) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 1153052360450097232) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 125905424130181) (lf 1144019870951653434) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302214667) (lf 1153055654555844622) (lf 5302214667) (lf 5302214667)) (lf 8855486620552901755048) (lf 3539297)) (node (node (lf 130304812884139) (lf 1062965520469164052) (lf 130304812884139) (lf 130304812884139)) (node (lf 7584096337) (lf 7231970443788607258660) (lf 7584096337) (lf 7584096337)) (lf 17114718439) (lf 116558433779747)))) (node (node (node (node (lf 1335431) (lf 105564660326444) (lf 1335431) (lf 1335431)) (node (lf 130854635749518) (lf 116011093688368) (lf 130854635749518) (lf 130854635749518)) (node (lf 1728659) (lf 1153035864956862502) (lf 1728659) (lf 1728659)) (lf 132507192107217)) (node (node (lf 5301854223) (lf 1144008873553674284) (lf 5301854223) (lf 5301854223)) (node (lf 9224218816401005428890) (lf 7231970428395444469768) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 1153025970157371442) (lf 1826971) (lf 1826971)) (lf 14020088513050675216444)) (node (node (lf 10671579283) (lf 7822338308443889827870) (lf 10671579283) (lf 10671579283)) (node (lf 6912811079) (lf 17180262412) (lf 6912811079) (lf 6912811079)) (lf 7852564549) (lf 3178801)) (node (node (lf 92919941079177) (lf 113262583578702) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323595) (lf 1044916484390125588) (lf 130306155323595) (lf 130306155323595)) (lf 1941613) (lf 3441009))) (node (node (node (lf 11074084997) (lf 131954281570416) (lf 11074084997) (lf 11074084997)) (node (lf 958515) (lf 140751649865788) (lf 958515) (lf 958515)) (node (lf 729159) (lf 7010609518202224869418) (lf 729159) (lf 729159)) (lf 16846332147)) (node (node (lf 5436219405) (lf 1008908581313708090) (lf 5436219405) (lf 5436219405)) (node (lf 106115691405495) (lf 846754799297871884) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843421) (lf 8781587031169715273788) (lf 1843421) (lf 1843421)) (lf 140204310388927)) (node (node (lf 10551960965571011592206) (lf 927847087897952300) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485877828) (lf 140750239547404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449927719) (lf 3408201)) (node (node (lf 102815948431499) (lf 8265096221399022469198) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 1153035863748902932) (lf 131405666967755) (lf 131405666967755)) (lf 1080994218402152652) (lf 3473789))) (node (node (node (lf 13355835527) (lf 123158389555296) (lf 13355835527) (lf 13355835527)) (node (lf 7852040213) (lf 855758700151930888) (lf 7852040213) (lf 7852040213)) (node (lf 2023647) (lf 1044932977064558640) (lf 2023647) (lf 2023647)) (lf 16443654372)) (node (node (lf 117108257235091) (lf 1144024266716463176) (lf 117108257235091) (lf 117108257235091)) (node (lf 9371810785588751548574) (lf 90163174998028) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348688) (lf 9002947964452679057476) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 303139) (lf 139650863120510) (lf 303139) (lf 303139)) (node (lf 119311039013001) (lf 936826793187737614) (lf 119311039013001) (lf 119311039013001)) (lf 7047258185) (lf 3490133)) (node (node (lf 33538393350181) (lf 116011093688332) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 936838887815643172) (lf 62128917192783) (lf 62128917192783)) (lf 132507192090831) (lf 107213927677996))) (node (node (node (lf 900812294652502148) (lf 102265856917562) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 94905178115550791936065562) (lf 6936714436824497684488) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272217) (lf 140750642249776) (lf 15101272217) (lf 15101272217)) (lf 1693418338862825560)) (node (node (lf 12282159239) (lf 1144046256949018736) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 882798990016725004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1153051262549065832) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 1026913085091496068) (lf 918844288031883336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772278987) (lf 6936714443421567451156) (lf 15772278987) (lf 15772278987)) (lf 7449976939) (lf 3309923)) (node (node (lf 129754989961386) (lf 116009482977316) (lf 129754989961386) (lf 129754989961386)) (node (lf 123709085573321) (lf 9002857874867945439268) (lf 123709085573321) (lf 123709085573321)) (lf 1974385) (lf 123155503644739)))) (node (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 11289920815357025861650) (lf 129756532932656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 846770192460939306) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419347177)) (node (node (lf 10671480967) (lf 112162401091660) (lf 10671480967) (lf 10671480967)) (node (lf 8389107771) (lf 8781496930589865377800) (lf 8389107771) (lf 8389107771)) (node (lf 2056395) (lf 9003074055346641010738) (lf 2056395) (lf 2056395)) (lf 2089087)) (node (node (lf 12550627467) (lf 12886393000) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 1062947375842476044) (lf 15503794375) (lf 15503794375)) (lf 16443580645) (lf 3359035)) (node (node (lf 127554691580068) (lf 116561118462036) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960629957) (lf 6936777493816350752788) (lf 130306960629957) (lf 130306960629957)) (lf 62129722466349) (lf 3506547))) (node (node (node (lf 13221798021) (lf 918844288233209928) (lf 13221798021) (lf 13221798021)) (node (lf 3422855189) (lf 1098994320709419076) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 8707709972986590625834) (lf 974919) (lf 974919)) (lf 16846315699)) (node (node (lf 1225023082331226124) (lf 109964048924744) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 140200686117047) (lf 738671705165299724) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 8781695117560772362300) (lf 794719) (lf 794719)) (lf 9445881518900173848766)) (node (node (lf 86441664369572064459407374) (lf 105564660006956) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527527676485861384) (lf 1044949469739221004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638257831) (lf 3440973)) (node (node (lf 8633913990596238000266) (lf 950373879711924232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 1153051256911921172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1067481769849749676) (lf 3383707))) (node (node (node (lf 1122313) (lf 774706007527227422) (lf 1122313) (lf 1122313)) (node (lf 855784546461073558) (lf 140746615259144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 855787287454646320) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443539668)) (node (node (lf 14295408773) (lf 1144026465739718732) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922748) (lf 936838887815544844) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821465) (lf 1153055658179723332) (lf 17248821465) (lf 17248821465)) (lf 3318163)) (node (node (lf 1351843) (lf 1144037462869262432) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 8707709957593427836942) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132506789404841) (lf 3490139)) (node (node (lf 59927477755949) (lf 17180549132) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843418185) (lf 140748494602276) (lf 62127843418185) (lf 62127843418185)) (lf 16175194343) (lf 102264782479418))) (node (node (node (lf 5033517067) (lf 123156577845344) (lf 5033517067) (lf 5033517067)) (node (lf 103916399648923) (lf 7674593206973476683784) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007709) (lf 140751447654448) (lf 1007709) (lf 1007709)) (lf 8389615723)) (node (node (lf 10268876937) (lf 105565331374110) (lf 10268876937) (lf 10268876937)) (node (lf 125908377215173) (lf 1071950177184858124) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 1153055660864077932) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 1324114368157466630) (lf 1080973874617516104) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551710789) (lf 9002749779680795328532) (lf 59928551710789) (lf 59928551710789)) (lf 8255266859) (lf 3228009)) (node (node (lf 11476983951) (lf 1004406082002976804) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579145) (lf 9002947946860493013028) (lf 132505178579145) (lf 132505178579145)) (lf 62129856913489) (lf 10201563203))))))
set_option maxRecDepth 524288 in
private def p25281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41358579043e2a6452c807b02fa2abc1278a73010206b20bec047152605b46c04047846e2abc11a8a7302ba07042988001150609c454c8a5900f607c4555857904e62a8c0b58a8b0d22011c0cc8aa90a16181c0bdc5a70f061b5c38781ac808f2a0c2bc8a7f035a1c4436c870902fa05ec29b8047155a0834536453183d62a6410f853115251446370878a843f087c063824714e5087e0ae800104d6057c6c841af8f561c1a0aec15f02b605745418a93035e07ac54c8247049229cc55780c7043d06be0ae8a9302b62a0c0af8d8914e600ec063817909de14b41168aaf04fa092454c41a9800a05bc0d48aae80032a2c0af8001035e07040b985291556082e0f08a58835f00040af81af0a5205cc0bb81f100762a64539825504762abc6c08a92835f00040b88aa702be2aac0028aaf0ada05bc0d48a83035e05dc0138a5900f60e1c6b141af80020014557816f03522a0c2b68aab0a2205c45538a8b0a462aa43038a5900f60e1c6a881ae82e3057c01f852f02ed05be5558a8b02be35640b98171154e148c5548a59074a181c1c389450b8205bc10586288adb2aac54585770af22ab454182070b8106a60af81eb153208f412a8a9314e600ec063817709de06c411640059556057c296817302ee003c013803f007629645538a73035200142bc8a8303d62a6411d8a93043f06c46ae41a995562a2c2fb86071a122aa429c856c800b2aac289838705c214b42d387870f121b6c36f87310dce0be420c809300f62a0c0f58a990476352c5494001951600045498231046e14c41528a99155e2a0c0e0816d03e206a4555870f0e221c4c36b86d90db61c5c384871d04362a2c3038aa90332195c53f8631043e00140bd472d8f06169a385c6db0e15001e00385790e2a1c8e27486e10ef10a960af8235046e29cc1528aae8d230df41c38d35154d14c60af8231046a08dc54c8a73155e07ac152c03b0a5a05e2000ca8b02be14c4539803b018e00040bc84ef0a4614a4296822d15522aac5578607054a07240ef891d15050a9610d87170e321b5c36c870f0e46001c541827d15321a4415240078af206aa000c9bf0a6229cc0af80011a0a18e45578249000d00064df816d044600040f88a990492195c55744e58b6e0bde2c28587094900066c98a8303521c4436c87090e1e1b5c3968717137e14c45398001000f0aa454c4001955605b40e08a8b04922abc10d85f70c0e34245548539033229fc6878d4b02f605f419584190856000400384e505ee2a9a0d4c1a9151526fe6c98a83038214c453980c702be35745578249153207c452c8aab00f615e40d780818e1e1c4436b86d90e2e1c24063815f045a18fc280803b151602040cc8aa90c0e086a040c9bf138229fc0bd8043008e009453680850102365609684a49b2714c453980c702be07ac54c81b11b2335741248aae9b1f1c1c3d587169b1b141c01281950a0e00943388d8381ee099a298c531150636240f5816d1b05362e00d81b7045936260af8d8909da13bc2968aaf04aa2a6413e822d003606fa6c4c15f02f200340078d89045a13ec0df4d89819a09f41458a9904aa2abc6a58d87897604ba6c2c15f0a5a18e40bc800f0455360e54c82551b0514c66c28530835306a452c4d8582da093c6c1caaf1b0318e432b4531849e14c455741a980f6071c0d445319516057c296863902f2003c0088027007e08ac52c8aa700f6071c0d4870f0e221b5c36c87090a62060c53f453182fa14c429b8d530a0e2ab41c38583155535fe08a82929afb057c0bc4d7b9ae21b8a6bcc2e5007e14bc1864d7785ca00fc297830e9aeb05640be4d7382be148c0b94d718f561c3a1d5c44f04cd0e961d5848d074935be1728311004a12f41ba83a69adb34bc0974d6b81261e246b4c7610dcd359e2388d65897610c26b1c1af1ac31c3c36b8d529abf1b943d087309abb18e41164d5b82be05c26acc15f007e14bc0ba47018f421c026abc593011206fa6aac0c70c7209f4116491d84fa2a6240ec52d0c7208b4007817882df29fc2a6891d0a6a2074013816f14b217046aa8a83040e2ab430089450c5216242df4d5580f6354c36b870702f9354e37180928eeb1b6c3ba84e89aa3169c6a7c70f0f561e0a2e0ca59015229b22dec5bd09da17020bfc15b008e05fa6a6c7bf0de5352e31c865a9a93059408881150459351e022853502fd35160d1819d0a4615aa6a1c1131a8302242524d3f8a3e195239dc4c709be137435c849f077d15d63cd873a8ae715d427585729a7b131c208846f08bd34ee26383f306e20f0269cc4c91a3d34de2c585f48d1b117c252863b0a0e1a1c33943658d1a1a2c28341199a22051c08c802486bf0d94225835e9a6b0b94215852b062134ce0af852f02f1162e2c6858b094934c623c81049a5f044408980249a5b1d94695c7b30ea134a608c808a9a4f1ecc3b2438b86d20e2a692c379078d1ace265845f0d661292691c4c9063a0dc41f883c09a43131c1fb8d1f863a0f1268ec31d098e0fdc1e04d1b8d121af268cc4c707fa12d42714d1786e20e8268ac6890c7e08b2689c4c502161a0c09d82918d461be43b687c685070a0c04381be851f0a44251828e9a2303bc08b81469a1f147c2b54d0d80da0d82685c4bf08c6129c26a4d09955a2aac2fe8a8a9a0f00ec0bc4d05818e08aa681c15702d1) (q (ReplayFast.packedGroup 6 0x1a08cc4cd02311db608589be82bb07540ae47578562344a351c3f90ead05a628d816880fb056403e44d9803a362a09dc4c5027512fe25f84d8835b056c0d641ab82b606aa17ac2e105e90be617082f8876313041d84421881a108220ec40d0839135e25f84d68987130c351413f898a04fa09bc4c5026d04f6262813c8d4b130c35246a189861a821dac4c107690ebe26083ae876713041d944878eda121a376c76d0dd91d7e3d6875e8e5f1eb439746ff8f5a1bfa3c2c7ad0f091d063cd87408f1b1e9c3d2475d8f661d7239ec7b30e791dc63df87708eb71efc3ad471f8f7e1c7a394c7290f211e0639487808e6b1ca439a44e98f5613a2298c7ab0a611dde3d5878c8c671e7c31947718f3a18ca274c77109d11dce3bb84e88ebf1dcc27444878ebe121a3adc75b090d1d763ae848682731994341810b027106060ac818089a312fc2684dcb8a3e195a269c4bf09a5246e00d822c885b11c425c842c8d4f130c353477f87f2246a03bc16500ed0e7e208877e806300c41cf4dc98a5a352a6aec1651ab9346e2658d1a9a4b13246924d1582ca3452184c2e506110c3e172830e8c831054320428382c60a0a065c417019505d60af817489c7131c2714433882210ca217c411085d0dee174837a86170b94185430d85ca0c321e0c4c907810ca61738328837f058c0df43c389920f0a1dfc4c9077d0f1626483c4878f13241e346c189961b0235cc4cb0d711af626586bc845b0594116422f82ca08ba115c1650455089e0b28226845305941144d0582ca341235dc4cb0d751afe26586be9b1319a46c44d5782c6355a68cc4751a3134462668d109b8f00e41d14147899a051a6e2c3e30b3633b26e1c13709060ec26e0c01501c136fe1b883a69b7b06442a54dbb89920c7422f47438f721db43a14db98e561ee26cdc4c71b3515be291856e928b132c344894489ab12fc26a4db7896a0fcc1d04da98f4619da6a8c3e90c211ce63d387389a3f170c108491b8bca246a3dec7bf09861ef43514d0989963422557c5971aa126fe2358683056226fa48dc4cd0146347a20fc40d083d1d8604b89368dbb348c49b400980121d8436e47b1899636a23abc31d155d1cae3b687568ddf1cac37747458f7e1d12216c4110859152620885488f331e6c3cc426184c21ec209cc2b1098604e243ac91b029e21d23bcc66f09961de26dac37109491de616387789b6712841d447798ef21a243608db18bc61b4a556c4bf095619ec55642618f661e8a12fc25f08ba09826d7c7650f661ec46cec6810c9a2702148cd9d0ced04e614881389b5b123c24882929b57103432584209b530b1c3bc4da78bf21a4a6b3cd2b0f4529ce3328a72923b12fc23584ab12391d662088d668e431ecc39045e98bd23692222c7bf0eb211126d2c6690cda141a6b2c4111ac9368e263840308ea138a6d0c7c50e971e6c3a54aad8d462ab426a4aa986ca2aa2268c46907d213426cfc41509492aa61618293052a088c5544d9d887e0cf26cdc4b50802138a37dc72b0df536661298bea9b2f166c67f4d93896e358a557c5e1077d1bce55786f29b231a1c34285069b13105434286408863104425c84309ac71044218442d85f610b26b0c51d0b7135461b383a89a6b1044216476b8eda1daa03bc0c7044d01d603a800b00ed349e2e186109a1f17a42f785069a13178c35c4d078baa176c28349bf898626fa557c7bf0ec5270614f8696937f13543b187bf0de61ef44df475193821d42556c76315571efc3de4aa9837a141a553c0db01aa0092549c31d06c52a0e3d987b094ff1d5c3b687b90d2d29e63a887b30e6d1d4e3d3875294e7130c33d878b0d461ec44e0c7b30f8126fe09c84430d45251616586ba923b1a5c26a881d9a4e1ec2060c09701811be63b686f88f53017c06047a18ed61db43d4478b8cf61a5a0b4c03302d11dfe23884bb085d152625c82fb085d151e2a4854708bd1de6344866f0d751b5e29586d68e7714942df4087810e1292370c00114f2091454c800114f2092c37047339a921292398c4fb0b7105f60b2817c8e3b014c22f47118896113439d407d80fa06b2387c7610e651c1e0d786fc8dcf149432b46e1824e29ca36fc53b0a0d1b6e28f8d808db311c422f46d78856197a36ac03d1a691a463d0877e8c63160c2dc45c1823e0474012456d8c2a16e20bfc7130e1605fa298c6d50011145e29485b8873f0b8428b841b05f10c460af8d06854b0e7c1cc84a484ab127c1d3417782be05da10fc4e90f061eac3b841778a4605da105c5290353057c0bb417b80ae117a0b9c2e5062105be02d845e8103169410d80810f0905762bc815b02dd02063d68718808f14b4002c15f02e500060af815d000209ac0238081038205ec0bb800f03522abc0028d5d03da07c45498a8304e22a620d4c04702be05ec0bb803b14e629640138081038205c4553815d04aa2a640f581f115062aac2b6807b070e35840d6417b94b202040e080470a5206a45418a8b0a462aa455586070ada14240b88aa702ba05be03d838702f502060238a8b02be05cc2948aab041605ba023c15d000209ac0af8047054a2a4c0bc8aaf049e02020bcc15f10390206539803b018e05e4277822c808f011c549815d000209ac0af8081155607c454c8247049229cc557817d818e3572040c047152614c454181c102ba) (ReplayFast.packedGroup 6 0x39b604180248ebf0adc16f472581460f1a159c75f0e4a0aca28bc5890a2d22360ad8153111939ae1fd85e50c5939a63378e629ccf178c35e4e35891a138a44ac2e90949223671a888d111e224444a8897094e192c33d8e659a1624743b28d2b048e1082446c15b111a221415f866f11261b14731c5e30d7d398615d8e5f8bc6346a72ec41d1cb70bac1d14e59894e134a72bc5e1077d22360ad81531119395632989c09ca711740a34e519b221ae2727c64d1c8d39360c1819e8acf15842b385069c4706140ce488d911e22540ad8e35095e224468586530ec61d943b38aab15061e344e08887110a22343d88e47112d223625786531122342c3b28a831382221c71a814b10be045415385f70d9212bc3298d0b0eca2a0c4e08887110a0adc69584210ec6353433786890d820a5443a888d1c4604dc071820104cd388e24282470d2d270634089c0911b025404b8e23111939260068e489c971a241494e49897a35b2723c67b0cca1a4c33b85f90d4138de04b8e37076502ee04b80ba9c8b025c09b4e43897a1292720c2bf1b221aea71fc373097a0e8a71ec2bd05bd38d64478463112117b639a87048bcf17b42f385069c67149c18649378d721aec2e182af126e0ed237dc6fb087a04da70fc32908bd386633d8e331be31ebc3494d67812e37c23a0c41d0e820e4a69dc00b01490e2e256838b0e82107249fc41d1ace19da49dc6810eb524de3a686fb0275222617583a882b7056c0a888888ec31d8409b4935864a028469d49338ad2100c1b1492d86ea0ea240dc76b09a9205e31b86568f771bbc3dd43398d121b020adc93f127612ac70c893308d213543b3873910ea22241f5892d1112056c06e84730976358c217852b05d624ec4998469126a104440b881b020a017c0348063067234bc1868313062a24dc26483f506e2117c1df84a50c6a17842c5854106ca1a3a70cc875111201b40ad847301ba0414496c0ed1259379e18e83be926b22240ad80dd126910c625c8431085e190c1758d12927b12041c74935927624f449f84ab1112056c23984bb085e358c175864308d6379c49a854912660fa426885590ece37ee3c687391a25379e25583e309a61d9439e8a830b36387c1c44de189420e9a68bcde1084124e61878527074d24be0a388fd8132027c012481987ea0dc46f34815862a3842396c3f51a2d056e4448149127624e4231815b1266342c70c83eb127e192c6f182ef1bee24d46e88765150617dc2538819102a23f44978551048e247434e867d0cfe13a43964941858e1b02497c7670f1a1d9454187631a9a19dc33084430cca25044968d9d048e24bc48e87b1058e1a2424286c1026e18746fd4e31830a0172379c6f309a538be11186409c5b112c22d81049a4f04dc04a80ad1a4e0f1a148c7390f1a0a4270cc9391276118c0ad8933127a0fa425384d30ece24fc3c6876515061b4c2ac864b0cee19944a0892d0f62386236ec52f02e5056e49d815b111238d436e4dd58e961da23b0c44107611b7649c893f111211e42538463029223f436e893507ca134c3b187670e8a1e343258de305d61d841ae836107f2153449b8677012e0da421f83b08ec30c743b08dd48dbb222423c846307fe1b741ec8937063a0d741758de28dbb22241ff8479094e118c26987651a5638b46f182eb1c7a0d720adc93b127224f41f78e2f08c6129c26987670f1a1d8c3a28d4d1112052449f86d30c96378c175815b126a16f42cd865919fd056e4448e3511fa1b7444484791c620fc449b8e3d06c2153433b8443087e056a71ec45b1a6138c625e8e3116d138ee2e48e39876a0ecc2208e37890604da71ac06d10e938ce55587450cf61724350843f076938c61ae8df506420c740524e2f88c603343d94e2d819a36aa715c459078d38561898e148ee7025c3ab40098012153c3b94e298c7e3412713cdb90d25381e70387c49c4b17941df4e238be6362a710c38f1c3f12043494e1d893e0ea270dc18b0ce2152a70ccd9d125d385e01c80709c2b017c1b04e13809601c2707c67b0cca383a708c09702b5383e2e486a09c1b025405d4e0b80720e92704c1bb05291b7604a80970db91e6e237879a9c0f1d2c1d94e058cf6380e33286a09bf702546fd4e01851a12926ffc03500e137f627b86549bf7025c49b83710be60f0a6fcc33f14f329e420e44c38d0619942614df785da378a6eac313063a37526fac375074537ce3328aac9be30c541d84def8ebe1df26eacdd5126d37b601c830a8523192c2ac82909bd714942dc4de986e612923c8c0f70f21379e2f283c29bcb19ec3494de3894e192c6858d2d9a5a10726f0cd2b0eca13523a0c7410ea91ece25387b2883f107c695876509a5377e27b865681df03bc0124ddd855e376e332867b098537662cd860e9baf14ac186465f86e20efa32cc65f09de19626eac3690761374e24183b08f67134c3b28d2b0f653746253864b09a634b42104dcf81de032a6e6c0090ee5370e33786ba9b17060c10b4d838306099a0c4c1891b05344e68986769adf1534378c183034514c629886f09a6700fc6994d13887e0cda4dfcd4d0ec612fa3dfc369075d1ece32884208f5b00f418647ab8306097a3d3c39709491e9618e835a8f3f00d401c842e8f3b014422f479b8966138a3c8c0f10049130601e8d6e82b713046e1400782b6))) (q (q (ReplayFast.packedGroup 6 0x379a49dc10b12753b5e2338ed69b070b4433780ed1b053d4e06e8d648cb713b432d4dfb8bca34e21e6c3cd06d2166c2ac83888e7f19bc334822a871311b4258864b05da37ec39f83889e4b0bac2594ea989623aa26fbc4691bed3c760e38f1c9e4716247914de3849e3c923b8c4631bc5103e20787708c67103c3194efd8a563d4a6fac4b51df9026e1bc809a8d4712f46fa416989961a8a0abc15702d135560b28d54883f118c253841e9eaf11bc7ab4ecb878a0f0c1928eca9edf1b1416f4d078cda19a46c88d070d791b6620886d89edb01441a283289ecf0b9428084f109763d9a624cc4918f6071465a4823903e208c425859f10b129fe328864d10a520863298a7e903f207c2cd85a31041207e424859d103d33d615381150576392a421c56b108633d27b5c21918cd3c2e25d8f0a9b6f0b941748db6896711bc2598d349ed30b9428084f108e63d9e32b8d349ecb1a3c2524ed78c96389a671cdaf1dad33866708c790bfa338a3d9c46b0f653c1e5d3823316fd210e421885497e32fc47834f6382ce2f1c0f28f04850f0a1c2524f6188f20b9417385691a193d763378f5c9e1711cc7854f5f897610ba7aec0ed08bd3d6e41682ed1061389e2578e27084137661f38dd89eb30fe43d24f57896610ba7aac1830586099a7a9c42b061d1a7610c8f528d2b1a5423f869c9ea716743074dd188d637427a8c3e112f917662ef85d90a0d3d3e0c182649e9b05940b182968b2b16542834d4782b2351a7a5c04f00dd3d260b181bf09fa00924ffc9ff13a627640eb89ca93ff3d244fc81dd13fd3d260ec81e31431284e51289e5038e284a7a3c4cb098e1b327a1c5231e853d1609381049e87066c0bac03702e93d061ac80729e7f013c02582129e7b0ac44a3415d8a260572751c57903591a6e28885a48b0315dc2d3457f8afe1604751869a9e7708041344f39830e067a79bc4cb098e1b3a73cc497092a132c2668e7905ad3cd615889289e6701140c0457d8afa06b2798c6010a66156a797c04f00493cb629b81809e5716b42834f298a6a060272cc4631cb13c9e2ad87810e193c96123824b17ed3c8e29481ed0b7d3ae6299850f1d723c860168d029e3f0d3c6bc4f1d80f606b24dfc09707b226fc09d4f1b862a0f441d84be59e362e8c1258be49e3708cc11a8b7a9e33160c2db45dd8bba0c8c1df4f1789720dc41fa85af060a0e8204dc09b1a513c561aa852100720c3a05dc3cf01751d0623287409daf11a476b4f1388d212fa788c4bd025d3c3e23685591bf50ebe3e287c70e961dac1d7843709a52f4e5838bd303ce319a786c0390a420d541864f0b81ba10ba784c32b0ad52fce5f98c6d17be078c58b4efb97ba078c58a4bf397e62fe40ec8b3297e7075c0ee8ae697b32f645f98b2b03b231925eccbd9161e075c5704bd983c607745ec41cb83962f3c58181e31889072e77d81d103962b9a77dcefb17f12fc67848bf1039a2ca2784c1d103962b7a783cc3b15f2078c5e44bc79e0e2f1c57981cf15b52f1e0ea8bc69e0f2cb45fa81cd187d3c1678281d103c62f2a782cafd03962b8a421c55910853c0e00b80191b493c061388c469dff1bbc3b74efd87e6138a77dcb33039a311277ccbf1165207646314bc783ce2f1a379c0a9016e1bcc09b4ef798ba08dc11a8233191e2e747498bde980b2b9460281e117b93bd61208bc09de72f7c57381e1180d2e9e5d38be9049e2dd25d3c24d04962e9a778cef115b2070c5824ef1839a071c5e84bc595e230740ec8bc49ddf14a40024eed8a7619ca775c64d11753ba61f283ef11b53b9e35e86bf0cda3642772c4a909a53b8e25483e309a53b8631783bd0c4d37be6f7855a9dbf00ec2194edd807600fc2174edb897634d276cc115025d3b5e25584d29dab12041d74ed38c721b9a768c6570a5610ba767c48f09220a52766c4090a92101a688cd111d9a051c08c84a1064a0f02766c45b01e60f04765c3790049152623885489d93161c1bd4e29852a38a41474ec79b4a1afa762c6810d2d3b0e6c885e98d7617a435e4ec18d26024449e4ebf98fe3af60598b429d7713bc1144eb98ab61e043824dcf889e116c1b0465b89f6196a68bc4a71a2d045e08b8dce9d6f06c40fb4eb583b2079c5cc4eb3877a101a758c1b1051d24ce23a89329d5f127c35e411d823a08aa077c0f301dd2e862de8cfe847308e45d04ead88ce11b44674eab8bc6189a754c59b0d021a62753c11106f612923a0c4ad05da1d02752c64d0d020a7c48e4ea3890e1ee253fca7f08413a8634386c09d3f2c540e68c2c9d3b33c464d824118013a6e2d186989d333a6474e8e9b183e078c5774e9d838607640eb8af29d37072c0e68b069d333a645e98ad703a22f0a74cce9915aa07745e34e99838e071456d4e97838607645804e9598d62c540e88c2c9b83002c6e04e9380763a462968d7c9d1f003400d80e09d1711ac7454e8d807a05ca745c46711d13a2625684209d0f14f429d845e9d073a0c1e04e85894e1082741c20d077d3a06296865a9cfb0fc41d14d999cfa3a046cc8c949d0308f41208bf89cfb302473e8ccc8f7b1ef42694db99b721e2a73fc76b09a539f611c8ca49cf706c414a4e7983620a5a73bc6510c9a23aa73ac1151c9539ce18080df073d39c628885a69a9f169c6a781ac9cdf0bb459e47bd8f7a1d8a691c0a31a45) (ReplayFast.packedGroup 6 0x10743a7875315561ed43508de50f161a4c12282470b2e1664467413588da3a2c09a88d08fe306c4108476f89760e7e7688d64826b1d641cf82ff02691d06325874087bb020c10b42f381420092040c2bb1a35001e41b8081000e2184438846b0952219c1ee84d30eca2a0c3b78873112621b41be864d0cf63b046ce86930f16217c43185970536217443d81fa800f20dc0408d87000e1fc42548cc905e51fc641b80810c9a361c23584a906fa1fc41ee84d30ec61d943b38aab15061e346ce88d71d82221c43b82ab1ede1fbc3328aad0cf619dc15786930d4215342cb85c303061bc43148217033e00dc03880a10809235e41b8cc9000d233e2e18629080a0eb42e887770e2e086c5cd8b73111714b47ce487b897635e40b6813508651fc6326846b09520f9426987630eca2aac5418ec11b3a222c45782b71bba235c332867b0d42170c0d8887b0aaf060c1084007800e235444988ea800f1964326846b095213543b187650ece2a0c3c68d9d1b7a377446783dd11261fc44768ec10cca19ec3c5888f0cee1a4c11882470aa2155c0d8840f000e2e32467c8d71cca233a6dec8b51bee22ba6c3c89d1b0e22a2449c46b0952224a6c3c46b09520f742698765150619344e08df71132228c664c2a710d704546c3408181022184438876f10e611ac3268e6510da1d641cf82ff095204d41f2886309a620744e0476f88d612a415f86c50cde377435f887110c6178432689c10ede21aa21dc43b07611dbe3dc83cb1cfd0dfe3268fa113810206254837f01021d641cf82e505fe04d466488bb0cae1db43b788f89993190c32b86390ede329e23584d50ec61d945558a830fde1db46ed82af04be060c43b47ef938222f23b7c66b0a0613dc3628e40826b0a9c08a82b71f3902061bf813501021bbe25482f385e61db445d45cb87f237ea179ce6911f1020623584a9054e0adc6ee865911d623e432883e509a61ecc3b2876f048e34ac37788811972333420e83f90c3a188c1798c6b11ca33246628e0d0b9607840404135826a0a6c15382ab0c9a11ac25484d5123a1d9424086810e7a221c1f28dbc826b04d423584a909aa1d945418d9d116a39947348f70826b196415b8ddd0c9a0cac23584a909aa1d8c3b2876715562a0c3c681350cca19ec3c58e650cee1a4c35087f10fde08c42cc85a10a66103c6f74135895211ac26a8765150634ac3b187451a9a193447683e51b563ed42208247194e1a5c65c813509020fe41d888e69f6b19341238697197212141fc8137012e239a7d9c5690de1377636287b086ff11ac254837d09aa1d94541837f0eb20e7c17f8ddd054e22a47a9cd9d1131377625d841108d613543b28a830ec62aac4548d9d0cae205c44c8639022a3ebc1498ddd1155341e6838e6286ff228c45483e5095211ac26a87651f4e0dfc7a9888511321b1415d82ab05bd3dbe15f8f6e9d371a0474d4fb18b56141a1d5c44d07553ebe26586c505761a2468d89311f5b12942ea85e106f53ea615884c29d370a8474d4e0d8ad2060c378821700be38327d3c64b1d813dc645e837f11f139a615f86c51cd1379632585a31bc93d4e45588a91ccb192c7324dbd8b4602441c7493787f23dc241bc83702923e9a449c6511a5920de44989a91f4e224c4d1846b095224441be86d31f52254c076883712fe34b44ce84bb08e603746eb879f020920de7d484a908f224dc4d58fad133a3c2c7a9852b0cf619942358839106e135448e876d0ec61d9c14d896b15561e3408a86a10cee2aa42e1854d0ce20c7c6de4fad9f52399633d846b0952399249bc47901da20e441b84cb0cde1ec44b5810b1f5a10447858f530db236ec2958313063e26546c883cb012e24da7d6c7b112d60dfc4ce4fab8cf61ef27d4c64b1f5211cc4ce4fa98c86192c7a9899c9f4f2324449c14f11253e962938e8c9a5b0f741768d2d09a53e8e29686569127224c4774f9f8d82127c1e183c7063a102a750cf191d4216da449cf9f1126229a7d0c7af05622aac6ed4d41899619bc3448931067212942c58fa09263132c3448d410529224e258846b09aa1d9454189311b3a22e415b88930d920b7a449c4b108d613543b28a831b3a22e4326837d1dd23b047c4889292630a6c15382ab1f4624c432685a30d293e8e2588d9c9f4317cc1bd437f896211ac26a840d0ee2192c3b28a830ec61314258810b0d021d6c1bf86929d832a0c39e84b10b463b027cfc14f11e93e7640b865704460a4a7cdcd7908653e662398f529f2f058c0de81bb1b192a4e226844f1ea924f623a83f7152511fe23f893c885f3e2433782d10d82084410b8f97036602847c98d63085e14ac40b4f978cde0b443608211042e1a140d980a5002a03dc7cac22d04d13e4e06c80df00493e46326859b0d293e3e63684e118c524fe23684ad05da194449f4f8d8cca12c433d864d0b36098633b82610d253e2e2af85651b213e2616586891f053e1e33289569f0b1934328899e9f0704541548e7a9f0306fc2768d7c9d4f006c20b8ea68c1f167c3074dd79e1611cc6eb8f529eff2c5420d8ac481d313b427a8570819703a40654f7d82260de40454f7b959e2afc0ed8ac49ef305940b082649eef114c20a822d04c93dd66308c6b08362e4a4a2c2cb128a36c419c4f739896326c1388cba94f311b425882ed0c9629e419b4f718bca)) (q (ReplayFast.packedGroup 6 0xfec2f286288e231b0c2f083fb0e22138a768c66f096e131c6dd831d07ee03dc3c884e31a5e0de425286ab077d3a863618da29d3719bc16886be9cff19ec340896e8013154c0044e6589623a6a6efc48f1bbd390632586969c4f12840974db18d7636c43604e0d864e152a6fdc113094937de4b482b1134d37c633785e303061b0434280f09bbf128c0974ddd800e36f609881548a5b16c429681f49b5f13ac6ef495f8f22257a6ccc4f10a02195a6c6c50109fa0ba47b24a31878e18741e04007829e001a4f8ca0513e208fc51846dd807e1b726c3c30b061235e401c8521034935262cf861299d700ec2a84ce5818e08b2003c153000d303e1a7879f0619257e19086d892b3355c25249498b1206fa23ec15f02c607ca1c9c2ab0b790e361c6847d0725223e4a482b112bd001e00388f08e4715646734449889a113c1324135900604d2003c64d02a6001a213c4671b55001e43f8449024e109c003859b0bee19643918cff1692331436482db1912077444681fb00762294070866f018a031c13147238892001c2138121024e166c2fb84b106fa16f444786c905b61c8c3448e75052a059406381ed0b1206dc2db84f10a3a067c0d280351e5d1c8e2fb837d0b360334391866f1d4214a428e8e4c8f97045434482948e4722dc3408ed712b1109e0a98449000e166c21388a50962049c3e582de884f112406c80df09761044003859b0bee0df4364812702420b6c452887f0cde06242138c0f08e23d9c69a8ce505fe3a8439181fb03ee057c0d98f92884f2294337887f0312036406f84bb0822109c7b38d4919cb39d449881650049303e2fb837d081623442ac83df19d6303c6724d4982fa1eaa653c5890b6d303e28e856b09ea16da5dcc03b01c12e86226844f04c52aa631b868e800f04c40034975830a068249fc4ed09f6195a445c7d70dcd206e025806e8893054c22445a1830a068a224c4490262103c2cd85a106fa222c40d864d178224ee1238ccc911f0b7c32688a50f970adc3e5488b889204c420785a106fa0b7416d888b0b3619345de82471989222e36485bd1f121b24452887f0fae221e3378883830603c612f826701e208b2436c5f3080d206e155864d1741112632c815308911ff625883930e861a4a12dc25d04b6117a3fac66f0d7d1f2e15787cb057e22923eac681037237c23e5c7cb0f5e1a4c340867b12e91f2e5558ddb11e511263ea87cb0262103c2cd85a106fa11245df8247198d112625d84110fae200c2db86570b0e16146b28759086611246bc84a51a9236623eac5a10d921f2c098840f05b6166c1be87d51f120df43fe859b0faa166c25d813106fa22943fc87f5116e21fc14f83e7196a102c203818308e217cc21748058c723e8a3fec4bb100616dc34387fc9007149429384328ffb1f5c32b8f191aca113436047d789de13ec2db47d5897616f476c872391221c8c7b547cb8262103c2cd85a106fa0aac2de82dd19160864448472391220a8445b471b853e22da2d0c1310bee001e0a980068373131449d4007906e001c207886f10e211ac25480cd10c21f3c3e585a1054e0adc6ee88730cf60f942698dd10eca21b4541864d0d26235c2cb885f037221722d0c46b0952218c1f28daf09a515462948d7c881f001c41b8551081e22a423584a9019a0df42d082a7022a0f9426a8dd10ec61d944518aab082212ec7d788ab0c9a376c76082af110a06c471445a19d4a2262207c837000e154420785a1019a04a4153811507ca1ecc47580df01b20adc40087fd11021bbe37785650abe2aa2377c183127e222c0cf45a1906e168433d82a708d612a432686ef09aa1d945418df68ddf19342d0867b0dde247415188748ddf19342d0867b0cca0adc23584a902521354732891d0ece0a8c3c687d70faa223c33b80df01b2060c2a6819f1d2624fa2d0cddd08d612a4066837d07ca13546e8876511da2a0c3268ec1112e220c15b82a705be37743268803100a04540dc85970c4616c434986951f3a19e41228bff1e460a52207c6ef08d612a440d88870d3e199433d84d50eda1d8c3b287670fba1f7c7758aab15061e3448e8ca70d421a4c46b8677046205f429985a10b32103c3ba872310ee1c6c3868183043635d4607488788d612a426a876515063dbc3f7c64d0fdd206e23584a90556221c40d87b8910f19346ce88d7110d158e5dc85630aba2aa22a8c837114a15444788d871b7a22da0dcc0df01b207dc0fd81b7037205b40128d8d0cd606226dec64d056e045415382df10fe060c6de8891036207dc30a82109b7b168c1518091166236f45964df78d2606c46f7c59703ed36f62928f9c9b0f23c4664c4b106fd2ee62388d3505fe2aa4338831f0322177c2a5493f9526060c69a825f033e088c2978f970bb2084246bc5a305461a52467c52d035121ee25d87591f35219e29286548fef0c941e341358eb20c342194007800e04d443747f38976129209ac007114a04d4478475386ce24da09ac837026a154673488f2826b193425887f70fe620dc332867b06fe22dc1538115056e04d443f8cc90cb223a42a885690ea622444338231048e389c6d58b9b177216842cc874f04362aac207871b0d4214cc3ba48678cf61e2c3d78aab0d4206c40c18d1e8ea70a8c0488b308aa312c41bf88b70cf61994326837d11a224fc176854d0aa2) (ReplayFast.packedGroup 6 0x1d94541814f031e385446a418f88d60fbc25f87651506053c0c782fd9c2a23920c7c2c10cde038c6898441021611ac1f784bf0ec61d1438f814f0262025c1d883b509020d9c2e18f2f0e9e099c131818f032208743e888810b860bf23e8c0a50036345217ec4bd042a069c13b82a10fa221d46c882fd0b6a0ea2469c64b0ced22e60a788b907b20fac4694e218be63862469c8e30be6234c70cc37107e2379a45cc14f117211ac25f8765150623d470ac4ab1b39383e26485dd1b3d38261ec84a909a61d8c6a687451c1102f678b80bc9b3f141c1b28d9e9c130da4703c0970ec11bae1ff86ea9bf30dc41fa8e569bdf12f420e842105d603346f2ce27074537763d9899c87a30fa41e8427584ea1f026edc3d712f1371e3d9894e9b77170470480248e43060c0ce42758e4209d21e8c3d1132936c62938172906f20dc4c54d87822a3d324a0c66f1281354601e8efc8e531ca43864d278ab23542690c03b1ab5344e0b2816104d11d667c9875899af05940b1828e9993149c2928d349973149c2dc4a79862a25924ddc4f50b71266e6ce894692bf12ac2358131081e166c1f184d31c421d92410c4af104124f625e84a11b8e34ba49cc4ff0b711d4e15187528e3b015c38e493383720d9c1d343df8c960f7a3fec93907451ede33782d11b611ea634486d88eab3dc43b24041860e01023a9c59d0d2901063cf8edd00811c4638885e107f6123424783bf08b21ae23a7c1830cde0b44133474d895e109a395c7af0f7206e439583671cb91d0e22884a48e830b2c73a46fb9ce6257c7c946f78b660e9a376c4ab09a91bae21682fb1b960d6a296c7b10a5a1b4a36cc5e31e5d12b6267877887bf0f7c25645758c2a0ce21e6c2ed079912b625682ed0ab20e2205dc3690df5001e003815101750f3623384ad08390e2e58b8a91014e2d621bfc2c31b15001e0038951017603b41e68479000e0dfc4b48779000e0e2c32c83cd0176269436689250c9a01b42b1cab3169e155e0598c8e8717001c1e680bb01ba0e44492437f934a1934258837f1382269c3d784cb0cde1d141c5899b0cb210340dc836706d2264c6dd81690da629221c5c4110db236ec189838b13250f360038925079a2542217c2a9025d0f3600389a50c9a25f41f084b101760df42178969079a266c32c82ed071215644d18d8719be335c296c6cd0c3a10ee33782c706710f3625d847301ba375c3cf83cc885f02ec258800706fe360c4d3438988da0e221e6c0ed02090e46076806d1a610e36326865113750e2e1b480970df502ee00380bb1bb90e2620e87551a5615d43d18d1284c33e2444241398b260dea05ec365094902ee46584b1017623241f3859b04c20f34462840d0c9602f40ad813911860da404b87d5115a3e2470c88cc827312dc46580bb119209841e688c5017a056c23a83f709c61b2c217864b081a166c25887d50be60e2205ec64b08ce11d41f3809104320e3409c87470dd61e542a6869d0b860e241c888c3012e0e2c1d880bd05d638521e6c261119602ec46483e709620f340ad852d11860da404b843b115a3e244668e0f0b92381a21dcd9d0f5e1d1421d81b88a5b02ec1308e73082211d43f187e707ee1e6c3658ed1113510be7c488ac879b0f9c0488219071a04e437587950a9a1a742e183911186025c05f43919a4224f404a87a887130d9c1b488c307ee379a130c8cb017623242cd83e7096222fc236855904c223141e682ed0c9629e41c488c31e1e37e4189844109060d9c37b87971a4d098646580bb119222fc2ac813902b611b413088ad1f1a3e244664261919602ec46488bf0ab204e40ad859b07ce12c43f187e7026236743db87990c1a170c6648879119a226c23784b7030610ba09cc59b07ce08641c687950c2502ee46584b7027222b42ab84751d42100c466867b0722231432580bb02b60aa40d8826111860f3c32c8cb91bde091c76b4261926e127c7c182c3113502ee32584670cf6199425880910b46379413087b90a9a1bb4395841d05d60d7c7ac805f0176230a1c8c8cb096e155c09c88ad022a1f8c3f3839102b60aa40d8889b0586158c7c1868b0a5a195a1c8c4b71d42233433d87e30fce02442d1839111860da404b83cf071a1d1c37583b101760c4c02f893310f10e4623a84b1126e1d041b38d651eae190c17586930e860e4237dc3cf0761155e4658139115a12c445f846d1cbe2334332867b0df606c43a688c505da192c20e874f1556376c35082af1136170c2ab88788e9b232c09c88ad0df60aa472f88cd117e04543f187e7096e3d9406f80d90e82230c3a6874b0f8a376c43c82af0dde226a3a0c0d901be0fec2f28ecb014202747c946fb917e0f840ad80910b460e343a3889b0e9a230c37d874111891bee72f88cd0df622fa3a6c3e106d2359a37dc3e102b6168c048867b0cca11b4258864d04c21ff42a6887905d63b640c18f5719d6067a1c6c73d0122168c7608fa7071a190c79288c4827312c425b84c502161a0437d8ea1119a19941588ddb02721d5c3e3843d012e121c3a988c28df71a0408584b1096e131445f83e11992233438888c306d2025c18a83b10e8e1d3437d875c9f3719943ab4e5f8d860b2c72f4d9388de364a7cbc475063a0fdc1ae4f7195061a527b5c5970d29388639e8a831c413d9625b812e9e5f19bc16886c09db3)))) (q (q (ReplayFast.packedGroup 6 0x133c09885f7081e11ac073810b05621d5c4df8aad012a206447240e78cca11ac45d87dd0fbe12ac376867b1dd61d8c3b287670ed624745558a830f1a0a8c35086930cee03962858577046214cc2d38633043d009e0a78009057612141538115097a11ac1d98027071e0a9c15d814f08d612ac376867b0eca2a0c2a7402781ca039c22082a7056e335c08a84bd0cca11ac09987ff0ff6200405e88e507b2025c25f87630ece1d143c683b1076a15ec1b785cd05c6193c3238dcd004e0db444042e38cee22042a68a9306da3b747264133887a199426781310bee103c23584c509561bb433d8aad0ec604cc3ad86650cf611ac376876315561a842bd82e30ece1e343b28a830ed612ac15385f70c9a247433b8693054608c429985970a16169c319878309d23adc3e943b3829e002415d8485056e0a9c08a84bd099e04c42fb840f08d60ecc2a9838f91d6129c68586510eca34ac1c784208aa719ec23586ed0eca2a0c25582a7029e153e326891d0d260a8c2cb8eb711190ece66b8115097a11ac1d98801017a23941ec84bf0ec635343a28e11102a0c4c2a788d48767199423585f709561bb433d87630eca1d9c6a6874515562a0c3c686a10c9a24743498677054615dc28585330b4e1e0c3c387770d2217441d9855a8a9f10b423886eb09de3e72242c46b115212ac376867b0eda1d9444c8a83054e193448e86930546165c75b8884890715a41ad436d856e0db21d9c3d910290db666b81830dde088412f42bb899e053c09880090bee103c15d88df1cd2227a05ec41109920dc41fa85dd01790aee235814f057623e43768763097a0db408a82a707661044241814f0c9a24741518897095611ac376876515061a4c2cb82a71d6d120e33c841f11ce12062648db4883f0f6404b87451a9a12142408760876723e423586ed0eca34ac25e88ed0e9a0e3e066812e86db11ac3768765150612ac3f742bb8012053c36282bb1cc211ac45484ab0dda1d945418f52863713241b883f50bba1cb42d785a91b3d0aee7348009829e002415d88f7114e133c36488f50cf6193448e829b1c790aee004814f08d6133c1f784bf0ec61d943b38aab15061e3415d84ab0d920c6c3268e4711550c6e255846b07de12fc3b3878d0eca2a0c3b18aab1c9e19344e088bd054e1d7a15dc14f1152002426782bb054e0bca18cc0971c750bce3648e3c857711ac1f784bf0ec62aac15d8fa9029e22ea15dc009029e23e215ac09d05e5098625e8db281ef12f40668889083d00260a7846b00121a2418c86ed0ec635343a280f7114e25042e185f311c60f6404b836d0635041e2ad82f50e5e1df207bc46b06321bb43b28009029e0fbc32680f7020e227c7608260820f041c20882bb022a0a9c25d8d40820f053c23586ed0eca2a0c69584ab020e227c4518f91048e36aa083c46b0d121bb40a783ef0ed21e6408340f788d6002434482bb06321bb43b3878d029e1d8c3a287650c9a0fbc5418d4d09560454153826b09961a7c25e8483082203dc252836706e21f6c3ec88a1012e0ecc1d882b5071d120e0a7846b0dda0fbc3b48799054e045424188a30f66033478844838d12053c083c9410b861a74083438f826e10fc24287d081ef39d41118689128219bc25e8115052a3d34265841112621294174820104ce113c07b8f930edd0c6e1ec8e36863300240a788f508d60fbc25f87630e8a35340a788a9029e1a244a085c30be623940c7c0971c71023e2e1808e821308646a441079f122232004c14f08d6133c0c781070012042c77484bf0ec635341608109115217cc3378f9f012a04dc071874f110104262358ee910e9023e10c860e8013041c1d6818f0d3e053c2678109117611ac1f784bf0ed21e643b3878d0eca2a0c45884a90fbe1f74267859b1dd6257c349808d011e121433f867d00121bcc3098dd90a9e154c3ba878f0ba5002622180e701ca002433b410982620422083c18f029e133c09881070632103c46d43198216053c235889d11ca382446e4107899e04c40838109881e25c2083c8bb08d60fbc25f876515061cf43b187451a9a1a7c25587dd0fbe22c4459859b1c120da415a8e111c6e12140848107071e0c6c18c85c50d26023c32286491b990db622083b4831f22e40a7818f06da17cc24188988b8f08643094483829e21dc1608f2f0d0a221a1b6c69f08d60fbc25f87670f1a1d9454187630e8a353445d87dd0fbe22cc2558097056a04dc40a8e111c6e1214457843f0fa2190c325842d11690ad604b84ab08d60fbc25f87670f1a1d9454187630e8a110422183b1076a120c240836d0b8e26fc3e882b50c8a19243ba8726831f063c45c493d897a16d40fd852f0751227623583ef10eb12fc19bc7651506385217ec93d025d063e23583ef097e1d94541814f031e3854454418f831e17cc08582c108d60fbc25f876515061d8c6a6814f066e04dc04a821703060bf219bc0e30e9e0bf670a8880831f133c0c7832b081211ac1f784bf0eca2a0c0a782fd0ab211ac1f784bf0ece1ce43b18745097a025c18a8f1b066e0d9c72d418f88d60fbc25f87631a9a042c3b3878d0eca2a0c3a2814f031e2284454889d012e12ac34081370882110c1da87d10c86192c21688a28fa3369c33b418f821611ac1f784bf0eca2a0c3b18d4d029e063c09b809705f9063e23583ef097e) (q (ReplayFast.packedGroup 6 0x11ac19b84d485e33ea470a89ac811f11ac26a87690f32133c24286d3106e0bc4047836d0af6155c6c1892085e3133c24286d3071e25b44aa82f10586154c32c8f8519e20dbc205438f899e121441b86d308d613543b3878d0eca2a0c3b18aab095613a42e683e30b8a25bc1c78e468b9b393c4c744e9895611ac26a87670f1a1d9454187631556393c4ab4485899e1214274896d128a19bc4aa44e9890a13a46c186d90d122482274c4ab08d613543b28a83099e266c4a28f890cd2056c20f894b1f0a235a242c46b09aa1d9c3c6876515061d8c55584e9090a25b44aa82c30aa6267c449836f1301154e076841f04c719ac1118262890b11ac26a876315561d9454187670f1a13a426786cd090a154c1f285c48aa711ac26a87670f1a1d9454187631556154a2e2c2c30b8a19647c28bc11d82056c154893a8b8b3e6420f86430d163b047c1815a890b3e1c54184e90952133c366846b12ae19ec350864d090913a626786cd08d626344c784ab0c9a199433d84e8811f2634178896d0d123e24165815b011e1af22bdc46b09aa1da43cc84cf106e1b4c1b689470aaf133c3448f89059616f435e886d1b890db64b183ef0d123e24165836d02b5154e26786cd08d625b41c7896f095639fc33284e98d42121634986770b86165c24244d58dda1354254898c890b1534313443d81d60412213c3750115107e239876e881f104c44a43b383a230ba1d8c4ab0d31009e2358027097e342c3768009081e267c1f58f0b05f6260218cc3eb07de25fa178c3ef135106e61d483a506e2102207bcbcf180e0754573405b998a310c0e48c6a804f0ecc07b840f0eca2a0c6958027097a002423584cf05e2016c32c8f85060e129c0998e8505d606e46f7893b019a04bc369862304c106e623587651a5604cc1758e850656133c15681b90da60fac678824b081230241b881f1075106e62d981b8860f267c255831883731d9469587630e8a11ac09982eb0e5a0ea41b381b914f20ec20dcc4a7081a1d8c262810b03721d6c20f899680b719bc26580ed097a10447cc84731e1603747b48305060e36bc3b7845f102e140c31c84271a5e016c1324427899612941b88f6d1c590bc61d980f70656103c3b28a831a561d8c5558027097a002423584cf0d9a121432c8f85084e04cc74282eb05de0bc412582471812333415681c105362d3c1be84cf03d607c46288cff07520e9403d857906e2024c204843d0dd217dc34d44859f3211cc06e876f0cd618e424289211f5224a2242c0ed1e9d0ece0138009099e1de408a80f7081e1d9c3c68765150634ac3b18aab001211ac24283eb076619647c284e9019a3a146ee899f134212ac72343b3897a11ac7cc80dd0766190c0978559053626a425689aa890b133c00486cd081e1d945418763004e121432c8f85169e13a42a7c0091f0a196426786cd01fe155c55944e9899e1b345a78115097a04bc1718bc102b608d4652827d18a2071c64744ad89561e2a242c11501da12f47cc847301ba3da4321876f025e140c335829b017a10f47aa89268863091c5e0442793423ea44b343b192ca025c1ec83b0872314ac1d440f7881e1d945418d2b0ec6009c004846b08623e1407b8981133e129c21080cd06df0e4449340f78012009c3b187651506103c2188f851a5612f426784ab06de1b4c07b87b10632109c0dc80cd12c20e4449040f78012009c3b187651506103c2188f85095634ac25e80f71cfe1a4c48e859705360c642138771019a0bac217c261025d0c664e0896681ef002401387630eca2a0c20784310cb23e14267836f0da6292452584ab1a5612f408a831906e2129433c8693123a165c14d83a7025e0f241f880f686332d3c25587451a9a0024235843d053604bc06680ff1b562acc4d0899d132202d418c436f8956002401387630eca2a0c20784311f0a10bc256836e885f12ac00480270ec61d94541840f08623e14217836f938225841b78966885f002425580270ec61d94541840f08623e1425e8115085e19e424f8693123a165c14d83a7025e0f241ff80f781ee25ea217c009004e1d8c3b28a83081e10c432c8f85099e1b345248a4b095634ac25e846b094a0dc45a7843d085e033407f8dab156625ec05a83ff19e110f6255878b123a107c4cc4431899e3e6478580dd0c8614ac17d8817130212ac4e08961022a10bc3c5891d1306107c3d8894112f21784369442f85363c42207c009099e36f21d9c7390f1a11cc218438f8c86192c7cc896683731a04255876515061d8c206864b0ee206e434982eb155d0dbe1ff84a7150634ac235864b0ee237bc175829b1ed60e921b6c6bd0b861a72171c115085d0aee34084ab0dda087e40e8698804f04c4267800902aa009c4a983ef043e11ac4a983ef097e1d9454184bd12aa12ac326899b0ea60454217815a843f033406e8dc68267129c20e40e586e21d0c1e340278012255423586ed0eca2a0c25580091336045423586ed0eca34ac2558131099e00240aa84bd0c9a009c14d8247025e109c06e894e804f11ac376876515061d8c48e8695083e165c4a6837107ea0e9a004c4cf0262053c00485f7081e0aec01388dd099e04c420787e90fd6199423584ab0dda19ec3b187650ece1dac5558a830f1a1a84326891d0d2619dc15180e481cf06441084027857600240a780270cca) (ReplayFast.packedGroup 6 0x4c43f68501003e13c400c8829107620d420784410d121954418864b000e0294416809716de1b2c200815116ce120c1ea882a827f04fc41288269053009c3e7482582a604fc41480090f9d1f9e2098d8c8f871d243e183d28f9f1f3c0a587cf02921f9a404c82510811f3e404814f0f9d1efe0488b4088730f2c2548439087e134c6ea87be8fbb12a41b483af0fba1a843b1843909a5214630b8615168602a463f48118d12132c1748413022a390a407c64b10a104fe407813f10221fe2407c027101d20963258844827f054c09f4811829e04fa407c13f0fda20944768153101e0f641728f0b101a054c4078743102123b63e78825829604fa409c4711db51e2e32583b489070b9400882e7003211d424184030f151fbe23c87ee8f8f301c5a581cd189d1f1625c8f688f1701bc1ae413f827e204a3a5c4711ecd1be63258830897f3d5c74984b285a70b4c3c5444188de3d9a1dac697150636a209fc8ed027e1f9c6c18824827f1fb441c83db107a1a0c2e48e030f8e1dac09f84bf106904fe41c87ed107a17243418e030f8a1d2c3e386f907b60ed422088f702160ac404b813e876b0ed404b88f689070b94173848291db23b447c8834890711d4201848291f305443f348f7829a2022476c7ed07b223b43f38f611056338c41d48ed895620ea231c4631a591e3e4768237174d1c1e7b1878e8ddf1bbc1248706909f04946ca47d58c861f52405c2e505d212f41d0440f898e12dc08a840e8fdb1fb44058151109d202e0138149101523b65d382351e0d1af60cd86bc91d7126c24a845e91cf0a9c14748e5896a138a471c5b11f61237e17b8d6091af15e478e48d381522d823a1c4ab0e863952232c4650ab2234a46acebb03510f4e18a83d30b923b5470148bd9b0e36ea388c6c30e2122ee0a7815a9173054c0ad45319dba3a420b7c16f0a611dde3348228817b12e405e45d18eee174245ac4731a6922ce29a83330056144c3848d470b3e3c9a458c1c11a6522be0e080371ab522ae49f85be915314a4188887a914f13ec2df48a3865601c2450c63f04590c2e6eb830a913f11d41fb8e351bcd17b62f68156913b00fc76f489981de117a44bc0dd08e6041244ac31507aa0ed2446c28b1c01183e757860e911312d41f983a2817f02fc26b458d914e05240a8888912050dee2c6837a9113009c4ae488782ca058412f4885804e001a072c4c9097a0392440c2d501461b0424f84a3078e116c0a34877895e192c53948759aae162404381be90db08cc64f481d82ca058c14c4819882a08b240ac6b1042519463268651123120067ad882a8fff08c462d47fb9abe024a3f7c4cb1eb91fae0ea8bc28fd313ac4dd47df8cb637aa194c34700a20ca2383c237049a2f822ebc5d71bcd19261ed8648805300a479987071a051f763a28aab0f7e10fc350475f8cca1d7a1c7c38f0f711f6e051837a8fb311ac6f947d39bd2141a3e8c0fb018a03823d0ce530d810ae62d7850682ff0ae40df407d82fe01f22cac413082a126424d85948b7707042dd478f978e3c140f481d315a91c562fe85808e1b1c3438a8181000606b23c5c0f50cfe128c0a345718a4215c23c3c47509c51de608781468eeb092c1198ba88ee32a841998cb08edb18043038cfc8ec305c40d4852306c102fe77f80be8ebf11ac2ac84d10f4219da3a1c7b90ed63962397c72f190a17fc63f472f8c061804673472d8c7208a2393c4bd06e20fd437b47098a1a351c17a84e98e5e1c220f2c1e509d10f761ee81be8de716440df46ef8dde2fa41228c928ddf08c41198bf68dd71334087840e897f11ac25f46bf83d609f433e822d00363e0235ec03702ed07960f286bd03ae076459646bd83ca2c440f18bd283cb07940f381db160d13a635e84e915ae07a45e944e983be13a235ecbdb15c607745fa45318a8e387a069c53101a51a7625483e509ad1a6e5e0824b18111a6620884150cb919fe33786c08cfb003c006827d03d606fc27d822c8c8f0e1c323464f83da154218cc31912fa0fb44d146498e8a35340c7413d858204f2099c463026515fe2bc857e852311941484647805e354a322ccb90745183e71586be8bbb18b41cd86268ba7118c12382491a2d17361f58f128b8b189430f83a48af704541548f108aaf16cc0d882a903ed154e2f883c68a9f0b2c19c452d83ee082c0f944e983c22b6a26cc0a9164913560638bb8890b148c188441f84f2099a1f4c2e905ca0ea21e8cabb01662d5a1c7c76b0dd90dbe3518f9286db0dc43fb4337866e0f444bf433787d2376a09ec6c51ccd04ee3a28d4d012e04f409d84411ba5023e036808e860f116c133408f88f2373c0824027860e023c0138009019a11ac26a898d0eca34ac46580dd05e23a244cf4307866e12ac235808f019a1bb43b28d2b1b562a0c004836d01ba0bc4183436d88d61bb43b28a830956367445643378012023c255846b019a1bb43b28d2b1b562a0c09081270252009c267813102aa03741788659130e235c4a783e502b60cdc26586890cde1ec4163852d1cea250414a8e2f0da6290426c8fac866f023c06e865900120bc426786cd0a9e2d3a178c6431f323e12047c131099e00240aa802708d6133c26a87630eca2aac541808f02160bc419b898d12aa382433782d10f6e265c24f86850be6107c35f899f0da6224c0b48980866f))) (q (q (ReplayFast.packedGroup 6 0x173e4d485a313150f4e2398d411ac50c562ac846d07da199444a87c3062a0f4c39c80ad067914de54380a716a9060629b81810e52173a308ce3303f50f4e2ac83d28b93061c57e44878d02121a1e9c5c90c221e4c3a28aab07a50f2e1e587dc9233240476545818a161602144c00d0511176617385d890530e1c50845db83de20a2287c50f1231175e00985d686ef0fe41bb45d58bb617542f081310a0d22ae29288aa9a8318e44d5418b8316097a08fc11f06ea367a537c0a914dd34fe69984be9a5b19a46844cc985aa17a25b2c2a509652076077881c93d331bc0548b648bb313c428085d893673644360493585ce0ba44d945e993d217a22f6c2fb0749170649a85c10bd90476147811d0529207608d82c91039324e6c48c92903b207449747d386ca1f4a06bc41119921392065c0d70195345e1e081309a2705840b1820e9a1f0bdc2dc46f7896a1bda392c5e51a0517662ec82e90e4a04c2681c3f30cbd33f608d82c91cf510866dc842099c71b0c6cd4cb98b6a3caa64cc4b507e636fa64ac2d5042d324e2f981311a1d1bde20086f6806700cc66c4c43962e2af40588b42987f127c250829298671e4c2e34c298bfe319260fcc6d05b6317a44ac5c91129087e2558681053e087a604c48f093e0e8a05fc219017d0ae62d482b893670f1c09849878b5a06d40fb4917981226cc4c3814b004e245a604c153130d121e24387b91b3917b625a8480806717b4019456d89fe13cc2b64bf797ee30240eb81d91661302677d8c6a97ef2fdc5ee81dd15c9301e31a867290db301c5f381db10d9301e119823718092fd612b8c5a97cf2b645e881e117cd2f167788bc497d32d241218b1e93b3112c226854a8767276463683b3162d2f6e246849101152f4e6138b0f03a231925e6cc61161607446114b01838e077461e49d993b231140ee8b0295fb1764108490185ce0ba41df8130911f223c48045d98bca04c42ec4a199d2a286459881c7188528660ee81c5160128365068247046a314a506cb9304622e424ecc1c7038a2cca4aec95d1432274c0e88a0892bb257450681dd139d25760e381c513b1254e4a98bcd15fa071c4ae4afd979a30fc0ee8afc979b077c0f081c915e52f2e281866b004a0894320494f89ee19c47ca47eb929e1faa5e3c1c7171b2e4411b8b9a970f2e1c5c6823518652e1e1278237170d2f0e6168b0103c23132577caef038e07545cc4aef958a07245674a7389da19f46be45318a6234d2515c1c303b22c0a50acbc317bd1fae5398a1503ce1faa50acad7039e2bba500cae5038e2f324dfca01142a272a3bac775137e2e0250aca1503b608cc5154a1584662852500cbc7140207844fc4bc78466079c5154bc3985e073458b4bc199162ebe0f38b1693f708dc4fd4ba795ce2f7c0e38bce92370b7434dc69b049a093c5c044ed89da13bc48d81be96ff06646b94b679d7e2ac25abc229044e13ec00d81be95b702e405683d095ab3bcc0ed81d916952b1e2758dfc95770b746454aaf822a0a52556c6850c6a1b0235ac49f0d6a0f1a53cc4b9125904ce3b3878d0eca34ac2348133066619da14cc689053129ce4a78bdb18520734588495996462fac0e68c3485070a0c4ac4a419482316c1198bdc9483093411b8bd094672c1411b8b148e1303d4167892e859b0b3438445818bf21602508c513005e0bd2507c4b90901282e25c8dbe940f04c476185f493e714a40f8831093d31a143438d0f1d8d09ce6548273192927360b08163042109ce1398c44937f08d45f5421f843e134a4deccc90c4e148428f8d349377141c0c880f0935b11bc1cf49ab88e60e7a322c6450b79206620b881893430d3c6f6499f83c228ca4cdc513133317f42bb83870b4d264624c841109161b746bb834d074d104e0b18415082616242948506930714dc6ba497f89c21b32018c7fb0061259e4b389f312fe1af44b389f31302284433a8a0e930310542088e8092ff27344de80b3140d25b62088417006e25b24bcc03b025d25c601c8db080eb0cac03a402b866600aa4b7c415082234fa4b3c2450496259c505496d81fe03824b3c12713d1259625e83a692bf12e41d3495d838a2cb24a9c95312ba2bbc0e98b0692bb07a40ea8c1e92a72c4461481d118cd253e4a781d903c2071c5e5494f929e2b8c0e18afc929f07240ed8ad490db093443649418a4a1a623f9c4110fe51ff625e87fc8d6f116435b83be927724ec6f18b77049a2eba49dcde3048a09245bf42898026007400f8d6c805314dc014428785120a1a36fc66b0dbd24767bf8b0a8e13046c72543cd8c960f32015c02b0e111ea63d4891c9233076479044638952118a481c4171231175e00f89028067146c019451783da145a241c15109050dde1bb85d6827318d46e54089811204e2498cdb7026124761688df082130f9c084491988aa3dda481c01d1c9123e62578e54806700cc17c48958d42368444a48f78322099a476cb85039a2b12440c4bd097605ca13fc5151a05032613f80c91ab9210611f82431811010625c80409053162439d48279dea2e02002c0051ab613b400681be904b326411a8bb4901f0f941f088d08fdb2b4411b8ac68f9f115425247a18436363c6ba460f9226192c486440f85aa17cc051860f11021aa43d0413f901e215a098c13100131f3c0a9814f00121fe2098c13f0f9e) (ReplayFast.packedGroup 6 0x23fa3dfc64b122d13fe08a84b7098e0fcc1b88dbf0746191417284ff0f7d0ab60e082ac8f7f0dc46df83a30e621fa432285270fa6160c228865e8b3f0f9c2cf87be8ee71b2c05ec6c30d8e02f40a888cc817b05440a686c7099e28443638865017a1c9c15486650d8e22b43b988c2817b1b1c26780bd14211e2e2678a10817b1b1c43286c709be048c09380bd119505ee47a8780817b10040ad84b7098e0a6c15688290f1610442208d3f073e364c7ab85030d1618d415280bd0fd605ec45f88c3012e0f541e88a6c8f173ab4462889b095e21e46b7878a9053226c7d988788ff712c448b442188ce192c25784208f3b02c405b8a4c8f1302d455a4781919a232c43b88c48dff12bc720451b8a361bfa39ac44d13791c661e783e5132513a62f9813102c613a2380c7d108bd1bfe6598a99066632aa374c6ff0dd21c0238ac1c716511c3e25e8de48e0b0b9c1748d168dff1bfc55b46618a3a1982381c16304063b9a380cb550156318a37fcb0701622ca237ec00f044d0ee61dc80888dd302dc0548b5c85fb12f417e46e593fa285c0ec89d68dc72b24593841b1661034e0698a87160e02d463146b7959208d458c469d877e1adc1918e5082b336940ac46619b4a1982348c6351f45139e04984e6830315dc0c046619f161ae22e8c32b08151606026879c84ab123c12a457d891e38722b7c4911bc1154625e84808a37146c6568335152d14de03d82e08a370cbc1988a9a8a2b143c5f0823516ed143e119824b173d13a610285e889cf14dc58344698c7619ca07ec10301fa117a196cd79141635da069c32d01a511162668898875b03bc0a342f989d20be2196c0b901662ca2186c63b0d1d08be146863f045d0b7e3c88264835b00fc1d4417b81060236052808d02f505662a58e5082af1b741a6879a81a7295405b80008127024c52a80a914d1024e05680b3156d023602980a480fb05140aa407386560c32024c16306ca1bca016c57903aa01f2001c3ad1aa6000c0168037018600b40018d5300922ccc1cd8cb1005e0df40468ccb02b2330428680d3188a01ec04982e10dca1b8c195870b1ae206b427380731aea3052069c08d19962ccc2348c6c811b00b4001804916660e6c658802f18da0df40468c4503da0b7c10188d2811b01ec46e8092800700b4024839b19622fcc00186e50e02055a001c003199600b40248bf316660e6c658802f18da0df4054809316c201ec0464003805a01245f98b33073632c40178c6d06fa055c37e8703035e35a4054809316c2000c03d8c4503fe3cb460a402d98da00b4196408d840e3112016ccc7088a33042858c6d0c0e00b46a9804906fa2ccc0f080d3011a332c0398c150a6a0c5c6228469840e234a046ccc70092354c01684451666034c63681e119820df42c08783035e0234039c037009e065c03940d39aa631b40698d5e888b00b435e8d5282b30d640ac43178af209fe738870c805b331c5fc8b33005a31b40ed851500920df413f86fd0e0a35c428888d701521c5418b42df85be056a17ac34d1af1056630d856e80f314d42ad87810e19012603c8cb100922ccc6a9834f02b101e60248b331aa601e401b8c6d01a6331c06180491aa60cac03c8b3318da034c66383ad06b2330428688f7099e1114622807b01522d8417a8ccb0afa1c4c3488f30888b00dc32743ad98da0cb659980b71975034e1958d7b0a2620a40f0870f016e0b840548789197601ec5b080d318890c5e6658d5b188901e66a98b3300920cac47b84cf17f2146c03c8cc718da02dc65d83591982143c382878101523cc45b08ccb05eb185c75942e1805e1fec17a407997f200bc1958d7b1052079c38787350f121ba4049807b00f231145b080d302b3361c65d40d386b2081c6608581199501265998c6d1aa601246588ded0072375c0548e1316c101266a98c6d16660c5c6c680490759030e0e08550809302dc65d86210c2e33040248cca811b260c60a4049806e23dc26780a916c2012c7098073080a065c1dd8c15005e143447b8a37146a28e451d814f01fe052408180fd1762117c33085d1011a1a743b180491e621dec0d78982809305641708469065a0bb422280490186034a2e8c8f70b9b009c48443ad9b1a17dc6368bf302ae1bfc38c821a82af055c5fc43179666354c6c48cbb1b1a0c5c63688f7099e1014469803700963b840cd8072862f36346c48b331aa6017c47b81fb198e0e1c63681e1128611a42fb8cbb0a26133c20280a90b9a0eb45b08767077a3b8439c8ccb0a9a15dc4cc833d0f060c5c2e84d8d9b1232ec47b84cf081515be29c856e9b132ccc6c3c0b718d915be0cd856e8b7b07042de4d7b870a0e1c65d8d5f869e32c26adc20716c1354e5508c6d01662cca6a6c32b080923de47b814d11ee35260a4814b118d35065b08c6d01522cca571c2070c4d17862f086b50d711dc63b88cc0881f043c20748f79a822b8c0a888f702a22192571cae3121d35060a988d9829e23640a7886e95c7001c4c44a1190ca23de00388c091eb0ac445648d9800e236246ecd7b0af9236e46c800710dd1cc62778730914f1644347478b8cca19ec3c548958c9623123aec4c50eba1bd43a38e0682ff0dcc6ab817f187d1f7627788a68f8719c447b47938f2623d42d188da8f2716742cf88dc8e532b8c1208b1e8b9f173c2ce859f1319)) (q (ReplayFast.packedGroup 6 0xb9417484bd1cf90fa625e83e88b3302b40ad801109e235f43f5454985ba1bfa298cf8902b507de4a981f702b5143e09882e505d2222226ccbd117ba090c5b944c391fa135a1fac13107ea12be2f2890083f307e4383815a85630374435415b82b60ac445d885e8563009c158415b8296056a158c8b91176224213ac2b104ea130a232c4ab1f551036206841c888717e42fd8ce6887f1cbc6468cf90c1633ba216c42d18f232042fd8c82885b10b430285ff190d10b63f08c7a883b3384301860919e51036300860b19d10e2e0e28ac308362bda1c4c1dd03a22e1420d8c22867b0dcc1d342f383d2322a16fc1d118410afe0ea8c2e857b34cc29842b3801e008c06382de8463143c123823116e90aae1f68c7e844311cc0b88edd119e22d20dccedd03f502b60a980ac831f0adc5574189910e26ea056c0ad0312053c4784189815a038e0a7814b004e21c2056c14b01c602b446c40e3829e009c0718189015a052c0a7802708d61bb43b287670f1a09ac541876315561dac255887310d21f243e6867b0cca1f64702864d0d2e19dc34982310a66142c2cc8633056506260a5814f015a1d3446d40e38296038a09bc0850fe5038e7528862815b21840a7814b10de038c0568861029e0e2c15588f3116e1c6c332875705620af426c8c1e81c70bcc056c38b015a3e2415f888705563dbc43084bd029e038c43f82bf0cde06243d581830eb61d3c27b8639089e35146ff8d6281c710b46cc84110cde132c25e842d05f6152437d812106ea29e425286850dcd02b6430814f029621bc155814f10c20e2c7b7822101c63a2c25e88d111de22dc474855907da1a0408584af0c9610741c486f50f461cdc3ca82eb08ca06e4221843f0b2e04dc19e80ad0c25038e1c588610442053c74582bf110e0aac7b788ef0ff222dc474868102161034257841d0dea1d1c71088e107b6063c722875d0b86038c1b38f2f0f8624f46c8441d8c9612bc25e8d2b15061072110c2bf110e053c1558cf50af610ec40882230442038401a803b03f632e42a2819d10fd2186217874d05e7155c1c582ab05e51d360a7814b1f123a9446a442f9d4a10ba20ec41d0e9910be013814f0296218a20ec41d0d2603341758597085d0e2e0a9886080ff0e2c03f80ad01662af2452c9571e2121860a5814f114a053c013886092af16cc2b74943818a117a08cc94308b60c9408c49439a4a0f1c25083ac926731741388c2e91fb12a4253891691ab009c43146fd8dfa235247bcf01192d23d62508491074523766378aa501662cda469c39b03f514b629682e290e7009c43948999e2214b6296803b03e522565f6823f1921220e11586ee9043078463145838b0617d205fc3ef017d1fee667826f18951f961ec89948fc317e463e47bb889a19a41cf47b58822283a308cd790c211e7e0c38201136505fe1ba817e8f03303c4d047058e0a3442287c2450a1d055e0ab8d788ee7018436945d983c2266a08fc5050bb1007600e811e8eb70af444147538a022f2a3a4ce9714011cd60308f8e8e57028c09888fc8e4b3a644a481e48e3f0f644c246ff9de62b545d78aba8ccf2b545e08ef28cc728545158ba68c932c0c0f38bce8aff076456144c5973231d420d8c88871f12ac1c740c18afe0304098438f871e3b12233c3eb07ca25da1dac5e30582273436285e3027a0b0473185e9091e1cd218ac5a3169103062f98e9a817b298c530823f14cd01fe5378a5e80c3054c0a880bd02a2054c0608315029a219403f8d19117e13143f087e50536232c23388ad02160ed403088c488cf01fc3d8889a862b0304466807f1a3222fc1f688cb0cf60c5446183f308ce3af433140c180fe232420080c111861e6c68c8649117d198e03f83f318fd192632c83d500fe39dc678457f85a217a2182cb6f060a2d3a233c4b500fe34641f983710f362ac41d180390ff90ed625a83b5024e1a144d643b580fe131c3cd846f0246049c3f983951ebd0c160548c8e852302a405b8b6882f7127c68440d1966e333c05b8c6e818301fc6fa844b0e4901fe0a8807f05ba02f6267814d142101fe25b82dd017a05ec0a8846705ba05442bf88cb096e0a6c06088ad09c201fa060c2dd02a2232c32680bd0afe0344464805f05520c140ad88c3043203043a9417b8522034616e829b0d86054446588cd0afe03443c0817b118a0abc1da889a8aff053443244ff895e1fea233c46f0f3e119c03880cf0cde226a233c1270a910ed633d829b0dfe21e43d781830f562aac13e8d1f1c090c1615484fe81831eec06040d1817a11bc0938d931ebe1dbc2a480d11c2d0bbe0d98f7c85230b74365427793a207344fb40d18c6a033e02680511a7903061ed80c0817b033c05e82dd02a22322067c14d02a20b742678a110ee6049c091814d02a2137c27082dd017a0a6c44d80cf055213fc21d815b0b86232c43288c30b3a193432487af0d29033e25b84c7115a232c432864d00fe10447af8d930a920bac1828817117e12043f983ed1e1e230c1b387491acd01fe462807f081a12bc47c859712661eba03fc895118a1a542068467095e1caa030c64d0d0211b42ac83ed081a12bc47c882107120ed43d787b501a208d406782ef0cce198c38f875b052209dc030857f00fe373243bc8fb1e6a248213ac68304e920a641489568ee70b743b948299e7a) (ReplayFast.packedGroup 6 0xe241c5891c83cf3dd437181e1175a32bc20d8cc48217042c13a41db847e0fdc0f381da85db0c54176472d815a056c1f48b808013002440e41898012062215ac0090569046600481188e5300243cf43b580120ed2330c0090cc11c0e004870282b300240ac469d80121a7217ec00905f91c6e0048ee6809300240244445801211121d6c00907591c4600487d28e130024664401d801200722e0c0090b811c1e0048cb88573002415c46ff80121c2237dc009125d1be60048d068bd300242f446df80121b7a37ac00911c503be00480ee8ddb00243ac46eb801222f218dc00906351b160048d9e8d1b0024707468180123e4a33bc0090f21159e00485668bcf00242f3464b80122a9a324c0091b4918ce0048d908c2700246b645d5801234ba1b2c00906c9141e004868c86df00242834025801200920e7c009017e1964215836e81ef1f1c07b81cf0c9113ce279893885d3320463281e9161d00661748c04800b001400c45c780c21b3a0d8c1b102b5167e36787748b3b002422f8445028234a22ccc5251a95161e3698d1a8aff15fc4fd8a028aff08cc1268a2c8adb28141268a4a8ad730041268cf08a030b7428045498afe2e12257c4af139514565c3824f094d0e36030838c8a1f08cc1268b208a0302b439886e70a021416093869a8a0728144f281d91449140605683930a2e14a42dc85850b0e02b40ad84f9142612f427ec123094913e64b38a23038e2782278c4b90dce10ca257c1c713f1129e5e387ec8907132420382e5148511f64e789f503b22822220cb71038e2afa1efc441049e08d464f439387be0e4c23e82dd015a0a9c0938bbf049e08d467f8179194111f6056815b029e1e4a236caef171511065de823717490fde5f38c5903b22c7a1fac72d0d350fa675a8f7a85d30ba40f38c8903b20ba21efc3930a910f3605687eb02b50e06056815b17ce08d45c0431583b2079c644824118b10bb617487290482076e0ed8b0485d32d240ed8b1485cf21b452042e585ce0b941e783d913690b9e1ed83e707de26ba172c9b907ca26c2118c7491d3e2f7205fc0bf0fc6052405f8807004e08c216cc1270f1d08c611881328553205c259423180c2047a0b4c841104d04fe093811e826702fc41941318462145208fc16302be11f474c815a817f02fc08f82d9015a058c0b081310ada0842098c0ad02b6058c0af87ea823f02b40ad816302be198a05fc0ad02b6140c0b1815f02ca1c1c37386ee81033e0c0ad401f8012058c73640199dde07da008c2a902b5002600c811f00220b9478584410012055200cc0110882002436984f1003213f42db8011107620d441688391b8a1d2c20540198012004409887c5088205540518011097204c400487c508820554375810f1ece113c26482e7028e1ad416487e68023004409882e509fa13c400c883b10a602b40ad80810b7e212c00f86c710b2208c048859f16760fdc17688448103004427e84f112621a042dc401f802204c417482e7003e0fec712401f803220ec056801109fa13c42dc8931104604ca00cc0190102007c00880ad09fa13c42dc89310f7e0044267864b000e053440640818df2006200fc6810021006600881310cee006428084f10caa13f400f882d0b6e2124056815b0432207c644401f8a1e004200cc37d0022018428084f10caa13f400c85b70102007c056815b103e33145a481dd1911020627884fd0b6e0044030813105d20fdc68e89010047081c0fb401f906220ac1ef883880330044098871107f624042e18019003e1b1c418883d105638143a883cc803f0064098801107f60df428084f10caa0b9427e8cdf19e20e0467f85bf015a200200cc483002304c417480110032007c41d8831105a192c231882b126e004441d88310c96007c416850109e2195427e85b70da6365c41c401f87ea184c53f850109e2195427c856b00221b4c67d88390ab220aa00cc8350023004400c813f015a14042788655026213f427c801f07ea16e440583f11085007e0088019027e02b40ad850109e2195427e88470b7e02445a4401990ae02b40ad859d0b4621541fa8846802302b427e84f1010216e405f80110d92006440f8132803313f427885b907d100460568081003e004427e84f10b7214040988023003216647a485f319ea10ec11541338a0213c432a8a7f19fd020605f80ad0a0213c4098801109fa008c28282e7003e00640998df90baa1b142df80811e921662099c13105d224dc1fa8169015a004423684ab02b61404278865500320fac269876515060c5448b884d0c9619ec33284ad02661a4c0f48a5d029e01c218ac0ad02b629fc7604169815a056c28084f10caa13f440483f50b7e20fc0488314817f02fc429813107ea212c0b483f9112621120b4c4af026102fe05f885b10a6129c056815b026213f427885b910b205a41f78e590ed21e642e3880b07e2211453f875e82d313f427885b90c6502fe42980ad02b613f427881690b7202fc319c09107d2212a05fc85302d2216405684fd09e216e4253815b026208641f78e590ed21e642e3880b07e2211469385c3126a025405f45c7815a056c27e84f10b72140432a8823169219d42e341698d3e02b40ad813105ca0ba431981690d8a212c42280911cdd1a06098867787f612ba2a4c0ad0a92056a319c13105ce37e442d46138262))))) (q (q (q (ReplayFast.packedGroup 6 0x201432c80470aea13f42ba82dd0eb215b40e38b8f046a30d2023c8b10ea219647af8805008e060c22445759e16226a2b6cb23046a2b4a2b5cb95170622cc5cb450f960607245a544fd8f3e0034153883489b31b344a282ac89072b6c3ce446792d2009c48243b7876e0dea1e7c50f079d102e16c86ee87a315d437c43cf95b208dc572439d8c661b021b3cc77065e31fa15dc91707ca0f3c4db423f804e001c3f040bd817a089c37080b1816202ac5284227815e20b205ec0bd03e30f4405c878883df13640f78b9104822e6a0f7c23f17e9062640c857e81af18d43734031805e00c2042c127010a16cc056877301ad04d605f86490d0a1ab40c4822881cf0e743d340d7810a035c1cb839d0b6a07c4073816913e2250432b863709f9039e0f880e70c721a6a073c0850b6a07c432b869a81af02142da82bb03e230045db8257047e33c46c08c9a810b0d9c06b85b11b020d9c06b82bb03e2089c311861504b2031c042822d1a0a09e40734085826a07bc06b82270c2a07c415d862304b20d9c0568f470022021212cc25916f6093c5ff4259849609345da40859e7e02fc0638035010a0092113c13506ce035c15d81ef03e202fc34d856d0ad6031c01a86171e7e00940088ce5010b18fc20a8077109e021410a8259042504d61b380d7057607c409a86210c3e15ac2d88d80826b07c403080ad034a102c36680d70c2a0d9c2d885ab057602fc05685c71b020c6409a86d905a218fc07341358976089c03b800f0269102e1b380d70b6236040f8850486cf0d9c06b43e7824e1dd21ebc3bb06520c7c20240d7857607c405683d701ae1dcc4458e9c81af0f5c0f88061015a1dcc23383e7024a035c238840a81af12ec030848301ad119e05681f107ae1dcc3eb8867086b049c0b443e7911605a218cc843124e248c3a1892082d305a45f5831919490f5e00881f1015a1dcc3eb8ce511161a6a1b3c2bb03e2049c5f286230ee90c6612b8ba88577018405682bb06320f947a84319857602b403083d706320f941e789930efe001c48742bb815a01841eb83190b660f242cb80bf053626344c484ab08ce0f644c28d391bce1dfc050809d06ce2424008865312c6245c15d86ed086a1f5218cc3e7063217c42c68e190d4916362c687e48be31cdc4c48e190b19171e324854e87af21040568695108a1f0405688410bca02fc2f88707097a10541eb85c70246049c240863f0c6e204405b880c8f831794352c3ef13151a5642280ad0fc202b4420806107ae179414d80110b86165c4d289a71cfe211c4878df70d4a1f04541864d0d29211e6918318908b21042f2806107cf0f941f38736908302b442088450e3f0f9438f48459082018405687e1079e264a420c5b31082018439b80ad0fc921061f7884087af02b42f1877307ad210e0308924908302b4420458d87de0f6c4c943d78bc617cc03083d70b6a0b921ebc5e30be602fc05680c10b1a01844a883d7129921061ed883180c2264a3f0c0611311190e13e87e0883f178c10a438d8c863e641c64299887619bc418829884cb107c132483f81ba26aa41ec2f70a4e16fa41dc06102a920e65e28231048609045b940e7817e07bc07386f4906b24fc0df48338e9a0ea2418c0ed1e7520b656d83d1014e2c32415c5290b71209e2948630885b28dc4f081dd144510765e18c8903aa2c52206c42d081a181c20e4823840a0eb240fc5230c5120762a5836e8a67317c59281c7186d041e286832f0a66041a408cb2315a6090c5a7480d973a31741218c8e8eab06cc045472f97922b7c0e38bd68ca7342c3298754838307043974005838200123eec1c114e518c60e0863089e707043ee42ef838213ca0adc2ef02b51c960e08724837306e40ad42bd83820af2405ceb102b52026452815a8a5b14b40ad48019132056a3fcc8d302b502b6056815a8c2318440ad47e983821fa20bac1c102e905fe0e0817e8e630704398404983820122383c70702b51fce0e08d0e8fe333f40ad46f78dee056a3f3c98702b513b60e084ec897f070425f4485838212123f1c1c116fd1f860e08b568507070414147df838221d23ecc1c11ac119160e086448fa707044a447cd8382237a37ac6f502b51f260e08d208f8f07046b947c5838222a23e1c1c111551cee0e0873a808f070402347bf83821f7a379c1c10de51c9e393815a8f471fc40ad43dd83820f723cfc1c11d211e560e08dea8af715ec0ad45578aae056a171c2e302b51e4e49e815a8f230704675475f83823e023aec1c11e851d6e73c815a8eb3070477b475783823bba3a8c1c11d250c460e083108e9f07046ac474d8382355a0bcc1c102f11d2e0e08d848b5b16b40ad41f183e2056a0b5c16b02b51d1e0e08d7c83df07bc0ad41ed83da056a0f5c1eb02b506d60da815a836706cc0ad45ab8b56056a2d9c5b302b516fe0e085be837f07040df41fb83f6056a0fac1f502b516d62da815a82db05b40ad45b18b62056a0f9c1f302b516e60e085b8836f06dc0ad473791de053c4d142c1858217a2397c3dd04211b8e1ba8024898b054436943f783be2d121c5c31504762e140e88ac4871308ec5614315862a2c140e28af0862b07740e88c1c80572b2c5608a4f00562b320f3c1e7062a07740ef8b3b1692106c5674275943209d47ba86e3038e2e2420d8c38862b13140f4891c84eb) (q (ReplayFast.packedGroup 6 0x104420b8451088e00ec070896d06c21d842b485230e8e02b41e7c4c50713278451180b313850c5618a818f07fa0ffc24c848b07520e24280832c87130e2428b89668717259c1c4c38913ae07144e8438983a2071c50b432d8a2e1b4c27c431582be127424c848b075202140f685ad1e2200ec24e8f11082a104420b8451088e200407085671a19063e24c848b07450496092818f054e02b42c485bf09da14a42ed840a84eb16ec372418f824a02b42c485bf0a5214945fb851d0b1905e620880ad0fbe0ed44534125824a07cc13a80ad0ea2377c0bc832d062a063c1c480ad065a09d409281f30ea2377c0bc81dd07150cb60c7812503e609d405687511bbe05e45798c31046a196a0c7c12503e609d405687511bbe05e4196818f0ca6071411a8ac8831f0cb409281f304ea02b43a88ddf02f20e2c5834179815a05e40c7874a865b049405681f304ea1d446ef81d1038e31b416d8aaf02f22832083c02f0c46187c30a832d079e07742b28c3d020e31021e7c02f184a309c0838c2a865b00bc0e881c70aca31a40838c6484eb02b40928225024a02b450c81f30f8a1b7413a891701220c6e124821d849e2b22092c0ad054e13cc092852913e6011c3a3800f045a073628a8b87094e18ac0e3812d846a316a092c0ad065a08c40928127025a095c2a4412d849e2dc2092c0ad024a071c0e684f3054e08c40968bc519ca093c5b9412d815a04940e3821d024e20e2092c1cd015a11f427982a7139212bc096812519ca0bdc18d83ce895f2b5c056832d157e093c3a441cd815a13cc15381cd038612bc19688ed04ae2c52257c9d108fa04b40928ce505ee2f1418d8241162911f623e84af039a070c4e9465b9712071c5c944fd979a071c0ee8c3885bf13f416f4653862a2c62315c5150be31fb42e5c235164117262e48afe88432bec2108b2a8b932c4c0e28b2e8b8314cc27e8b088b7727440eb89c88b2702b45fb858d8cea2f622bacc6303c62f5a1c1c93b018e1bba083c383020d15c60eb8adc8acb30ec38a8c6289fb07740e28af48327064c2a544c185ba07ca25fc5890b71120e37984a488ef162429485be8843071458742f398da0bcc58b44018f8e1d5c31343fb8c4205ea1e1c89b0f5221e21d5c5890b75041e2ff8106858f0e4c2e74299858e0a62159c01b056503060b180c082ff05fc056437f815a1d6a0f8c63f03e1056e3ee81ea813b02740ad43798fd607d21bbc79501090cb63e1808486371cec04241f39d3207ca18bc1650c720dba183c0bf098107ee0e4831683cb1a7438d417b83ca07ea04bc183012e2bf437a816d03f101260a68048812f13dc27585c88093025c2008371096a018437b83a3009222c474c409782a2025c0a98864812f0c1c0a8817b02a6230c04b8f9b113622b408a855705860c6c03084b5025d0c6e0a881530546193408a84b500c2033421088c508de0af40f28bf70b5e3e720bdc17b02a2054c466430782a2054c465426780ca382c012422583ee1e4474c417b99c6113420086c30f3612d4750806104ce05ec11283070ffa00f46ef8d08860f0e640f2422588021b0c6718477044a38fc05f85e30c561984316417b880212d475086c30f36338c2268d7702f60e8a133c5b3044e35dc0fd42278b660e92112c15310f107c614688a6833b2b4405b8b9a82ef012c00f40b1833a000427e80b114c903a60b581fa81a7067437080b109062992024c0610092172c1fd85e5078a0c941e1848d094205440bb80d30aea1b1c1bc85930646116422d80e90e9a0dfc44d40e982c603a41d5419d844e07c20bbcdff025d03a644d87211e9e05ac112802481a717941fd80490aea1b1c06940498bca01240bb84b7060e028419684bf014607fc041819d096e0fec0b180e9037e04541bb865f04ce0c6a1bbc15106ee21f225fc0611b46187c0f2437782a2133c003885c860f12dc1fd81510bca05dc02480a303fe028404184cf02c618a473585890fa60454183837703422174003887c86ef0dc42d7868c865b12dc0a8808300c21c940f281150c3e04bc44f8dfe860f16240a883071c2e149c70c85be860f045425b83fb02a201840978dff09be1e920e0c51d0b7d05de0bb80ad038105de0bb81b50bca0fec0b18377075619ac10181ff060e080c0ff83fb0bca01241df848d097e0fec030832d03f5136e05a8a90897f05dc02481ff033d0dde191837687571bd41b785650c510dde2af8e1a865b187c1d584e284cf0c8c2b84177815a034e0a88878809307fc10180830bca0fec030804907c218ac31486c704ce0efc24684a101a625e40bb40d38bca0fec050820303fe1634024808307c218ac31486c701a606d40b1816b0abe007c1b781c1044a097a133c45908b6099c0e0c1511135034e1fd85e5010601241f0862b0d8e18a40ff820303821d741bb808307c20cb425f865b096e020c1f08c9901a61d7a1f0c7d303d901261fd85e50b1a020c0d881bd009216fc1fd85e50c56136c0d885e507f618a43ae862b0d8e020c02481bd0b1a080c03081630b8230fc402857f01a7018401d803f113a079c7cb891701a602442e383e112f5171e5a081df161917061fd81150d191636294881e8aff1d1c061881e8093058c32f84b519320dc422883230a520e8c024803f0b8115d61e283c3089638d227ec48315b60002023c8b10ea2) (ReplayFast.packedGroup 6 0x9dc0fa82030f6e02f448f806904ce3c32110cf0b097602fc35e8221007e225c2b4830b01d61b8a0b4c2dd00c2055416e808f00c21b346e586d30c320b54556412d8406034a047c12701e20b74030812d011e1b4c31280b702d1089e093851f0a4603c43c7413581e204d40238485011e073409681e107be076e30f8516826b0b7409a861f0ee5067608a84bd0e2104d616e80f100c20b9c09c84d88057095c127802b16e503c616e8061082603c409a827d04f21b4c31286190c3e0ce439f800f0afe0de209ac2ad01e31b6c0ed8f991f0a01843698413026a15a436d81db1f3218940a480f11aee089c060c23f018104d6209801100c21b4c07881350db21bf2078c1270c4a021400886db03ea0964078819d0501076e41d8413002201843698619010a076c169889a83b718640a280f103b60de409ac5230d0e04d2078c619058e1aa434286ad045207fc07842c78406076a142c8db004e21a20cec24d04960672140cae501562d4212bc25707d109de6a181f48487192436041db8d8219fc3bb41c387be023c0f0812c811f023c3f64169904a093c11b8ba2822f12f41d440c995aa045c2878b4b03be2ccc0238b4f01921d1c27786bf046e2c8a08bc1e103ba071c6638c4f008e33fc08b803b0cfa10b208bc1e103ba331c0238cff038e313c3a384ef0d7e08dc65040c9807619f440840c18c1e2424483890d08c6243a004c06102d200240e181690012030416e81270702076c39640c1822e00240b48061019218e4120839305ba1fac6aa827d0c861d3427684bd01820e9c32e81f10f6a3b32120c2ad04fa1faa0e1c6d30ccd045e08b800902d229043f581270385045e093800902d2045c3f581c3801209f448d82ac822f00641768be7048600ae7bd81e116f900260b48009072600ac08b412d971a093c096402b9162011c093802b038610741278aef170906f622682bc822f05a4004811705ba143c58b411780120e4c45881690055023e12785ca80570a9c09588328013011c0b48061055a0454093812b046209ec13e8285022e13e40de84cb0b0e1294142827d1162011c05f81bb0be2324c10085f306f60df41d2852311620024015824104862c72004c8b1017e01844578037081200240478154848300ac5f4824316362ba44598a52837b01843678810822f0ab40b48127008e08c413e824103c2045c62d82351735045e156812702d208c412081e104fa09ec03081170402161c3678758822f090408b85cf055a05a40938047025622c4118827b04fa1f1c3d5835d0d7a06f41428115074a120432980bf00c20554204847909e619042b34117855a05a40938047025622c41188115050a09040f081bb04fa02fc0308277115e00dc1ae8009058e0e942408155011e1022004c117001109de13b82430ad629c213bcc5518162a144598c5684830ab40b48127008e08c413e83de8463011c0f7841d04620904127846c8483011c0f7841d03aa093c5c24231808e07bc20e824f158907be02381c303de2bbc0e4824f169107be02381c31786093c56141c3838e0784315416980c214041568169022a04ac28b882b03860cb417b41c389961b3c50941698b7a0ab408a812702560ddc1c88169046209dc3e687f30a4e200c0f7828101ce070c120877317bd090612b88ec8387049c12081d90386095c5614241824e1cbc05b8abf15ba2b8420d860b133907be11881ef178a0904121844082d30ab4093811502560ddc3b9827d02d10e461568061099611f4367827d13e10dde2de83910a4a0ddc3f9858908f9194e0a4889a8c57313412781271715186e338854b08b6253a1e8c5250c92132c3ca87df05960f42274c4e90d710e4624c869912820e4213bc96704ee070c0e389c88bb7161434745cd849208dc62941f982be058c0fc45758aea2c322ddc2b50fee00922cfc0610b3d165601389128b1b377c557455d856a24622a4c2cb0f9514de2e689888a2b377c6bf43838706220a289c913004e2692133c02504ce1604239830e89e711747a244a784fa0ab2223c92911f6042c490442d9942090c5df441380c21b3213ac2750dca07740f189f6879f12742c085d484cb104420b8bb880db09940b883cf0822099436e806d11620214209406d80da0f3c13284110dba104e20989910345104e24c848b09e501b61e78265007e104436e815f093a105420b84130b5a159c0d1806d01c23c42209c45108a60e2c25385170826152c30a842c879f09941e788b101590f3e20882650dba11442238199032e0d8c1ff83cf0822099436e8451088e06640cb836307fa00fc0af849d082e055437f889a89e70d3c1d344af84922922253c2650e9e0e2c2b08412862b0c544eb89db03be274218ac315133e285a18ac1dd03d2287a132c4a704ca00dc18a879f01860d762a48515138e093c4ee4315894e0cac20a841709160c544c0808503d6259c171822d095e13e42798513070e14da18ac48b093a129c0974265888e11441b084a7062a12742298455091604bc1ae87c70fc615a4698839311360994481454993de093c522451583c227ac1278a2089f3271c4ee824313a913ce4f78a45048628a2257ca3f13da090c513435d82be111c228836106ba148c245849d094e04bc04281eb09e60b8c05684af079e21e2279c61b0aba1652257c455033234c4481889a894f))) (q (q (ReplayFast.packedGroup 6 0x5c401b88cf00321af404781270186032c08580bd0c0e0e1c64780311739042e0478cfb049e2eea065c079018615e403d8037005a06a42848171003202b406540c3806e0064093802d119e02140478cff049e2efa03cc007011e00dc01688cf18a2049c1278b8e805b001c047802d024e2e3c127823518a2201461a402d832e00dc00c80850d7a023c085802d190a304464585350af204f4285807904fd00660618018805b17dc0cb808f0216304435e8c850a6a01ec0308085191600ac285802d0c0a2d6463f83bd1d6610241be832b069e0b8463b410b8d7a023c0e38085021617dc01581470c0e182c6768085011e01840548b6d024e0ef45df8ecd049e08d467f8dc91941051e2fb81c7010a01ec047806119ee235c3048d7119ce02a45b583bd0812191c1a782208217051c0e380850d7a023c085815d19ed07563bd81a7835e35d20c4c7130e1635d20aec5350f41042e0e3810a828f071c042807b032e1af40478c191836181c2858579027a353c03cc57903aa0df41c28d791e3e0cac6738079182d04f60ea808f02ba31dc085c8d71ae21c5c10d40cb806e21e446780ff017a00bc1c38d6b0b4d02f60478cdf049e2eca020c08f049e2b4a00cc007011e032464582bf162d002632484e8800f00240d8801900c2002405680070a25006600480ad000e05244654007803202f4003804100120214056808f053612ac065894708d6193408586970f721dac2688ee309a625844b183c90bd9042e33c8dc31cfd032e7528006803302f40038019001202140568061106e26a44b5846b1c2a12ac3dc876b09a60f2450583a505f60cda05ec0070032002404280ad011e19647c28cff017a26a4752896a817b323c2fe8d01040e0c12003c009015a01844638009015a01844a889690082069c047829b02920e34487800702161f844d384bd0cde1fd435d82070d0a20fc32c83048083010400481eb0cb2011a020c08f040a010474d8127001212ec0f5808f0f761ae434282290ee9010600480ad04ce07ac05e402b84b233e467b85fd1909006600481eb017a032c0158009036a06cc0f58085015a069c047829b0c4e3aac317820704022aa40cf8659088e12ec05f810f028e0eb400c8127089e01041db40cb801207ac023c08f0a0900ae00481eb010a023c10280bd0c4d0066266810f00310026093802b008e023c3ba8009094d00ae0048277055900260048125017e023c28085af058200ac00482a70fa60034327858903e22aa416c402b8012049428082a70fa6003432784bd0b12023c09e802b1282140c043402b80120a9c3e9800d0c9e049425e8589011e0624281828280331f3c0a3400980320a9c32c893f082212ec0df801b1aba00ac04383b5001100ae02389be8033049c065802b003109de093827904ee07ac458827d011e04ac219880d0192030c01b8f8501662aca13cc27d011e204213bc08f04fa10d2133c27b024e021404782050c4e07ac25d826705ae021404786271c9a167c1e9887884cf023c16783f50b3d09663b68c8b0bf2181c646425798c630a46344087837e2aa43a6808684830324179423f83ba2d1a118cc7703ba2cf2113cb4b0c0e2d1a110ccdd0c0e336a0f7c20700fd076e3a6848283a731ac0f08b308387077452d41a583be07a45284179984a074c631416983be074c5c2405b82d2016a0b7cb8b038a2e620adcc67197a1804661405b80b6056c644416980b6077c0e28c4c82b7074c6164139984a0744586413588422c045e94123830a3cfc0d141078c3e185470682b8820b14cc16f85c081fb02b40768125020a023c458879102461cc408380fd1e21041e056808f14320c6c08384fc824703b405680c3001e1e44047822d04560adc2c680ad018600dc3ab81db0de104163a886391d0222c427840ed811e03b40f9817b0b1214946d783168207203c14240ed898203b409280ad011e040c14686f30c7e33942eb41038206023c063893a820702b407680fd0206049425e814f011e052c13a89ff025e12040738e8f1b820384052803501a5040e07684c10b12041404780ad024a040c2c94105815a03f42c48125097210440478399073627fc252828d0c7e05e432241038b8a1f6207ec4a3092e1274248828b0fbd03b6047817a8197011c0e181350461023e16e808e818306cc34040bb88a2105440e408f80c2023c36640958e322622047c7730786023c03089a502921652047c14905e2023c04a802711fd02560308950811f04ac09380610d9a023c32c89ab0d0a1eda047c1490256049c09180cb055a021403086cd0cde132c369808f012a02ec2f1862881773e640308467024e02ec3c783c901da2064060810301fa0d1c0b7819f063103060768061053604140d28461071e249204acf99029204ac093812301960ab4042806108ce1b34369808f0bc618a404a80bb855a018439383f9018102561e481eb1f320214030829b05a2360c797841f02e2126c04a857d0a6e13fc2028ec50fde1ebc3dc83130e8a1dac05d84c31061032e03086cd0da6004421d82990c2a0f4c13e80cb048219640f7841c826b09f40ad40f1840e208a05ec1270179032e1e98f84817b023c34d86db0eea023e091808f026a19640b48f0b01ba018416e86cd1b961b4c30c8aad0c4a132c25d8139044e205c4b7808501e202fc25280cb0442) (ReplayFast.packedGroup 6 0x1c13a42bb800e159215cc00707150ade00383828563001c4ae42ad800e35fa153c0070a910a7600383fa81d3001c0744225800e089204bc007012d0a6e0038e988533001c7884297800e1dc214ac0070fe10a4e00382e8851f001c3a0428d800e0ac2145c0070e4906e600381b88513001c4054285800e2022141c0070a590a0600387f884ff001c308427d800e1ba213dc00709cd09e600382fc823b001c08e4277800e30fa139c0070fcd099e003827284b3001c14441f7800e07da128c0070599093e0038bf0849b001c375424b800e377a120c0070f2508ee0038cd68263001c0984239800e3dca11bc00713fd08d60038c488467001c1bf4229800e2f62113c0071c5108860038ece843b001c309421b800e2baa0fdc007165507d60038b2683e7001c54b41eb800e31820f3c007196d075e0038c6883a7001c54f41cd800e32fa0e5c007165d07260038cca8383001c5f741bf800e29da097c007025d06a6003829482ff001c149417b800e32ca0b7c007153505a60038c6482b7001c606414f800e318a0a5c0071651051e0038a54824b001c53e4105800e2c1a081c007150d03f6003829681c7001c14740cd800e2a02056c007166502860038cba8127001c6604091800e2a82042c007199900c60038c6c803f001c6544005800e02b4002811501c609040a782db012204a407e8751003e00c402dc1dd03c2008a018c0070b9a1ffc042401f800e02b4002805b022a038c120814f05b6024409480fd0f9222c40a58741187e007c3d583a9019a024c05083c911b6130c3b2873d15061ecc48b803112b5028600380ad000a016c08a80e30482053c16d8091025203f43e48d7f092a06a4458814b0e8230fc00f87ab1d1e0ea4188852309de13ac0d580070d92236c33981031eb202340504093800e02b4002811501c6090416d80910ea2016c0a7812901fa28cc3e4803b1162052c3a08c3f003e1eac7478dc10752112c04981ab0d92236c2bf8e25040e028615d85d30dd1024e0a5814f015a001c36488db08f624dc1ab80a501260a8c2e9895a803f001c09483a90ea200ec12082bd01b2204c22586c9020606ac30e8405078e028400f40fd862213bc3e4803b1a0a031c0708a93057902460038115116204bc28a84bd097637240f38917012203f4123824915a103f6003821d0109038e00380ad024a1e44788405b800e02b41d981f701fa0b6c4734005800e02b4071816900f222c4002814b00060b6c02d81250f2203f40b784bd0e1e0414311814702b6073202dc16900b505be00380ad024a1e442eb87d280f3001c056807917e505a6151829d12e503b600383b281c710bc071405b800e016a03cc0ad01da01e4016405b804605ec0bf87470f3e13bc276805b19ca093c003816900462e240e48b9282d305a40b7419983321d3a0dec1a5151d06ae0d58007037a208459441bd83d2171a0d5c02318f607745a041a9800e0c520c4c00716560784174417f82f61e7c00380850b9a08dc0f08b1882f7001c006800f007607dc0df84fb045a28340f086b680f3001c09880790ddd05760038d4082b702b44158585104e0b6c36081bd0f7d051e3d5888e827b001c08d82c9052904ae1ba8dfa824f001c0f94003800e000a08fc113084d0436003810d112a2eaa086c10d16f208ec5f1410d84a208e2085c32708be01642a540f7800e098478840cb800e072c2c481c10187001c5f985b2817b1a1469640bb8c661b32011c007017a330c0118007017502f60038c67017a32d405b8b2c817b001c63380bd153a02cc59640bd800e07dc00380c3017a304a061c007165a319c05481ff16bd02f60038b2d18ce02f40548b5e817b001c01680bd130606bc38b8c67006e170c025821b02b6066c7a040bd800e00b43ae8cbd017a19d466240bd805a00dc3cf40bb96be319c0548b2c810f0cac6a84085800e074c6624071800e01c477c4079800e14943a881f313fe09d42c485bf00f2021c042859902fe02ec14380070b32219c31b8d7e8177001c3a88079010a2fcc00380fd05b636b2042c007010e1d440f985890a4a16fc13a89ff023e12f4042408f800e2fca043c0070ea207cc2c487950a4a16fc03c842b08522fcc003862301fa05fc1d140858b1214943ef8087158e18ca03cc0070ea207cc5f98275023e162429285bf097a1e5402486570d9a18dc1e84071800e15d40eb81dd15bd018605f836e808f13dc373404188a602ea018c2a30b4611fc1d8402d800e05ea008c241000f049c018802d000e023c2b18805011e15b40208007011e004453a40418166023c5ce823518b900b6003808f005a093c0938a74805b049c020808f049e02cc5ce401986561eb2008c007011e08d454a4007808e00b4003808f13be278c5818011006e1af458b8019168e02145a5822700c22bb40cb88cf169e010407f887880c3142c2bc853503121c340fd8ea3035614441b5810d0b4a12c42434011805a023c0038ae7049a092c1198b4f15a62c8c0638d5d1da603dc0084047805a001c04780ad008e2b9c1e6824d04662d3c7698958808f02b401b80188063001c0478663006100b6016808f07ce011c03c8639024e018400881491aba005400780710cb211c43b74061815a01840aa812b13561962023c02d008d01e6047802d000e198a018c08503e900b603c807b005a)) (q (ReplayFast.packedGroup 6 0x8601082b283d7122c0f5432b86561022184c32b06110c3e195830e86ab0cac2b942f186c60bc21a9c35b05e10c0618082f086a30fc4178434f87f20bc21a6c34d05e10d2e1a782f085f70bec178434986a20bc21a3c34705e10d161a282f086870d0c178434186820bc219ac56905e10cc62b082f085ff0bfc178430386060bc2193c34905e10c8e1aa82f086430d64178431f86960bc2176c35705e10b661a982f080cb0194178406b80d60bc215dc47105e10ab619082f085370c7c178418182c2060214bc15107f50a4e013832684ff0c8c2a9424d81fe0872122c1b101f9070e0e18ab0847f127c2508089035108d62fb838a8437100c17840af87fa0bc2055c0af14ae02ac53540af815e02d455c41f596c62cd40538aa2838b125c09740c18182087209cc2bb027207740e28af883d7126403683a083b307fc03f414786be0bc40ec81eb028e2a2a0f5c32f066a2a220ecc35f04360bc20eac815053507060e081d50ae22c2a0e0c1f5038207640f54231806a07f402782ad018e09320f4c02304620ccc0f4421b98f22a341988c728413321411f809283d32a440ee8a5e834b069401141df873636c20e1cce70666336202dc1df03d2016c0f541bd8526016c1fb81fa834b06f40d281c283d3077c02d81e918e9077e5858b3b03be07d20f9cb3914b22cfc1af843282f305e411a41e59a320bc20f1c1b5024d078616c821283af133c1f441d583ba078c5ea41d3811e11dc00841cb85ce02420e3ca9518ba02cc59141bf848a091c5c040bd8bd202f42f1836f0c920c8c68485e1093e08240f2862102b106be23c82f0834f106c14f800483130ce421f418183fa1ca20b4c21d06221a020a7c51701d9051e638833318f1040e1358ce4819b126c24a84a30fe503261b082f08047008c17380c9019a04140a784e105d90336082816909c209ec0fb81ff02060e2a064c105019a051c06484e1060905a6173802281930324018414784f603340fb802305ce07fc081c1050c4a0112066c5bd0046041431182e6804704140818147031207640e38023037e033423b8517029f0e6c3108623029d056e1ff82f0829f0ffc14b82f082971aac19b4125820610d40b44045820a188c011861d079217dc016814f024a052c0c081d70e6a01140ad4181808a02cc0e584e102b7060434f83188297040c0b781d30a1614d40a5803f02b609fc19581d51e61056e2bb85350a1617dc1be815b0b4d052e29a814b02b7069c3c1414f820a188c011861d029e0bc40ad8189820607840a3415b8c46008c0c4833302b602cc13a81f482b709d40f5414f8046062428585f7065609d409285350ab61dec3be81af0f0a351c0a5c10303e6051c2ec81d2824b04940ad80b304350416233814b029e02d4082414b817202cc0a5446782061b8405b814688c7179c1e342698d8209a420544538c460cda228cf030671111e0a8831288831abc18c43ab8c3e14741d5443b8c920c6221ac33303d50b061af82c105e110ce19982f0886310445b2442f805a329c093406780ce0bc218ec31d05e10f4e063873f07a510b619b8002885702ec2d9442988ea0bc2213c78705e110861038126883f16cc19c441d9886107405580b716b110764288b68800b0014289441b800a119a209c0050989102e0028828880b001443b43fb800a23221fac00511350fa60028a1080fb001403e43e7800a25fa1efc005131d0f760028f8487a700144a243d1800a3cda1e6c005105d0f0e0028924876f001440343b5800a25521d9c00512110ec6002894a872700144c44391800a242a1c7c00513250e3600288c4871700143694387800a265a1c2c00513190e0e00288fa87030014493437f800a23021bdc005118d0dde00288cc86d70014456435d800a25a219cc0050d950cde00286d0865b00144874327800a244218dc00511fd0bde002890c85d3001448942d7800a245214dc00505ad01660268059034508de0a6800502a201243c541538cb21d4a05dc0bb0922127424b84a304ea22c409381150fbd02ee458800504ea0bdc05f86150b52149c0a98049046e0a6c05d82e90d9a061c35683dc85ef22c4047428b96b202ac63f4275916200b20a9c74f02a60e6c01641538e9e054c11bc237005a09d415241538e9e095429380490516001409381bb003602fc12a849b092a123c17b8049011e185436680bb0d0a1ab41ee8191045e054a065c61f01950a2e174828a86330014366406d882201b46bb4315800a232a189c00510f10c460d981f686170d7c1784305800a1b4c07680110a2e023a165c1ff024d047634486d9059606c408e42fd86e2379c17842f387da1c8a178c00505e2052445f42f1800a241c179802705e10bce0028151117d0bc6002897c85db0014369800285d3001434486cd011d064e193819285cf00c405980ac85bf003c6ae877485bb06cc09342db849210c20aac00502a9026604c81b31a5104de25d80bf1dba193c2ea8025026e084a16cc61703ed0256002871f01290a0e0d8828285a7001448f42d1817e004c0068e8f04390b36250812e80f3036c06a809d056a1fdc3254005800a01e2163c5f5087d054e2d78657081500160a9800483a307446154257872e1d340fb4007800e095a160c0070a350afe003870e82f3001c0bc42bd800e172209ac007026907e600381f884eb) (ReplayFast.packedGroup 6 0x2640b1815d00fe05ec0c0803504da11141ae81d3036d0266087812902c6053409f8089003e03cc22e845b08aa113c0a484cd013200d445184450366059401683ab0b7a20f4311840c82cb00d40a4801f01e601bc451814d032e066c4588217081a1874182409981a6353420386230c4a00b4064803b11620264222413f803e03d40628455099a04fc0b2814d0282071c077803b006a05fc03f41c7825608bc08f413f803e117422d8455089e04fc0ca81410006024403f817b030200d4136844503760d720c0c9e9166d05ee5ad8c5d01522c8a048c09107ed04fe00f845d08b6115422784cd020e053409f817b007a1114095811f0b220a5c05d83370d5632540e1802d0f9214bc0c041c38a4e16e20bdc14d097a070c496817b0d45070e083813f029a007c077803b006a05fe01680d302f7188c1c5410b82be0bbc1bc41078282007a071c00702f618040f3401f803e041c071401f8ef200a40258149006a228c40d801f029a0cd41c541078ef200a40a480351036065c16540e38292038c06f84d504be0fd2071c7790052052401a819f1035011e0448ec903ed00a60238028812f02fc094808103620a0c3458097044d011e0a4814d003e043c219804707a60c62023c3ff02fd00a600f814d0ef204141c586250c46109c022401f8006007c01a8389021e1de4094801f001a003c01d80350052011c06f84cd01c6041c1dc888d0215041e08382530cb205f65a78ab3016a33c2083cae714f602d460040e3803e034601d81268187070c1854047899a030c0018047015a129411684fb0fb5030e45081cb015b035c1ae409183ba23da014c01f006a00ec0a68779021e00a4093404786ba20640234029832a1334016808f018616d414980030146081c0d881ff0bd20d7406b817d03e22064073802907b60fbc1c7401f803e05243bc809106ba0654056820b01c502b60d880110f22023a048c19501a2071c103820b0392027c1738031015a024408388a30642056c11e8092838f0654105826681a306540e380d1188e09c41058c9681a3081c669809f11ba034463788a30642056c11e8cd0838f06541368239040e082c5918ca3013e071c62e88a3016e041c190815b193a08f63008292847309b41378195186a082e063872a832b05940b1823b06ba099c0ca81dd84de09b461a419582ca058c11d835d11ee099a00fc7790146007a023ca2f04da28f200fc779008e007c04a418d966e2fec6698eb919a1062e26d8b1681af237413681c6812b04fc395401f81be04a40a68779099a105c0638095020e3534085835d0316237464b801f06420f5c1768271047a117c6238cd501ae2b8a0c5c4cd021e053400d84170ef2042c0c5835d012a041c6a6818d036a081c7538195038e09b40e5419586420f5c176862711d616c4381830c831b099c136865907ba32920c5c1db01d9042e07181d30511041e08380d0815b02b405b8030820f2d0c0508c7f19360774136828906b9011e0a6840705ca02846678047020e031c64d826d06ba0a242de81aa808f05940b1823b008d041e395877881bf043c06c80df017e1bea023c23906b900be0f5802f085600ca021c58101a500ce017842505f6011c06e80d9082207ac01983d107160ce40a6866d02420d5c35586890d5a3454021835503160fd2021c10b0086186c1fa40438a8e064407c4033805e0bec023829307da33c412480a0805f011c06f84b9083207ac05f837d09661a8c69a86810576010c019810713b2177c149838b07da339c60b8b4319b21554794802f05f1041e27b818d032a082c15b4033817e1a8c34084b9008e34d415d844d096610640f584f509d60df408382930b720e2c19886bd07da00cc60041078a7214fc27b81070b66030c2af840086630a4c1c583ed16cd00a66788c17156233bc0148c00808f011c0f5cdaf074a00b422483a1017e0cc427588b103d605ac1878f990ade25941fa829909260dd421286771d0d112601688b1074205ac0f584eb097a15bc1d3829909260dd423f83fd0a8a15042a18489084a11f426a844907e9122605f88e508be1114243c0fb02a911fe1fe847f0bde0ce2242c42908de0c3a241c3a50026006c1ba895f060d11fe23f855f07430e841d2447f8bbe0ff223ec1af08e60c3a14dc29b0662032223bc06b08ed11ee298835c88f308dc149428985920a2223bc065004911d60d8835c86b7028c1ad4471882e126424e8755004911b61028378878303ac1e041f58a5e0c3a055c0ab03e9119e14d82f083870fb40e1443585460e1a219c35d08630a7c18a442783fe07da20dc02b0c4e0a4a206c44f08b60d4a204c2f10616068415d86dc88070ab417843ff8d120c621c0c29f07010ff6206862905250fde071835c838b12240e242cd891a0b321b5c0af084d0d6e1b8835a86bb0dac1fb815106b90fee024829280d301a403184bd04990fe606e836087ef0dac267814908350fc614c83e9821e05521e7c5e505250f262d9829287830ab422f43bb89161274097427b84f6041402b83bb01490e860b8802c86c70a6c1a94361897604ba1afc0ef004a0ab471840298a3200a212ec25d0c7a08aa14bc37501310a4e149814907f50a4e14b82930e6d0d6e18e83c0820f005c0834359892e0f3a1abc4c7086103c60b180f0856724cc01840cd891e0332095c4bd0255)))) (q (q (ReplayFast.packedGroup 6 0x4bc0dc8781053a049c05f810f0b56188c03f80bd040607fc46e81a10809037e00f815481b300a414040c1811600a414085d0813304bc03c8154812b27844e180a713cd022e03685270736138403984b7007a0b8c0148073061211bc01e82df1ac901b6014802c80b3038c003860b0c060732026c5dd007f10fc14940298a5e00fc00e807302e200a4026806d066a0d341c582931e3201645218a250c06291a036c04d00520074791815f007e14bc44086dd02f605c4036808b005e030478c87d7042608540c281830baa08ac11984e481170134014801d1e46057c01f852f11021b74017807302f605c404480d90baa087401280950116127c06f8f1f0131037e15d80b1032e04dc30a841c812b02540aa40d9830a010c0f080c18e56055204cc62302aa019e0bf807e80b314bc01f80730dba22040b8806d066a222c272812110f5013600e814d02f6075a021c2ad00ce0614204402f802a036410e40298052007436e852f007e01cc15d888102f605c40af81f7005e004c00a82ad009a0a4c021809901620bd4270802b0402016402e4099898e0a4c00e86dd0a5e00fc03982bb00da057c38e81b50122055c04c404380260054021404d866a0bc410d8043825205540bf835e805f07dc00e86dd0a5e00fc440815f018100a600e86dd0a5e00fc039888102e2057c0338168803b05ec0b8803f0a5e00740178299021e00a40338051009a05541878d3d0d22364a014c02900860e6c0584043805e0a64087817b02aa00a414c84a112ca00ce270807e805300bc14c810f038a00a400e852f007e22040bd806d02be0554242871d00660c3c3488d64806702bc1b5856f0b5a0242017c121003a05ec6e082fb084a00a4009852f007e2204036815f011200bc0a680ef01be0514019839506561294192836d027e117a019c029052600740bd8dc105f60fb4212852f007e2204036815f00660dc41b9839903d6010c149843b0c9233b469b8f09088633ba019c15f01621604019814a805f00a400e817b1b82022409084250a5e00fc440806d02be055408f84e3005e05dc0be814b0e3a02c20bec029003a14bc036815f06e6024438e80d282ef138c0af80cf02960dcc048414b92ca068c252411f82f605540448121003a37042128029052614bc01f888102e201b40af839b072a1384252811f0336033c015813f8c76052a08fc15f03ee164403f871d0c7619240d888a6805300740bd811f1b8200a417d411f80920fc2014c52f007e0c3c2d981f70092007400a817b005205dc0bf8154805316cc0b8801d02f610940fb8049002614bc01f888100da057c090802903360144026808902aa117c09f806106e60e5421d862e80c3117c25282870d6601da014c049007e057c058815500fe03bc01482d507cd007601f852f1102057c10e8061061e1a040bd817d1146120c0f6811f0b5a05fc0aa84c7020a00bc00e843282ff05040c4417d82be00fc2978881043a0184187868107360c420a9c2d5066d018601f852f1102057c10e817b05f61f440be8061015e0d2c0aa838b031201fa030c17b011200fc297888102be087417d87d102f617540be80610b5a054c26a82d100da05fc15241a38c761c1a0bfc03f0a5e057c0bf80b083130514014417f85f6220432c8189090a05341b5817f014a0ce41a18c931a0506261c5816482ff0a4c23382f10c660c7419c82c682a70a4c0b8852f00da057c0cd82d9068a0224152845f0c76052c3248188811313340444061807e14bc44082fb02f60b44030825502a60fd20bec17b05f61354297803f110205c40af80490b66056c19a81f70c5e0ff403082550b1e10ec36b864082f700fc297815f110205ec0be85b302fe175410e83f901aa0c3c0ad830682ff057c0b8817d00d205ec0a8852f007e11f4036801301d605fc18780dd1f3205242bd81c50d22117c0d3827a82ff056c19a840282fb14bc01f888108fa01b40be417b8a5e00fc440847d00da05ec0bec6dd00e603747cc815f038a087434883c082f714bc01f888108fa05c40af806902f60c3c06e843d043905ee0af817100d20bec209807f02ca0e6c1a681f703fe068a0b2c65907ba05f2030c1eb074e0dcc030414b8b1615041b7412987d204ba068c33b086e0cfa04cc2070055024632483388113131c0aa40778c76229a00fc01f08b602240a6807706ba041c04c809104a209dc51883368123026408381290122058c0a68089003e03d4062845b08aa13341178d4301de00ec1c581650059026603b835d0122058c00f845d08b6115422780990376111204cc107006a01fa03bc0890146007c07a80d104d601dc04c40d18112007c22d84550252026c048814d08ba113c0b184cd005a00ec22287050232350c30e814a813702440b18089003e03cc22d81490146026c068807f02cb185431183c481a300d4451834f0e09026e00f80890122028c0b1814d0a2e103c19b808f00fe06cc01a80ee813305740bd826d03010246044801f017e026c06880ee8113022409f801f08ba116c22a844f021e133405f8127007611140488141024e07dc2948bdb09c90246044812703ee00ec05f813f003e03d422e845b08aa113c0a484cd0282167411f8077013202440ae409986ba188c218827c8113007c0a0813f0112007c07a80c508ba116c22a844f021e133409484a5045e) (q (ReplayFast.packedGroup 6 0x3c02d832b06e20ea40aa810f0532007c0a2806708a61ab435880e480cf055408780670531016e009800f0b6603dc2ab805b02aa03fc04f81a70395027e009800f0b6603dc0aa84bd125a02fc32580ff0afa18942d083190db20b4a02dc013001e16cc07b802d007607dc25e892d04c2052400f80f1028a0b5402d831900fd016e2d9802d00ea066c0604013897a004c05580bd025e031404f80bb0752016c12b80ff02aa0b2400f409f818a004c01684bd017a04bc01d80ab00220cdc1958371081e0ea404f81f4818b02ac0ad8304817b004c01681f7097a12840898115035a1d7a055c01309c20042009c0130156138400983048157053c0474013873602fc024815b0c4616bc310808f01da08240f48175006e01a445181550026012c03687d280b7069402d8011066618940de40a18b66018a049c7d903860c2a045c1d1057901ce0388517027100c601880930c160282036c2c90236344c1d6406380da0e9202bc3671909014e0d38002809f01c40e0832f0451011e13a83a4808b0a7c17440438c3e171405d806c8083005c01c80cf061d00fe25e85ad067900f62c088a2805f18b401f4019809e0104108800f005e273401481e3003206cc01e80430c92022c12181930d02092a01ec041001e00bc00c89cd0052078c01e824b0486010e021842f0c5a08dc18c4043801e02f41fe403d809e0104007802f07fa00f43d1835d1f4a16cc0628292807b00a40cf402f808a013c020821103661e8c10b89cd001e006401481e3015600f41a18043082212ec17d8301005e00942ae8053008e018c22b853b0dbe015c28381211ac9018e02984111a7a1c7424b809e8087003c1918105068600640558029005a0d740318fa50b66197c0528053008623ac3608029005a3e94007841f02c9010e32486df1dda02440214063801e041400c80ab005200b40e283bb059a0efc052800b0e3a05cc32486df1dda107c021403d805200b4022804f008208440d98217001e006401e830900c616cc29e8f08807b003c00c804f0082085c10881b3008a02ac014802d0f4627340f184bb007a07141258d65025e128402b80a5077e116c22c853d062e09a408640578822014c38e8e870c921b7c603403d8822003c01e868102420374039805300ae027c04485b308be02443cd40ab88960d24026806386120c3c32f8d3a809b11bc2398154808b013c02087a306ba085c4e6800f003200a40f184cd020e043c0a68299028201340318f0d0692011418440638532003c00c83fd13b2022c2db83190c59013614c800f003200a41b08173061200e40168105077616dc02681a1070101360078105005200b474383430c3e1bd422f80438c7a035a020c04f001e00a40f1804305ba010402680ab0822006401c8f0d00e60ff415d83450b6e18b40a680bf08761112026c4bb0822043c01482dd099a003c09380bf0532050c0a2802d01a61a04212839900a20182021c04f0086010601481e3015600a40938163001e006401c8f1511020c3c0b983fd00820b641a285b3009a131c271809106b2117c3e8812e809b0ff401c8019009a024419b835909961ab4152404380c602ac01c84bb00520b74007801903c602fc093802f0362080c012835d01b23c340398043070209f206cc0bf005200b400780190b6605543cd80cf8122033a062c38100b1018e0558039097600a416e800f0032054406e847d017e00bc1fc821d08ee0d64031807308820a141aa804c8157003c014812d024d013e014800f0156013c0fe8126815700e4053c12703fe034a027c0a702c2003c00c80291102049c0ff80ab043a013c06940ab8052049c0ff802d001e006444082dd02c203640c381850d0200942ea84710c960c3c7d280c5073202ac044834505b2052c22f40d98052049c0ff800f015603fc7a540bd883e0132053c2af014e003c014810f003e0a640168127025e07fc25d897101a5029e0538191030e0b4a053c2af02c2003c00c802903c6022c0518183081606c409340a3855e10141b28080811719241ce40198a4e14841fe400f80da003c00c80af0a4e086c05e81b50b6d021e5a98a7b014e2b9a022c4bb021e05fc097400f80320d0418f8029017a06d40d981b101160a0405180450a4e077c7d280870016003c0e280d90282117c07186350ca9038e3c7863d04590366052834f0b6d0116014801906960d3405e80a303fe068410381b106ba106c022838a81830c6420d40a38052006404582810146077c01640a386960c0c016807f0c4610ba045c01905f6022c2038029063e0d2c1a680bd036606c418080d902c60d0407184bb014600bc09782b50daa0302071c01905f6022c203802906960d3405e81b1060203640b1834103fe07f41e381190942027e1fc81548117006417d830105fe02f41a68341069600a42fb81b5036606c406c8163097600b40178623004a022c0ac807f12ea027c1018405031901161c0804481b308040d080d90c2e00b206cc35d080e17cc1c0842c8183358c340805d01e6121a05ec029024d022e0ec8126810f104474683ba8033030406c808b0976021c014802d05c6149c00c408b80520c242d8802c810f021c7cc808a8147128408885ba8117022c06c8d4d018200a401685270c4601cc01c807f01460552043c4bb011603646a680c1005214ac043842300e6) (ReplayFast.packedGroup 6 0x10c03d800301ca014c1e486a3019203b2008c02d0006028401680bb011200cc0478049002101ee00180110141014e06583c880931e4414c402d809214e405a802d00a60fb400180cf09920dc42f5831d1d0601dc03d8033048201f2067c02d016a01240678539000600fc02d4049816a00b40018019074a012409340b5805a11d2051c003005207b41d2402d80a6028c04083ed00060e9417d8f150432000c01681a5016202d41038b110bf62c4a051c0ef03ee147405180a905720ac406e40538006014c10c8a1d143603e4127817902be148c05180a901b903e602980030356020628e80d680a703e402480fa809b051400f4049897a0204019800302be07b400e803b0746063c60486a30926014c02486bd018e02c4012825d02fe1c74080804d09a903ee23a812681f3000c1d2802908ea0de207bc42906a500262fb8008803717dc00d40f38bee160a050c0a10525024e2fb809280e717dc039406d80da0d72021c043052501062fb8040812317dc04840ef8bee042a04bc35d012e0a4a075c23106b903a6122835c81cf17dc78440e588560a4a071c26b03a903362fb80cc81bb06741ae40bb81760a4a06dc35d023a0a4a06cc13d06b9032e065829281af17dc25f40d584d6076a067c2a706b9032613583e0818b17dc41340c1852a0d7205ec5f70c6102be147835c815b0a341ae40ab84c60d72054c5f70fd1028e2fb8730813f17dc3ec409d8bee191204ac5f70a2d02262e28292810f17dc3e640838a9e0d72040c2e306b901f6362835c80f708ec1ae407981020d7203bc22106b901ae3d8835c80cf09ac3a640658c2a0a4a030c5e30525016e2fb85f480a706a41ae404981fa0d72019c11506b900ae111835c802f17dc19b401385860d72007c2c906b9002e16d80848013005c04885808007000c2708013000602bc0a8800b00ea09cc05f83f3029a003402484c70152137400481f7024e16d401b819b114600f409186490a82160a004c003015e0544005807500260fcc0a6800d09ba02a413980bf0092131c004802d01d2066c0b6803d083608142a08a068013004c0d88003015e054400583f3029a003426e80a904e602fc1cb85b5001e00cc2518008801f004c0078003001602bc0a880bf04e60fcc0a6800d015206c425e83a9048200cc0908111094607b4029802b09ee02a426387330ee900ae00180af07e605340a8800b001a01d400980a9098e160413980490bea0ca422f80f90056362a029c07500a619ac1fa40538e0e14ec79c403382a202bc263829901ce137401a803d0c9201da006c04b11460034052400b8006002c223402b84b6039c090813080370294228808c8017000c270800b000605341f9812700fe020c71180a48017000c0248151015e12f4009800f02be138426e800b01ee15ec1dd85b5003605ac10e8293098e00ac784807f0a761c72015c559086604940b780b303f5006e2238002801700ec00184dd015e01242638013001e002c08b84990036148c7848e871b5e3b6c3e8401b801607dc00184e100920a4c0f7802a8017000c0a683f30016005400d80a50066000a005c003098e04840a8801304ca039c2da803b001e0aa4070400380060fc4005805b02b60554044801f028601f403082ed068e0194054805b00a6000c1f881550112048400f814300fa0184176834705aa117c0fb80e70c7602f42ed4065866e1abc132845e80c301fc0ad81528017014c005800307e2016c1bc8155003e01f40308065010d01860ad8013001e0df4190838b17fa2b9c5e78c0300f61434170405380060fc402d815b097a05540448121003e050c03e82d5040a014c19b807f0642106a005c00302aa002c00183f1003e01f40a1810f099a016c25e806100a70e5c029806585aa114a030c1670059014e03f82ed068e02a4030400b82ce049a001c0bf0006016c02e814906a2056c005800d014a0e2c03f400380b601740d78013001e014c15680eb0192019c0018065022e1264249837308be3a1c035836f0c7a07dc03f81b1040602b2035c52300590196029805b035e01740758013001e0ab40648067000605247858659012a04842578065002616b42da845f01ce3a1c36f8f0308d1019e02d815b0715014e02d815b0826004c00784bd043a192c49685ad0b6a0dd42ea805b00ba06bc029828305361b14032c9e5138a02cc51240538292014a02ec4bd00ca01ac05f824c80b712f4009800f00b60cac1b883a900ce02fc2d685b500ba192404f810101f602fc264809d064a117c20a85e700f1027605f809d0c95027e02d832b00ce02fc02e85f3002612f40078371075216d405f85ad0c92092c20986b880bb016c009832b00ba0ef4033842d06e201e40a480958af6069a02ec4bd0026003c02d832b06e20ea42298067029216d402e819500fe01a40c0827f0145017625e8013001e016c19583710752114c03385ad0b6a132404f857b022a02ac08080ff01b6035407d8f7d017e025401286c5064a151c02e409f897a004c007805b06560dc41d4845300ce0d7405f807f02ba01a41c04067802612f4007805b06560dc41d485b500ce05540878299003e00d40a288a3002e0c9404f8453062a03041ae829f02b903060aa810f0532007c05ec2c507e902ae14380a993c2279c0548a22813f0dc435a8463082a1542033c4bd0026))) (q (q (ReplayFast.packedGroup 6 0x3aa4001401b9c8e000a00cc59b0005005e00083b0802b00041c9401387c6000a008c3ef0005003e11a8002801b00041c2400b80020dfa001c00f0002000c34f84790632004c2308011001a199418a84ab0c9a0dfc1f28ee508ca1d941fa82af15062e8400f89c1095a00ac0058fa3037d004e00780130c9a0c52009c00f062a00040018665002211ac00984bb001e0034255867b06fe0f9477287bd0eca0abc1fa8a83003e03d44e080ab073d004e000800f00061a7c23c83190022196473b808506fe0c541c683e5048e3742001c001001e0ddc18a801106fe0f94254846b0c9a134c3b28a831d822704001401188f20dec007c149001b003423c80070002009c00782e907660f94254846b09a61d945418ec11cca02b4328400f804e0ba40008027001e3c2c17b83b307ca39643b28a8311f2009c00880130635004623a8033004e0edc23c807900ee127c00883cf0131004600080790cf211d403b802708f60b5c01983b307220f2c2e180110421003e00083b307ca12a400780190722170c030836908720ebc16b86a10d4e19e434182af00f1004610a8055014a025c12c400f879e0062006c47902a900260008151029a075a003c32d000222141c9400380c2036c33480828003005c0a88011000e00340018023005200241f6800f0002051c05981f2801f002401180170006001c01482bf00760e942da818f007e0052004c023001e005c001800700520afc01d83a50b6a302425a818f11ea120435180a302be00fc2638011001a0794214830b081a0244004801b003a1a040cb802109aa083c07180e88047000c0038017007e131c008812702c6008c01280190072108403185b5090a23940488359053200bc1a28031005a11c44a14031804a00bc17d8007002e008c01c8003024e018c2da848502c600fc00888e501220d646e08298805f005c0018025004600e400380630b6a1214472803f00220104451401591460054017846f01c100be00b84c70022000c00488e4804b005c0018023057e00d40038127074a16d40c78c0902c600fc2638011001a00940f2842906c602440048707005a031c0e78640804b000c15f8023006a228c0068075030a067a011c00d0006029c0d08312803b00740018007002e00fc2638011031e008c15f401d802e12d4008800d00060bcc1b54017801e055400b8011000e000c0128029003210840698c4300ba00741554025802e00440068003007a030a00bc2350023001c00180a0801f001c00b8019005200440a4814d006e003c1e4846c802f00440038003074a0f240a6801705aa026c15f4011800e009405180030052302406c80110006003400380a1006200bc1f6805716861fec106801c8023000c0068007004a00bc0af8029074a16d438480a106b603cc27b8007004a028c00180291812036400882bf1886040c00e82b2804b001c0088149029a0a5c08783f100fe00d401280f1024d00960068003005d00860108f79004900de06f83f0801f1ac400b4007800e0fec001800f02be058c0fc8133011e093c03283eb07b20bf41e6400f8086001c05d800d0006003c15182c0801f0124001800701761a8c01b804b014a043c02680490006001c05d86a3006e012c052810f099a12f43958417001e035411282be801f001c05d8003001e011a01bc0370006001c05d86a300860fec15f805d04fa00d41508052806f0124001800701761a8c028804f07d600dc03a8149004e0e0a027c003000e02ec351804900a20fec1e1838f07aa00de0018037000e02ec35183fb001a013c1d2806902720324029c06d02a900de01b807080a3012c052810f0292228c026c035053101260018007017612f41b883a28087012402182cf0769012600383fb0009011e00f82be8087007c00380bb00060afa01ec0ff057d001e10c800d000600f40398007024e04d406285ff01160162003c003007a01cc1f783ed07b602a425e800d012a035c2c48527012602743518c09057e0dc403380eb006a001c0cf805101ee24aa01ec003008d001e05f8219001a000c01280c7086a02bc02d8006805b0b740124023806a00240374011821e013414c400d897a00b40018011004600f41b583ed001a086463f400d800612f4271844b06d60fb40a6815100c6147407385390cbe00345b3403d804600440168003017e00f40218b67009609e402680ff02a9010e1f780b9016e180c1e18a5f169a066c210403d800631fc1f6818b0646017415f804d02a9008e008800318860a2c00ec00305210046008802d0086147400e8081013e02f400181270426066471f4011805a008c021801d01020ae40084023898e132c00b4011808600b428e801d019a020405e8597097a00442a68003010e04ac087802305fa0fb40394023814a012c02a821100460abc15082e9070e0f6c09d8c32803b010c28e84bd005a000c01f80bf01220124093801d11ea1a8c0c78c0907460afc240849300a600f4058804d0119012602f8003097a01241d18019040e034a02fc003097a01241d182eb0086165c016854d00be0c8c1f680d10e721e5c30685c30031012601680430a3a02fc001803f01221264249837506e20b34024803d00a7137c11a403d81fe00d4048803d00120c9c34087008093000c069804d046a137c04640438006018c008800303ee019c4b2402d8022) (ReplayFast.packedGroup 2 0xc6a480068007221400e801f0c9a12c400984d70eca2a0c00c86930cf21da43cc80030181007e009846b0032087a00ec4b10026135c3b28a83003e011400e401f8962004c26b87690f321d9c3c6876515061d8c555846b000612c423d82d70c9a006a001c0030cea3b02000c00107bd000e0848002803b)) (q (ReplayFast.packedGroup 1 0xc0a48314800b000400180048003003400081510015000600a80110956003c23584d70ec61d943b38aab15061e343268d9d0036005c03580008007) (ReplayFast.packedGroup 0 0x8009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25281 : (runProg 6 (evenMask 217) (s25281,get4 s25281 0) p25281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h60 h64 h70 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u60 (R u28 (R u26 Z1417 26) 28) 60)
  have u32 := (R u60 (R u28 (R u26 Z1426 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1428 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1429 26) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4116 u12 12) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1187 87),Z6336,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2089,(R Z7478 u64 64),Z2089,Z2089⟩,Z2847⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4950 u12 12) u20 20) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1499,Z6809,Z1499,Z1499⟩,⟨(R u45 Z2309 45),(R Z7678 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u80 Z604 80),(R Z5253 u27 27),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1772,(R Z6969 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7852 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5759 u32 32) u126 126),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1955,(R Z7201 u64 64),Z1955,Z1955⟩,(R u49 Z2700 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4356,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1292,(R Z6486 u88 88),Z1292,Z1292⟩,⟨Z2178,(R Z7570 u88 88),Z2178,Z2178⟩,Z2878⟩,⟨⟨(R u87 Z345 87),(R (R Z4995 u12 12) u27 27),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1528,(R Z6855 u64 64),Z1528,Z1528⟩,⟨(R u109 Z2326 109),(R Z7729 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5363 u20 20) u32 32),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u107 Z1819 107),(R Z6990 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2551 113),Z3591⟩,⟨⟨(R Z1038 u88 88),(R Z5778 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1990,Z7240,Z1990,Z1990⟩,Z2751,Z3854⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4600,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u26 Z1316 26),Z6666,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2223 43),Z7602,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2942⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5013 u12 12) u32 32),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u87 Z1607 87),(R Z6903 u70 70),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7790 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3263⟩,⟨⟨(R u80 Z755 80),(R Z5472 u32 32),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1864,(R Z7023 u70 70),Z1864,Z1864⟩,(R u113 Z2612 113),Z3675⟩,⟨⟨Z1095,Z6008,Z1095,Z1095⟩,⟨Z2044,(R Z7292 u64 64),Z2044,Z2044⟩,(R Z2786 u126 126),Z3882⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z4925 u12 12) u27 27),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1408 u92 92),Z6731,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(R Z7653 u88 88),Z2242,Z2242⟩,Z2999⟩,⟨⟨(R Z509 u90 90),(R Z5037 u12 12),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6941 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2481 80),Z7833,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5708 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R Z7144 u64 64),Z1887,Z1887⟩,Z2664,Z3756⟩,⟨⟨Z1111,(R (R Z6098 u64 64) u70 70),Z1111,Z1111⟩,⟨(R u8 Z2062 8),Z7435,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2821,(R (R Z4081 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4216 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1191 87),(R Z6404 u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2100 u72 72),(R Z7488 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2856⟩,⟨⟨(R u65 Z239 65),(R (R Z4956 u12 12) u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1507,(R Z6822 u88 88),Z1507,Z1507⟩,⟨(R u109 Z2313 109),(R Z7683 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z633 45),(R Z5269 u32 32),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1778,(R (R Z6974 u70 70) u88 88),Z1778,Z1778⟩,Z2522,Z3500⟩,⟨⟨Z970,(R Z5763 u32 32),Z970,Z970⟩,⟨Z1964,Z7218,Z1964,Z1964⟩,(R u113 Z2714 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1302 u90 90),Z6518,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2200,(R Z7574 u88 88),Z2200,Z2200⟩,(R Z2889 u88 88)⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5000 u12 12) u27 27) u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u78 Z1553 78),Z6869,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2331 45),(R Z7775 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3238⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5381 u20 20) u32 32),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1833,(R Z7003 u70 70),Z1833,Z1833⟩,(R u113 Z2555 113),Z3613⟩,⟨⟨(R Z1063 u23 23),(R (R Z5784 u32 32) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1994 u70 70),(R Z7247 u64 64),(R Z1994 u70 70),(R Z1994 u70 70)⟩,Z2763,Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4636,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z6710 u64 64),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2227 107),Z7619,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 Z2957 60)⟩,⟨⟨(R u65 Z449 65),(R (R Z5017 u12 12) u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1612 87),(R Z6908 u70 70),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7794,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z5658 u27 27),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1873,(R Z7032 u70 70),Z1873,Z1873⟩,(R u113 Z2617 113),Z3683⟩,⟨⟨Z1099,(R Z6042 u70 70),Z1099,Z1099⟩,⟨Z2049,Z7417,Z2049,Z2049⟩,Z2795,(R Z4053 u12 12)⟩⟩,⟨⟨⟨Z181,(R Z4929 u12 12),Z181,Z181⟩,⟨Z1412,Z6739,Z1412,Z1412⟩,⟨(R u43 Z2247 43),(R Z7657 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z542 107),(R Z5042 u12 12),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6948 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z7837,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩,⟨⟨(R Z906 u20 20),(R Z5712 u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u45 Z1892 45),(R Z7162 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2673,Z3761⟩,⟨⟨Z1115,Z6182,Z1115,Z1115⟩,⟨Z2066,Z7442,Z2066,Z2066⟩,(R u87 Z2828 87),(R Z4089 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z6442,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7511 u64 64) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u8 Z263 8),(R Z4961 u12 12),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1514,(R (R Z6828 u64 64) u88 88),Z1514,Z1514⟩,⟨(R u109 Z2317 109),Z7697,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3176⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5273 u32 32),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1782,(R (R Z6978 u70 70) u88 88),Z1782,Z1782⟩,(R u49 Z2527 49),Z3519⟩,⟨⟨(R u87 Z980 87),(R Z5768 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1968,(R Z7227 u88 88),Z1968,Z1968⟩,(R u113 Z2725 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4568 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R Z6532 u64 64),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2204,Z7579,Z2204,Z2204⟩,Z2893⟩,⟨⟨(R u8 Z363 8),(R Z5004 u12 12),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1588,(R Z6873 u64 64),Z1588,Z1588⟩,⟨(R u45 Z2337 45),(R Z7781 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3246⟩,⟨⟨Z724,Z5460,Z724,Z724⟩,⟨Z1850,(R Z7007 u70 70),Z1850,Z1850⟩,Z2575,Z3635⟩,⟨⟨(R u87 Z1070 87),Z5819,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2018,(R Z7264 u64 64),Z2018,Z2018⟩,Z2773,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4676,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1324 26),(R (R Z6719 u70 70) u88 88),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2232 107),(R Z7632 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨(R u26 Z479 26),(R Z5024 u12 12),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u87 Z1616 87),(R Z6915 u70 70),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2456 u64 64),(R Z7811 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z5667 u27 27) u32 32),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1877,Z7080,Z1877,Z1877⟩,(R u60 Z2636 60),Z3708⟩,⟨⟨Z1103,(R (R Z6054 u70 70) u88 88),Z1103,Z1103⟩,⟨Z2054,(R Z7423 u88 88),Z2054,Z2054⟩,(R Z2810 u23 23),(R (R Z4060 u12 12) u20 20)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4935 u12 12) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1471,(R Z6752 u88 88),Z1471,Z1471⟩,⟨(R u107 Z2270 107),(R Z7667 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z5049 u12 12) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1746,(R Z6960 u70 70),Z1746,Z1746⟩,⟨(R u113 Z2509 113),(R Z7842 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3412⟩,⟨⟨(R Z930 u90 90),Z5728,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1918 109),Z7189,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2678 u124 124),Z3765⟩,⟨⟨Z1139,(R Z6232 u64 64),Z1139,Z1139⟩,⟨Z2076,Z7455,Z2076,Z2076⟩,(R u87 Z2832 87),(R Z4099 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4331 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1217 8),(R Z6460 u88 88),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2155,(R Z7560 u64 64),Z2155,Z2155⟩,Z2871⟩,⟨⟨(R u87 Z340 87),(R (R Z4991 u12 12) u27 27),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1518,Z6850,Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z7721,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 Z659 109),(R Z5301 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1801 43),(R Z6983 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2531 49),Z3546⟩,⟨⟨Z1019,(R Z5773 u32 32),Z1019,Z1019⟩,⟨Z1975,(R Z7234 u88 88),Z1975,Z1975⟩,Z2742,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4576 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1312 26),(R Z6599 u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2213 43),Z7598,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z372 8),(R Z5008 u12 12),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u87 Z1600 87),(R Z6893 u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2360 109),Z7785,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3258⟩,⟨⟨(R Z747 u16 16),(R Z5467 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1859,(R Z7016 u70 70),Z1859,Z1859⟩,(R u113 Z2602 113),Z3654⟩,⟨⟨Z1077,Z5843,Z1077,Z1077⟩,⟨Z2026,Z7285,Z2026,Z2026⟩,(R Z2782 u126 126),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4716 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1397,(R Z6725 u70 70),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z7639 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 Z492 78),(R Z5031 u12 12),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1655,(R Z6935 u70 70),Z1655,Z1655⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7822 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5693 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1882,(R (R Z7117 u64 64) u88 88),Z1882,Z1882⟩,(R u60 Z2645 60),Z3716⟩,⟨⟨Z1107,(R Z6068 u70 70),Z1107,Z1107⟩,⟨(R u8 Z2058 8),(R Z7429 u88 88),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u87 Z2817 87),(R (R Z4073 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4942 u12 12) u20 20) u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1493,Z6787,Z1493,Z1493⟩,⟨(R u107 Z2277 107),(R Z7673 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3105⟩,⟨⟨Z559,(R (R Z5056 u12 12) u126 126),Z559,Z559⟩,⟨Z1756,(R Z6965 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7847 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3465⟩,⟨⟨(R Z934 u90 90),(R Z5754 u32 32),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1931 109),Z7194,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2688 49),Z3774⟩,⟨⟨(R Z1146 u70 70),(R Z6304 u88 88),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2081,(R Z7460 u64 64),Z2081,Z2081⟩,Z2841,(R Z4104 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4118 u12 12),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1188 87),Z6342,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2092,(R Z7482 u64 64),Z2092,Z2092⟩,Z2850⟩,⟨⟨(R u65 Z232 65),(R (R Z4951 u12 12) u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1500,Z6812,Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R Z7679 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 Z609 80),(R Z5254 u27 27),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1773,(R (R Z6970 u64 64) u70 70),Z1773,Z1773⟩,(R u113 Z2519 113),Z3495⟩,⟨⟨(R u87 Z967 87),(R Z5760 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1956,(R Z7203 u88 88),Z1956,Z1956⟩,(R u113 Z2708 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1293,(R (R Z6490 u64 64) u88 88),Z1293,Z1293⟩,⟨Z2195,(R Z7571 u88 88),Z2195,Z2195⟩,Z2880⟩,⟨⟨(R u87 Z346 87),(R (R Z4996 u12 12) u27 27),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1537 26),Z6857,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2327 109),(R Z7731 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5376 u20 20) u32 32),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u107 Z1827 107),(R (R Z6991 u64 64) u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2552 113),Z3599⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5779 u32 32),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1991 u70 70),Z7242,(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2754,Z3859⟩⟩,⟨⟨⟨Z88,Z4604,Z88,Z88⟩,⟨(R u26 Z1317 26),(R Z6672 u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2224 43),Z7603,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2946⟩,⟨⟨(R u1 Z408 1),(R (R Z5014 u12 12) u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u87 Z1609 87),(R Z6904 u70 70),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7791,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3298⟩,⟨⟨(R u80 Z756 80),Z5473,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1866,(R (R Z7026 u64 64) u70 70),Z1866,Z1866⟩,(R u113 Z2613 113),Z3677⟩,⟨⟨Z1096,(R Z6026 u64 64),Z1096,Z1096⟩,⟨Z2046,(R Z7411 u88 88),Z2046,Z2046⟩,Z2787,Z3883⟩⟩,⟨⟨⟨Z175,(R Z4926 u12 12),Z175,Z175⟩,⟨(R Z1409 u92 92),Z6733,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),(R Z7654 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z512,(R Z5038 u12 12),Z512,Z512⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6942 u70 70),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2482,Z7834,Z2482,Z2482⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5709 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,Z7146,Z1888,Z1888⟩,Z2666,Z3758⟩,⟨⟨Z1112,(R (R Z6099 u64 64) u70 70),Z1112,Z1112⟩,⟨Z2063,Z7436,Z2063,Z2063⟩,(R u87 Z2822 87),(R (R Z4082 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4228,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1193 87),Z6414,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2101 u72 72),(R Z7501 u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2859⟩,⟨⟨(R Z244 u70 70),(R Z4957 u12 12),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1509,(R Z6823 u88 88),Z1509,Z1509⟩,⟨(R u109 Z2314 109),(R (R Z7684 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z634 45),(R Z5270 u32 32),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1779,(R (R Z6975 u70 70) u88 88),Z1779,Z1779⟩,(R u49 Z2523 49),Z3501⟩,⟨⟨Z971,(R Z5764 u32 32),Z971,Z971⟩,⟨Z1965,Z7223,Z1965,Z1965⟩,(R u113 Z2718 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4556 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1304 u90 90),Z6520,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2201,(R Z7575 u88 88),Z2201,Z2201⟩,(R Z2890 u88 88)⟩,⟨⟨(R u8 Z357 8),(R (R Z5001 u12 12) u27 27),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u78 Z1559 78),Z6870,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2332 45),Z7776,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3239⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5398 u20 20),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1837,(R Z7004 u70 70),Z1837,Z1837⟩,(R u113 Z2556 113),Z3620⟩,⟨⟨(R Z1064 u23 23),(R Z5785 u32 32),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1995 u70 70),Z7257,(R Z1995 u70 70),(R Z1995 u70 70)⟩,Z2764,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4644 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z6712 u64 64),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2228 107),(R Z7622 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u60 Z2958 60)⟩,⟨⟨Z455,(R (R (R Z5019 u12 12) u32 32) u126 126),Z455,Z455⟩,⟨(R u87 Z1613 87),(R Z6910 u70 70),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7795 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5664 u27 27) u32 32),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1874,(R (R Z7033 u64 64) u70 70),Z1874,Z1874⟩,Z2626,Z3684⟩,⟨⟨Z1100,(R Z6044 u70 70),Z1100,Z1100⟩,⟨Z2051,Z7419,Z2051,Z2051⟩,Z2801,(R Z4054 u12 12)⟩⟩,⟨⟨⟨Z182,(R Z4930 u12 12),Z182,Z182⟩,⟨Z1466,Z6740,Z1466,Z1466⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7658 u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z547 107),(R (R Z5045 u12 12) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1731,(R Z6950 u70 70),Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z7838,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3393⟩,⟨⟨Z921,(R Z5713 u32 32),Z921,Z921⟩,⟨(R u45 Z1899 45),(R Z7166 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2675 u124 124),Z3762⟩,⟨⟨Z1126,(R Z6186 u88 88),Z1126,Z1126⟩,⟨(R u8 Z2067 8),(R Z7443 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u87 Z2829 87),(R Z4091 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4276 u20 20) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6448 u64 64),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7535,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z272 u14 14),(R Z4962 u12 12),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1515,Z6833,Z1515,Z1515⟩,⟨(R u109 Z2319 109),Z7703,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5275 u32 32) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1784,(R (R Z6979 u70 70) u88 88),Z1784,Z1784⟩,(R u49 Z2528 49),Z3521⟩,⟨⟨(R u87 Z981 87),(R Z5769 u32 32),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1969,(R Z7229 u88 88),Z1969,Z1969⟩,(R u113 Z2726 113),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4570 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z6586,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2206,Z7586,Z2206,Z2206⟩,Z2916⟩,⟨⟨(R u8 Z365 8),(R Z5005 u12 12),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u32 32),(R Z6883 u64 64),(R (R (R Z1593 u23 23) u27 27) u32 32),(R (R (R Z1593 u23 23) u27 27) u32 32)⟩,⟨(R u109 Z2356 109),Z7782,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3250⟩,⟨⟨Z736,(R Z5464 u32 32),Z736,Z736⟩,⟨Z1853,(R (R Z7008 u64 64) u70 70),Z1853,Z1853⟩,(R u49 Z2576 49),Z3639⟩,⟨⟨(R u87 Z1071 87),Z5823,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2020,(R Z7277 u64 64),Z2020,Z2020⟩,Z2776,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4688 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1325 26),(R Z6720 u70 70),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2233 107),(R Z7634 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u26 Z2965 26)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z5025 u12 12),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1617,(R (R Z6916 u64 64) u70 70),Z1617,Z1617⟩,⟨(R Z2457 u16 16),(R Z7816 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5668 u27 27) u32 32),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1878,(R Z7081 u64 64),Z1878,Z1878⟩,(R u60 Z2639 60),Z3710⟩,⟨⟨Z1104,(R (R Z6056 u70 70) u88 88),Z1104,Z1104⟩,⟨Z2055,(R Z7425 u88 88),Z2055,Z2055⟩,(R Z2813 u23 23),(R Z4061 u12 12)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4936 u12 12),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1477,Z6758,Z1477,Z1477⟩,⟨(R u107 Z2272 107),(R Z7668 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 Z556 107),(R Z5050 u12 12),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1748,(R Z6962 u70 70),Z1748,Z1748⟩,⟨(R u113 Z2510 113),Z7843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩,⟨⟨(R Z931 u90 90),(R Z5745 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1924 109),(R Z7190 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2679 u124 124),Z3767⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z6298,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2077,Z7456,Z2077,Z2077⟩,(R u87 Z2833 87),(R Z4101 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4332 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1223 u20 20) u23 23) u32 32),(R Z6470 u88 88),(R (R (R Z1223 u20 20) u23 23) u32 32),(R (R (R Z1223 u20 20) u23 23) u32 32)⟩,⟨Z2175,(R Z7563 u64 64),Z2175,Z2175⟩,Z2872⟩,⟨⟨Z341,(R (R (R Z4992 u12 12) u27 27) u32 32),Z341,Z341⟩,⟨Z1519,Z6851,Z1519,Z1519⟩,⟨(R u109 Z2323 109),(R Z7722 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3183⟩,⟨⟨(R u109 Z660 109),(R (R Z5317 u20 20) u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1802 43),(R Z6985 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2532 49),Z3547⟩,⟨⟨Z1031,(R Z5774 u32 32),Z1031,Z1031⟩,⟨Z1981,(R Z7236 u88 88),Z1981,Z1981⟩,Z2748,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4584 u32 32) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1313 26),(R Z6600 u64 64),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2216 43),Z7599,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5010 u12 12) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1602,(R Z6895 u70 70),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7786 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3260⟩,⟨⟨(R Z748 u16 16),(R Z5468 u32 32),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1860,(R Z7018 u70 70),Z1860,Z1860⟩,(R u113 Z2603 113),Z3656⟩,⟨⟨(R u87 Z1082 87),(R Z5855 u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2029,(R Z7286 u64 64),Z2029,Z2029⟩,Z2783,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4732 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,(R Z6727 u70 70),Z1398,Z1398⟩,⟨(R u107 Z2239 107),(R Z7641 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u78 Z496 78),(R Z5032 u12 12),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u80 Z1661 80),(R Z6937 u70 70),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u80 Z2477 80),(R Z7826 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5696 u27 27) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R Z7127 u64 64),Z1884,Z1884⟩,(R Z2651 u20 20),Z3733⟩,⟨⟨Z1108,(R Z6086 u70 70),Z1108,Z1108⟩,⟨(R u8 Z2059 8),(R Z7430 u88 88),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2818,(R (R Z4075 u12 12) u27 27)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4943 u12 12) u20 20),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1494,(R Z6792 u64 64),Z1494,Z1494⟩,⟨(R Z2294 u124 124),(R Z7674 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u80 Z592 80),(R (R Z5198 u20 20) u32 32),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1768,(R Z6966 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z7848 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5755 u32 32),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1939,Z7196,Z1939,Z1939⟩,(R u49 Z2693 49),Z3793⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z6306,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2083,(R Z7467 u64 64),Z2083,Z2083⟩,Z2843,(R (R Z4113 u12 12) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4120 u12 12),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1189 87),(R Z6348 u64 64),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2097 u72 72),Z7484,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2852⟩,⟨⟨(R u65 Z233 65),(R (R Z4954 u12 12) u27 27),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1501,(R Z6818 u88 88),Z1501,Z1501⟩,⟨(R u45 Z2311 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z615 u92 92),(R Z5258 u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1774,(R (R Z6971 u70 70) u88 88),Z1774,Z1774⟩,(R u113 Z2520 113),Z3496⟩,⟨⟨(R u87 Z968 87),(R Z5761 u32 32),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1959,(R Z7215 u88 88),Z1959,Z1959⟩,(R u113 Z2712 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4476 u27 27) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,(R (R Z6492 u64 64) u88 88),Z1296,Z1296⟩,⟨Z2196,(R Z7572 u88 88),Z2196,Z2196⟩,Z2883⟩,⟨⟨(R Z348 u72 72),(R (R Z4997 u12 12) u27 27),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1543 u14 14) u32 32),(R Z6862 u64 64),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u109 Z2328 109),(R Z7732 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z703 78),(R (R Z5377 u20 20) u32 32),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u107 Z1828 107),(R Z7001 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2553 113),Z3608⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5781 u32 32) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1992 u70 70),Z7244,(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2756,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4616 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z6694,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2225 43),(R Z7604 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5015 u12 12) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1610,(R (R Z6905 u70 70) u88 88),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7792,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3299⟩,⟨⟨(R u80 Z758 80),Z5484,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1867,(R Z7027 u70 70),Z1867,Z1867⟩,(R u113 Z2614 113),Z3680⟩,⟨⟨Z1097,(R Z6028 u64 64),Z1097,Z1097⟩,⟨Z2047,Z7412,Z2047,Z2047⟩,Z2790,Z3884⟩⟩,⟨⟨⟨Z176,(R (R Z4927 u12 12) u32 32),Z176,Z176⟩,⟨(R Z1410 u92 92),(R Z6736 u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z7655 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u43 Z525 43),(R (R Z5040 u12 12) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6944 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z7835,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5710 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,(R Z7151 u64 64),Z1889,Z1889⟩,Z2667,Z3759⟩,⟨⟨Z1113,(R (R Z6100 u64 64) u70 70),Z1113,Z1113⟩,⟨(R u8 Z2064 8),Z7438,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u87 Z2823 87),(R (R Z4083 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4232,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1194 87),Z6416,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7503 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u8 Z251 8),(R Z4959 u12 12),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1510,(R Z6824 u88 88),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R (R Z7686 u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z638 45),(R Z5271 u32 32),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1780,(R (R Z6976 u70 70) u88 88),Z1780,Z1780⟩,(R u49 Z2525 49),Z3506⟩,⟨⟨Z972,(R (R Z5766 u32 32) u126 126),Z972,Z972⟩,⟨Z1966,Z7225,Z1966,Z1966⟩,(R u113 Z2719 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4560 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1305 u90 90),Z6526,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2202,(R Z7576 u88 88),Z2202,Z2202⟩,(R Z2891 u88 88)⟩,⟨⟨(R u8 Z359 8),(R (R Z5002 u12 12) u32 32),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6871,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2334 45),Z7777,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3241⟩,⟨⟨(R u78 Z716 78),(R (R Z5444 u27 27) u32 32),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1840,(R Z7005 u70 70),Z1840,Z1840⟩,(R u113 Z2557 113),Z3632⟩,⟨⟨(R Z1065 u23 23),(R (R Z5788 u32 32) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1996,Z7261,Z1996,Z1996⟩,Z2770,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z6713 u70 70),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2229 107),Z7628,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u60 (R u26 Z2959 26) 60)⟩,⟨⟨Z459,(R (R Z5020 u12 12) u32 32),Z459,Z459⟩,⟨Z1614,(R Z6912 u70 70),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7796 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5665 u27 27) u32 32),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1875,(R (R Z7035 u64 64) u70 70),Z1875,Z1875⟩,Z2628,Z3688⟩,⟨⟨Z1101,(R Z6050 u70 70),Z1101,Z1101⟩,⟨Z2052,Z7421,Z2052,Z2052⟩,Z2804,(R Z4055 u12 12)⟩⟩,⟨⟨⟨Z187,(R Z4931 u12 12),Z187,Z187⟩,⟨Z1467,Z6742,Z1467,Z1467⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7659 u64 64) u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z548 107),(R Z5046 u12 12),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1742,(R (R Z6958 u64 64) u70 70),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z7839 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3397⟩,⟨⟨Z922,(R (R Z5715 u32 32) u126 126),Z922,Z922⟩,⟨(R u45 Z1904 45),(R Z7169 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2676 u124 124),Z3763⟩,⟨⟨Z1128,Z6206,Z1128,Z1128⟩,⟨(R u8 Z2068 8),Z7453,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2830,(R Z4096 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4329 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6452 u88 88),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7538 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2868⟩,⟨⟨Z300,(R (R Z4964 u12 12) u126 126),Z300,Z300⟩,⟨Z1516,(R Z6838 u64 64),Z1516,Z1516⟩,⟨(R u109 Z2320 109),(R Z7704 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5276 u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u43 Z1789 43),(R (R Z6980 u70 70) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2529 49),Z3525⟩,⟨⟨Z982,(R Z5770 u32 32),Z982,Z982⟩,⟨Z1970,(R Z7231 u88 88),Z1970,Z1970⟩,Z2731,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4572 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z6597 u64 64),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2210 43),(R Z7587 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z366 8),(R Z5006 u12 12),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R Z6889 u70 70) u88 88),(R (R (R Z1594 u23 23) u27 27) u32 32),(R (R (R Z1594 u23 23) u27 27) u32 32)⟩,⟨(R u109 Z2357 109),Z7783,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3252⟩,⟨⟨Z741,(R Z5465 u32 32),Z741,Z741⟩,⟨Z1856,(R Z7010 u70 70),Z1856,Z1856⟩,(R u49 Z2579 49),Z3641⟩,⟨⟨(R u87 Z1072 87),Z5828,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2021,Z7281,Z2021,Z2021⟩,Z2779,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4696,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1326 26),(R Z6722 u70 70),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2234 107),(R Z7636 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u78 Z486 78),(R (R Z5027 u12 12) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u87 Z1618 87),(R Z6933 u70 70),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7817 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3317⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R (R Z5670 u27 27) u32 32) u126 126),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1879,(R Z7109 u88 88),Z1879,Z1879⟩,Z2640,Z3712⟩,⟨⟨Z1105,(R Z6058 u70 70),Z1105,Z1105⟩,⟨(R u8 Z2056 8),(R Z7427 u88 88),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2815,(R Z4062 u12 12)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4937 u12 12) u20 20),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1490,(R Z6763 u64 64),Z1490,Z1490⟩,⟨(R u107 Z2273 107),(R Z7669 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u107 Z557 107),(R (R Z5052 u12 12) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1754,(R Z6963 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2511 113),Z7844,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩,⟨⟨Z932,Z5746,Z932,Z932⟩,⟨(R u109 Z1925 109),Z7191,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2680 u124 124),Z3769⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z6300,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2078,Z7457,Z2078,Z2078⟩,Z2834,(R Z4102 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4337,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z6472 u88 88),Z1254,Z1254⟩,⟨Z2176,(R Z7567 u88 88),Z2176,Z2176⟩,Z2874⟩,⟨⟨(R u87 Z342 87),(R (R Z4993 u12 12) u27 27),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1524 26),Z6852,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2324 109),(R Z7726 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z5319 u20 20),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),(R Z6987 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2549 113),Z3557⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5775 u32 32),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1983,(R (R Z7237 u64 64) u88 88),Z1983,Z1983⟩,Z2749,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4588 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1314 26),(R Z6626 u64 64),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2218 43),Z7600,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z376 8),(R Z5011 u12 12),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u87 Z1603 87),(R (R Z6900 u64 64) u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7787,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3261⟩,⟨⟨(R Z749 u16 16),(R Z5469 u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1862,(R (R Z7021 u64 64) u70 70),Z1862,Z1862⟩,(R u113 Z2604 113),Z3672⟩,⟨⟨(R u87 Z1083 87),Z5978,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2032,Z7288,Z2032,Z2032⟩,(R Z2784 u126 126),Z3880⟩⟩,⟨⟨⟨Z139,(R (R Z4921 u12 12) u20 20),Z139,Z139⟩,⟨Z1399,(R Z6729 u70 70),Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R (R Z7642 u64 64) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u78 Z498 78),(R (R Z5034 u12 12) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u80 Z1667 80),(R Z6939 u70 70),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u80 Z2479 80),(R Z7829 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5698 u27 27),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,Z7139,Z1885,Z1885⟩,Z2660,Z3735⟩,⟨⟨Z1109,(R Z6094 u70 70),Z1109,Z1109⟩,⟨Z2060,(R Z7432 u88 88),Z2060,Z2060⟩,Z2819,(R Z4077 u12 12)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4944 u12 12) u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1497,Z6797,Z1497,Z1497⟩,⟨(R u45 Z2299 45),(R Z7675 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u80 Z596 80),(R Z5212 u32 32),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1769,(R Z6967 u70 70),Z1769,Z1769⟩,⟨(R u113 Z2516 113),(R Z7850 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3488⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5756 u32 32),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1943,Z7198,Z1943,Z1943⟩,(R u49 Z2694 49),Z3794⟩,⟨⟨(R u87 Z1185 87),Z6314,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2086,(R Z7473 u64 64),Z2086,Z2086⟩,Z2844,(R (R Z4114 u12 12) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4214 u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1190 87),(R Z6402 u88 88),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2099 u72 72),(R Z7485 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2853⟩,⟨⟨(R u65 Z237 65),(R Z4955 u12 12),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1506,(R Z6820 u88 88),Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z7682 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z631 45),(R Z5268 u32 32),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1775,(R (R Z6973 u70 70) u88 88),Z1775,Z1775⟩,(R u113 Z2521 113),Z3498⟩,⟨⟨(R u87 Z969 87),(R Z5762 u32 32),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1962,Z7216,Z1962,Z1962⟩,(R u113 Z2713 113),Z3813⟩⟩,⟨⟨⟨Z35,(R Z4516 u32 32),Z35,Z35⟩,⟨(R Z1301 u90 90),Z6506,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2197,(R Z7573 u88 88),Z2197,Z2197⟩,(R Z2888 u88 88)⟩,⟨⟨(R u8 Z354 8),(R (R Z4998 u12 12) u27 27),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u78 Z1548 78),Z6863,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2330 45),Z7774,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z5380 u20 20) u32 32) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u107 Z1830 107),(R Z7002 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2554 113),Z3609⟩,⟨⟨Z1042,(R Z5782 u32 32),Z1042,Z1042⟩,⟨(R Z1993 u70 70),Z7246,(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2757,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z6708 u64 64),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2226 107),(R Z7611 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 (R u26 Z2950 26) 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5016 u12 12) u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1611,(R Z6906 u70 70),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7793 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3310⟩,⟨⟨Z776,(R (R Z5653 u27 27) u32 32),Z776,Z776⟩,⟨Z1870,(R (R Z7030 u64 64) u70 70),Z1870,Z1870⟩,(R u113 Z2616 113),Z3682⟩,⟨⟨Z1098,(R Z6034 u70 70),Z1098,Z1098⟩,⟨Z2048,Z7414,Z2048,Z2048⟩,Z2793,Z3885⟩⟩,⟨⟨⟨Z177,(R Z4928 u12 12),Z177,Z177⟩,⟨(R Z1411 u92 92),Z6737,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7656 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u43 Z530 43),(R Z5041 u12 12),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6945 u64 64) u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7836 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3378⟩,⟨⟨Z883,(R Z5711 u32 32),Z883,Z883⟩,⟨Z1890,Z7161,Z1890,Z1890⟩,Z2670,Z3760⟩,⟨⟨Z1114,(R Z6166 u64 64),Z1114,Z1114⟩,⟨(R u8 Z2065 8),Z7440,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2827,(R (R Z4084 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z6430,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7510 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u8 Z260 8),(R Z4960 u12 12),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1513,(R Z6825 u88 88),Z1513,Z1513⟩,⟨(R u109 Z2316 109),(R (R Z7687 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5272 u32 32),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1781,(R (R Z6977 u70 70) u88 88),Z1781,Z1781⟩,(R u49 Z2526 49),Z3517⟩,⟨⟨(R u87 Z979 87),(R Z5767 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1967,(R Z7226 u64 64),Z1967,Z1967⟩,(R u113 Z2720 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4562 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1306,(R Z6530 u64 64),Z1306,Z1306⟩,⟨Z2203,(R (R Z7577 u64 64) u88 88),Z2203,Z2203⟩,(R Z2892 u88 88)⟩,⟨⟨(R u8 Z360 8),(R Z5003 u12 12),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1572,Z6872,Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z7778,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3244⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5454 u32 32),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1849,(R Z7006 u70 70),Z1849,Z1849⟩,(R u113 Z2558 113),Z3633⟩,⟨⟨Z1067,Z5818,Z1067,Z1067⟩,⟨Z2017,Z7263,Z2017,Z2017⟩,Z2772,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z6714 u70 70),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2230 107),(R Z7629 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u60 (R u26 Z2961 26) 60)⟩,⟨⟨(R u26 Z469 26),(R Z5023 u12 12),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1615 87),(R Z6913 u70 70),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z7807 u64 64),Z2435,Z2435⟩,(R Z3314 u126 126)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z5666 u27 27) u32 32),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1876,(R (R Z7036 u64 64) u70 70),Z1876,Z1876⟩,(R u60 Z2633 60),Z3707⟩,⟨⟨Z1102,(R Z6052 u70 70),Z1102,Z1102⟩,⟨(R u8 Z2053 8),(R Z7422 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2809 u23 23),(R Z4056 u12 12)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4932 u12 12),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1468,(R Z6747 u64 64),Z1468,Z1468⟩,⟨(R u107 Z2269 107),(R (R Z7666 u64 64) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z551 107),(R Z5047 u12 12),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1745,(R (R Z6959 u70 70) u88 88),Z1745,Z1745⟩,⟨(R u113 Z2508 113),(R Z7841 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3399⟩,⟨⟨Z925,(R Z5716 u32 32),Z925,Z925⟩,⟨(R u45 Z1905 45),(R Z7172 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2677,Z3764⟩,⟨⟨Z1130,Z6218,Z1130,Z1130⟩,⟨(R u8 Z2069 8),Z7454,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u87 Z2831 87),(R Z4097 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4330 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z6458 u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7556 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2869⟩,⟨⟨(R u8 Z309 8),(R Z4965 u12 12),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1517,Z6849,Z1517,Z1517⟩,⟨(R u109 Z2321 109),(R Z7711 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 Z657 109),Z5286,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1792 43),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2530 49),Z3545⟩,⟨⟨Z1018,(R (R Z5772 u32 32) u126 126),Z1018,Z1018⟩,⟨Z1972,(R Z7233 u88 88),Z1972,Z1972⟩,Z2734,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4574 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z6598 u64 64),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2212 43),Z7597,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u8 Z369 8),(R Z5007 u12 12),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1599,(R Z6892 u70 70),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7784,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3255⟩,⟨⟨(R Z746 u16 16),(R Z5466 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1858,(R (R Z7015 u64 64) u70 70),Z1858,Z1858⟩,(R u49 Z2588 49),Z3653⟩,⟨⟨Z1076,Z5838,Z1076,Z1076⟩,⟨Z2025,(R Z7282 u64 64),Z2025,Z2025⟩,(R Z2781 u126 126),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4704 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1327 26),(R Z6723 u70 70),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2236 107),(R Z7638 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨Z489,(R Z5028 u12 12),Z489,Z489⟩,⟨Z1621,(R (R Z6934 u70 70) u88 88),Z1621,Z1621⟩,⟨(R (R Z2459 u16 16) u64 64),Z7821,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5671 u27 27) u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1881,(R Z7112 u88 88),Z1881,Z1881⟩,(R u60 Z2642 60),Z3713⟩,⟨⟨Z1106,(R Z6066 u70 70),Z1106,Z1106⟩,⟨Z2057,(R Z7428 u88 88),Z2057,Z2057⟩,Z2816,(R Z4064 u12 12)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4941 u12 12) u20 20),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1491,Z6784,Z1491,Z1491⟩,⟨(R u107 Z2275 107),(R (R Z7672 u64 64) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u107 Z558 107),(R Z5053 u12 12),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1755,(R Z6964 u70 70),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7845 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩,⟨⟨(R Z933 u90 90),(R Z5753 u32 32),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1930 109),Z7193,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2682 49),Z3773⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z6302 u88 88),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2080,Z7459,Z2080,Z2080⟩,Z2840,(R Z4103 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1280 u27 27),(R Z6478 u88 88),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2177,(R Z7569 u88 88),Z2177,Z2177⟩,Z2877⟩,⟨⟨(R u87 Z343 87),(R (R Z4994 u12 12) u27 27),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1526 26),Z6853,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2325 109),Z7728,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5353 u20 20) u27 27) u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),(R Z6988 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2550 113),Z3589⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5777 u32 32) u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1986,Z7239,Z1986,Z1986⟩,Z2750,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4592,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1315 26),Z6646,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),Z7601,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5012 u12 12) u32 32),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1605,(R Z6902 u70 70),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3262⟩,⟨⟨Z750,(R (R Z5471 u32 32) u126 126),Z750,Z750⟩,⟨Z1863,(R Z7022 u70 70),Z1863,Z1863⟩,(R u113 Z2605 113),Z3674⟩,⟨⟨Z1093,Z6006,Z1093,Z1093⟩,⟨Z2043,(R Z7289 u64 64),Z2043,Z2043⟩,(R Z2785 u126 126),Z3881⟩⟩,⟨⟨⟨Z141,(R Z4922 u12 12),Z141,Z141⟩,⟨(R Z1407 u92 92),(R (R Z6730 u64 64) u70 70),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(R Z7652 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u78 Z503 78),(R Z5035 u12 12),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z6940 u70 70),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u80 Z2480 80),(R Z7832 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5701 u27 27),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,Z7141,Z1886,Z1886⟩,Z2661,Z3739⟩,⟨⟨Z1110,(R (R Z6097 u64 64) u70 70),Z1110,Z1110⟩,⟨Z2061,(R (R Z7433 u64 64) u88 88),Z2061,Z2061⟩,(R u87 Z2820 87),(R Z4079 u12 12)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4947 u12 12) u20 20),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1498,Z6800,Z1498,Z1498⟩,⟨(R u45 Z2300 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u80 Z602 80),(R (R Z5248 u27 27) u32 32),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1771,(R Z6968 u70 70),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7851 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5757 u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1949,Z7200,Z1949,Z1949⟩,(R u49 Z2699 49),Z3795⟩,⟨⟨(R u87 Z1186 87),Z6316,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2087,Z7477,Z2087,Z2087⟩,Z2846,(R (R Z4115 u12 12) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25281 ok25281)
