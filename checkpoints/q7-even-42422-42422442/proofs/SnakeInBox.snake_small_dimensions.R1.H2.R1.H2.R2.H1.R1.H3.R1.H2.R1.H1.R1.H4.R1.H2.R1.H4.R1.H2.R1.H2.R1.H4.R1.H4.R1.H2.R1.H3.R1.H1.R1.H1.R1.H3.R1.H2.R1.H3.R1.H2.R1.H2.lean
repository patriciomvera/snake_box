import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s30291 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 7527172396562072010796) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 8781415869095107444750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925291)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567259275278) (lf 14966439950) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1071978770998051014) (lf 801734202898137130) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8523817079)) (node (node (lf 6493974569610265067656) (lf 12080021544) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730989123407855638) (lf 738678308946083848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 8560118002699601379364) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 7969822190145161576584) (lf 136353267253326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1024045) (lf 792721504743063564) (lf 1024045) (lf 1024045)) (node (lf 1585320401457315920) (lf 107763548586026) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 14228414548) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 9371810779537410097204) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57729796874309) (lf 8781532962685419290638) (lf 57729796874309) (lf 57729796874309)) (lf 1957999)) (node (node (lf 112709673787525) (lf 86871619387416) (lf 112709673787525) (lf 112709673787525)) (node (lf 105564995944592) (lf 1004407181514620964) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 855781796473192498) (lf 1745107) (lf 1745107)) (lf 13872496543863466164312)) (node (node (lf 117108257235091) (lf 113261241024556) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 6272640657369000624136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 7010528451209908797478) (lf 1007709) (lf 1007709)) (lf 3490079)) (node (node (lf 105014166282383) (lf 927828389891735582) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 6494019602851450667020) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 882802289357127728) (lf 1990891) (lf 1990891)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 1008913529518686238) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 7822338327135587500096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 93468420816916) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243)) (node (node (lf 113810124972175) (lf 7600770210677578252312) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187621) (lf 14966669354) (lf 3557187621) (lf 3557187621)) (node (lf 9003002017000365523092) (lf 15570567272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1024123)) (node (node (lf 10671562903) (lf 105565330604086) (lf 10671562903) (lf 10671562903)) (node (lf 66524279119913) (lf 7010555456314998652936) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056403) (lf 7010591501604692099110) (lf 2056403) (lf 2056403)) (lf 3277117)) (node (node (lf 864779649745617040) (lf 7822284265248361283614) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 139650863194294) (lf 101164465455116) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876165) (lf 104465953177656) (lf 1876165) (lf 1876165)) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 954873085252239432) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288653839) (lf 1044957718224109576) (lf 3288653839) (lf 3288653839)) (node (lf 12249052440094493458500) (lf 828752502127525924) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 139104933028069)) (node (node (lf 26939175837705) (lf 9150539907251877609496) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025331) (lf 5239505895649074839560) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728711) (lf 7010528450110397169700) (lf 1728711) (lf 1728711)) (lf 14093884496544365527102)) (node (node (lf 10330573028832560988168) (lf 139650862661696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1116998273120780468) (lf 127552476479496) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832804045) (lf 7231916403891613597738) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 810742502000967812) (lf 900825483422728232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 869299194036617376) (lf 10738581518) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16577781927) (lf 134153170223166) (lf 16577781927) (lf 16577781927)) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 13087637548) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 7600977387255553949740) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 8560081961807954444302) (lf 5302198343) (lf 5302198343)) (lf 16846250155)) (node (node (lf 10403045515) (lf 113259361976336) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 116010423418930) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 1071950180540858410) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114800375)) (node (node (lf 792721505079378056) (lf 13690830888) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015777091751) (lf 801728703729385480) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 8560145024297365651492) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 10671579283) (lf 136353669906516) (lf 10671579283) (lf 10671579283)) (node (lf 8389042221) (lf 1044923083876270092) (lf 8389042221) (lf 8389042221)) (node (lf 1013431976714764448) (lf 130853293113386) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 15033172035) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575394) (lf 9298167918430513791028) (lf 128654404575394) (lf 128654404575394)) (node (lf 99135754527527676485877828) (lf 127552879132686) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 17114718439)) (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100617462112403) (lf 1004399485067329574) (lf 100617462112403) (lf 100617462112403)) (node (lf 1744981) (lf 11946688562) (lf 1744981) (lf 1744981)) (lf 13872496543862660726840)) (node (node (lf 117110136316053) (lf 138550008840236) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813353) (lf 747672310303211528) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007691) (lf 6789194543922755797030) (lf 1007691) (lf 1007691)) (lf 3457321)) (node (node (lf 8191210140627843072142) (lf 1144001175226744862) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516127) (lf 7231889365801174908940) (lf 516127) (lf 516127)) (node (lf 1990819) (lf 11811815472) (lf 1990819) (lf 1990819)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 105564055535656) (lf 10134560903) (lf 10134560903)) (node (lf 11879686315) (lf 9298113881832055013440) (lf 11879686315) (lf 11879686315)) (node (lf 1663051) (lf 6789203541226405904404) (lf 1663051) (lf 1663051)) (lf 68727597867093)) (node (node (lf 7600770206283894702214) (lf 864774695634141208) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412501) (lf 1044957720908464176) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 6494001601647080685604) (lf 680007) (lf 680007)) (lf 16980599019)) (node (node (lf 12282159251) (lf 116560447045686) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 96766150443016) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056347) (lf 7231979452087373643814) (lf 2056347) (lf 2056347)) (lf 3506497)) (node (node (lf 1008911880453030032) (lf 9298077834343338311710) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 139650796011678) (lf 107761535320076) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369543845) (lf 8781695115361749106744) (lf 15369543845) (lf 15369543845)) (lf 3539327))) (node (node (node (lf 110511187370119) (lf 1144030866671910996) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449485327) (lf 1004399483322499084) (lf 7449485327) (lf 7449485327)) (node (lf 13758931085) (lf 1071946882005975076) (lf 13758931085) (lf 13758931085)) (lf 136905641205941)) (node (node (lf 10035389073414974177288) (lf 98966650126366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973625493) (lf 6493884492663606050824) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826967) (lf 8781415881189735350308) (lf 1826967) (lf 1826967)) (lf 1148555360443547838)) (node (node (lf 101715631349911) (lf 123158724870216) (lf 101715631349911) (lf 101715631349911)) (node (lf 516139) (lf 6493893502061884063756) (lf 516139) (lf 516139)) (node (lf 778319) (lf 9002803834970951778346) (lf 778319) (lf 778319)) (lf 3440975)) (node (node (lf 8412526040113556504708) (lf 1144019866924613672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 7010501416418004992014) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 134153572876356) (lf 66527500509225) (lf 66527500509225)) (lf 878296495538143256)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 8265096202707324796972) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 8560117990604973473806) (lf 13490512007) (lf 13490512007)) (lf 2072805)) (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055115281) (lf 127558315409512) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412361) (lf 828759099197292592) (lf 53331750412361) (lf 53331750412361)) (lf 16577880247)) (node (node (lf 12013707411) (lf 16643981352) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1044923083607834632) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 1044925280483409956) (lf 16711950553) (lf 16711950553)) (lf 3424537)) (node (node (lf 34636696870935) (lf 138553498501216) (lf 34636696870935) (lf 34636696870935)) (node (lf 532543) (lf 6493992581253686394892) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 7010591507102250238000) (lf 1892581) (lf 1892581)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 16912769148) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 9371810780636921724982) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 801728704534691860) (lf 128106595147973) (lf 128106595147973)) (lf 1958121)) (node (node (lf 2080514063) (lf 113259898847256) (lf 2080514063) (lf 2080514063)) (node (lf 8929043885775664726162) (lf 1044957720237375526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 1044939577892864062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1121531563521933528)) (node (node (lf 954862087250813074) (lf 109963242962996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953558553) (lf 6494019600652427411464) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 8781442903887011250214) (lf 1827037) (lf 1827037)) (lf 3359031)) (node (node (lf 123705863954585) (lf 7600869293167915466782) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341879) (lf 93467883945996) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 134152230699056) (lf 7047258149) (lf 7047258149)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 864790095440904244) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 1004380791356112904) (lf 11879686309) (lf 11879686309)) (node (lf 13893214411) (lf 9002839851673342902292) (lf 13893214411) (lf 13893214411)) (lf 68727329169461)) (node (node (lf 927828394254614662) (lf 9150359763266782461976) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638464533) (lf 1044957721445335096) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 747687703466000420) (lf 581655) (lf 581655)) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 139650191573046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297269) (lf 7231979435594699227144) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 107763280150566) (lf 6510321741) (lf 6510321741)) (lf 3342661)) (node (node (lf 1400995) (lf 9298167906335885885470) (lf 1400995) (lf 1400995)) (node (lf 106115691389105) (lf 738678309348737038) (lf 106115691389105) (lf 106115691389105)) (node (lf 6912794663) (lf 8560172060188781084734) (lf 6912794663) (lf 6912794663)) (lf 878288798419763216))) (node (node (node (lf 110511187435657) (lf 83572547584016) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228210703) (lf 1004392886386851854) (lf 4228210703) (lf 4228210703)) (node (lf 61028331806735) (lf 792724804620124198) (lf 61028331806735) (lf 61028331806735)) (lf 139104664330421)) (node (node (lf 97316511015053) (lf 112160789856286) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098979476296319140) (lf 6272532570977943535624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002143725928598) (lf 792723699739787300) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195139)) (node (node (lf 101715094446217) (lf 113263388508236) (lf 101715094446217) (lf 101715094446217)) (node (lf 1007659) (lf 8781289767206029213708) (lf 1007659) (lf 1007659)) (node (lf 1827023) (lf 97867943788586) (lf 1827023) (lf 1827023)) (lf 3391829)) (node (node (lf 126456052375714) (lf 6715425585324827770924) (lf 126456052375714) (lf 126456052375714)) (node (lf 97926681079912863791333380) (lf 8781388847497343172622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136904835915977) (lf 900827138058944536)))) (node (node (node (node (lf 1597579) (lf 13691543628) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 7527136372163099492404) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 8781505941087655018510) (lf 1646665) (lf 1646665)) (lf 2072749)) (node (node (lf 9887797121270329483268) (lf 9298023783451228373008) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751766673) (lf 1004393987374891044) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535388905489) (lf 1071953479075741744) (lf 44535388905489) (lf 44535388905489)) (lf 9372063017957968363702)) (node (node (lf 46730922074117) (lf 100067101294636) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642742935) (lf 6272631650169745866760) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 134151425392676) (lf 16711884953) (lf 16711884953)) (lf 3359007)) (node (node (lf 10551960982613777367054) (lf 139654889193596) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 6789149493632830849036) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 7231979457584931782704) (lf 1876131) (lf 1876131)) (lf 3260777))) (node (node (node (lf 13221601413) (lf 878296495940796446) (lf 13221601413) (lf 13221601413)) (node (lf 3020251173) (lf 9150593966940080570422) (lf 3020251173) (lf 3020251173)) (node (lf 119310502109321) (lf 6789140490831622602772) (lf 119310502109321) (lf 119310502109321)) (lf 15973810352)) (node (node (lf 87420906365067) (lf 138548666662936) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639475) (lf 1004407181917274154) (lf 3825639475) (lf 3825639475)) (node (lf 9003002018649834406084) (lf 13154648132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1121531562716496056)) (node (node (lf 2080579607) (lf 123157382692916) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 8560054936911655288840) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 7010564480006927826982) (lf 1810587) (lf 1810587)) (lf 3506487)) (node (node (lf 106113677861009) (lf 9150404802561591132190) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117047) (lf 8781442889593360089100) (lf 140200686117047) (lf 140200686117047)) (node (lf 16443580645) (lf 104465550524466) (lf 16443580645) (lf 16443580645)) (lf 3391869))) (node (node (node (lf 1122313) (lf 1008913531800387648) (lf 1122313) (lf 1122313)) (node (lf 4228259883) (lf 1004396184519131144) (lf 4228259883) (lf 4228259883)) (node (lf 8634004080183119200394) (lf 747687708834709540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905641320629)) (node (node (lf 44531361898509) (lf 7822320290746845429784) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852171301) (lf 14966833214) (lf 7852171301) (lf 7852171301)) (node (lf 1827033) (lf 91270471270436) (lf 1827033) (lf 1827033)) (lf 139105000128732)) (node (node (lf 10330428896601853558792) (lf 116561118134336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 104462731952136) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 8781695105466144456742) (lf 8389369933) (lf 8389369933)) (lf 3424585)) (node (node (lf 88255274414894044227608610) (lf 1144013269854748712) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194036617376) (lf 801728704132038670) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257831) (lf 12751339582) (lf 15638257831) (lf 15638257831)) (lf 900827137522073616))) (node (node (node (lf 900803497552822404) (lf 86871082516496) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449600015) (lf 1044951121556996110) (lf 7449600015) (lf 7449600015)) (node (lf 100949364644900102929465358) (lf 1044926383753330726) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9150688575524852891828)) (node (node (lf 88520417976457) (lf 136350046027806) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 8781289765007005958152) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 6789203550022498926628) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 138552156323916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 532525) (lf 6493920523659648335884) (lf 532525) (lf 532525)) (node (lf 12986944728738600517712) (lf 8781505956480817807402) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)) (node (node (lf 26940786663461) (lf 8264952087519248678956) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 91268994875406) (lf 117111478853765) (lf 117111478853765)) (lf 16712016073) (lf 1144021517937393688))))) (node (node (node (node (node (lf 1106053) (lf 11543085091) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 7600959372857044434988) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 6789194530728616263694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846282987)) (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 122606687879206) (lf 1450033) (lf 1450033)) (node (lf 999912930287337614) (lf 828755800662409258) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447)) (node (node (lf 720655664502898824) (lf 12214255656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 747685508200841224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 8781478931584518651940) (lf 5973286937) (lf 5973286937)) (lf 3375377)) (node (node (lf 7969822190145161560200) (lf 138552290541646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362510381) (lf 828750301762093068) (lf 4362510381) (lf 4362510381)) (node (lf 123709890961569) (lf 1044928579018293290) (lf 123709890961569) (lf 123709890961569)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 8265042163909842763828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120437257) (lf 1044913185855504398) (lf 44535120437257) (lf 44535120437257)) (lf 8523735119)) (node (node (lf 112711552868493) (lf 10200875032) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 1044957720103157796) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1044932980823097394) (lf 1728707) (lf 1728707)) (lf 13872496543863466164280)) (node (node (lf 117110136283283) (lf 116559775957036) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 6494001586253917896712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 8781415882289246978086) (lf 761883) (lf 761883)) (lf 3522847)) (node (node (lf 8191075032088930599054) (lf 1008893184392364062) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516151) (lf 6567806579146423091212) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 8560172052492199690288) (lf 1925315) (lf 1925315)) (lf 3195253))) (node (node (node (lf 2617319431) (lf 1144021518340046878) (lf 2617319431) (lf 2617319431)) (node (lf 3288702989) (lf 9298077853035035983936) (lf 3288702989) (lf 3288702989)) (node (lf 8560262138234951729288) (lf 7010555462912068419604) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846315699)) (node (node (lf 113810124955787) (lf 9371657641756916432920) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187605) (lf 950357389721616432) (lf 3557187605) (lf 3557187605)) (node (lf 729159) (lf 15973220462) (lf 729159) (lf 729159)) (lf 1040507)) (node (node (lf 10268893319) (lf 109963377180726) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 7231916385199915925512) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728667) (lf 828753596270444582) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 1008894837821472912) (lf 9150449838557864919070) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019871287656606) (lf 855760900383555596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876133) (lf 107764488110136) (lf 1876133) (lf 1876133)) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 1008918479804039244) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485351) (lf 14966390792) (lf 7449485351) (lf 7449485351)) (node (lf 100344237589254090412032012) (lf 855774099891798052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104933028053)) (node (node (lf 44531361882121) (lf 9150593950447406153752) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 720652915320127496) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023635) (lf 7231889378995314442276) (lf 2023635) (lf 2023635)) (lf 14093884494345342271550)) (node (node (lf 10330573028832560971784) (lf 112163608428616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1116994424628740248) (lf 720654015100207116) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980353237) (lf 792726998274670634) (lf 16980353237) (lf 16980353237)) (lf 3457357)) (node (node (lf 1026919682631049378) (lf 918839882200645672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115221553312) (lf 6125057700878335901710) (lf 106115221553312) (lf 106115221553312)) (node (lf 15503777959) (lf 1098986069003206724) (lf 15503777959) (lf 15503777959)) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 8265060173910305767468) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 8781442890692871716878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15772246187)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 4362477609) (lf 122607493185586) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 1098971778305130538) (lf 44535523156041) (lf 44535523156041)) (lf 16712130791)) (node (node (lf 792721505079361672) (lf 13825065000) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091735) (lf 828750301493657608) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 8781505953182282924068) (lf 16711885013) (lf 16711885013)) (lf 3293461)) (node (node (lf 10671579275) (lf 138552693194836) (lf 10671579275) (lf 10671579275)) (node (lf 1423205656265392172) (lf 1098966279404814348) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 123709958095008) (lf 134151828045866) (lf 123709958095008) (lf 123709958095008)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 7379562420672666271798) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 134149948997646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911055)) (node (node (lf 918828891447050372) (lf 105563317338136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133602945179827) (lf 1004400584578973734) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 1044936279357980728) (lf 64327135043605) (lf 64327135043605)) (lf 13872496542763149099064)) (node (node (lf 117110136283269) (lf 139649520484396) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 8560036922513145774088) (lf 31339772813337) (lf 31339772813337)) (node (lf 614427) (lf 7010555472807673069606) (lf 614427) (lf 614427)) (lf 3359023)) (node (node (lf 8191210140077751713934) (lf 9371720695450234617886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1040447) (lf 765688907835981836) (lf 1040447) (lf 1040447)) (node (lf 8929278100447367282850) (lf 8781695110963702595632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 9371900858127027437632) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 7010564470111323176980) (lf 5302231115) (lf 5302231115)) (lf 68727597867061)) (node (node (lf 927820697673220230) (lf 1116976278524985368) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825639461) (lf 14161412144) (lf 3825639461) (lf 3825639461)) (node (lf 778311) (lf 6567788577942053109796) (lf 778311) (lf 778311)) (lf 17114816755)) (node (node (lf 10671546503) (lf 123157516910646) (lf 10671546503) (lf 10671546503)) (node (lf 66524279021593) (lf 7010591485112017682440) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956932425629850) (lf 8560145025396877279270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522881)) (node (node (lf 303139) (lf 9150512888952648220702) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9395896332) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 127555697705016) (lf 7449944167) (lf 7449944167)) (lf 878285499884830736))) (node (node (node (lf 84122371432581) (lf 1135030264486920288) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228210727) (lf 1071979316256817164) (lf 4228210727) (lf 4228210727)) (node (lf 14832738445) (lf 1098968479770247204) (lf 14832738445) (lf 14832738445)) (lf 136905641074869)) (node (node (lf 10035389090457605750792) (lf 100066161770526) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 76974940848136) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023623) (lf 93469494558756) (lf 2023623) (lf 2023623)) (lf 1148555359906676926)) (node (node (lf 101715094462601) (lf 136352864600136) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 7010402336126691033100) (lf 417835) (lf 417835)) (node (lf 1040479) (lf 96768432144426) (lf 1040479) (lf 1040479)) (lf 3457359)) (node (node (lf 1368103) (lf 927851479636181032) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7231862345302922264590) (lf 1663171) (lf 1663171)) (node (lf 13282128667113555558440) (lf 1071984262045827152) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 878300893584719896)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 9150593961442522431532) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 8781478919489890746382) (lf 15503843527) (lf 15503843527)) (lf 1876173)) (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1310803) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523123217) (lf 855780696961564720) (lf 44535523123217) (lf 44535523123217)) (lf 17114783975)) (node (node (lf 7748434236364146507923) (lf 16912449576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1098966279136378888) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272217) (lf 11006509092) (lf 15101272217) (lf 15101272217)) (lf 3473689)) (node (node (lf 10551960965571011592206) (lf 139653010145376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 6567779557548658819084) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 7231952435987167510576) (lf 1925349) (lf 1925349)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 9150503894947532996662) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 855771900063236116) (lf 110514274869385) (lf 110514274869385)) (lf 1958065)) (node (node (lf 43432789811215) (lf 116558433779736) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 14966636582) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704738771093) (lf 1071961175657136190) (lf 134704738771093) (lf 134704738771093)) (lf 1121531563521933496)) (node (node (lf 954862087049461892) (lf 112162266251316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023607) (lf 7010528434717234380808) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 9002803832771928522790) (lf 1810643) (lf 1810643)) (lf 3408183)) (node (node (lf 106113677910161) (lf 8264952079822667284510) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823216672799) (lf 6789194529629104635916) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 9002839868166017318962) (lf 7852564549) (lf 7852564549)) (lf 3473785))) (node (node (node (lf 11208417415) (lf 878307492533633076) (lf 11208417415) (lf 11208417415)) (node (lf 11611185293) (lf 122606285029384) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 101165002326036) (lf 13758980235) (lf 13758980235)) (lf 112434676543674628493180980)) (node (node (lf 1187857) (lf 7084369463003828371480) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 14966784056) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 8560036937906308562980) (lf 974871) (lf 974871)) (lf 1711436586065756252)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 855758701360300040) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 1044926379995037734) (lf 8389402717) (lf 8389402717)) (lf 3293511)) (node (node (lf 1466531) (lf 864790088797028392) (lf 1466531) (lf 1466531)) (node (lf 106115691389089) (lf 747685508603494414) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040927463) (lf 9002893917958615629886) (lf 16040927463) (lf 16040927463)) (lf 107212047712272))) (node (node (node (lf 684626317392527492) (lf 7084234350616960499728) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600043) (lf 1004396184921784334) (lf 7449600043) (lf 7449600043)) (node (lf 61028197556295) (lf 801732003874881574) (lf 61028197556295) (lf 61028197556295)) (lf 9298276040563618513108)) (node (node (lf 88520417992841) (lf 113260301500446) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476296319124) (lf 6493893499862860808200) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 8560081973902582349860) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 101715631349897) (lf 116561923440716) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228276267) (lf 78074720927756) (lf 4228276267) (lf 4228276267)) (node (lf 2089183) (lf 8560118005998136262698) (lf 2089183) (lf 2089183)) (lf 3473749)) (node (node (lf 126455045701766) (lf 7379508371979579588652) (lf 126455045701766) (lf 126455045701766)) (node (lf 97926681115943859833552900) (lf 6789149494732342476814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712016101) (lf 927848735823216664)))) (node (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 7600923348458071916596) (lf 57728186064937) (lf 57728186064937)) (node (lf 40136939708425) (lf 9002866869972572291086) (lf 40136939708425) (lf 40136939708425)) (lf 1679533)) (node (node (lf 95117487743115) (lf 7527172381168909221904) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953460909) (lf 1004396186398179364) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 1098975076840013872) (lf 53331750395921) (lf 53331750395921)) (lf 2039929)) (node (node (lf 46732801155093) (lf 105564659515436) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 6493992579054663139336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187708924056) (lf 6494019617145101828134) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3408159)) (node (node (lf 86441664369572064459407374) (lf 810734797835272222) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 7010510422517748121612) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 8560145030894435418160) (lf 1925351) (lf 1925351)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 878307491057238046) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 9371954895824997842998) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 9002749779680795328532) (lf 128106595131529) (lf 128106595131529)) (lf 7852679219)) (node (node (lf 113809185431691) (lf 139648178307096) (lf 113809185431691) (lf 113809185431691)) (node (lf 31339638579237) (lf 1044957720505810986) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 134151156957264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1121530463204868280)) (node (node (lf 3691192343) (lf 136351522422836) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 8781415865796572561416) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 8560090982201348735014) (lf 2056415) (lf 2056415)) (lf 3522871)) (node (node (lf 123705863905425) (lf 9297978755151535980574) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200686117023) (lf 9002803818478277361676) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241477) (lf 11946033202) (lf 15638241477) (lf 15638241477)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 1135014321366990912) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288686607) (lf 1004399483054063624) (lf 3288686607) (lf 3288686607)) (node (lf 1679437) (lf 765702107344224292) (lf 1679437) (lf 1679437)) (lf 139104664576213)) (node (node (lf 26939175854089) (lf 9150485864056349065240) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852171285) (lf 680016) (lf 7852171285) (lf 7852171285)) (node (lf 1777863) (lf 6494019616045590200356) (lf 1777863) (lf 1777863)) (lf 2089087)) (node (node (lf 10330573011789929414664) (lf 123158187999296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136902151184565) (lf 882780299124572168) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 88255274414894044026257412) (lf 864791188308672552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624272048) (lf 828750301896310798) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577847527) (lf 8781695118660283990078) (lf 16577847527) (lf 16577847527)) (lf 918841536031588368))) (node (node (node (lf 900803498022609030) (lf 9664004112) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142328842870677880846) (lf 1044957718626762766) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 100949364644900102929432590) (lf 1071947981517602854) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298262528114529304756)) (node (node (lf 97316510998665) (lf 138549069316126) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 78074452492296) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 7010564478907416199204) (lf 6510288969) (lf 6510288969)) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 139651667968076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1024065) (lf 81373255860236) (lf 1024065) (lf 1024065)) (node (lf 12986944728738600517712) (lf 104465013653546) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599)) (node (node (lf 31338833174565) (lf 9150395803058917769260) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 6494019603950962294798) (lf 117111747289221) (lf 117111747289221)) (lf 1117020816129425608) (lf 10940039198))))) (node (node (node (node (node (lf 1138821) (lf 11544059948) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 8265042159511796252716) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 7010555459613533536270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943819)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 3288703017) (lf 122606956314666) (lf 3288703017) (lf 3288703017)) (node (lf 1071978770998050958) (lf 882798996190953514) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8523800631)) (node (node (lf 792713258540826760) (lf 12885426216) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015777091763) (lf 765699906710355976) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 9002839860469435924516) (lf 8120901657) (lf 8120901657)) (lf 3440913)) (node (node (lf 1269787) (lf 139651802185806) (lf 1269787) (lf 1269787)) (node (lf 8389140533) (lf 882793497290637324) (lf 8389140533) (lf 8389140533)) (node (lf 123709958095064) (lf 11409162282) (lf 123709958095064) (lf 123709958095064)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8265096207105371308084) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 9530114062) (lf 57729259970569) (lf 57729259970569)) (lf 17114718443)) (node (node (lf 774698310208405636) (lf 94568200896536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 1071979317867429924) (lf 3691421747) (lf 3691421747)) (node (lf 1990867) (lf 1071954578587369522) (lf 1990867) (lf 1990867)) (lf 13872496543863466033208)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 6789149491433807593480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 93469628776486) (lf 680011) (lf 680011)) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 1116979577059868702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 6789167508031340363788) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 107763951239216) (lf 1925283) (lf 1925283)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 107214463729704) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 8265096213702441074752) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258696) (lf 9002803822876323872788) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9224480056519836713138)) (node (node (lf 113810124955783) (lf 810731499300388888) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171315) (lf 950360688256548912) (lf 7852171315) (lf 7852171315)) (node (lf 974937) (lf 16375873652) (lf 974937) (lf 974937)) (lf 17114833147)) (node (node (lf 12282175639) (lf 112162400469046) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 792708306576998408) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 8560118003799113007142) (lf 2056395) (lf 2056395)) (lf 3375425)) (node (node (lf 1008911880453079192) (lf 9371810767442782191646) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139650863194270) (lf 8781505939988143390732) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443547845) (lf 1044936275599687736) (lf 16443547845) (lf 16443547845)) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 1008922877850550356) (lf 84122371432583) (lf 84122371432583)) (node (lf 4228259855) (lf 122606285062156) (lf 4228259855) (lf 4228259855)) (node (lf 12249052440094493458444) (lf 90170691551268) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104933028021)) (node (node (lf 44533509398541) (lf 10603528222) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 6124949611188743929864) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 765702101975515172) (lf 1827015) (lf 1827015)) (lf 115457101795695841518534718)) (node (node (lf 88520954929301) (lf 113263120072776) (lf 88520954929301) (lf 88520954929301)) (node (lf 1116998273120780440) (lf 6051171644292049518604) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16980353229) (lf 8560081977201117233194) (lf 16980353229) (lf 16980353229)) (lf 3359055)) (node (node (lf 1026915284114751620) (lf 1116998268757737512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 6272631653468280750094) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 13153992772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 878288798956634136)))) (node (node (node (node (lf 1138823) (lf 13087703092) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 9150503889449974857772) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 96766553096206) (lf 13893181639) (lf 13893181639)) (lf 2072811)) (node (node (lf 11476885643) (lf 123154966773776) (lf 11476885643) (lf 11476885643)) (node (lf 3288670225) (lf 122607895838776) (lf 3288670225) (lf 3288670225)) (node (lf 53331750412365) (lf 11409817642) (lf 53331750412365) (lf 53331750412365)) (lf 16712130743)) (node (node (lf 3422724115) (lf 14227767336) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 882793497022201864) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368537) (lf 104464611000356) (lf 14564368537) (lf 14564368537)) (lf 3375385)) (node (node (lf 86871821664394) (lf 139652204838996) (lf 86871821664394) (lf 86871821664394)) (node (lf 1564735) (lf 10738565132) (lf 1564735) (lf 1564735)) (node (lf 123709958062240) (lf 8781451916583824146480) (lf 123709958062240) (lf 123709958062240)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 9463472261) (lf 9463472261)) (node (lf 1053936882281627786) (lf 7822284278442500816950) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 738678309751390228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17114718415)) (node (node (lf 918828891648401540) (lf 109961363914776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 819754100241744018) (lf 1004403883113906214) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 102762974726248130400632900) (lf 1071957877122252856) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905775554793)) (node (node (lf 810731505810817156) (lf 100067638165556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 9002758780282980319240) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007643) (lf 792724799251415078) (lf 1007643) (lf 1007643)) (lf 3457327)) (node (node (lf 88521357598865) (lf 6715425577628246376478) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341855) (lf 8560054939110678544396) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 127555160834096) (lf 7852597349) (lf 7852597349)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 900827139401121836) (lf 13355786375) (lf 13355786375)) (node (lf 11611234469) (lf 8265096218100487585864) (lf 11611234469) (lf 11611234469)) (node (lf 7181279307) (lf 9002812830075578630164) (lf 7181279307) (lf 7181279307)) (lf 66528306045013)) (node (node (lf 927828394321764490) (lf 7822194189957278826520) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639445) (lf 14966718512) (lf 3825639445) (lf 3825639445)) (node (lf 778263) (lf 6789149506826970382372) (lf 778263) (lf 778263)) (lf 17114816747)) (node (node (lf 12282224791) (lf 136351656640566) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719541) (lf 8560117987306438590472) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 8781505954281794551846) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 1351843) (lf 9298086841542593069086) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 127552744914956) (lf 4362543153) (lf 4362543153)) (node (lf 7047274567) (lf 134152767569976) (lf 7047274567) (lf 7047274567)) (lf 10939924496))) (node (node (node (lf 110510650499205) (lf 1144037463741677664) (lf 110510650499205) (lf 110510650499205)) (node (lf 2886000655) (lf 14161117196) (lf 2886000655) (lf 2886000655)) (node (lf 990904631520952460) (lf 11007164452) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104664461525)) (node (node (lf 79724190736521) (lf 105563719991326) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 720654014831771656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 6789194542823244169252) (lf 1630359) (lf 1630359)) (lf 1148553160883421374)) (node (node (lf 88520954912905) (lf 138551887888456) (lf 88520954912905) (lf 88520954912905)) (node (lf 417819) (lf 639588118269378572) (lf 417819) (lf 417819)) (node (lf 778271) (lf 8560090984400371990570) (lf 778271) (lf 778271)) (lf 3539279)) (node (node (lf 3691323431) (lf 1117002666804314152) (lf 3691323431) (lf 3691323431)) (node (lf 1613893) (lf 738668409583337486) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 15570108496) (lf 16712016103) (lf 16712016103)) (lf 878301993096364056)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 7084369478396991160372) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 101164599672846) (lf 13893165191) (lf 13893165191)) (lf 1876141)) (node (node (lf 42334217707533) (lf 9150296708473952649232) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416572945) (lf 1728672) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412305) (lf 96767761317936) (lf 53331750412305) (lf 53331750412305)) (lf 17114783927)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 10738532360) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 8781695104366632828964) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 10551960982613777399830) (lf 138555109113976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 7010501415318493364236) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 8560118009296671146032) (lf 1990885) (lf 1990885)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (node (lf 3288703019) (lf 9150512902146787754038) (lf 3288703019) (lf 3288703019)) (node (lf 128106595147913) (lf 1098966279941685268) (lf 128106595147913) (lf 128106595147913)) (lf 16040927409)) (node (node (lf 5301739535) (lf 123155503644696) (lf 5301739535) (lf 5301739535)) (node (lf 1089971177395601554) (lf 1004399485335765034) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 12751994942) (lf 134705007206597) (lf 134705007206597)) (lf 1121531563521802424)) (node (node (lf 954862087250813060) (lf 113261777895476) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339772715033) (lf 7231889363602151653384) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 96768163708966) (lf 1810635) (lf 1810635)) (lf 3424567)) (node (node (lf 123705863954577) (lf 9150395795362336374814) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 7010555458514021908492) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 101167015591986) (lf 6778560549) (lf 6778560549)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 878307492667850806) (lf 13356032135) (lf 13356032135)) (node (lf 792728653582860428) (lf 1004392885984198664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772278987) (lf 104463537258516) (lf 15772278987) (lf 15772278987)) (lf 139104933028083)) (node (node (lf 9346855575561) (lf 9150404799263056248856) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 1044957721847988286) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 8781397866791225835556) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599029)) (node (node (lf 31337759301641) (lf 112163071557696) (lf 31337759301641) (lf 31337759301641)) (node (lf 136902151184567) (lf 8560145008904202862600) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820749) (lf 1098969576328790054) (lf 6241820749) (lf 6241820749)) (lf 3375433)) (node (node (lf 1351717) (lf 1008905279020367912) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 765699907113009166) (lf 106115691323553) (lf 106115691323553)) (node (lf 16577798375) (lf 107764890763326) (lf 16577798375) (lf 16577798375)) (lf 878301992559493136))) (node (node (node (lf 7379382255801213173892) (lf 9150269686876188377104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449436175) (lf 1004403881503293454) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929465414) (lf 828753601639153702) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298276040563618513076)) (node (node (lf 97316511015049) (lf 116558836432926) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098977826827436180) (lf 7010402333927667777544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 8781442902787499622436) (lf 5973385289) (lf 5973385289)) (lf 3482023)) (node (node (lf 119307817394313) (lf 123158993305676) (lf 119307817394313) (lf 119307817394313)) (node (lf 11585104751532353863706) (lf 720657313635139596) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1826975) (lf 8781478934883053535274) (lf 1826975) (lf 1826975)) (lf 3539285)) (node (node (lf 1035927981061849222) (lf 7527082324569524437036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747322053) (lf 8560036925811680657422) (lf 117111747322053) (lf 117111747322053)) (lf 15638241481) (lf 954870333587488792)))) (node (node (node (node (lf 1597587) (lf 13825761358) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 7822284277342989189172) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 882783597659455502) (lf 57729796874311) (lf 57729796874311)) (lf 16980222125)) (node (node (lf 112709673787531) (lf 9150485859658302554128) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686289) (lf 1004399484933111844) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 11812470832) (lf 53331750363153) (lf 53331750363153)) (lf 66528440295481)) (node (node (lf 10182981059645083369476) (lf 109962706092076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 8560027915313891016712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 6567806593440074252326) (lf 761939) (lf 761939)) (lf 3440927)) (node (node (lf 88521357582479) (lf 864777994169024542) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 747674509326467084) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 8781505959779352690736) (lf 1990887) (lf 1990887)) (lf 3342697))) (node (node (node (lf 13221666949) (lf 918841536971112478) (lf 13221666949) (lf 13221666949)) (node (lf 3020251149) (lf 7600959383852160712768) (lf 3020251149) (lf 3020251149)) (node (lf 1044953874296258756) (lf 90169885884436) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16846332147)) (node (node (lf 87420906365063) (lf 711652306692849688) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579221) (lf 1071979318270083114) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 1310800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056315)) (node (node (lf 3691241495) (lf 138550545711156) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023605) (lf 93467615510536) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826971) (lf 8781451911086266007590) (lf 1826971) (lf 1826971)) (lf 3391803)) (node (node (lf 123708011454617) (lf 9371765731446508404766) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551833759) (lf 96766418878476) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 134152364916786) (lf 15638241445) (lf 15638241445)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 1144021520621748288) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485355) (lf 1004403881100640264) (lf 7449485355) (lf 7449485355)) (node (lf 44535388872717) (lf 792723705108496420) (lf 44535388872717) (lf 44535388872717)) (lf 139104664576181)) (node (node (lf 44531361898505) (lf 9298086838244058185752) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 15571083368) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023641) (lf 6567806592340562624548) (lf 2023641) (lf 2023641)) (lf 14093884496544902529118)) (node (node (lf 10330573028832560988180) (lf 136352327729216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 136901614280857) (lf 107761266884616) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305037) (lf 6789194546121779052586) (lf 15101305037) (lf 15101305037)) (lf 3539273)) (node (node (lf 99517413499013) (lf 1116992771199516712) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624272032) (lf 87970460336142) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911047) (lf 127556100358206) (lf 16040911047) (lf 16040911047)) (lf 1008913528579162128))) (node (node (node (lf 900803498022609028) (lf 94567664025616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567661961230) (lf 1071979316391034894) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 100949364644899552838074382) (lf 11141382182) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9298276040562678857908)) (node (node (lf 97317584773261) (lf 139648580960286) (lf 97317584773261) (lf 97317584773261)) (node (lf 93694038668630720082395158) (lf 6789068426640514777096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967257) (lf 9002812838871671652388) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 7969822190145161576596) (lf 116562057658446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 434221) (lf 738678309214519308) (lf 434221) (lf 434221)) (node (lf 1585320401457348696) (lf 882798990822244394) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490135)) (node (node (lf 22542605918217) (lf 9371756731943835041836) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 6789167509130851991566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1958123) (lf 13087522846))))) (node (node (node (node (node (lf 1204357) (lf 11543273516) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 9150485875051465343020) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 792711605111881742) (lf 1630279) (lf 1630279)) (lf 16040943787)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 122607358967856) (lf 4362477613) (lf 4362477613)) (node (lf 1071978770998018190) (lf 1044928582776586282) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130803)) (node (node (lf 792721505079378060) (lf 13422362664) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 101717107957927) (lf 792721504474628104) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 101166076067876) (lf 15101272277) (lf 15101272277)) (lf 3457297)) (node (node (lf 253979) (lf 123159530176596) (lf 253979) (lf 253979)) (node (lf 8389140525) (lf 87970326118412) (lf 8389140525) (lf 8389140525)) (node (lf 1013431976714764448) (lf 127554758180906) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375457))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 368683) (lf 9150593965840568942644) (lf 368683) (lf 368683)) (node (lf 57729796874249) (lf 8781695092272004923406) (lf 57729796874249) (lf 57729796874249)) (lf 16040943823)) (node (node (lf 918813498284261508) (lf 98966247473176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7717969971) (lf 950356289538883622) (lf 7717969971) (lf 7717969971)) (node (lf 1728659) (lf 1098976176351641650) (lf 1728659) (lf 1728659)) (lf 113643491687329514818043960)) (node (node (lf 117108257235077) (lf 136350985551916) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 7010510420318724866056) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 6567833615037838524454) (lf 679963) (lf 679963)) (lf 3326245)) (node (node (lf 8191210140627843104910) (lf 1134993975837786142) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 7010528436916257636364) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1044931877553176624) (lf 1990851) (lf 1990851)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 100066497314856) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 9150539929242110165056) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044953874296242312) (lf 96766955749396) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2007157)) (node (node (lf 711647915559436422) (lf 819738698689347608) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 29140480991253) (lf 1004403883784994864) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 6272640672762163413028) (lf 729111) (lf 729111)) (lf 16980599027)) (node (node (lf 10671546515) (lf 113261912113206) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023593) (lf 8560081958509419560968) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 101166210285606) (lf 1663131) (lf 1663131)) (lf 3440961)) (node (node (lf 1008911880453079184) (lf 9150503881753393463326) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 104463000387596) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443547813) (lf 12348686392) (lf 16443547813) (lf 16443547813)) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 1135023667417153620) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600049) (lf 1004392886252634124) (lf 7449600049) (lf 7449600049)) (node (lf 13758980237) (lf 1044925284241702948) (lf 13758980237) (lf 13758980237)) (lf 136905641205973)) (node (node (lf 44533509398537) (lf 94568603549726) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 6272523563778688778248) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 8560054952304818077732) (lf 2023647) (lf 2023647)) (lf 1148555360443678942)) (node (node (lf 88520954929289) (lf 116561655005256) (lf 88520954929289) (lf 88520954929289)) (node (lf 516147) (lf 6272532573176966791180) (lf 516147) (lf 516147)) (node (lf 794719) (lf 8781442906086034505770) (lf 794719) (lf 794719)) (lf 3408207)) (node (node (lf 1026919682161262724) (lf 1135012667535654952) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 6493992582353198022670) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 107212584583192)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 8265069181109560524844) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 8781451897892126474254) (lf 15503794375) (lf 15503794375)) (lf 1925293)) (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (node (lf 4362477585) (lf 122608298491966) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 801737501433020464) (lf 44535523155985) (lf 44535523155985)) (lf 17114783987)) (node (node (lf 10403094675) (lf 15033172008) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 87970057682952) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 107763145932836) (lf 15101272265) (lf 15101272265)) (lf 3408153)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 6272631652368769122316) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 97868346441776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (node (lf 128654337392778) (lf 9150449851752004452406) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527527676485861384) (lf 765699907515662356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1144045712696983758)) (node (node (lf 1171471) (lf 112160387203096) (lf 1171471) (lf 1171471)) (node (lf 1089971177462849698) (lf 1004407181648838694) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 102762089264516544363790356) (lf 12349341752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641238745)) (node (node (lf 954846693886673028) (lf 105565196386356) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558569) (lf 91268592222216) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 8560081975002093977638) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260721)) (node (node (lf 106113677910169) (lf 7527082316872943042590) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228309023) (lf 9002776796880513089548) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 130853695766576) (lf 7047258181) (lf 7047258181)) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1116999921515298860) (lf 11208351879) (lf 11208351879)) (node (lf 11611234445) (lf 9150593983432754987092) (lf 11611234445) (lf 11611234445)) (node (lf 5302214667) (lf 97866467393556) (lf 5302214667) (lf 5302214667)) (lf 66528305913909)) (node (node (lf 927828394321764486) (lf 8264916047727113371672) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852204085) (lf 1004407182856798264) (lf 7852204085) (lf 7852204085)) (node (lf 974919) (lf 7010510435711887654948) (lf 974919) (lf 974919)) (lf 1144052860663513322)) (node (node (lf 12282159239) (lf 138550679928886) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 101164197019656) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 104464745218086) (lf 6510321749) (lf 6510321749)) (lf 3227973)) (node (node (lf 1368227) (lf 9150593953745941037086) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 134149814779916) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274535) (lf 882809985938522174) (lf 7047274535) (lf 7047274535)) (lf 13087408144))) (node (node (node (lf 110511187370117) (lf 1144052856904466556) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449436199) (lf 122606285078542) (lf 7449436199) (lf 7449436199)) (node (lf 44535523139655) (lf 765703206855852070) (lf 44535523139655) (lf 44535523139655)) (lf 139104664461493)) (node (node (lf 88520417992845) (lf 109961766567966) (lf 88520417992845) (lf 88520417992845)) (node (lf 828761849185206420) (lf 6051171642093026263048) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2023575) (lf 7010555471708161441828) (lf 2023575) (lf 2023575)) (lf 9408965512754617893054)) (node (node (lf 101715631349909) (lf 139651399532616) (lf 101715631349909) (lf 101715631349909)) (node (lf 1007667) (lf 8559928838321111941132) (lf 1007667) (lf 1007667)) (node (lf 1843423) (lf 8781451913285289263146) (lf 1843423) (lf 1843423)) (lf 3375445)) (node (node (lf 100066766635142) (lf 1135030259721961512) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734412161093) (lf 8560027918612425900046) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 15972810832) (lf 15638257865) (lf 15638257865)) (lf 878307490654584856)))) (node (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 8264961099116549947444) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 855761999895183374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2072781)) (node (node (lf 9887652990688889487364) (lf 1116971880478474256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215908654132547092496) (lf 1826976) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750395977) (lf 1044931881311469616) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943)) (node (node (lf 46730922074131) (lf 98967589650476) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505322675) (lf 6125057697579801018376) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564270233) (lf 127554355527716) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 10551960982613777399822) (lf 139654620758136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 90169349013516) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 101166881374256) (lf 1876163) (lf 1876163)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 9371900852629469298742) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 6567779561946705330196) (lf 128107668906181) (lf 128107668906181)) (lf 1908913)) (node (node (lf 5301854223) (lf 136349643374616) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 1004403883382341674) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 107762877595716) (lf 134704470204565) (lf 134704470204565)) (lf 9187586568371679461560)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 765686708812726280) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 6789203551122010554406) (lf 2056413) (lf 2056413)) (lf 3473719)) (node (node (lf 123708011454623) (lf 8264961087021922041886) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372703) (lf 792710505600253964) (lf 106115691372703) (lf 106115691372703)) (node (lf 1908965) (lf 8560145031993947045938) (lf 1908965) (lf 1908965)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 954870336271843392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288686631) (lf 1004393985495842824) (lf 3288686631) (lf 3288686631)) (node (lf 13893197963) (lf 9002893894868871446548) (lf 13893197963) (lf 13893197963)) (lf 136905641320661)) (node (node (lf 26939175854093) (lf 9297978751853001097240) (lf 26939175854093) (lf 26939175854093)) (node (lf 3557072917) (lf 1071979319612260414) (lf 3557072917) (lf 3557072917)) (node (lf 1777875) (lf 9002758795676143108132) (lf 1777875) (lf 1777875)) (lf 16980549853)) (node (node (lf 31337759285257) (lf 113262583201856) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297241) (lf 8781505937789120135176) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369941) (lf 11140726822) (lf 8389369941) (lf 8389369941)) (lf 3408201)) (node (node (lf 29140078370853) (lf 1116991671687872552) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288670369) (lf 792721504877281294) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257863) (lf 1044939574134571070) (lf 15638257863) (lf 15638257863)) (lf 878307490117713936))) (node (node (node (lf 900799099506311300) (lf 9297843639466133225488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449403407) (lf 1004407180038225934) (lf 7449403407) (lf 7449403407)) (node (lf 100948774286038799349235726) (lf 91270203179046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298276040563618382004)) (node (node (lf 97317584773263) (lf 123155906297886) (lf 97317584773263) (lf 97317584773263)) (node (lf 1098979476296204436) (lf 639585919246123016) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901717) (lf 96768029491236) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 119309428007049) (lf 136353133035596) (lf 119309428007049) (lf 119309428007049)) (node (lf 532533) (lf 6272559594774731063308) (lf 532533) (lf 532533)) (node (lf 1843297) (lf 101166478721066) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 1035927981061849222) (lf 7822230229749414133804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 8781397854696597929998) (lf 125908377215173) (lf 125908377215173)) (lf 136904835899593) (lf 1008913529116033048)))) (node (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 9298023803242437673012) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 8560172033800502018062) (lf 57729259986953) (lf 57729259986953)) (lf 1135035764260307116)) (node (node (lf 95117487743109) (lf 9150512881256066826256) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460881) (lf 1004403882979688484) (lf 12953460881) (lf 12953460881)) (node (lf 696403) (lf 828760198708920370) (lf 696403) (lf 696403)) (lf 66528306077753)) (node (node (lf 99516071190675) (lf 112161729380396) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 90169080578056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 6789167522324991524902) (lf 761931) (lf 761931)) (lf 3473695)) (node (node (lf 105014166282391) (lf 900806791724859422) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523358271) (lf 8560036924712169029644) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 104465416306736) (lf 1892547) (lf 1892547)) (lf 3285391))) (node (node (node (lf 13221798021) (lf 954870333990141982) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 9298059838636526469184) (lf 3288703013) (lf 3288703013)) (node (lf 972888033719779464) (lf 6494019607249497178132) (lf 972888033719779464) (lf 972888033719779464)) (lf 16443662515)) (node (node (lf 113809185431687) (lf 7379409281792660979736) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325255864371) (lf 14161362986) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 1071984265401319528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523849851)) (node (node (lf 10268893331) (lf 139650057355316) (lf 10268893331) (lf 10268893331)) (node (lf 31339638497305) (lf 6789194527430081380360) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 97867675353126) (lf 1728715) (lf 1728715)) (lf 3244349)) (node (node (lf 123708011454609) (lf 7379562407478526738462) (lf 123708011454609) (lf 123708011454609)) (node (lf 105565935550622) (lf 97865930522636) (lf 105565935550622) (lf 105565935550622)) (node (lf 2007269) (lf 855785089639366712) (lf 2007269) (lf 2007269)) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 918844288233209928) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259879) (lf 1004407179635572744) (lf 4228259879) (lf 4228259879)) (node (lf 51132458639373) (lf 801730904363253796) (lf 51132458639373) (lf 51132458639373)) (lf 134706483601589)) (node (node (lf 44533509398543) (lf 8265096191712208519192) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973740181) (lf 15973736558) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777815) (lf 6789167521225479897124) (lf 1777815) (lf 1777815)) (lf 14093884496544902398014)) (node (node (lf 84628054252196339615170568) (lf 138551351017536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136902151184537) (lf 9127460872) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980386013) (lf 7010555475006696325162) (lf 16980386013) (lf 16980386013)) (lf 3375437)) (node (node (lf 125906229502117) (lf 1144014369366392872) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624206496) (lf 1071944681774759950) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911015) (lf 130854635290686) (lf 16040911015) (lf 16040911015)) (lf 1144021517400522768))) (node (node (node (lf 1138699) (lf 98965710602256) (lf 1138699) (lf 1138699)) (node (lf 11142328850567661928462) (lf 9530138638) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131405532684431) (lf 792727003643379754) (lf 131405532684431) (lf 131405532684431)) (lf 2023543)) (node (node (lf 97317584773257) (lf 11543085096) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123407855654) (lf 9002677715489687502856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 97867541135396) (lf 6510288921) (lf 6510288921)) (lf 3326217)) (node (node (lf 7969822186296669536392) (lf 123159127523406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1024053) (lf 765699906978791436) (lf 1024053) (lf 1024053)) (node (lf 1585320401457348688) (lf 8560172049193664806954) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359067)) (node (node (lf 57727112241189) (lf 9150404810258172526636) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 765690007347609614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925323) (lf 1335336))))))
set_option maxRecDepth 524288 in
private def p30291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a92795c0711c413ca62b7858a9e4f38743d6406580d6019400f4f25853e0f8a791c64f0d493c861a9818102fa00bc77c473d8f761cf278fc49f07de12b2398c7bf0e611bc637887309e3b3a643d547778f7e1ddc26a4f1b8d1e1a4c2d54e938a5a3a4a78cc56f0a1e16123a5c74d0e953c5e3e2876b8f421daa78ac6c50dd13c4e02e81609e2319c4787c5630db13b8e2b683b31dc53c361d78df29bf71a0c1968dfa9e170d641f14f098ace1a0c36183a71e0f1b7c74d857c9e0b0e8c65a4f0386ca32ba25ec12909793c0635f8e929dff18342d54efd89a2056a778c56b0d0a3bc277dc5bd03c53be62ba83b71df2011c0d44ef98aea0edc7538e5b0312007a771c6bf1dc637ca77bc4fb093a15ea75cc7450e921efc3c887190f1e3ae40ca4e4f8942393a77ace8f02721e4c0ca87238e9a1c8a779c55d0b0d3bc61d886de9ddf152436c4eed85b233fa775c7b10e693ba63c58ee78f621c42772c68b0d0e16aa771c1831d253b863a287490f7e1e4438c878f032a148c2be4e659cca1ef276fc62d09013b762b983bb034a15243744ea98ace061c2bd87870f7e04e41d48ea89d573aac38c4edb89fe159c0c38ec303293b6636686cb0b553b5e01a812d1dab00540554ed3894a1b2c3224ed18ace125c2bd4ecf8182120a766c4a10ac212f2765c4a1097912e61fa84b89d93128425c4ec78f221e3a762c11105593b0e705815c9d8304e4745407d969201ee03d800300f93afe2af86d89cef17cc73b4ebd86620f3a75dc56d0162066275cc4c70af93ade32c86690b553ace34485730caa19843628eb29d6b15b41d481949d671b9c758c6250c5216aa757c51902f93ab619583009cff15ac73f4eab8f7e1e1a754c71903293a9e2ba83b71d4b05340d24e7f8afa1e1c3df87190f7a39fa751c5191ce93a860c580b903451dc619d87709d0713e424f8e828e771d3439d4771893e13e409c811b02ba1c3438787bf0f761c643b881950a4612c274fc5150bf21ae2742ce850ee13a7635f8df51d263a6e3c38e998f7e1ef274bc56b0d0a0e6c36f4e958f0e37d2749c56b0d0a0ecc36f4e918bf218e2747c4ff0af939f62b78e7c9d1b103422247b98f761ee2745c56d0726061c0ca4e898ee21d5e3dd87569cf714641af8e7a9d0f127c27984b11c3e37d2742c7bb0f813a0e258815d1d031dc43dd870e9cff065426986de9cfb14447374e7b835e05040be4e798ba61b9a73bc6890ae617b42d586cd0c4a1b9a73ac14502f939ce32a86610b551c863c887209ce31a3435a4e6f8abe1622736c4ef0d6939ae3528e698f1e1e443da4e678e3239963df87449cc7051434a831e9cc315cc34486e896af15bc5ab4e5f8cd6397628586b49cb7062c0d24e598ac20fd425d4e57869214140b04e558bc617842784e4d8d2a1ba20fac1cf0bc607d235dc1cf0d760c4427885e31c991aee0e781f106c21a2c35d473f8b4a166c02581f28e2b1ed421bc7910e29093e2dd84370bf508b63008085049e08b2056c08d0a9502a6054800501591c9639f87249ca7180411442e783a60b9a728c5c50ce91e7e2ec8e408def136c26e86f68e831e7c3a042e782220b9c7184e4f8ab612f2726c05503e5392e045822a9c93000c0634e478baa16aa3d4c411003d1e9e0e9859b0b4207dc00782b48f47074c006801503ee167415a47978a1213c20fac05503e91aee2f184f0896f00f425b46b38d66137435d46f18f7e1eaa000c6f100011cfe3d4873e8b671e8c3db8796880b0f9c234840487e70f942d984ab07e51c5e28484bc8df30584379c6f90e2d0476329811d0de61e9a722c3e70809390e02a84f08f4b1e7c3d24e41809e07ca71fc1ef03e200342cd822e9c7b003c0994e2f839a38ba23fc1cd007e17240f3405187d2014423f85dd082d38ee0e685c70c7e07a400382b09c731804115470b87ce00fc2e484008de71bcc385474f8e021ea43a74e37839a00fc2e481e49c6b1ea43924e338c16023c1164e318c7e0aca717c5c70c7e0acc00381e89c5b09b457b4e2b8c0e08aa5abc55b0a0e161a5a0c70316671efc38c40cf89aa1c743d8877a819b033400680ce964f18fc1728678918f0d1c1998349118d234e19b834b11a52c865938b211662097c5994b2796822c9c12c8b22968309ac12b8b40967718ac2d54af5811618041174af195ea2bc457c827116752bc613c827315e12bd65998af504ea2d5a714c5df0bfa18ba713c6810d521d6e1e787af0f621d1a37bc56f0dce151424046f58f661ed437a86f70eb61c5421684d102bd38963d0875a963b08140fc8b1c9c4715bc22884829c3715c470d4437886e10c427844478316007a220c44709b6110225bc3e7096e171420248c181622302302c6050c06152a460c0b51181388628b81809c3f1e2470ec7bb0ee102460c5809088c7112c23144cd89a6133436f4e1b881a121a70cc40d0ade120a70bc56f0aba16124d2c35f1349385632182b29c272c8c59f8209168d3846303822e9c1f15b4282813906920664706c1611c171c643df870c9c131a541e24e0786ae381628c81809c0715b40c386c3032e380636f81838e421e443e341798306137c0bc4dff811a08b26fec379124937ee15283009bf3141419c86a49bef0e646f94df58ace13cc2a7857c9be704f40ca457989fe15e2043c083010e152a6f8c035014d) (ReplayFast.packedGroup 6 0xeb470147858ace3bda3c1c1d11c7d1e060e88e528b030d1c46943f184062c720cbc56d032d0f962b3858083b30f941f841cb839607620edc1cb03b511de2b484768963127c25844ad893e12b22bfc5670afd1b7e2b586de833715b40cd41938ada064a0ccc56d03311b862b586e08dbb15ac36e46e58ad61b9223ec56908f911ee2b4847a88eb15a423a44798ad211e23bcc7910ef100063db80008ec71e843b147078f421c1a394c7a10e5113563d884d48eff1ec43d7477b8f761dea3b0c7bb0ec11df63df877c8e571efc39547438e861e723a8c7430ea1102e3c2840a8dfb1e1437e458f8f2a163a297c7830a5d1df63bf852e8ef71e0429744d58ef613523bcc77d09a91d4e3bc84d488171d4c2054f458d86061c7a24fff827a06562b681948af7159c2bd44b98a12158425c4ffd82820692371c56b0dc537e63418df89bef15b46fb4e798ae639e27cac5191f293eae28b8faa9cb715d472d4ec5837e3ca2751c3571d4539be0e98ec487e715cc737402b80560fca725c1d11c9539060e78e4095eb074457a4b278b8e2c9a718c1d31c6138be1728e2e9c770b9471d4e1583a63852708c1d11c2107a60e681e883cf07340f343fd87ce0ff2201c3e70805191625286449bff07446ff4113894e044a0f1c1cd03c507960e681e483c307340f041f7839e07da2c3c56f0b0d07ce0e781f283e3073c0f841ef839e07ba260c4a1098112ee25084ba897f128425f445987d611621ffc3e707fd10061f38400890715c4241458d8ade163220bc3e9082d08be0e8822e84530744114422b83a208aa242c571090912062b88480890f15c424344898ae21222377c5730ddd1b9e2b986e68dd715cc37542b383a60aca15ac1d305690ac60e982b0855b074c15642af83a60aba703c1451c0d06a62ba81a8834715d40d141a58aea06920d3c575034d1ba62b986e88ddb15cc3764ffb8d8a39827fcc3b91e753b4e3478ed2845b0744116479f839e1e7a719c1d11c653fde2878e169feb04fc0bd4ff38bce1aca7f8c6cd0d9618a473b8eb70d6506ae2ba81aa9fdf0aac2d54fed881e13c27f5c1930a5611da7f4c13b0af313fc2b381611dd215e27f3c4ff1bea3f9637c87929db704e476d4fe38bf21ac27f0cf1d0d493f7e09d83029cf31a4c73c4fdd8cda196c7584fdb8d8a39327c2c11b1f093f663068f1a9faf17542fd4fd58ae210342784fd387623c1a7e8c17d030204840324ea18aea3a827e7c05907da10fa21ac43509e13bce2b78ef29f9b15bc28a858c8eaf1024231842b0eae1d82747c68906ba1e3e35a86b90cb239da388c5671d1e1e3c3c587910f621ed43888f829f973c9c35340b9817202f400f4f838a0a0d2c03085e91f0515f62b3857c9f9301c40bd84ed08893f1e19b86830d493d2609c8f489f8b0eac7834f39869e04a479c4fc38ada04e40ca4efb839a3bea7e0c6650d693efe0308e0c9f7b39941e74fbb822a3b2a7dcc11502f93ede26387188d931b2436385aa8eb31ec43ac4fb58c621aca7d9cee902b13ec62d58e730d0e1ac277fc6111dfd3ebe28181609f5b157c2c54f839f0605827d5c141035a01c40bd4fa9872e0f3a7d3c55f1e31282e2458a0a9f4b1aa43d587bd8f7e15ac3de86de9f4715bc7374fa19cd21aa27cfc7bf0f7a3e6a7cec68d0cca0d4435a4f9b8d863bc273fce7f1f33131c2628e009f2f18c43584f958d1a0d5c35c4f418ad61b0c34086a91e821eaa2c5c56f036a162a382c05f0e093e4e2b9862d0dce1bac34a83be9f2313f436183ad1cfd3b3e2ba840d1d9d3e3e19b8f8d8d061aa27c5c28d03da31c225ec50d097939362ba83bd1c993e262ba862d01821b9c27584869f0f1d943aa4f3f8d8615ac79f44af893e12ba7c2c64f1d0516162b785849e5f15b479747198ada0f3c3a287470f7e1ec438c87af032a3e0e26986a88e6b1c743d887351e993e061a383ce8e0b3d6c07587590f621c127bfc40908593df63b287029ef707341784f798d121ad2787c6631e1d3dbe1788f6f05e53bd62b68ef4897b19c425e4e2b83a238aa7bbc13902b93dd603881089ee7016c0b04df38ada0ecc6f94f71843e2c7a7b7c03b03c93c362b68f0c9dbf103476f4f6d8a2e01c40858109010202ac01c80351ed710fc276817a8e9b311c0b78d968e131d343844f699dce1c123b2c7bf0ec938e601680a482c7074471c415982c6131c0ac4f6787623d327b2c55f0b1315bc0d885889ec71ac47698e769ec31cc43a24f5f9dce1d1a7aec4c7098a0c0a25cc4a1097139662508e589eb717a4280805f0812124c2164e6d89be39b27acc68b0bda1ac238bc4a10ac619c438b4f5785160e7c1e74f5386ba19947a986b49eab1d141e744bd8942158c25e4f4f828215d40d681a3030205f405c8f4e9c2734bc10f8e129ea718443068ee49ea30a346954f4f823e01927a5c3471e953d360f683029e970a2c1e7472d8f421cb27a4c6c10d023d127a3c4a109793d161d68e018ad6380218ec50506393d0e79386a49e831efc3de8f3f87561b7a735c4fd1bea193c7354f078ace154c35f8f06863b057438a86a486370c6c277831c9e7b04e47414e019c02065279dc6951e293ce60a28f378a1a05f278ac5731e293cd61db835307b93cce1a683dc9e63127c32484b09e5f0654733ce67079d3cb62b785898a261622752c5390a62)) (q (ReplayFast.packedGroup 6 0x1cc438650ef8c6e1aca75dc1391d75403e0198e449f070fac2a54a11919a246c4528923124a24a48078f83125637d43c5877f1422249c32486810d4a0d2c47f4a11914a24946fa87891c3a420c48b834d0f0e2ccc3468e9f123a43bc50890f111ce01741db807b225d43be84888a49f0724a449183b90d2a1bb487789270c9240fc1f68df506fe1e2c48b877f1dce23fc1a68f8306960f6c48e91010c6a016422050ef87721a54376862d1242202440286e90d963ac4494892306aa44a473b891d0d66124433490ef224d403e4948925124622944668919201e249c88c89190a9e1a2489b90f111ce0eec376862d1242125487e51378d821a242b3854f093e2024402818721421c6c5998e1d0ef61e1c8418449224e245c1ad8e9f0f1e247426d8491224a248284bc64b212d44d62e38672a26744342be500fa01e39a46fa513180be03aa897c3ab16b144b61468b48a2570ed475d51298d120d5474f51278a9e15ea892c62d090144868908160a2473aac6fa5121a22e1c3288fc6810f21447609c86bf0d02419288dc6bf0d0a419288cc92b1fa71a147e951179666428288ac68d1ef20ee435c86e90dda19a42e98ed89de31afc778511386aa1ba43768f790d721b3436585d30b7216aa888c3af1d75443e6fa910d874a061c3c38b331ffd442e1d481969be71ce477587210f8637ca73fc187075a1b0c73f51098d021a92882c923220a3a52883c5bf0cf1441674c8b3321e224646f9892aa20716fc2fe85aa8e9f016c1a5857883b31d3c0ec51019bea1e2c3bf86a509a63f9a84fc0b3213e11e287fcf9b125543f647f90fb80b63c2448c50f98166064a87bc78716663ad60c38eb4a1eb0ee476c86e8a123061c84850f3875e2462878c87d142306cc47348cf841e365a466c8cf119a13fc50848cf89f213cc46750ef8f12245c70e9082a1db016c78450eb9b4a12ac62350e9922e194449450e79d963b2409390e58b82100286fc6e70dd218841c690df08f5438e0c580c3034543863b28476882f105c2785023827a408a866c3272199437e3b68723032d437602380ca8ef31de43da50a3a146064a86dc5c507f943663da90d79d8e15f286ac63d0ce92f760598bdca1a70204052432d865a1a92868c77f0d49433e2758444a19b01640c050cb828a0602864c40d0901431e763857e9fb318447ec50c589ba13bc0bd50c389de05f2860c0b3032d42fe2048ff2a073153c279849707de40e285ec0bf003d42ee2e08402a173013c0fb50b78bd23e3a85ac0b508ed1e3e344878ea1673aac2bd50b18d8a42be34486e6a15b07b411150338d0a40ca855c5c91c8942a62778180a14f1dac3c650a582820602851c4d108ed42861d281871ffd427e2958192a13b143c2c6509b87da191c7645099877a069284bc3430d4942560598790a1273d0c2585091875a3f0a847c039080141a683487c4a11b11d478b86dca1173b9c743508989de0692843c40901663a1c842c75908593bf6217842d09563bf2841c55702361944258505f8a06191c26083ed085e417c21550818d2a0ef43775023830e408a83fc76b0e3d41f608d8e829f2312c40ad864709a23e4283dc6bf0db941e626986a4a0ef157c2c24e819d020562839c7651d3241ca83ac69105561912839c47520e314a436e506f8a5a1b7a749cb331d3237ce7498df2a0db16ac835c4550c4e1202834c76b08f1419e35f86810db9419605883b50332060c36f50638b3a19ca830c42f1d133a24256502d829240b2715c08b1c553a1e38e87691d0d1c5682687151bf1417e268869f02c1417678d86e6a0b71b0c82cc6810dbd415e31186e29f77191c7dd4f8d86723e3282ac40d0905414e7ac86c90db141461f7903ea09f114c236504d82760ce40b0504b8d023c1a824c40908ed411e01983fea08b1c840cc50438a221612820cb330f0e15f281fc54f0c9237d470fce1f095940f674d857c8ec73c5c23a446188c21d8c3b9503b88f63c5c3705039895e38743c4857aa06f051c00f50358d0240ce35f86dea0630f040d4502f80b210aa816c2a9022540ae2e28400a0533c9c2565027881211ea33ec55f1e5119de33e85950ced4096288858ca0471b0c1d28e0088371a0c27c849f0c92155c6fc87ab0f5a1ddc70e841b095940862258476a03f14ac23b501d815e064a80dc147022540662ef81f6a02f130438582f68b1f1b14375440b8816163a80ac6950dd1107e20f8776a0271424765500ba0161a82808c55b0a0e1612807c6491bf140268048160a01b00fc2e481e8a0133b9c804500b899e10a2804c78b07c9401e59990058f0e0f92801c62d20031b143734fdd9fba1b9a7f9c44b08e93fae7648ecb025610027f4c4eb0d713f4601e84009f9311442414f938cc61aca7c8cff308593ad609c8eb49f1316ec1fe46fb967618e208bc68d0d6d0006010811700c6000437d4f67881a10f2754c50b1d513d262ad85869e130cd47f44ef9805e00cc25d4ef7829e3b8602684f09d7316fc2e086b109d610f2754c55b0b093a3e23084750eca1d7a743c5691fd5394e2868fd0967717f459d4e3f8a323a3a382c4930e09380e7c48f92963b053477c48d38ace3b823dfc5671d711bd628186f48f77145c7e447b7830e3d223d8c1871f211ebe3428f668f4313fc754479d8a9e3a1a3b8c56d0ee11e5627e8f088f23) (ReplayFast.packedGroup 6 0x3b228e5d1d50032472a1b9c373191937fe6ff854a9cd339a435451d98c0e08a28eac5631e3619b48ea51d3841633228e5c4dd239e474c78d80132395475e04391910149475626e91a11d9217048e9c01b003a3c6a8e8c5c303c5473e004800b1e3547362ef90b8a39704b400f83e70975472627e857ca38f3e7c2be51558d8a158c8aa51c588f2470e28f857aa3831bac37686931db146fe2a8857aa37b0eec05c4ed18aa23b42292c52509a946ee06280c3003d46e601c91b78102029a8dac647097146ce27f849d00ba0f94774904ca36300ec26049b5936a1a0c4d651af807600fc25d518f83ee1a4c2ef86eea2b304f434184fd07663e7c8ac857c9f3f3e7c3c35101a20215f2899c4fd226545568c786d89f771dfc7738fba9cb3142425c8e590c8e04548aa446588ca1e228d6c5091d1946ae2a9857aa353445c3d551a78e3e1dac38e856d0166102426a852508ed4696282815c9f7714146fc8fbb02b945563419154a3433b248d08ecaa3473b2c7648111234300f40964f1d8d7e1a9478e86dca33f39540fb414b89da052c241919d88ae007a8cdc487090a13b42a381aaa333142472c51978a1211128cac3d31939464e12d82691911464601a803909751d8e311840908961d8c37240b9a2fe02e28c7c6c51fb23f7205cc0b9088f45fc0d481a70296111a8c6cf1b0dd915e624e8578a31718b431c518989fe15f23a1c595055d1c9e2f587430e4d461e3619146a30b323c1b58c7e9c23022c7085183a2463ffa618c415017e120a4d7c9af091a26c2616cc31058630b2618cc3105ae317a8a9cf9b0e76454a8c0c6851e0d45fe0c481470349406e0c4901a98970e9409e8dfb030e1ce4390819a8f370e8c62546fd8bd6018c37e879aa2fb112c23c517b9bf643a48504d69823635a26f0c6491bc145e678a86c50d1e441e88386d8a06f052c81b517787de315a46cc4f70a0223628bac13b027223aa8b9c6830d0225428b8d0890b0e45be26e84df1db9422629c8537077642248b6c3bb0dd13d0e3248f42a2d715747944fcb89ee3f2c2584de987de19246f44f439e8612b26fdc13d1bf5284608d8a10a1d31c8439c4e35816e43a40cd4c2d858230b26fdc3a51bf535a62ab8e829a330e8c1138d7a97432f3c6d882411a311c0671a870097232bd412a4b8f971e08fc11c824517412e3e5c78b91047a336a5c7c23504862e3a5ddcbbb047a35a28b4c03b0b8e07a279ec54f1e79237e27e88de9d8704e47618fc2a2cf00f4722457980ba15e28adc5210af9237e27b850511bd3bb62eb85d509e1293e2a784b091c3238427f8a4e88cb1d8423247258e4a0e2a6decdbd058a3bb26decdbd1a3131ae8ad8c6aa28f451c2bd515b858a456a653c5750ae60f22635cc6b194d459627b90938c9e15548494c1b8162306a8b1c64b1fc31afc7f086de946f1a043418a36a2c31a94734ce690af528ee34086831475457e0598aeca2bb00141154a118aae2842635c2c118d5456e16c8c5ea2b3148c2908e009b7b0b046de473b8e761f228abc4f70c92155c849515582760c728a9c3a71bf52bb65b18aed01c22f5a8a8c5f906b63a7c35984eb0cd211148a7d00f087945361a59104a29712343d05111827a44428a4c3550d1a3a7a8a3c7bd0f0d45162f686b2a2873aac89341358696016c0ac4131826a001c09851419d32416a89fc3bb07b544f631983daa277192435251398f0e3a6479f51378a2a17e421e4a11827619445084ff18d121ba47f886eca2531a043c8c0b10f2144161d58dc0a1f71444738c3551ce143c61d18dc0a0c300dc05248cd80b603aa237c91b08de06fc0db887d11ce229449184f9119a3e9c48e8ebb124e418448c8ff912561a0427c849f027215b43619091030e0eb438d871d0e4213543e3840708121b94490862109021124228877b0aaa247a830cfa7123a017409c904d0e1a2ccc8884ebb8abe410a466c8e710fa24a4466892720c224643db892b07721a5437486ed0a6e18843168f19124224741d480b10926102475d90e9a0fe11ea830c4f911ce21f409c90a10e3a3b9c7b988fe919b24a42ab84f90a22385c48f88cd12320d543468e9f0d6a1ae448e86470bce01741f7849920c12336494855709f2127c09c88cd21d2245c08d8a1186563a0a466c51102722024402835b0f1e24ac35f83b30d0a15b4888871d0e4213543e384070dca1884311892109021e5629a858488df246c5088923124a11bc7fc892b0f2a249c3408df50f0e3a644664f91868639aa466cff91e7e24aa3cac46f124a248c2a788a5119a0d543468e9f123a1e5487888e7093a01743c283b70f121e2c70e87591dce3acc48b811b1f213ace33290ef07b51e562378ff912562294491892506aa1a3474f891d119a42445998787224e125c3a7c617123d11be49289230a9e22944668919027611bc4938eb321e2239c3ca892b0d8a0eec375862d124212543a788fe9d6724644668923124a2024402818f0386034c88286c521422ccc3c391270c2e247c24689210c5a14be7ec86e688df24642a78809100a3acc495846f21e2185c48f88ff093643ea237c6850276159c2a7849f030e0e94850871d16661c8439187870f8e449c36184d50a5e1b94203846f0892188424089209d671b1475986891ff61b9c1e98fb49ee70d2c7b951199bea44067498786a1fb))) (q (q (ReplayFast.packedGroup 6 0xe2c1a6874087170e2c53182ff03be073453a82970ae615d41e284e709d20c7c54282ab159e086c10c8ad514be1cfc5634a6394c60e2e1a7838a94c7139c274920706450e2e7148a9685ff29d4141829707160bfc53181f92439298e14b8a7515660bfe17f81f103de17640258a631546295610e8a5494c708441078a6285ff0a0c17f834d06122a145508211041e489a53aca75240e4892913cad50e5e297a912ca7524472b64542c5730aea271253dc5df03e129d614d8acc94e30f545424a5194ea29c410a821314f61cbc52851fd89ce13a48fe5221809e07ba90fc26723bd2aa652f821d15a9295e52b8aa914b607f454e4a5794ae07e41018a5494af295c1078a98a4130d441904e298ade15d40e24add95ba087c1098aa295bb298410a8a5495a700bc03b4ac78bb2485217fc2ff1c522b7456381fb04262b4a714c2ff153a2a7c100821915321cbc52a4add83f208341078aad0e5e2972569c2ff15521cbc52d4a81809607ca531c1f103de17640258a609343012c0f7474195a6086410d820114c62b74559872f8096172e2ec81f2871715c42b986311c520e2c2e58a9904222ac22e5c20503f22a8a1c5ca9d159207fc5544297934248242e583cb04620e2c3a0872f052e2b321c5c9a1079608c415b85730ade15d448788e50716485c48a45cb8ae215d406985cb1501487654c8263154929f60e1829907b529ce1d589a88b9715c42ba85ca84f329f45398279157929f6139827114f9486e1e98a96a0471a1481149a1920a481c4d08ad8a433213437052178aa639fa380c39115b1025e3808096a42b07cc00985aaa427153c73f5211816e065a4e2c39107520eac4e2520f809648362ef81f2a41715c42ba80f5019926862b98575073e0e744d4472781a603322e5c0b1016a26820e5c5b10b961c9c0e55209a40a2b6414d92078ae615d41e25205875615cc1d4857513512a060668a80a40703c40665201869e06028ffc5710ae6181c2e9862ea3fb0d3419151fb82fe07128fcc57f07ca147c2618476a3ef1ae435a85ed1d6d211e1a8866b108d449e2799126a3eb1a142798f06a3df177c72051df8ae215d412c8265157a29f4045804f01a10bfe17f8ad1158e084454f51d38a321ae217fc2ff1592085454e42ff841a086c55142fd85fe134c17e47518a2a146403c46ff80aa013c24140638c020924725402b8042108c01580630ea21bfa779c51303763bca803c0b3092a401c0cb51b78c461b828c7c409092211da8bcc513037a05f218cc4ef0dce1ba42ef831903ed44f601680ed236d41ce28585630cc63b22724c62b0826120269dc43b0b7600cc20148478a3204a47668847097d34762db85bf0d6133ee27d84910af502260878089003d337627d91aa999713ec1f24ba389f61024248862307ca41cc3c34b23829a0edc0d981a8909f1a0c2f486a6909b1f143e3876b1d8e11d4261857a908f1a340a286b702fe19b601985bb08761002008cb230cda15944238ba307ce002c2d1801d0032165c00980111e2a1a3c27584dd0d8a1bac7fd8ff90c661864318913d231e08ac05581e5087a0d645c7884d056234ec4278b938bd223fa591c66d0aca158c4238ba30016168c00c85970d8a1bac1e58b230c3202ac2378633045607945c74b238d8a1bac31983de8cdb211c5d18f150d8a0f9c2d184dd0dd63fec3369179097618cc8ef466d8cda1b143758359227919b64238ba31e2a00743478ff9056a19b47fd91790ae6211c5d183eb1e2a138c362854b0016168c00e80190b2e004437586330c3208ac1ef91ef03ca2c8c5c9466d908e2e8c78a86c50b463c443364b23814a06cc0c64b1b8fce1f943f987f10f9602cc38248478d8a1bac318801103a2074c0e681cf108e2c6c66e8cfb04d6332a423cff9108e0e8c0e980111b712c6e58d81d1039e074c0ff8d1c963707440e981cf1a752c5e58d8211040a087458b4b1b9636085c0ff8b229b6f36dc7244b1ba3a62c6a724ccf7048a2ef26dbc23f04862e5a6b6ce49014d339e6b68235047e339a6b6ccf30472359269dcd6d1a7609ac6db4d1d9a720da468e4ba39fb23c525c9cb93047209145d14b9399ba08f45c951e3a39e33ac1228bb0a39f08f411c8b96a397044415a4d219d621baa392c72503b5004636286eb0bfa473c30c8f151ff2472c00891e3231e34828e5c6c50dd617f48e791cb1e2218641518f150d263fe433785c305ea0bc41ac91ed03ee348411591f3800a005409751ed8006003c0974d2186d634828e7c3670c323c5436286eb23da17f48fa91f3239e18c46cd823f1a1147d636291cb1e2218648f791f38d8a18cc37551f18032002c05551e383a2181c8f1822aa3df0f2c1ef83db06b211ba008c01100263c6a8f6c6c50dd618cc8f64cef9abe08e467751ed9e2a186436286eb0bfa47b48e7c5c3239e07928f6d1e911fe367c11f8d0ca3d7170c0f251e983fe08146774d2186ce34828f3c3671af52e761358b9ca3cb0dac6bd51e380323c6a8e5d1cb0c32245c1528ff9123147860d781a4a28713cc8a151df9e2a0f7c1ed816f0cd947760de8fa2a3b7171c0f151d596fe08e45be51cb8d8a1bac11891d91e2a1a4c7fc81f123960a941d182271a4207b448051cb86fa24b2336c4dd0ac619b48e542bf9b1e365c15f82bd057636c4623916919ed19b62b1866d0b82) (ReplayFast.packedGroup 6 0xeb48c34ee99eee3ba48c452258a5a065a90ec1391e89486e0018005018d48562878e8ca41702c41ce8e670331389e1d087bd098e389a7dbc18707263edc9015205889602cc0c9907f08ed480e0c383931e5d3e162aa8f848f7b1a041d083cf1e5e1d1429687bca40341642968fc2a3ff0e547de8abc9caf0e4c09c8a971c16395a518c6830d0228c250fca1f0c96192450e4a1f943e193c52451fd87d2128c27851fb8136027c00f4ff58a1a04847fa502989ee40a2089c13f0225430e26e90c2a3c3050c02b4de787de17a46f351df96b2377410b8d0ca3bb074c0e78320954b05145528180953b104402b4a8380e22a74541519d888a10fc8bcc5bb1c8936ee6c2836b1b753c8e27b8f22a2e3127c2aa877aa2d32084411801ea2872044407801e9d133a242145137828a4802351c6a3098a1aaa860ce99157942663718f1722f940a681486aaa127050c034817aa10715641f78f42a0a3141408d90928b0f161c26d84df0906151c0d1504d839e4852563c1cf158d072e10881ca909f0cdc4274f1d8d023c726b4c6511ad13dce2828f728e2b141438a503f89f6414275cc5b71d711a9e28286a691c3237c4704eb386b63aca7cec4f3207d3e362828f8c9f2314148264aa98ae62aa276fc14123c10c6602983189d1f00c40f048d98a0a2362714c08b02c537160a690989a4313e48414c498ae63b7a56fc2490f0112c608d84ff0a9e12c43b78b331f8518d6283863495af144c8ee4ad1836e45c2560c2ed22d12af6361839520b12aee1a9814522f12ae62438485082a467255bc1bd16ad1a3e349868f1db234823cbc4a10f2d11d6248840908e92ace2258e8e95630bdc177863f0ce51a9e34183390d4d2abe0d6814103023a840324aa989460fa428c868909e12a9626e8320954303440834a9d8b3e165c52c85fa95371f0454cc7b90da52a46283855b1d912a3e1af868923a52a366e28da70402354a543c3e70b4e165c28684bb1d9204a433a46cf8d9e152a542c35f0a323de2529c6bf0aa613f4340914687e32c5c52983f119a6083c5954a8387ce0fa428b844294ef0eb4538c6df14df134c0ca4a6b85320f8a532c00b0032185c0554a638ae6128c1f48a2f8d2a28ba52ec3ad218111962a8848d089611948934a5987ce0fa40388517087d29561f583e92249294e58b8b4719e607f46974a5187ce0fa489b4a478a323e72522c51909460fa43468a2f828a13c2515c11b1045270e8a181949383046c62449bf829a0c8a4dec6650a320d747bc499d8d023e42380c0bb08ae120a31ac55b0975180e2e986030b5513a609e819289cf14842968ef489b31c8c3e486e0880b101411a823f1535101654e823915690a5e533874084f300e42e08404812f075414b8701123609e404b84d9153a08e41168ab489b3075414b8701123609e404b84d9046a08b454d44d9852e1c0411f891a84f30a5c8f584d9052e38dc29884e705d212ec380891b03aa15bc2ba8037006209e40e2835d069e13a42b78575038a0d3c1ae83270e0215cc4ce89610a9e13cc2ba863513864404517499d8ade1c044ad463589ee1a04272857509b237d43c5877f0d52179c221863522b2276c2f48a2a8c6b26742f489be89d315cc2b78575149629144e08a2d22b2291a273c2970e02246c0ea85c303ca00dc01d803114c609e6543824314c9075614b81d515620e3454289bd069a47f431a81cf09ce13a418f82ab240a09e45288271156e2a6c109821514b22aec39f8aa884f30754558838d052e2a144de834d23fa18d455082788c6b482c90286351c821e7c2c881e514b926f61d489bc8c6b15c42ba8003000a03420eacab114d6075431a8a71240e0f545298a5514dd294e529823d14c9294e14b8a6f151a482c52988ff043e081c548879f150529c62b8857514e118d60ea85710aea18d4538ca77019a03dc547463587a2481a0eac1d515620a5c319863504ea29ae55c8a71240d18d655e823d047229ac6538aa483ab2ac43808297123607541e8863515be09d456046358c6a23fc54c8aaf04da2adc1048aba95332a649078a5c955f2acc550c5710ae62b420eac297156215c42b98ab903aa2a8413a826d15ae2abc568c5df03e618bc001859283ab075414b8701123615c42b9827504da2b5c55785df0c6a18bc47f873f14f60d3452e4ab1852e1e024d5c3a9075626aa4dec5730aea0e8c1d589bc955b058c11480050b2529562b8857524051d0652a87409547166c1154701879615cc2ba83c50e012a7e00480aa95332a7c54c8aa303f62ac254cc209042a2a6254fcaad15a207fc54f4ca7806e47aa2c9c59303c92b76042816295ab16f4567c03703c92b2607b80cc95570c241e34a678bb207c204bc09714d208fc5334097848a090c54e4027804e025a554c5d90b6e485254bc1871f8529d62de8a6094c715bc274857509b247ea530c03103c9297656e8a9f14ba085c5684a5f86a20f1a52aca5514c2083c5514a558422295252dc949074e26320edc2ed0d69025e04b81da8e832a7452d821715910e2e0598a6e85ff176402581f6852f0a5c53a838b05fe07c40f78a630bb2012c6538aa885ff0bfc3a082dd071629d414b85730aea297c54b8aaf040a098c12b8ad515ae47fc55c4a9784be0d9c5554a6384ce29ec8ef4741852e1d0453a4a5fa4360f1a1c5c29714ea)) (q (ReplayFast.packedGroup 6 0x1a0c19b8fa09e1b04f41d78f4c8e6b04f41d787351e194c363bc85eb260a22ac27e92db0f161dfc27e87bb26170dfc49747bb9e7204a448289411f1e408c2f387bb12a54c2601a812e8ef31de42f5895e83271db43918192a60f14dc94c50f78e363ad23bcd0f7260a45ac87b93050bd61de44b08f29213a32f44aa853712a6122c70189568ef317ac3bc9083869624123bcc5eb21ee4c143408b5712aa141409c856d0ab2256432490830ef2254a982c5eb12b50dce1b98ca8a1ef17ac4af850521ee4b6a981c48d016e45f281fc959207e254a980c3a51de94bbe97787b49ed7145c2a984fd22ae3d0c08a83ed1ed54bf61dc9266a5ef1f0c3bf86a09e6340d47428f30a5df3b1c9724e0d827238340c952cb8cbe41d277ac5531de944ee1a683e29dd3154c77451238aa642ee87b9188a16f13dc89d50238a0242da797d023129d3c0e6fa898a8bd74bdc2f54e25931625b41f789788f33456c82c45eb8bd64bb43cc48d7a17611b23ccc79906f6235c1e5869b1e051e663cc834711bb0dec48947a586f622e23ccc37b13324b4c977837b07961e649018e25027202bc96580b710ee237495585451c051e661bd92f08ca70e6409e8f2e8bd70dec4c8912306f64bf41c984fd06f64b4c15b856d25fe1a0c09e90a125be4b84901871d166618ec3bf8eeb0f0e1aa41818df507ca15f42d682050b9e194c28e87a509aa1e6420e85eaa5ff0dec4a752fd8666253a2c9c037010a092c2c9822a8b67194c2d985eaa5e30a2c4895123a5e2448a97dc393078a32d2978c37b25e24be61a3891296832d040755123a5f20dec1c988b91316448c54b52f986f64be408a88b906920e4c76d52f986f60e4c45c8913152e395c59980610f0e25b4913919912f14bde36d83a1196a0f2c0c783c4a5eb07b463e52f389fa4b6c3c9874b25631e1c3988b3325614bc696992ef869e32ba976c5130b1939d61a78e7494bb061c52e52eb810e11623bcc50f0ef14ab64b3848b12f93be602780c687f30fbc95690be80830fe477c9191235e0102974c6f70c5a14d429b848109d61b9a85fc48b217d4b9e3c392dd1c014b9627e92daa5c70454798c5571e61028e051810aa5bf1a0c09e83010e723b1c39092dea5c34adc3d587b516663b1c96fcdf725bb148c2be50d58b7e435296dc5530af945862a984fd22c141e62639078a5b30dec49e4e518976394476552b18d060ccc95852d7873a065a96acc9d162a083c63652d386f60ddc49e4e278516389a46bc3330692235a968c347052a0f3a958c399027a4ac2967c48d20414ab695692c8a59b0fbc96452c787424b1a8a7c44b229d4b2e058828f1c494b2627b855509594b1e34087bd098e1a92962c13d0f793fb634b8feca5873be40bf475b8a021d6a960c6c525313c8e3988f22a5330efc374519d853a4a8286fc40d2339434632386a48cdf19bc32e85aa9e471eac791500b8d020eb4361929920b21f0c3bf8f45859e1a82733c0b721bd38960c383931cce065a3b9c681157a3d143e184c721a11d6e25687731c3a38943d6900a8d4b1d6c352520b851e0ccc09e920aa57f1924939514f891e11da727c5071c9d3f3e2678ff28f530fa43d44779893e14147e786a5080e1de284dc40d0a1e453c90a4fcf8a0a1a943d687b51c3a10dc2568fcf02c11aae3bf87590d56426c21447478e8e0f3a37bc62d0dee1612902c56d24094af675886e6a5771a543735205889602cc24792050326132495cc77b0e354ade34183330d494ad6225917095630bdc2df8ab0a5670ed481a52b183320c0c13083cea55f0a3c905520196663a6490052ad8ed61dca955c62d09094aa616b8d04891314fc24446998b3e169c34c91fc8d9f169c2d183eb0d9d288e2f48a22a54f2a040c052a5808e031a951c32306361a4415952a180e2042a855c03f21554a7e02e8b14a53b01ec58a529b8b820ff294cc6810d860eb47d24f699ed203aa94bc2e9252b00ec0f35293815e386a948c11105654a3e09c9064a51b07bc0f880531ca9023e047822ea51710443cb5289839a074412a51a9a35237e280bc671202d3cc627b8f30a50f170c0f352858c0208ba941c29b07c54a060598476a4ff011c03952738d7e49ca93ec3b9202949ee341868113bd49e61a58cae9e3b188c78e527786360c8c0a482b2862f0c5c18a84f0a4eb1a543765273953640d2917c63f245d49c62df85c1098149be225848d0c462134371526d8c4602d48be440b8c9a102a935c48d237d49a605f8108a17b0a3460640bb817642f2933c29f07c149961da9162a4c7171c0f351638d02458a615c649185549865999110a4bf16fc339525d86721a0c3bf8eeb1bf20c0432382a305e54176316905ca4b735ac11f8ceaa4b31c747738f72a4af1a0490e52558ae210343cb518b89321024902505186864142814c5e90aaa0fbc814505d9892462c2a284550bea4172929c48d08c549461c683dea49f02d4612524d89fa15443278e1ea49718bc31c5249881e1792923c29b07b549161dc83daa4870eac8a352418c1e16aa91fc3ad20b548f61dc83dca47708d464652398c5a14be362852ea46f1b0c24d9146a46b09e42205233881a1c02196c683065948c61f78de49c3f125c1f78e1f0af548be2e38674a02f3b2c2849016a45b125c8a3522b893646fa914c1cd05dd489e2a891889eef) (ReplayFast.packedGroup 6 0x1aac19384070812394c3808a1a9093158c2868145094215cc34a8a6309e2101c42489550d5713f424b85510af61aac3c548498d8a14342b184190bd221247ee90e68d571d6428686ab219a10b21b0c04506c2256a50ac18303350d861b08a15008a25545168e8b00e2145c0228961147a24ba520c55124dd28f6340855109fa3ddc86b900a942b01144a94361808a256c0228e8b06c201c44a9436186c201144aa4361945a1de427e86c51d16011434d8a1505f20d8485486e70c4218b451e85171e5613b43188444942b011434d8a150ef21b1434a86e71f6e1884525855109fa2902525c04512ad28f62a88a3d148302dc246917d214e15ea50aca1513b60d841a08cae945b01144ad8a41209a01144aa8e8b0ef212f420c8a2d00d60ffc02284970aa232dc1f7850114961a047bb4a2d808a28b44aa4a318bd21b0c3dd4a2d8a02011424b85510af61e2c3bf90c30a02154424b857b0f161dfc7458779097a01145169039022a05e4193834f14621aa42f489da945b28b41a790c102f129060228a4112b542a626e90a8a07f0164267903f02f1290682685011d161de40228a4112aa125c8df878b0efe430e81189049483431425e90c102f2016486186c50a023edc373862112ae12442048a41255610b2520c4910eaa1d643b2878b217e2902862c34f1281430608a895520722562841c683066e3c32826c779008a3a2c82684f7210625844aa895b12a601c428b9137128204f486287ab0f0e43048df90d78bce12347468956a18b0ed43408b331d321b8c82c86210c4614b44ab9293033543067c78904a1071de40228e8b031e12f484184dd09d6254c0388445087e43142fa9166a1074b040a2834f1e56254a826c4bd12b13d167a286a8a057024c085501d8012006c0964fb78d8a380a7d2c08701553c8e32391089533191c54c4f159d961304284870a8d1f1a3c3744a41a24e2902745ce8b008a22ac92b89609d17011478a869b06ca3a2c6574f158ef2011434a86c50dce18cc64e89050c320a1448d4e8ba10622aa73ccc6d03f231f2735cdfb195d1dc632787709c4f1d247638cca9bfb136c2414dfb879a3272226c7ab089a1ed23d6d0c10f0d1c6625d902b1d9501163bc8719008a1eb433e890f1bf6332c3c38e99157a24526fdc4970c2e24223d6c7790cfa1c6402286c51c0632f4487849112151c663bc87ad008a19f41a385e90e32389c4c94719873a0d1c2f4850105161c6478a83ce9053435c3a448258d021eec354852121b11eee3408fa48f5b1de402285e908321a6c3628cc11cf21e662db85fa8ee7177c8264045808a1c5e33e87788ca70a2c6cb45d189fa1742020c517024e01022e8c7450e92113674c8ec70f31102e3408e6a867b074c0e78324854f1a0c7918dfa808b1c5c3dd833d0ef21dcc1c9818700e215b44128829129604f43418333214245ec329871b0e3a24e41418dfd0efe3bac25e80a306020c0c4c3897506de0a9c24f84f70aaa1dec26a92b7089a112c2e8804508151dce28b8071226e1eb219ec7170f761de47458fb709fa01c488b854f0aa2443c25e901d067a1dca887d10f0666252288bc57d1cfe1e1c88b89509f6f145c0388145226e3cac1938fb70a9e15443b9c377127e24dc49991b50ee53ede73f8377127d3a2e38b87791f6e3a2c1bb901d89fa40742a78551126e24b449991b525c140762be8787166642844964e8b80e212f480e910f064e0ccc79581371d162ccc3c38df51291443e0c3910f244e4284329837916660a0c3c380a31bea248a913c393030e25242a787bf079e0de414180a31231443e4a2910f12e540761c9818709fa116c2a8857d0f7e1e1c5998e8b026e3cac19383cf050640727dbc7170a2e01c40a291371e560ddc193857312022a5458a86bb18fa0a2c1058fb6a03b18647b64f158e92148c86b47bb8f763c541a389069e2b1c5c3bc89690726061c25e89670a9e1efc1e7828b120d1c5e3bc867d0e2d0fce1f984dd1e29405e3238e4e8fe7045476147178e2e37f430c87788f5b0ddc49c47178e2e1eb43f98377114d3dae19e84fd07324b8416292de8fe7063c97d87791ed61e1c3c98b330e96061c1c981970fe6405c1a388a2a02f0e4c1e782830fc202dc809d05d11611fce05783eb20aa02dc3f94f6b89fa37d42be88b30aa219c425c88ae8e2f1c5c3d64e578b82391238bc34902721c5c1bb8e5706f23a2c9018059122e2ccc14180a30f0e489c4994edb86121ba238bc34902721de41c98e5706f23a2c9018edb00b22ccc14181150f0e1c5c9138df512e6028c4914a998ac6404a50fc563202d1eee1bb89308f5b1de41bc861912391de62f5895f143e1de477993050f7617ac7b58953255613dc324855715321c6c3d687890d4233ec4ab845120394aae2f48904a03b134c80e86812556258280ec18720392a66360855715313dae50f87791de64c142f587bb00e2145c7b58941226e4c2a81fc3270d511eee3bc903f143e4c4477985eb260a4c2c4a0868309fa1eec48287ab066e4c32988cf390bd64c2a987c3b5032d4c363988f0ca07f17ac4ac4a1f943e4bb43bc4fa18812122c2154a1fa60a4c342f58779143e25544ac903f128201c47b5c6831ed60cdc4824a1f8ef24c342f589550bd61a6c7d08677143e33127d0c5eb028a0d3c795903e8ef31de42f588aa9e9b)))) (q (q (q (ReplayFast.packedGroup 6 0x2a7405780bf087e2d5c1f68911139e295c28e89c6939f28cc51c8a35091a319464a820f161d271e09e83af1e1a1ccc39c87610e42066c2918981131e494c4bb49b98aea02f494691e0934b06e40a18f2b06a612840388517134a26e44e381ed139e0a5e14b928c939f2a7405f8b571396273c2469331965233441078d2ca65f06e48ce45bd88fe079c2de8442a5e706e45354c4b989624e2630d2f318c14c9e79a83bb125a240499393289bbb06bc0a086891db9060628c835f011306040be8047005e0222686cd9f1a9e081410181f91bba2d64686932d80624cae2de81e6a65307b41d18d4ea64f013c0f78f35835e3cd2992c63f055d01960a08ea1034604240c4806489d3061c2745323851e3ea294ac2ed25294c865c8803b250d4c7e045822ea63b011c03a800501953d1e02f849916bd10b60da909c82ab140c2688155085936ce2868f469a0b06f423742b9857233f41658db285730ae41608d04a6370ca40f682a51a6d1eb63d6931989fa0f92949c7651d324a4a98bc33b1ad1405e08a90169e670edc799511387721a542859112a62b07b413f53138d161a1c2d58e73207d4c4631690b09f9f3a643b286231f9e1b72986c481090a105406353058a321ad297dc2eb24c534066768d01040a3332630cc5d18c2086c63348d1867e0d0446852f3a5e608441068caaa5e7325c10a8c90882f395420b52e78d8a3afa970c685060518263048228a5bf05040d78e20a5af1d945998850a56f154424d857ea5631284252867a88e71324239877aa5571a54377529388f611e426790708b0f03042c381b50a6a14e4241928b89da068a940c3531e55456e293819a945b098c1e74193892a28b43c3915b032549be0cc819709a2134c295852d08fa3c5c372524d849a0782914c2ad055e003c2ce81f69873314416c8c38a44f0d7c8e9522586be14640a28e071d461a347ca8e7105ce1cbc1904f4f8c420fe2557c35d1e9e06245574eaba1423aac97245b38b660bca58ec1af028a0d4c710806f163947765428a8f0dd21bb431f85b90c05475e0c392d6a2630514346835723b917de2fb85f11db13e660c386c31f320f924f4c199032e131c4f44a2d8eca2ccc5165093852a44c20c9c57f07ca147c0c9507f892a3ae680f878720fd161e0da8586909f14044274e538a2a3ae2527c4f3149d1e9e2798e528c17145c849408f8c16023a3d1c3130f461e9c1174fbb86723eea77ec5031df9469e25091d6a2a314548a8441b8276106a15fc2b7057d396619c8e588ec7124c8d3414b89161d8a0a3c147029544561ad9114a1eb1a5487a475789161d5a50dc4fb093a02cc50d51c38a16470a901c2e50c7e19ea900c787221f0ed488751c38cc639c28dac0cd18493fa626d8fe894ef061c74c8b330d8629da860c13d2181443e59991b5221d41fe059849514de0f94291851f0986065c83f92809df3022c77c4193898e064a8dac0b12449456e291857e832702cc0c984789437102450d51378be61ada69dcd3b0066100c2e286b6a26b12746654a6f892a15fc80f878691a72ccc74c86e10dc614b453744cd87421d143a488d31d323b1c8ad84cca22f4a1c12a510f9d322ccc1da84cd2255442e3c3857ea1b32db40708c0693db0ed486c4897912e01744f650e7865e0f3a86cc6bf236e41143e384c71d8e4b6a822d1b70f8e02dc82250c58e1a3b9c599878b2189435e8538476a19b0cd43d7509f80b6427a863cec70e4243168c485231f85430e27f813907661a1488084e70a463802860c6851c013b362858ecca15317e42204ee989fe3ba2851d0c70f8d3c260308f08a13f0cd40b0504d876a46da820c01300320fa40638482a07f17cc359501f8eca2ccc0598199032e134480f500b82720662804c35b07b509f6058828f04f93f3e2468fce9fbb2ccc3bc444d89fa11327b5c4e7027213f4340920125cd3d162fa8f4487333dac1cc4f85873a3d2a7c1d0410ef13d162f785aa9e7b128c7c14df782720d2490145cd8c5a32da2d9d13505dd147633f928a883b074c914439989fa4b84199839925be18ec09e88d3079e4bcc341856d256215f46fa83e50a4614746fb871d0efe3bac26a86a9060610742d685cd040a16ca729c54f09590a4e149829511fd32de228848494971d94599852d0a52428a1fdc3fb097528f624e805d201128b6059909f09a211ea510c3a91de91de60c38778943b017c2164a1b8e3e2ccc3b58787238611da50cc19704fa1cb438f4853892a15442bd878716661d9442949e98a4615ea4e9c69507721bb2429c44b10a302cc851484988a244923bcc0b122151c5e2288c488827104c24344b1830e12c2355c11b1e790d8609c83431f09011602286170ef1011638b8361008a256a214c41309e10d860228955008a3a2c2bb8a2d06c21aac214924d12b110be2f483410d5110a627e8a19143a125c2a8903907de15ec08a878b0efe1d644e985e9085240fc21746ab808a255427e85510aee0d8424b857b10923a2c02287790d561e2c3bf850d0ac6106427e8941065a191c8734849808a15dc516892e8d5701144aa855109fa0114745857706c21de42b18145145a212442886ab0d02125c7bb46ab89fa154424b857b0f161dfc4f485e91e8a133c355485189fa154424b857b0f161dfc3bc85631d160114510885110a6274c34085e90d52) (ReplayFast.packedGroup 6 0x1e1c3b28e9920e211d2745c1c51d1544e689c91c89fd7156c283866b152245847f55219837e2d5a82fc1b307b13de6285866b06b63de2766c66b1d99056e2ae846c82ab417c08a815902b61a7c0aa51fb8a320d740bf4aaf8a322aba8f4c1bb25d947861ac8a6aa37b02c498751b98a6613c2859c779093642ca8cec39f1481459e19d811b1d85459609c83490f791d1e77387469b9b19dc6e64ef5830e3bd28b0c5bb0d61456e28a8fd499af15442468cd6a22f0eac8b150578756415a870c515088929ce1d48a72984f171c94a4c2383a6073c18d4c2192260eac008891495ef2bdc6114af9984e30842128af8a1bf1a043714af795ee109460e4d7d9afa109459b506f84723172834c28d2629413e09f811f1899412e554885c9f673ecc2be4dff9c6618046ff4ad380962b4a0cdc683027a0e9428080b3030e1d8c0cd4b81970203545834a2f8ae628ba81fd1e91a55050e0a18ee0a07b4bac2a54fd998ba31fc11d8b809f8b03045914f5385da3d4a67cc68125ee48fa61ccc3905b64aa216cc2d919f10b1616282b89f330ee434a8e631c2a1ba27a9c3e302f20a6c5304f2d8c4e4322789d2270b722a12028c5190d1205042ba81b11e5a14cc29b853909e242bc02881a29e1b06c49764ac983422b2235dc6bb25193b4e31180b520d21b72765c6c525ce184432e8fd925793abe3b28e991fe6133c36e4e8186aa1a3418f4e6989fe3c1a71ac145063d38861da84c89b6b0ed47b54d5586523c3254ec4091c691756288835b0abe199454e85d481130eec0d781411dbe06a476e84dd011134ce1a683b7035e0f72690c4fd0d023f120c0c181035133f67ec86332001335e311844b243131ae28c8f52899313f4825447d8e361c7c3bd876b099211f23b6c56d0ed21db426a872322b5319602a81f298a739dc36590ae989b0d747574c4ba5261e1a55ec4fd207a2af2266c745099a1efc74c84c520dd175636c86b30d6a17543644c37828601a47104bdb82760ce40ae4b2d9f3229dc3c34a9d8cd240fa541c6890dd928ee93884c11d9611a4284908e9473095c12e825b18ea32b48f78bda8d770c3c35d4a358bb207d40fb805309e128ce006800500ed28a61268a74858328a416b82d905823132514ca2905860b6c67e4a29986e0b1461d4a25801a00140394a17a37244f421f49d1829a4aac4e7c5490355273609e8198939306ec79649c78a063c4a4ddc5170f52007c034843e9373034c02e929c936f0eec00849b5818201924d9c1bd1e59027608d8e811a41010603885170ac20fd48cc8041087e04843d4809d209d0dce1d0910f051e3d52163c37319690aee15d82d1058e36d215dcc530576313a305c1fd041e34d228ec51d187a0b0c67f451d85ae0b046274133800a04ca153c7ab021f1cc4841404fa5e60d64153810f0372013c28e932f1506182c08a909d144a0d4c50b8a270d06289c19391570c3228a2153c1b9213a043c0388299014625d40dc932f25e6013c28e8a830c1604540878353054d182e03885170c1605ec09f91fa854f427419382a7131e28ec8b28986854f427404f91bd131e252c47b82a7130d043e28e81b91506043c09f814323f646724d7c54f0aa225ca4d1c4e908964ae2087c0710a2e06e40bd810f00760a6404f80050ceb4a1412a41338116445a087c675037201c414c80a30a2e013c86f817b1e560d64099800f002a043c4d149a586fe24ea087c10f0532068c91a93208ceb17d40dc80710a2e05ec02782990146459c33a840f087d268e0688f748ceb18640dc8f2b06b2079c14c8a830a3a01c428b817b009e04cc08880a322ce0d4c86f8115064e19dc30784410b56179c76986751b7a24ea33ac4fd22e61aa43da8ec70cea268c8ab874186fe24da33ac4fd237e269228ec04f037201c414c80a30a2e1664004801b1c8a19d41ac851d026605ea28ec0710a2e147233ac0710a2e388428ec4ed087d013e0dc8071009e19d40bc81290a3919d60dc804f06b2147628e880a8b7b1a0c39a451d8b5207342cc81d30c3219d4635404f9506013a04dc811074a1ff2027c61900e206e414c8ff5265e47ec93481431e560d4c193860b0252027c04d87a916ae028c28b851d0b7a1d044d7894b132224e4487864b03da3dd421f804f096e35524d7c9a50aa213f44d7894f128e24b405b844b0c9615ec8b08787099e43824d7c55100e2145c34184450bce269e27e8e68934b25e449989450c961a0c8b047418b7a147403881b905323fd499791fb24d2145c3058129013e026c3d481431e560d4c1938b570146042422280af0bce1d0427e89a50d061aa43d58731134e12348418908934f420c48549a5928e12344a249a392f212344c147419896252a2dec51d00e206e414c8ff5265e47ec93485170c1604a404f809b0f52050c79585bd06a62d5c25080a313721d04084843f009e12dc4d289b7136627444d181ed0c9634cc66b820f165926964d7837f139a12344e4474180e2050c79583270c16145c7ba8445087e013c2f384b70e8226944dd89a703da4cc24d2c4fd0aa615ec3c5877f0d521a8c32589b48e8326dc4d989d11346192c0f68d548a3b145c03881b91fea4cbc8fd860b0252027c04d87a90b7a0a6405181b902863cac1a984a100e2145c4dc89a50a3a4a340f885d90e82244228ec1431e560c9c04980710a2e)) (q (ReplayFast.packedGroup 6 0x23fc6b98f5f26961a0c4fe8a591f563dd49508115017a00d48ab89f706fe212a4fbc1411d4201c400f8ff506fe27da4fec1b31dde35cc47f8f5f2696383c0f683a313fa0a9499d49fd93e614047a089fd07764c9c9a3533b85fa1cc43d590231239383e2f4837f13e535ce14f814103663a840b188ff05f20d6479581ed1c1e35cc49385e91239383e19b89269ae74b046b98d951c1e09746e452c194ce351a69fcd3f06d634927afc337065227ea777c1b3125226dc0324e0786ee245a032c065140b185c494457f874e4cea032c3f3125228144928809100a249c495891f00ca245c5578665114a13fc7af8921018215fc26f84ed09de3e5c243457f834614e4777406592564b0445281410a32019448c868d06ae3a8c703936b26da1ad2032c92b258222940a0880510120be42bf8921018201940d4829f07814b0627f8f5f12424b0448c83a72582246499dc68526e63e6a960cfc5239b0ddc48d4f5fa4d61e1c3618fce8aff15447cd87c71d8e12342bf4a0587e6281449289191256247c27e814d0d02154436183ab19ae451c49084970182247479dc1a30a8e3b3a502c3f3124a24ac48f855109fa1a0c7cd86c3074e1f0c8a38eeb091a125c490891d01823b3c2a388ff03460cdc0f6813706050fce4948a051f5a0fca3b8c7c50ed642fa1f9c929140a1dc40c7855f07e6246c99d8f2887e70fcc43e474782761d1a1f9cf651d76249c452833302763e9c1f9891d12560e6c1478f5e8ee31dc448c4a0592523cec5028ad7037e4732502cf3b1252281406989c993920702502cf3b140a22940dd887c940b24a42af85850a22249c502937f12552816494855f0ee228127afc3cf1ebe271a3a3c05d0a060cc43a38160940b28142c24f3b8cfa24a2502c4dd25811dc6494855f1e5224a4502892b13921b147268ff90ee207024e4c55f27051dc64948a0512563fe49bc86c51c9a157c4e490110ade4d1479d8805114a248c7658770a70b3f6c49551cda022473267dc1fb1b29197632e8cfa940b24a42af8a052707144c2c24a05940a22929c0c77911cd4df61f78da4940b24a4502937d26ff495c473537da6f224a29bdc34b169d28160a9937b123606dc1db8b571e66281409883ab18a94dee33e81b510fa0a3c93893799d76249a9bbc14d0d2a3b729bac3b90d2a0d542fb86e8a6e71cec756441f82761a0c7c6841f1f213ab609d82a51d594dc687c8df4897f04a425f50f99fba1e1a7aac68523393a564698e949d9b04a47664e9387363a4c1988f54a057427448e4ed5806a3b5409747639f4201648154527836a409226ac76309aa149c87c53358a4e13528e6c1c1079611ba20bc5111e3217e474f855b0d6613ac20b508b877a49d2843c7770ede4b32807c0b30926102409c908b138d268e0c389a29c1f35cc6ca825704b635148e68c108def140c02e908687e7157c37b89211f4e247443e8493114a0d2402e83f31fb6246409d933487e7229443e83cb0382239c1f980b3071a383a721c1a10199105e21e90e10b8a403a18cc3191c86105a744c4f507de122c2048e888cc317e428c91d309d61acc21e84450cc61984807536d95024db29b7c14526db0b9c19052a7828a4a9a9b5c68b0bda1ae2881c68b0d0e440c31c5369827643328e5d1cb056a0bdc00381e4a6cf199487753658b3a1a5c9b1c2b3063d4d8614f905e9be302046f8535f83723c929aec3b924ea18a487a535b802600740a891fc9efb0ee4191447b80ba102405a849301d63df423d45f78d1214542fb86b8a6b335141088d289a6f0be40f68329054a4d5469b52678372499a9abc68918a6474a7d7c0611f5d1d5e1f78756a6ab15cc53d928d0a8242ba62ccc59042231e29a9c20f18b14d4614f83dea69f08446674d3983da34e2693cd1b06d6349a01ec03d07fd4d360dd9024940b281448b509f89fe414e09d909e8b8341cc33185630b82414a874c13b219a43a4895534b86fe27ea9a4c1f114f6178437645bd830e16f2349c1f114f61a4c80053478352069c277854922d9111e0f8922103de167c00184469a730a941d18d38a68b006400e818d1e794d0e2ce85faa683213c79392cca67f126c876533da4b244aa99dc1b711cd4ce602d81871c194cde8ed91b103c147160d98dc48f1b13fc02d828d092a02d407587030e0e1d943c691c4a2cf13e48b34f6980ba3da44e347719236245c1c6877112560ef4473533580ba271c14780b51ed1282e29b90ae940b046c4914a01940212445054a01940a12345005333a61a0332998c4830c5d4cbe1188e36a6430034052489b88ba038c44d5315847a091462d52f7915e025443852eb847a323295cc88f012a25da662c23d190d09066628cc10d3e32ba119c24116fe08cc5be4241848208dc62d463b971a327411b8c8c8593168430f411d846202a2086c10d0c760b2408e52ab852a439a954ce37097d3eee09d8fbaa2cf0e4c0c3916691a70e8446952958a1e1e54864479f8f3e1aca938c34923fd46c601f91b0a4d337142a49080a06f40dc278525386a61a54191502ba056118a91ac409092611ea81dc6232075489e36186e09897312c8934f638d123d8a838c68508e914a627e86810a52147c8a34fe1851e0ccc2e8c5d1079d389e71383ce958b13dc561c6490d023f82553cac515860bec5534cfb8d8e41d223accfb0c46) (ReplayFast.packedGroup 6 0x4912607cd67047e33a2605cd63047e339241dc3e700160fa4009850f107530060d68bf782823caa59bc3331f512ca628b8a2e96473b24338812c9457050434c49c78662271a50dc833105e0f9c2d38597104619cc6f449d1872648423f3c7e50fcd270e0598c2490b3206c42ac617106521162b08a869087122c2258409216920ee039843e907314141a593388fef1a043fac6c309fa490a3f8c1b516ad1fae340814a8c6b18d45608a908d9f0ef44e8444380160fac00c855d1c2e3fdc28388d70c3602921c5c3bd1c9a05344e742818502034c1c5800b0026110c03a881f0d9e12542d180190b3e1fac11780cb03e61f945948e2d166d1fae40f84950fe2034c005801300ea1fac3f347ed8d8a15cc2b293448fd7017c5af47e580ba205a3ebc4f31c3d110e1c5828101a60f9c00583e9002614542fc807308851f4633584b88d9f1b3c4154281850220dc391838b0d9e207c005801d0032004c3e787e50fae1f8c41587d1104620341ad87eb228604ec3f487f90ffa026c4e147eb8e461f94406835b07161b3c3f1881f10561f44839933b0f421ff23ebc00b003a1f5c7bc812c8fd30eec9b047e587161f8c39182b7003a169c159838b001604b43eb87e914561f923f4c6890b4e165c1aa83b91ff24d2c18f47e5803a169c15b82b3001600640099143054a313a3ebc6890ae60f9c28584bb0a6e1ba48b683b926b51f4624887c994a2205a391d37910290a069bc828110290bee3c3926a85031b6c1c586cf103e168c2cf83ab0c4618bc3e787230fee1f442ba82fb015e0a040a692a123fa14543fa87f10922312a140c6230756169c00e859f00260ad43f681f70d0a415c3e2872d05021f241b58d3c85030a043e4c1ed0fcd0bee2d18019045e169c00e859f00262c8c15a87ed03ee1f243eb8d6f1a460a9417d87eb06b635d23ebc22704da096c3f482991a611f2660c8c010f922fdc1e8825718151f462cf85a30c5e0064117838b103e004c3f280d1016e1f5c60c8c01044e1fa414c883a8e471b6c2cf85a30c5e0064117881f0c460eac009872301a21f5c3e88839183230041ea883b98160dac12b8c0f06262fda41cc5a3003208bc05b8d89044e09b412d883905323674698831306d636323ebc5a3003208bc2cf801303ee0f2460c8d4d04da35e23e8c6230e46168c00c822f19122f7c11380b7232620e414c8c988e47188c1d581b30fa21c8c09d93888fa30edc65947238366188c2d3801d0b3e004c15a81f70e464e246568ca505f631ea391c00b003a0064009835b22860eac34290570f863bac75690cd10890e2e9c387cf0fae1c8c0d78ddd06be00742d3838b05f20ad49c3881f0b4600642cf8013045e07dc065862f016a1f245ea826f17a51f266078c1305f62fda391c6cf20e60e2c9c3881f10aa1f441c5885510761b3c9c39073103e1f3c85087230f923e6c537886c8fa321043e88843092a3ae242ac6cf270e1f5c1c5881f151e17e43fe90a110561f3c50d881685b30dac65442b985720b6416782b890770e941d388428faf4de440f86cf07164e1c3eb8855107605048258859092a41cc75cd0a31f35215642c8495074a3ae21c5d3870a321b3c9bc881f0032004c9b787d710aa2914950883b0192071c1c5538b8032004c0d78141019606a29b7d38726de4e26005801d0032004c8a1536f86be1464005859f0026051434691491ce201dc0f9936f02fd4e1e9bc92a7902a43de1af935e9d470d7c28c868d1d464a9c9b78e70a0e720ac52ec553270d215e10c82071a691fe60c387fc8d9f4de440a86cf037a4bb23f7c00b003a006400991688d9f1b3c9bc8815204a1f2e0db87fc8d9f4de440f93890d9e205473e855f07ce41cc368818f0ade06fc9a286bd0d8a1f2c9bf844b030e15a42aa9171240a1c6c84887de8f97112c0c385690fea1f2c3fc91710e362972367c7ef0fc6216c2b786cf031e144442b886f8a6e1612367c019003a063c0c68187094621bc367854d240a1f3a42dc1bf2049215e288856f0d1249f49ad47ef90b615a40c3844b0fde43dc360917126da215a902c13924094e269c1881a90df1b0c360886ea70f153c9bf4aa982822aa29c1c5111c2d4dfe1f3800b003a0064009916920e620ca7fdc3bd1ff54de61bd883306f21864404537386f620ca9b6c3e70016007431a8a910cd604b28fec50b0d1a47f225fc66b097d44e63409138897f143425f534b8cf639b299dc59f00261a340a683b703e60c8a707c1b31c1d2bf60308afca5431a342ba814d23f914ee2a0853b09e1490629885331dd90286050806d80da042a901cc9d040a31f28e5c34320f91bde09c86f6a393185492051578a221ac27fac5c724053e1e09491989eeb035c5714f37a5f61ac274dc36b161111de20483ef08963e847c3847695b70d643b1c1291e6d1d8636190591d3647222e0c5c107ce41ca3a9c5690ea51d5656d877a8ea7122c204849f0aaa0fbc3a987770ec21d543b145c18a1617027b7c38d23013d7e27f91809ddf01b40f24e0f86b63c926b9d1cb1a7f3dec7b749f78bd21eea3a1c74303cd111e47f89f705f234fc0d9844725e927de47f89f71ae60cd44524d73877624ac1c688ff03da27dc3428f9b0f863bac181813b114934fe47f81d1039e074c0f68d3e93ef06cc14f89f706be0f8a4fec20d1a6927de14f8eef0366))) (q (q (ReplayFast.packedGroup 6 0x5bc18f4ce58a1a3942669d01d0a3933460a081b1034933368f792749987170c2df82ca996700840864cad852a2242167c2cf059a1e72654c34f02fd329e48d8c9986f624a2644c1e5000a058a63dc23123b1313e42f88fe989703cc93f4c3b8066395a615c309134130763858c271d91306627a8f1e97bf12649184bdd8a6a120244dc4231135031e04580c697b712645ad4ac9879e399437043bf877e4aec1e24a49947e0fbc52440f7834203dc56483d5038e2f5697483c497a7003c00a80c6858b310459e81571aed0ae616282b8859730e416682cb059e30ea5bdce09077d2d363488e46846708cc7ec4b3f87fa436c8b044cd8c924b32265c3a1099911ce1a98f988267132c2394081810204ca596c3931659209627e8824947b140c51e4a218aae2882595c50517b52c962aa8e889647154499f4b1b828a494a586c6891e251f5e2a887d695871a248ab4aa188aa3cb24e4c3eb139117ae36885ea950f094c6534a5594aa026a52cc28f0512246a51bce410b36392a515c13b24b9288627b8f42885f14042174a1b8a0a425a4e4d041013521b636e886b9e2e48d2434c68b0bb2474a433cc9d195e080463e446980760ba40f04039807209e4234919721c90fee2b083fa90cb43ac6d8486390c6219467882051a2121960ff81f91b4d218e6a98d2d04223342430c86110c6384c10d82191655218e4308b251a5208746a2486190c2218c10182051699218e4308b3f04163652430c2010412081c5a3485f90c2217c6808201041233ca430c86126b2083410a8d2e90c33334664821b19a5217e0fc81ff19f5069e71481a70316058a42cccc919ea09dc5f34853829a4a8a426c90103da24b2420ccc317c211c465e483f86be14640d790a4907b0ed4822483b89ee127c2b48409210d207e2af89c91e511fe628981c08fdb137480047e780b644b23f2c3271f711f7e341813b0eed1f7676482ed09751f562558b7a8fa706cc79246e38c460e7c37147cb8fca01843ec47858fce1f4a3b6c1bf21391c8e949910a898b12342a884c5099e15ec8538ff285f713ec85f876505f51a662a8844b109a3abc36e8787098a15ea292c3971d790a061d88f5e829706fc8b5409b850220bc0a5809b105506161f383eb0ac211b2064c56307ce002c00e8b230975026e04d85510aa6216204dc81f0e46026c06487cf092a006400980b501963092064c7e30016007400c8013019219fc3418681228620dc7fc83b90dd220cc2a491c50ff228843fe40c98fc60f9c064881710020d2c27e83e9030a149441b87f51e820eac24685e7103610f430b850910662b0c411452583660f9c1f583e9077642248b79347087e10f407685e708da269c246881a830b1f8c1a5800b003a006400987f90ffa3ad43d88735166620dc8a187871ff24b9441940c9819220dc24887a10ffa0eec9b08327134e17a440040c989221024292409b8e46207c0648a59030a205c2048491013620dc292c6810d861fd4311851f2119026e52c881709fa06e4005801d0032004c2d391430d06026c0a089b7077620cc93381a906b20dfc993409b8016007400c801322861ff404d80b7027a10242b484e90eda1c74292918e8b4f06e41a992fc88bf0a7c0dc8f0a830b052c41540c982961a643ee87230032004c06481af08be032c39181af0282207c2d180190b3e004c0d4822f0c5e0edc05a81f70f0903260a58699030a218c3ee8281103e006400980c9108202cc2d3911f10d9169e2d385970fda211443588650ce630aa34cc81f0f9e1a643e583a90ff91f2e3fc84fd200e1ff234cc7cf0e4606bc22f86990e4606bc40f85a30032167c00983b7016a07dc11780cb0c5e1e165e98bd504de2f7a34cd38b0e45117e00c8013107906160a5881f08be145c0c28187105613f42a887b110a649ac3ef878714c61f520c2c14b10561e1422f85170016006440f844b0e460a042b4801d002613f493587890ffa15d43e5883b0a7206148b891690d322a1a41dc83b0fdf0eec76f47cb8d861b0441b89b710651e1639181af0ff9117e0a58723103e006400987cb035e1fe406487fd0016006422d80a708960f9c3e7848f01664b5c5b68c1d0f0e117c40b878510551f2e40f814b0f961fbc00c80130196123c927483d8776032c9a347ef87ce1f743ec848d24611f2e3e5881f0032004c0c780c90fde1f3a3eacb3321421f523f7c48f17b91f2e411872305021f2c34cc50d0ffa1c8c1408575028226dc34c83b727151f2e3f78a870a1a1ff429c8531211220ea0a5c723029606f48b5909d0f96206a41dcea714551f2e3918ab715ae0a0450d881682971c8c140881f0b4e165c55087cb037e42748b58ec50cfa2d5c29c858d0ce6137c40d81bf107620fc430886715a23a9c0d286c110d228dc1c6814a9077205c1f3848b07de378c32488328f971f8c41d800b002601d42218aa10e4620f43e5800b002601d41f3801d00322d5c40b91690f9e0fbc02e8b0c907b20f442f87db036e4a7a550c723103e2a840df883b08861f8c40d8139030e306440b4aa1830e063c391881f22d642745508283053e2c6c09c8817103630668c587ce95433064005909d031e207c00c80131542032403a915f0f9d2a8660c818f0032004c5504c19801642748b5818f003247c405387230536002c00c801300f203440844c13869a) (ReplayFast.packedGroup 6 0x30d61d3892c85ab0ea447e42d1988e0afc16882d519ee38bc6d84c1b8506039c06d90d897a716448314b8785d6476a58dc3b916351fb63f68fa2933f01744cf4aff8d2a05341918afda4d247bc0d44a918d0a2a0e35f8a4f827a41920a7c14f2029238e471891290a745fc0a681a910a64d947204a15822249f24efc3ab0746277a4f2c68902221ba24eec35900f5276e05a903a935b0e9c8fa4181835e05040c08ffc91c72394487890311c63aac48848e39206238c4878187135a0bec45183a5030e2a141bf89010cd6460c48649ad9dc62452471c37b1209238628b8e8c8dcb12042418621015e285437248df9dce28ac08a8b2a91ab0ddc49d48c992060d1c4a648398de6231c1a2832f11a91fce28a86891fc51ee65488fd11c9d1e6e28c835d1f811e3617292628eeb325458780e1170d1bce37988c9118e232a379c6f313b60ce44f246f38662231c4ee46bd8a1613c2185c30b09e116fe2b2846c8b73238446f84f309f2238a269c3a3075226b20a7c6cb0d2a49dc4e985df03e6003c0a7936288e71b2c3668eb123190af619c90f0854b02c441c41599a0e0af467f41498a1616e433386b0822305640a48473054a229c269892d077204444e944d388e6134c4808549054a229c3f7893b066e16f447442a7854e3e3a269c473054a229c406880b0d9616fa0a4c4730d96134c0ac880b101a05242dfce77151d052623984d30372056443f85bf12721af40a4893b0da743e497246bd8a9211cc26987ef0292184e1bf88e88c070dfc45345bf88e614dc4d984d3854a056445344739a22056449742af89223c22152c14906fe0abc49c8149054a0554688892f055e24e41dd8a830c4218b418f893510fe1e34480431f877606cc9a8431d80c23f9a157cd11125e14dc157832706390abe0aa8511101a202c34486cb1cee1ae20aac1491a221b140aa8159125e24ec49c8ad111d20abc1dc83a9202219dc6f08936855f0564688892f02aa24e456888e9030e24ec282815302921b141b1892d06720e9415789370c92373218ecad111d23c649748ec5126224d4807887e855f1b2c36285370fe633ea0aac1491a224c2c0a4815902aa0a9689188e882ab0abc0a4815912760a9427f85530d961b142a486bd0a6e471443f92e50f121e2c3dc87591dce0c749488e510a1224c402e849d02aa1b4a18ec3b90d2a34f44e942af8292056449d82a50aa614dc496813b06720bec47482af03664b9443f878b0af23eec284893085f7061c98042af82b224ec49683390d0604ec0a982a50d961b142a4853707760abc0d2864709be394408a831c855f152429b81a522fe137c8d042a58292056449d8937054a192427f92e51f3a1e2c1f6877f1dce1a8c83c85e702c20164212844112610a961a5890082b30dfc0a4cd110d8a257c152814912da05644c886c5106220cc9ae89d30c4218b44c182fb0c2625e20acc6c51a22257c48982af132a05244b684731172018469783430a0a14dc56888fb030e056490c8891016238320acc913132a25b445c8061026219dc4c5811b0c9e2bfc762807a82931b14688895f029234bc23988b9055e26541a18537063e04c433b898b0236193c0ac8f19132105663628913149e153c7418c350eea134c1eb86f31f96311410e8158863f1b141528d1112be11cc45c82af0c061b2c29b85091ca24a448088991063e25e486a84b8863f1a5436285490a8a154462489d3130634f424687a111f5052615286950c061b2c93b86c5106220cc688895f13a6177c87a85bf0d8a0abc4ca82a50d2a180c23988b91a5e14dc57e831f09be05248d081310f36262a57ec6c510620a944198d1112be1a5430186cb24ee274c2ef90f51a5e11cc45c82af132a0d0c29b92910f36262c26085c918711e6e1a1811b0c9e3142157c2a50d2a180c3628473117220c44198d1112be34bc3658a8306aa444c9ba92770262262c4b685df023643d41578e811c2a003c003891300f20cfc57e432b86aa340473842af89be340473642a58c061b1423988b91a5e1b2c157894f054a0cac5e981311316046c3cd4bd395061b1441888330d96142c75886671ec5270605a898286571b1469784730d960abc4a782a5065622e44ca8bd3132245ec47d86031a22257c60d8891138214248d9896c93831b1436582af129e34bc1528473117226541958683027614dc72881151a621c3439883a31d590cae45c894f065604c41b189c11315306e0d983a319412f4e362894f1a22257c6978ad1161b45ec47d46038d8a34bc23988b9071a34444af83b9129e0eec47d8187054a0cac7e1871d1dd60bf40f6891288e71b14688895f1a5e1b2c2a487ef11f611cc1dc82af129e45ec4ca851906be34dc48944738d8a1524688895f0fde23ec41888331a5e180c4ca847313a62c32239cd110d8a257c41988310c0615243f788fb1a5e2f4c239811097a72654586d17b129d180e3658a83151e2c3430144738d8a34444af81b90a6e15243f78831106634bc365869506a611cc6748e6323ba265467286771316193c44888fb17a60ea460d45bb899e42143c545b98b7616e47644d3d829a0c948f781aa82230d4c58d84731cc6044490781789a630d0c8d24d2f8d8a24f2696c00700ed348e0dc81452501344636292d29a0316e435c4cfb8a0e3942679c6b7265a0b2a674c1452522)) (q (ReplayFast.packedGroup 6 0x174c17f81fb1b2e198e0fc8d4683f707ec4fe465b9a0e33dc10c8201163e0bfc66c46558ba6341c67b8219163d174e2e98b4f041a2d222e9c213119d0ace14f8093057e0aca084c5d905fe42e408442b381060a7c1e588ff05660d842378317992a0bfc96a42b3853e185c36883f30c1a18c418b88ff0a9616dc04985ab0bae176464a80ef090e0aca2a5c3e907d6120404d453d8b3a17b433c44b189621202259c48d11e512c67158e330905119661d843c88b325144a18947164a2522205d15d03c910165da823f17290c562aa8c1884ef0eac1d189508107020c049c6190f01020e14f83150c32185c0418317171e2012041c60d0c220a7c18a86190106101404983610b5609dc20582bf844e496a13bc60d0c22185c14f88c5062a186415f81bf0106101404983610c7216ac7a285d905662e3c07c80ef211e11642328c0f181612c411f812f04ee2fea258c18d1632338c5f28423040e11c44f54465847208d442c445988b2357411f8cde88b308e411a8cec8817174c2ef8c4e880b29945c78808857f23140498361053e020c18a861113520afc6278809039e1bea1b0c5630d8e196c36c42bf8c220a7c462808301260c541e589a91012201430686110ac631442d58f110db2176448b8663057e351c12b8d768567026c7a282b31b0a37bc1378d56856728045078a09092e280a0c6ccc7046a3322097c23f0472346a064c3e90906026a041c6190f02185c30c834d0126158c18a829f01061b6436380c9171e245c6de929123460acc61e8509000e4392064ced71475020e30686110c2e18641a688c507a6024c2b184a1062a06cc7fc829f0daa196c0c680c901062e3c20280870a9626a422c40c98cb612841a18917025e0c1c187851d096603242d58e5515b2487c566412f825e23fa0c6c0930cb61b5430686110c320d3446283d30ac6128418a81b31ff20a7c318818d0c1a184430b8619053e020c5c784051e7a152c18b80870df611621a1c1d319a6212a0c6c8ff13561dcc686412f93563432049c8c50796288c462818d025e04c414f835504621a8418a86170f022e3c04980ef06861b1c32a86d91f6a0b2c29a8485126e24cc23289348687185c118829f0f022e3c18b8a65080a06cc041860d0c2226a477f85ed26d61acc26b86d50dae40f2097c3550cba344400d812f01363bfa0c6c6a1118a06cc7fc829f031a0d341ed838d025e185c351418d918a1a8418a81b31ff20a7c098861706860d840c687a111d1063632382cb07a60634355864f122222dc14283b50236310a1b0c93f132e193c4c64343935e3fe41b0832707b60e34205893f132e0d0c45d440b88161d8447c440b8d5633fc3d884b1116d0d861b0853d0d56102c3d0c3b519fd1aae4c48db51165102e355840b116d0d8647e893f132e25ec45d8361131914f6474818d91f223f4450899d11e9020e11885390a8614f42a48dff171e020c4cd818c8d4327541aa88c50d4204bc46181bf0f41288e30c846e8f43185c3d049d5853e2314350812f0262230c18a81bf0796186430b86110f0211bc5c789a901f203bc2ce84a50d8e288c00189d50c62121429a86d90caa1e824eac1f307e20df44ea4a238c32185c5c7831714ca15c40558015010e48cc55c86d70c620b2c7da8ce713aa288c513412f862a231414f83cb0c22197430c89a908dd006e004801b025e10724d4c6170c1a1e045c780ef14ca0c5c59d84130b55230e46281b3037e23da3d0c98f127222d44ba8361130d1a8646281b3037e3fe430b86a0862f005c54f431597760a7c4628cfb069a0f6c1c6865d0c2207340d981bf1ff2186430b860d1a0216ac68883150c8e0b9418b86fb0d421a8e35189af130222dc4bb914b11f11a8e4d78761130a25ec47e848d0f4222ea350c8b50b73261c4bf88f71326061c84886c30e3625d4298c56925690c5e34b85e714ea176456a8321020a04dc05785b9062e263c4d7857d0f0e2ccc0cc88f8862f0c5c4c989af0afa1e1c3c58b330efe066435188c3069626a218bc6810d4245043d5431599f60d340e6865d118a1844306829f037e0f6c5dd8d010b56344434b86191a7e0c5c7a285d70a360c5218bc29f039a231467d86110cba186430b81bf069a0f6c5dd8d010c1a16ac6888697215618e42ee83150a363bbc2204315862a14ec36c85310a660c5a688c6652289340630c800b03c92eee67d86110ac619c430c91b103c92ebe5dd8243046a2eba67dc61923a133a611e8bbc98a3151472486c893b3323464e825b17c1275e00a899b800e02aa462c8c5053e0f8c30c8cfa918b33a414f83e306aa4d44182913b076e0e347fc823119f60a7c1188c51171e19f430b88c51dae30b2462c23118a22314142906f18fd23164ec88c513aa266c7b589d699ff229c474893f1ed624ea67dc34d23a133a69a8829f0c3223fc6368c9d192a08341848cae99cb23fc64e8c7d192a081477d8cc0992b39e464e4c5195ba38a40834c478a324dac7399313260908a60b18229001a00542cd85a103e60acc18d429185222c1a622c0c1090902360b18e29011a068a61ec563098123467b588a685a73bec34686b30d7238bc26f8e808577185c05441598576056461e42d1802a001c05242bf91fe33dc15f8d9705a20b9c169820d1b61198e47f846f0cc6234261cc5ed1ce5075e0eb833f1a0d) (q (ReplayFast.packedGroup 6 0x69c1a9884b11ea0284044898c8143069c42588f5076e055441188210c2e262c0c08989163a259c2a9868101421a8a425c1a702aa185c4c58553109626342d389d3111618b41d48a6f12f9212e30b921713151bee2a986fb1cfe26320d3c1550c2e262c36085531042208c4a481a711ea212c4c484fd0d060dfc49b835901120d640d78141131a296c8a388c31116125424e897d12ce438c28b92df186e05f4017811f22d1230e0d7882110460a7c60089b51185212e0aa81a711ea06bc30b898b06be1dce941827b8702248a0d3c9490c2e262c2a981a7226626220d3c949030e055430b898b034e3b8c4c641a786be25244108823150a2a3c71f932514ce243498d893682ab185c4c585531042208c45984ff034e448c47a83b7029a212c4c68695211639343b98edd0c4218b40aa81b312fa0d34923857d111602d47be89230f0e07ac11382890e5609ea425c617131622cc42589890d020eac73440a1876e2084411829f1f8a0284461c97d08ea259a425c6171316069c459912311ea0edc1aa914926c2259c445849d075637623b9c3b906aa1dca0d3c8b30c2e262c4a4884b10b2262446183bb034e222c8d989670e2e25f424a83a31bb1069e1dd81b30c36069c68c89229187252430b898b10b22624341898d14b639a242cc821104621641dd89e506b63fc242cc94909fe263452d9180909722cc30b898b05f623d22a4c5491b8920a61ab868d26091fd63748e41139d1bee28c913114c61bea3d0ca7d07b91e7e1de84731c991dce7f889e48e3303042e646fd822242ba37dc3b90a3244544f246d79b6e08b415f46d5859a0b6c88446aba2061aca2a4c5491c9902860d980a1017119e61cd833109fe19e2351c88b093a1fd2350c355029a0edc34683231d023a9c0c481a91e6638c43cf46798a7a0f3c29088288cc327941a88ff08cb70a3c3a345e58bf201c447045d786664b122e9c4c70e4244aa29ece9706623ef2260c4c10e161f7228dc3b5016e40ea260d1af183a498c78a44138a2606c40a0817a862f20c41bd881285674b6449742b18c56104a136c031250d09ae01b932a83eb381c48d41e3892e332a0c6c497115905c64d7857c82d729ec0fa8486821304245fe8d1f04c23572084c109180609b4694410984ae096c5f9408389fe3eca035c0c1090a121c2a3928a805705c401181b9053e0f7c015806b021608b49af835302120d7c04186110bf6186478591d10c2e0e341938ad7057e23fc52b816b056236f40c64171804606e414f802b00d6042c9af835f010618442fd859d0c32185c1a98f0b04d505ae30886190dae1b540f1853c80d700ac011935f06be020c30885fb0bae16747eb8617053e06e4785806b02e205ac0bb92410a761c64883418d93f227d44f989f1092e15442f481518d06269a015c02326be18640a8818d053e06e4785835300563392158c8ff141a27ec4ff8a07142615446de84fb092e0a8c2bd87870e6207b417e415182a2063630c802326be0a7c0dc8f0b23a20d4c116818c83c7143425091911f49063615f82b0825f16549a140838c2e008c041835f0cc1020e01181b9053e013c7b640238c32008a015d22113420402011c1e3004600dc30881e480470a7c09780230056078c04182b10126336c31c82b301de2f9c1368a7b03190ace14f8c5c825f04bc04981e300460acc1308be501de316a159c02b053e024c04182b1004613040c6412f8056020c11a82b08047020c01582b1047e0a7c04980830056078c158851b0566008c67383170b62184430b80d30c72174c2e78a7b025d174e20c8427084a423c6d045cf8086173c37e451b81260a7c07c823918fd0c5e14f81ff042e04bc4d082b384722cc2158c29f11fe0acc18b8dad03fe085c69a82b116910c5e14f8211041e07e45b082b11ab50ace14f8d1719ee08741028b1f19b20ac602590190c7109ae4eb82b083c7020c01581e301260a7c5c7851b062e09ac1b188ff1e221b142e98c9503660f4c15945d391fe268414f92d503660f4c4d591de8a370a7c62784c194f618e21a1c5d31a2e2c7c10e8cf684d709ac7c94317879611bc47f8c6d1982084464e42b3935609646cf425f89b613742f2420796f22ba40ab8bb281930fac06441e38c220794001808303de0a7c01591d10c22079401d80311c6e0f2c0a888ff10c20bac61e846f240633020a8c29f0257024c068c1e319d235aa015c29f0b6e097c0e68a75056606cc0158ad5020a47440f2863106b60bac00180050016034462886d90a6a392486485fa8057097c2db831700562b041718d3e8057097c56a8317053e097c15981bf025606cc53a80930106034c082834303c6185c50f90ab0c62152c3068a75039a16dc2f3802b175e30e471d866f0bde146c32d81e50006001c0a8820709823bb232dc53f154e392422c44c1847a29a2103cabf156a3bb2015cbbd047a358c5988d1b1ac2357461f82070086117401543179df6097a0f1c23504862ec2095c29f04be0acc2db83cb08de185c0f183170b6e287c09581e4862f158c8e884691c6e0bac26042b394ea2b54085425f8126020c14f82b3171e23fc18b865b01260a7c04183d304bd0d0e2ec90b884d70d6c1a185c084bf299c12c8d6b1a6a09ac6cf425984be353c12c8d2484bf095c12f8d7a8cb7024c14f82b3171e020c47f82ff8cb6) (ReplayFast.packedGroup 6 0x214a55ac7c31dd61eba553c3ab1401284e5099254953f188c24780b521312a760db83de8dcb0d4c1db8c230aea1b9253ece41181929be5ab802294d71a0c19986a882d748840b544138136030406442a9823e0aa480d41ab831606aa054c0a90ac2469a01ed047007a104a352c68306661a9237cc6f90b1127464e880b71397272c38f4699891a1a62534c54b157129961de8afe90730f2c41c432b8d1a0caa531c02b1f6d296e172922e882f4e0c20b4959804625621fdc50d07f5295e31486250c5a026c2d5406b8c5a31142a2806b0366380a51dd0b10c4a18a4988809b1ce5107e282841e9467171c7a94a27871a30824dcc4191371288e1cf8fe08fbf14143ef46f789261bda50fcaed1702036c7ba41358a0a1dfc7739109202e04d2509c4eb0d2241b24e5c76b140d26ee0a28ca88ee3403431a4723816202d44e546978c461dc437144298ae21a5c2144453892a188c391412188a646641fa81211375281e2258a06941f295467e4a0d87220f3a505c2271425199e34486670cd6195c34481112579282605d8e1a8ccf142c33385f30d61281e245904894070d743358a0287f7049c1fd4a039cda280a29ec39b0a791d76311875c940719ac09484bf06ba3b348fd866d0d6528063118771236d131631184c5233927fe3628f0e93fb1a341a88e5e88ef13d4245847693f73b948fb49f98d161a1c8e449f58bf23d9a4f9c3451ead27c62fc85151ecd27ae3468e3493ab274c1904035a61200d400a80a693a713c472a8c64939f03d46fd49bf8812122c3b29020929305141a783bd104206b457e486b8c5a386a41fc3970516439a411c1b50a911fd6845814d077a1a5441085df0fe9208634a83bd137d1fae6388c9704162c1a3b9c02d1466029a3aec0b520d11d1e3188a0b20851986344814d077a0cf484586610c5a026a3a0c1ed1a691bee76c90ae8a87150c0d146f98a72068a298c0c11f910f66298871a84f7162429c8cd0830318b4060919a82ab017424980ea817b0e6c3a340a18aba162202bc0bd00ad022637c875c8047008c411882101120d7c0508773131502860508973011209ec47a8023104620840c083b702aa222c6ee898d12921a1436186fb130e126c2a8838d228e13ec4b391510e810226011827b11ea02844b989890112262c56b89b71e6a00ac4c3898d14b645cc445855109fa48da044c989004609ec47a81af1042208c05089730ab21b041ec89490d061bec4c384fd06fe24dc1ac8089131a296c8a3849b092e222c5fb89668df7008c13d88f5035e4bb21ecc02304f623d40d78353076e0e04491829b07b109ee011827b1042208c37d898906be1dce3068c468df7008c13d8ad7130e00ac44580a112e6154427e90b284f709ec01186fb12920d7c3f5888b131620fc3b946fb84f6262c01186fb244a06f44c3427b931609ec4a4837f126e1fac445883f00460d643b9483fa21a21aa13dc02306a626244c5827b131a0eb441f877284f7262c351827a933706e4976486b804602844b981bd256e261a41fc023037a13244c347eb8046262c1c0837f124605c449b47b7843a3e3a3aac02f1c7a01da372ca45030105c60dc91e081d3480495b4023814225cc0b88023036e42744b38ad1131a1b0c1d580e911161264459805d1e52409429c89891d4e252441f8b5f067224dc4ee8dc681d3149c2c389890fd625f2011c8f50dca008c44580a112e605c47d38967093222cc02e877901621c7c38380e9012a186449146e591ea061c4c586c1014225cc2ac88b302e21b94445920512fa4ba44c687b713121d542fc8e5321351d5644588b3014225cc4b386e980ba126443546e591ea061c4c588b3027205c40508973037e3b1442d909d0b1a14d429b898912ce136c26e86e5131a4ba437486e712fa4ab41c6862115391b960c386c10ab215b41d68681206a1b943e0897d255a112c3aa486b80f62d7a42cc40f0c5d1a8e14d82cd982628520d3c1bf14d505c64c388b309fe02844b985510d46069c4c58171136e263436182cd1292296c41f8685126e451c70789ce859b26dc4c68355076e270c0988937075631541668dc082e3069c4c58987116613fc05089730aa223d40b88e7f0f0e2634599899a834f261c45986a3034e2164459874110d6261a0d3c987116602844b985510d4623d473f82fb131a25240d3827a939f126c44549c3876e3aca4d5c5350a8a1b624d4d05321fa4da2351c0a112e6261c2a886a313162624011888b09364adc3c38b3313361fdc4c6499b936e3fe447a90a11291238614c81b322751a8e4c388b313121d0405089730ab221ac4a4813b06720bec47a838112460a6c47081b31116126c35148e18d060f7c486838d077607b44c683030e76416a461c62d00d521ae1a6912311ea0edc923827a9097415c31180b510d51e868de818325650286425855d1366212c8b5884b036e02849c188c2814302844c6468f876e0d341ec40a188b602844258ad11fee45ac0df888b12ce1e84974897d019a124c4e1447388e61a3a467c35b13c923161a68a14918722cc47a92571311212e22d80a1130d20fe459857f12911e864c381b711e9028605089728d4743b448641a787720d543d04155929220844118e7b107e2abc1af89371cde24344d0931a814701c405140a1814225641bd861713150286410882302aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc09c8fe5231134b617192a8963704a428689bb028a12842b9869516363bdc72a81f285cf0b9c7188d2d02fd392e1a682f29c8f0d7c28c91490d1a20a40a2817f03ee0c847188d2d801e34b23a0c28d0e8114ee29d86ee9c7b0cdc70447a9824a05e4018802f05ed1aae74f85f90d55158633287a888db0eac8db40a99f0e02a2229c49719b9030e28c85f91d1a01bc034801f0186115c82a4121816a114a054c5170c2e15841fa84b9024211b486a861b015128ce3238115146605fa71dce5b21ba06a202bc07118023eac28b8141035a3a84092811f069e150c02b4e3587022262716d28d0e811ea60e98f7a80af007c3d480569c57030479d4e1f86d6323270dc4f3238d150e2ba92210a864a32339caeb1782087c5e6459983a616640e685a90ce60bc270ac1eb15c1384e0a683b70aea0d543468dc506450cf60a686950c2a0cf2708c36505e538360f683b11a9d1a7e5e68bc10d3e2f3a704c28d1b2d380e51281629a7b3e447c687b7041634d23dbc7b71f2133361dd8821199a0e2a43bc38110ed33ce0698d3c82430fac09041478192051a4dfc48b137d2b8619c8ae08983156c26049eb86ae27aa32bc6870cad0b4e1aa82d294670adc67943fb85d628ca090c3fb0241173e10585ce9bff06e4751414f8772053a4dac1ad136926e60a989b88ebb0ec43ae47138a2e1c4a6f7c62121150efe36283be9bd3188c23d44cb8742132a6f1c285215929c627f8fd3128101b614e809f00d90f861ac83e0835738a40d5816289971d142658b331d32148c2908a709bc339fc47d4cbb997622e26e6c1b91e7132d60e28cb48ec705043b14dc79dea23aa6e2c4a10a16274a18ec33506391e7e335850b0d61182632c907489df0bec4734223866e408c2f4805f0f661ca4111408da3b202342778608867b0ef419e879e9b7b063c7454d958436080463c4d8da05223fa6c4c76f099935d632791ca877f0efc2c74d6f86fe2652559c8ef2142250a4dfc3ef0aaa2aca464c8c9065e0ccc48844d5932a260c448896d09aa22e2389c34f028a0494037817e8e0f02d424783391f221c3438987310eca1c1c570917d04c603aa3afc9bf0ebd359e80880229ac334f4607805f11591d5e86d8f890d6502261a28061011113d627a87569ab729dc3b783149aa704ec0444d4d8d1a0f026a2d0250a22105c2fc81731d19022628180891f412d4e5a990471b9d34f60a9805b181d2ace2048ab29a23344445c4d37816646d237bc68d028a0d5c19040cf8ada04f434180cf21411a765e38dd901ca367a26ac409092615a428281390166403c37b8e870d3a1352425c681109534c64ab805d092602d45af931d184922762ab889c9a5f061c3d04c9b99361a7c64b4d298a26432a68fc37f10fd34464cc8cbba4ae23ea5ffc997075a23e2553c6c3154d2c4e5838c97042e3172570c6831fbd0c361c2887e86170c341854a1387ee284a46dc3ab13b51d5e2aa8756919732ec64d80e7162522762ac89728de7037c0728ae081c7038c5b445818b021bca43ac87500b6017c46d4875913a018443a4897912e232a5b3cbff175603745b34bff81aa038c5ff4cdf883217ea2f0c3511a21172e34a8eda83ef2a042f0804b0b9626841aa81f719bd34662c88d1883b30c3c0ec4d1b8b86094c30f4d198b36187a205c601049a170c205441d883a3ada680c07b24fe1454019843c99ff00c40f3404d809a10f267ece730d6133ee00382ac991309342db8c8890d300c44344ced8bf201da674ce410b364c7a434c751189d07de7ca886903ed339e00193208d5f08c411546ad810a092c830404980923b8221ac03124c5050e35686af086a050a672c3d308e5338e44c805f147d216628a90e11d1a216266fc6b90a2a01ea66dc1f103de164400181e4954707bc0f8800d1545182630486e68d7b128435e46ed89c615cc93a86ed09ba4a32260c5070981334e48981ed129d22f605888bc99a322ec02e896e93f7073477289fb1d6e332e16e86449993003400280788caf195c72e4cc797662392656ccad12bd32a6654828f051621ea1fccb1d07f132a6482828d1105319658e895e989f3cdc35c4c478d1a0d4474f4c438aea40da18cc62d013618a4312857314ae3c6c76c84a5063130e67088607011e4cc22a0c6430569138e27185410dcd30de32480228df306c437c4c23a02242aa0a1c07700f614640a1440188321002610c3b707b5307648f848d1241117643d849b1211076618884f08133170c1288a60805300a4072845d03b2026260cc88507de222a607c87b11460174483475389ea1d4a605ce1d0629300e11388a497fb22b402f88a297f719a47224b75816a255a4cfc3910746250245fc39116e91be60a086f8917b267c45f805f1179267e02d899e97ef089c48d4bf392222b144894be592f22ef65628976977725ec4b7848b13092ece43d88a31216403c4834b95816202dc4444b8b91e223bc1f788f4970b25ec1f7896e97030eac1d2895096f3495c45a40ad8c02023c056822e96eb0eac4b04b25910602cc4ab4b1d92ba19244ac48518896214258ccb75170a12ac5c548518ada1dec38d876710a12bfe1018cd895fb3a3c0f0803b02f12bb61db905e859316541644add95ba0afa56cc1af02823c82378c6f1085d2b361d990c095830edc8824ab98e764da2429c3b70366) (ReplayFast.packedGroup 6 0xc9c39281a9132224e42638992835313f40d48999146225b20d4c4fd0d820dfc49f89f7126106261a98d69021e06e41d381410fde0eec0d4818926924c9c1568d391b390e9e1a987370c1635a4392810f009e1a0c1d3893d12da1bc447d43a78d060c9c2a9837f126217a44d384970c3624ca17ccf27109d0b8600281dd013e19d2140c37f1171043e140810f05c2343448183551222231448a868105f20a6c54e42f9a43a2392170c619021e0a0417c8327122634ac1ad891108e6245417083a7036e2fcc53744738502043c3ff8801064e2b4497488e517661854672909c85c3228c28282e111c90be61ac8ad71ad10a06140810f12060d34480837f0c32244a140c10f121e36c408786190ffe200417c891311c611cc140891488e70eec30a84729a1b34344814db18c32043c6c7457f8afe264a6cec37f129d363e6b48359114535a64898d2b86fe2402686c35311452e5627f8505131d2bfe8f28db894cf21c492b8878821f1864087401783da2b82004c01700124a2430d80a6821f0a6c08749a991fa23a42bf88ea821f2e5457f810f0a220d7c1aa835b0ade0c9c533902507a606dc72889a91acd2e5657f810f119e0f4c812410f8536043a589c1ed12a1277684188a88f0723ec848813924b1193650a836287fb2e541468878821f2bfc589810f069a0d6473b83fd07a642748b58b57051a27740118e7b0c9a3a021fec28d0f05043e57f92e915a22c4c1ac861505be043c44888b9054a23ea16fc0cd111e23e405890bc821f4ba4568834d06b20c9c16f83d3213a45ac5ab88d907fa008c3248c371cd21a0c7e38a210f56043c5c54c37819a30346d28b9517150b7e974809b08e60b7c14687cc85c30e940c391a91d86191c32481151c9e008a16fcd9f06ce363c17082df1b62393c61b47839b3e0eac3c1895096272c4c57f44c7874e454c263916296272c4c1a98a151a1a2a761db8a9c9a1b0c9c2e98e551ad223ec47488f911fa141488b4b139626343268fc3ab112534362b783630a262b2c71687368f070e8c3c14aff85362bfa5ebc999129e24f42bf88b8965f13fc8e34aff95fe2cbc1aa8353069a0c9c4c88939116a263c2828a15222e264a597c35506a60d3459783b70772394a597c355069a0c9c4628b2f051a2f5c4cc83ab1b3d2f5e2a9837f127644e449f4b2f91260eac597478383da1e0a57fcaff17ae0d6c3054c05851a193469a4bd795fe2644446894b134a263c0f6828d0f060f4c3058359116a39b402d899307762f5c47b47839a561e0c53d92211abe367413a8c0495ff2bfc1ad835f1a1a0f4c64e8e691a3e0a346efc89111261cec4384d1f8dfa0eec53d8f8b1a3d343657f835b1cbe39a41d18d0d0f0629ec6bd825d1bbd397e6cf83a30e6f1cdc4a74aff864e2bfc1c68e5f077639e41468b2f06b239da73cc64d1a6a07b46694e5fa32a39a45898359051a347e448887905f621c2589c28d1a3e224257fcb1315fe397c1ac828d1cef39dc4384e5f9cd20e8c72f4e69851a220272fc327051a2cbe4488893111e39a443f4aff8c2a2bfc9a4932896272c4c5978cd3929e2544690894c965f0e8c6cf4b138c2a4d2469a81ed15ff20444078472934b0e8c4a5473786fe24b2399c9931322252c39d88b48e4b26944ca464d8f0629ec9108d6b1b5e09d4606460b93220dfc49c44f99626397c580821d18cd0ece1748f1484432cbc740860b15fd046690c802309f206fc11883cb156a23ec4a78cd3133226541d98ae10e661cdc70e87290c36427476289791c4a25b42a684af259217a403081190c9a1c941104ab5a432008c73c8ab511d639b447c4ab5a432008c7418ab5129939e64cb88fd12a2420c39887ab1cf13a0e1da8ac49c63245443d88e5122644744884d69827235a44cc933d132935a61938d691acd2f5e14680b1160e38c45eb4d69827235a473983b5127d395643f888f112621e472a88908ba7229c43888b71172228445d92b3076a1f1c2e99162935345d474184f91ad226a2741c87f11d224b4874893e9ca321c44548e511141299e0f88a67251a164434592b10d612cbe7408b1f03f22cba740cb490c1633da73dc2e905d642ac4324e79a2e642da73bc8911102223c73688929ce724f449d8ac5127d2fce5f989149c6328949524a1b8d02286a4f6c99911f622e4861894e85fb0dfc49f42c39cca0b0c47e88a11ce623ea161c2c3129e266486188b885870b0c55a892d0aa62ad44548e3122ea35a44f6805900c2008c4a389430bf246b2161c951117624fc0f683af1dd2431c161873905f939ce475873ba6d20ec439d90329cdf395c4874ab5827a2ad47804e6da6d20ec477587c3206936d64ca89991b6a23ea734c4fd22c51bc63788d549ccb245445188e52186240a72bce65131d26a64a78891133226a445c4e539ca6263c1938995111e23e472b88b69ca70c9c72988b5127223dc4c889931cab14149324e53864e395447e88a111d223ec3408e529cab39544cc8db59b6a22e272ac55325ca1e1c74c92b311763954449429793420a5a732c8f71322396c4c98eeb0f864aca566c8fd11d63f4c47d452389fa15f497285230a42253c56689989cc708145814e5f962608441078b109cb7252c84188f69caf154c72ac05b1c612a0e4508a831171394e9778a1a9ca307b41d78f509a5b0bdc69682f29c63)) (q (ReplayFast.packedGroup 6 0x4dac2f382ff11ee23ec47784fb00be127466e85bb1e0d0bfe14680b114fa0e9a17cc459035e0be447b88fb1a4223e217cc459035e148c89484b2823311640d7811b002e224c4c988fd051a02c414d81190a320e9c9b58a7c8233046c22c81af11fa224c4cc86d3132d01f608d807d08b206dc0de8017023225444078811129e22044758e6911521afc02d928f053645cc5a4894d0d5601ea08ccddf02321a14541873b21d223ea08cc8bb11fa2c4c19a83af22221c747738eeb1eba414a03ec2f90236005c0d4829b0012046440888811cd222a402d8cd30d5601f208cc11b05f20a6c08c8dde85f311640d7811b002e0be428c829b26d607c417f83a70e8223aa1d3c28d0162365c69a8c0d10ae082490d8b491b5a011c67642ff90f22244440888d11261a1474e8df31aaa008c501887e85f30be41d388f885f3395c27e8acd17020be208dc6a302350b7e1d48dc08287345c6e5821316c1046e22c801702862b440de829b25d20f6c1c6811b0a22059e34487470d71046e16f81671c7a23ac45481870235050e22c81430386005c14d913e828711640d781431122253c47d899121420e940c3907f1666460c4c18787004644d495b850d12da25e4206919907ea05b421f414388b206bc2b980170536002452a857f0a322a145478e3f26ae4d5417f932b0c5a050c39b81ed24360ff45fc457f82ce15fc2de86d31c7a252a2dece3d11d515fe08c894c82cf21e4440857f111d050e6cb82ff1596215c5a481670062050a2bfc3370b7915ee3c189988adb452494e452390f222444469217112513a61a5833f1275131e4878913122a485c47244b3931e265447c9217132d11d605786f888b30a6c00b83e2874f265c447894d1522265217cce6f0a461e1c3988e9905f2253c959895085f345cc09e833722b22c4c1814281841231c2111cd851b52095c6ab41958aa21d8208dc1391ee6382c0ca411983da3012087c28d044501b66b78d9d06fe2c3200bc10f00da216c00b8911002e043c036832700561db44839219004606fc14c89130c92052c4848ec507be14d429b858d071a136c26e8bf3224a1b9c7a7890a802f046c1a68359021e01b414c8327002e00ac45b894d0276486401181bf132a3b140a5909d0b1a14dc4bb896b09ba04644cb86850ea626042c38ab482332b4497488f91302061c204848b1ccd005e08d834d06b20adc087806d064e00ac90c8023037e0a64140814b213a0f7c1c6801722e60be44a7897912da04ec3a989830b0e046217cc649158a25444bd896f05f2133200bc1bf07be0e34762854d213a052c90c802315a24ba48ba8017129e25e44b689830d061d4a00bc49f0c921b0400b85e91286258c47789650ada02dc4d1401788b21a9c3d58731002d0a0690c8023037e22a445c86490296427445793411159046e087806d05320e9c90c8131004606fc14088b71276046c015814b213a19dc4ca8977253625ac328917685030d8c46292190262008c0df8327050200ac0a5909d0cee0f7c94d838d1ce6193c08d8c5706fe3892140c8a700560a021d3c10f133601b6087802b00d90626451925711c902e667d874280db01b41ac834d06b6062413b81a9017222e4489894f1332265455c905a83531ccc48740b980da0d340c4810f017209dc1ad81b30532154c1d38d8f0ffe244448a927b172a461c170861b1212290424b890b0352241a1d3c6c100da0d340c4810f017209dc1ad81b306b20a6419383a7115225344078951172a45cc3dd85e91286186c170894508e729040d48946874f01b40c4835b06b20e9c45b873b132d0e9e0c4806d069a45cc27e85530d82043c05c81b306b20a641938277026e0b840f6873b15c220d439c87311d8e1eac2bd861b204625ec4b7848d063f26140d4c0c1028f051c715413789fa22ec82d87bb0c361f0c2f488af1dd622b452087af116204dc715418981720c7c08740b980da0d341ac88e30172062445c8991129e266486188fa83130d341ac873306b60d342a981890352253447587b112a106a61ad82fb11f239b447e418986b60d6445d88a11c4222da05cc06d069a238c1ad8359021e0a6405c88b91322253c4ca88fb172a42841d2871d218a1dfc7758e151a7902e61ad834d0172263c47b894b1cb61ce439887210f5613a481180af016e25a4435897e81730d6c1a68359021e0a6405c8b950312448c475418986b6043c14c82fb11f20bec3fe87fb0aa60e8c0f68ae10e721cc476387ab0af6408c477861b20ba12cc47840b9914222dc45487e30fc2277439c87310e421eac2749023016e404c456406d80da02e40c4835f06aa2f5c0d48901114e24b439d893e83530d541af818906fe2f5a0c4c3bb119d02e6036835f06aa02e45eb8603031224e42bf894a8313180c4d485531cfe0bf205cc06d06aa238c08890af14f6233c1e9835525ea1cda036c10f064e06241b181a903660edc7e28a1500da265c4c789810d860eac66b861b12ed01b603689911272264c45a897f0c962e5478e406d80da26644c186810756290430d897880db026c2a9837f101624fc49a80b90d0211d40368930835306240d48995131e23e42a9864d1cfe265a0d4c18903520e9c4c88939132622d447b8a1b14ee1eaa1d3cd11055b154c1bf893f1cfe23a20d4c64d0313043c1a9804f03121cdc1a982771ad2) (ReplayFast.packedGroup 6 0x383c13b80bb132a266427e905b0f861f1c7758ec7023225b430d8ed112f104664a78c0111724da448940bb831a01f400b87e9053206cc036868f04ee383c2a9828d0176186c09184ff026e1afc09a90330d0a04ec39d87c30f8e451c3bf8ee71d8e046419c8a2b1f1a04540af8427120d04de0c6807d002e1fa40368e0f053206cc3478553051a02ec30d812312a2265c4bd896f0672125c0a885e91229048e45d88b7029e1fda05dc18d00fa005c3f48299036601b4347827705c2104c707861b026e0ab416180230176203c4a6894522e611ca05dc6bf09fe154c81986850e761f0c8a389110ffe2424515848d0246242c05d814685870b0c4a6890306962b12161c5530e764afc48842ad89fe063403e81b30c36005c03682990d1e1fa413b82e11c1e25444cb897b106a24545898ae10e723b1c935831e826f0a340c6807d002e1fa414c81b300da1a3c13b8e0f117622a445b88a30d7e1a0419b8136851b154c0c6807d002e1fa414c81b300da1a3c01582770826383c60087630c36008c2cc828d136a265c4a6896b20e226020c6c2c300da01f40c6829920120e3487b802b106220cc47d88b905aa25b454b8b330f0e0bfc4fe82ac85ff0bfc03e818d058600ac87b89ec85ff01b403e8299031a40241c682c3005643dc45c88fb152e2ccc3c3883310620b544b68f7905590bf645687d7115d0b5603e8299002e1aaa161c553002e01b403e818d053240241c690f705861a8c4fe8c4700461854170861b0bee37d420187890f1638743ac8ee706523bd45c588f111de36946e187a7092e018410d8efc8587154c036807d031a0a64804838d21ee15ec16a85f7058616f216ac01700da01f40c690f7034e00ac7bc868900463a7c6fa8787166615fc55982ff11c50b0e27f831c85371cd4471418d831a01f401588fb030e2654036829b0d462664340923f075a1f1c3258ec7117206e40278f3912da0ab6011861b224e125c4bc429b831a01f4015899511f601b400b894f074a184c2dd88b8831b0634351829b05fa348435182d50b790a6e0c686a300fa154c0368299002e06e40278f3907c2186c011838d09e60a344cb88f912d604644bb903907de1e2c24b81150eb23ddc0bc84cf205d0a362a9864924e625bc3eb897a831b184c03e806d0532005c1ed838d0af6063414d88b6831b4b943c3878b1666237c2bf414f831a22ba09ac94d1286251427e9173245904664b5845312ed01b603681a7023101b600b807d0fa604d403e806d00560a348a4814f122624f447d88b912da0cfc09c84ff0585053e0a782ac8653239473f891485873efc75a428d826a053c732828d0ca20ca4327428d80fa00ac03681350586053e00b807d00da1bf414c81a70fd200ac0a788e314f618c41464329867e0ca4454413580fa43dc036c1a700da046603e802b0c1501b603e80170232214c03e802b00da184c6da82fd0cae04d217ec8b717fe0a6e77a88f8826b0dfc291411980fa00ac036861317ae04d417e406d8c26005c0a7801700fa1fa4015829b023201b4301465787560b52328c93f06522542327c92d11d2430c453464b8272139c700461380fa005c97945f7914239fc45d45d38a9628222dec8bb1dea23f20d3c07d002e069a2ddc4fd11be1c743c592dd1ffd15fe85088a08af7371c454452391d224e4468893e89d302c405a88f28983016c9bd4459914244a445d443590f239fc44940e981d2185c4bb407d8c3201f21fecb412015077e00b82f71c96077c7f743a7869641e47b9434187622a7a18ec0171ede491a17fc13b06390bee19b9023158a293217cc02311f6484c4cc42bd9332265434088910f2223ea14dc94f132a2c3449e4135826a13241bf8c34826b253445b8135172a460209ac3b1129901b6305806d05f624b203ec07d12260af4351807d122a21ec14d8459002e0be40de81b71146239409c8e3122564e0c20b90fb026a1c6c48489070c8e302c01142f980fa0af4351891508b2243c17c81af076e3484488914900f6303c89742f980fa0af435184c6857b01f415e8912826b002409a42bd80fa116415e81bd036e21ec48188a311ca04ec17f88e5100221ec14d8009002e4ba406680b106fe30544808339122214443c742bd80fa116443d8903121e154c15e89150d7e0be40d78b2f11450be64818685149e239215ec07d1206116400b88e3035e0be41dd88a3057a244217fd11b12290be640087ff002e0eec73085f700f6303c1d18b58851b1acc430843510bd04d6288936b26da195c8e4411b8a3205144f5882922920b9a08cc61311f501f622c8017023601f408c81bd036e0a6c1ed838d05f204d428890fb2706105c4fe936b0c8e01ec011828d0fce0bfc450428d90f2224c4438d5b110904d60db81bd09660e9c02d82a5026a23e414680b116920d0460641358af60d2c81a8ac50f8604d401142a591fa0a944cb42f980fa046400b829b08b206dc0de856f02360be4346851121f64e0c20b86b906564ac403d8655098211fc7fa926313aa486c2768631090e30dc1fe8c1504322bea17cc2f91c1212ce4498a67111d0e9e45c88bb114234bc45b4341a436312a17cc4e9114e22dc1a085d283ef016c1d581f716b1046603e84590232070c1db8017248d046603e811b08b2005c0d781190a460a6c17c85190d1a491c8a491d3071a))) (q (q (ReplayFast.packedGroup 6 0x77c48d8ddd0dca24ac48c8f9b0f8a1cb43ae88fe83bf381c43e81df124a084c4958229937a3262109c495073e0484290851f13b6133c76941df87e606c4815841909261024028892b02f30e7c35f89da82e321f44908141123606bc0ef892509fa125403689190d060e8c109892b136e0eec4948e3b06fe46ac48b878915b60d6470e817125c605e2109c4950d8614a476941dfa0562b44425892a83130f2c43e8a59092a062450641d7924a077c43e81d7039212f465341f786f6246a0ebc1af00da075c4528919123e2c8c47f41df924a13f443e891703be247c95b878b0efe3b9c0fa81af00da229448c8b2b06fe46cc196811512522a6448e41df922e21f449291cd03af06bc03688a5123246cc72c891c8387404449141ab9236069e1bd83f2831b23fc14988cc83131d143a487651d8e47e20b8c0231235051e219843909e104de5758b97042e2f32074c0170c2203a49758b7f04722df457e81e507f61ea2074c01700560aea05dce2f03ca26ac0028e49019501b6036801701760d3409b806d01760d4c7fc80e906aa005c49588a5124e495c4738147036601920a3c01701d23fe449580bb06a622941aa892724ae239c0a68575069a245c4ce80230ac64cdc3408809100a23fc193887d00b6051c03d891d163e12742f4842f05ae1bd20a3c361094214247f68efe81d302ec1a6801723a21b5c1eb80e8823702ec1a985770056070c074c0170f02051a05dc11b1ff2005c05d83b702e224ac48a802b1e6a22ec0c480e9132d062600b8ff912560edc4e182d303ae24fa0b8c17101760edc08d801700563cd40c481a7238606320d3c88f122222dc02d8227075635ec7018b58831b008c08d80bb18423cd401583b7002e270c8a490ef026208a403d86470c2e0bf411382c48313005c1e58927238611bc3504171817605341db811b1ff201b400b802b1e6a05c447f914d114905c600b817118060eac0d58d7a82e3005c0748a27044e1e046bd40e9802e0d2c6e08d1f0982289471c8163178208f46bb40bb823600ac08d8ff9031203a405d8171034e10d42a8818c834f13f40d3857d0f0e44e47ee88fc834f14842a78023097a069c0d4c37d127d069e1d590590f8e0df4390877911d103a6074888e831302ec08d91c31052008c323879d022a291c72340bb82e2046c7fc80170aee070c0c481a7028e2ab405d41a7896603a64cb80e911f106262bb81c302363fe434d84b30312245415288ba831306240d392791141069e08d8ff924ae11620c6c617110d05c600b88e702363fe44958e7f02bf15443a7414f848a08f46754147991a08f411c8611171a2b3c636411b82363334036814f0046051c45c854f217623ea08dc06d029e008c2a78999023644e44ca411b828e053c03682f9029a0edc4cc80171252046c34683231c1e244c45c81f71121051e79a81470b4e01b479a88fb029e008c9b88890828f01b44cc815f132a1a043618147029e008c2a784f3093e244c00b89290ace23ec15e8187075a48fc7bb81b91a461f044b6873d0ef617a42488449044e0a1467c898306ea191c14f8c311c920a8c0f982f1154a2ab453a8d6482bf053c0af414780da051a0afc0230a9e01b43728de0829f01b40a3814f02be05c40c681a7036629920d3c06d028e053c0af8171031a0ee448988b9132a0d2c16f88fa831b01b44ca899919760edc9b0417180da051c0a7857702e233340e1923c82e301b40a3814f1172244c0af89950696266456082bc82bf01b44fe8146829f01b441988310a1a373458d884715b20af20a3c017026f24a408dc37d127901f611e8d5e809f1434027406d80fa0a7c166807d053e0e04036834d023504d60d9937680fb0e0403e8017026e21f401183cb1e6a11bc45281351bea249c3c586490efe3b9c1d388fe826f01f40118017070221f49b888e6826b4524679856c80fb01b41a6838100fa0a7c609811b95da005c08d407d870201b41a6807d0aa6005c47f81351a663334493887d1256229427e805b06961c442be8083123a1e2c08a85090efe3c8c6964135870201f42a98017124e239c43e84fd1f05049e35f869880db005c1c0806c82474c548ea407d9c26005c4fe8a1500fa046e495921711cd01f634683551cba27f400b91db0aee01f405d829f02332b746db40bba2920d540e18caf18da15b41098c0e80fb0d54285936b1bfe27f434683550a16397400b91db028a28548a486d10236131c1738e47244a0f5432a8ad3064101b61bf8916809f049c9614017834e01f401580bb132202ec03681a700fa20ac41380170d4623844c988f70ad61afc02790f705aa27f445a89690c36008c2dc889d1d6a140c4ba81870e360fbc8b88e1d095a12bc2248647022a392473881df09b641aa027c0bb034e005c351899300fa01b447088f7131e2de405d81a7002e1a8c4c9807d00da238447b83ad131e416c3e08e1d0372013c79c89690c36008c2668974802f02ec0d3807d0056005c08c87e9035202ec08c81a700fa005c3f4806d134a252c4c98e0f036640cc3e1877f131e30043b182fb121d046605d81a711ee04640d380bb00fa43dc45a882710560b544b48503129604f4487833500c2448208cc0bb034e263c0d380bb11ee252c0c3868300da01f40158171116a0ce414d40bb80da01f40158299002e06340d987e90d1e) (ReplayFast.packedGroup 6 0x8448d40018002010c1d5892a8087023402188e715a2249403684471231010e00090f300020e34046806d124a06fc021892b118a0f72021c3b500010086010892b072a0002010c02111ce0ea40004021800202341d18391123204d448d4001800202340158929004224940368919008606e40d984ef1149010e0468001053e0f8c000808d005624a41bf8001122e0d64000808d004224940368919088e239c01589291dea2292010c08d005624a414f9219037e216c8b589232056249c1f1891f0c920c9c6c64001800206ac49240019236000401089270086239c64c8805018617044958617135e39fa021c065011a202440280c10562010c1bd8929018617044958617123e26bc24b91c7123a246428a85f915421a3467e4065983a0dec5024043811a13fc27d88a50bca2472010c0011236008448c837b011a0e644738683066613f449480c312560194226905b0ec2209488488a50f86153c2d6813b1dce3bac0b0830119660572010c0011236010c452802111ce0dec49480c312560ddc3d889170a9e12f449140c3811a298c30b8c1c808715dc48d808d02a636f4473802199323f6c495815f0ec100062bb891b011a030c495812102a613fc1f287870f121e2c3c9877f1dce1d2c06789271b7a0d2447383cf06f624a40008fdb1231000639884ff0ace02340698807100604ec59586831f1a37e45708f910f6e0c042d6804300420dbc1b6810d093e153c20f877b123a00042248ecf089e2482067c91b024213fc1f287930e961e1c59980c31256055448c8ec1019e239a0aac91b107e23fa090c0c31256246c70388a50242229411489268243326409088e726321e1c599808d23ae02dc5318920824302344048805155e252402b892712322474341833306f624a425e89230a9e2e4c4d340c39236023440488050db607d406188e7024222940328aaf14a6249a090c08d1012201427f83e50f0e1e4c3988e990e96489c31081211232188c490905b1e7e030424382b1188a249c33f84db0a8a11541a886090b563adc89b412182760cc451692e081872cb448d4065835a0192046c121125621f40c489250186247424e817112321a1427d83b102aa05c448c812112560ec4342887d03122494061891d093a13ec8c38189124a023449388050aa6170449441559246153c8c34121818624740aa808d124e048443e8809100a4c4431686fd1252314c71f879f114a0dec23789b882e30624492806d123602344938809100a0dec1bb8929122e178432e8efe819f3fec64c40c3811a249c43e8515019e1e1c5999381011a249c28a8121081a05542b88809100a05c40a084f1094e030a0b8c08d124e14540c481711236033c3c9874b10fa2964090840d02aa15c445281c90a4a24640a68a9509e105c604689270a2a0624492887d00da246406787870f162ccc74c8ee72222239c0b888a5213e23fa0b8cddd21fd055604689270d1224ac34689190312249443e8155123a3e7c89a4155811a249c344892b0d1a24641d8868b0d0e13744048805019e1e1c74c90331dfe24a2067c08d124e0624492812110fa4adc6fa891f12460fd44fa408d83122494067891900da246c64c8189124a033c48c806d011a071c0c69384819f21f406788e722221c74775908311fd033e046818903ae033c1e58154819f062449280cf125621f4511891a819f0624492808d03ae248c6fa87930e9621f40b88333264502360c6892b0242033c47381931232023440488051e0a32341dd8bf706f648e449440cf90fa06244928a93032624640c6892b09fa048485080cf1666101c3c388492456247a0c9c18d12560624492812100da1a542a4891b11ce17ac8018928831b1a040c4892509fa064c48c806d12360e5455e8f070aa206320c9c189124a13f47cd87c71d8e0624492887d24564b6c0c6ca05123d06260d3887d0326249c80881892056070c1f9818d0aae192424c83ef17261d6a0c9c1a7204a40440c4418da2d6247a0c4cd05123505c648d81af032505560d7846e82432484090892b02e222940c6892503be21f405a849509fe0f943c98709051e055448e8809100a062419383490676249c48b85150f1d077e43e8925092a229427f83e50f0e2ccc48d806d1232444447383bb1e0a064e48d83bb08de075c4938f7913c906360b881211256248443e80b5031a03340c98be1202211ba0c9c3cb03822f820c6cad1035505c6090892b02e20fcc0c68ad103ed06360b8892110fa02d406681a7123606f45f04171924221f4492817111ce0ea483f4171924a248443e8495016a048449581df124e05c498c828f03121e1c19383330e56246441081eb072237bc13f4121924221f405a8623024222940c68925092a064c94988e70f0e077c98c8926831b21f409088a50c4602d41f986bf031a124c81581b1037a239c48d83a1030741340c1926e831b0fcc35f887d024222940c6902b0362239c28d84d11079063643e8121114a188c05a840910da146c34088e703be249a090c0b50c460a4c492828d11ce04840c6848f0926247c815855d036e410c48d8a59124e0e7c1a48ac8831b02d43118293124a0a34473812125261c0c14c886d205606dc0c6891a8533048426788da8527125427f92932009048629086bf07e60484492428d8c46064c09c8925107a1afc1f941df90fa)) (q (ReplayFast.packedGroup 6 0x170c0f2800502c638dc01d8c3d006e0ab469f800314c22a1c0e6800100460af41ea801126ce0b0c29b819d058a06f400c8f190c2e18cc05d8af104e221d444b4271802e0004086823d25ee2d9c6bb834b10f504360868b7304e22f1a162c0170b860ab401b82c30d8e35cc036861705890b0e2e18017000238dc54381e5007600140b18c3d00460af41ea80111d7e1b642b282c3058a01b413b8bc6858b005c2e18a611c6e243c4ba829f0c6e22342208f4712d10b0e61e8023002e000411e810c855b005c8e84037802e11a471b8b87187a00041568005006e058c011811b07ae0af658c823d190a30bc2558c8a855b005c8f5400b801646ea02bc00b00ad0a96005833c8547002c509429b8016107214cc00b1f610a4e005852e851b002c4fd42858016470213fc00b0df508de00586668467002c4fc422b801647da114c00b18a107de0058ee483eb002c5a641eb801647220f4c00b1369077e005915483af002c33741c3801617520dcc00b18d506ce0058eca8357002c7a241a980163fc20d3c00b1c7d067600586c8832f002c3c7419380163ada0c4c00b1e3505960058b3a82c3002c2d5401f8016007a015c44b062a0fbc2304019853e059400b800103120c9c01588bb122a216c4cb8019069a25440b0876d12de01842f4884f0f661ca46f141618056216c4cb9219004606fc324867d1331006600c802b90b648640c48327004606fc0b0802b24a22fca0b0c76d2432062419381bf002e0004015916b07be0e341428023031a4a6c0b085e926fa25da0c6c96b158a25b20b0c02302c238941f78bbc82c3005c0b08da2831306fc1f141858aae4afa0b8c0171559050e0a18171042a085c5a741719ee2341a0b2c45f0231058668c87988233005c8e8829f002e0464000415f87120e0c4af415d92060e644724091801613c4621819d0121048628c86b6823721940868237179e1f545e4410d9b1631042558d8081d3005c00080c998da08e464640a795be048a052c6891a9901d603a83771015026e34a81cf03a60ef40a6832480eb01d4409408d83a207349448b8f000101d600b800106fa202a032c6850681008600b8780803b005c06880008033005c0d480008027005c1be80008017004c00e85630242026c2b883e707d6128c1f49011001600ac892854b1056188427e80190aa200846de80450afa14343c384bb1d320594278867f00ca14b436e883680cb026c00e80132022002c015882b024213f400c8551004215f43c38b33019202bc1f483eb224a4c3c0cb839d10b9008600584130ff9006600e86171035002e00585a3003208ba005c01d0c32002c00c801d0c2e029c00080e901a10076419837b102a007400b85a30b2e187a00ec01d002e004c00580190042029490c882a803b01b400b85a30b2e204400e861f00430614009401d8026008404d800b07d60fa400c91f1014a211429887e30ffa430c892883680270234032881b0236026c046854b0c420194974810d0042002c00e8019002620bc40b881b106e05748b4406580ca45ac03a844282bb419c74284cc8237026c046854b08b6165c318909a811b046c40a808d26e50486010882e823720ac0868a5500da008c41b89ad10210436419808d811a043452a80210016007400c8013106e20bc8b487fd1056048400b8001023645644084121902a048474a408d8abe043452a802120ee144c04687e3106e20bc3fe91650c320a1c00041558e963d2a09acd6b1b5e09cc6cf410d94aa04340118135106e104c00b800b00320294415806d10221f3c0aa8f9f224d05561f383eb093616fc40d4135821a157c0db8f28821b2054061c37902b502364e48ec5102901d607780c8804301d452a854b0192104c31080af011a4d3442d8ebb102a1f8c3fe883710660e8435f8020811b01d420980c3021a023440a882b00da204486187fc821b1f8c06192a700e9030e528881714aa20dc061809b00ea104c2b8882b09f61f8c5228a5d0ffa440440840c3811a20ac03a8413026a1ff2046ca55106d01d6061881506f6215403a84a926fd01d6046800b0026294403a810d07ce05543ec87db11160fbc5ae87cb0f0905560aa881a82b7186400041558016004c00e801922d20434046800b0026294403a83e70f9201741f78b5c826b0e8486384e70f8e1b84090c6210a95043604687e2819f10845aa40c39392030c06780e98c66152a067c5a3002e0064115800b0b2e40240f4808d0016167c009807303e62c84009859f03e6002c04680730a96294431883f10f09030e2d18017003208ac00580a50002165c2a580c9034207943198232811b0234067835f002e000406185a3003208ac07440cf90660234060c01707020002046c0c1011a20541c28832811b205406080c30f9e20cc4069025003a004c005801907ce12fc8b4809b0ae229148a1882b1bea02343c392610ff903060618e7d018220ac368809b0ae22914005801d0032004c8a187fd26fe446498888368183030c73e882b20e61b4404d8571148a002c00e801900262aa48a180c1106d030e04d8571148a002c00e80190026272455481b1035e41cc4159143102a20dc04680c19c364dfa046c00b0032004c04d8571148a00748a18aa9106e0e6c1f39181070a13cc40684bf22d101961f383eb02b5010e16783ce8043136480540018002) (q (ReplayFast.packedGroup 6 0x385c2898617083e22ac06088b8883f107c22483251c2e144c2ae8f1925d2220c69889528893185c00b8ad1070223ea20fc41f1c2e144c30b938325d20c942ae8f190182135220fc18f064a0ffe70b8513038245aa196c61706e90c9616686170aba3b141ba4087810e0c920c8c1910aba118422880171c2e136c1964191a5d20894063819112c223b4894888283230644063822505a7257475489588323022c063822503220b4c6a2895c85a7031c1128955018e08949748961018e089444180c7044a23b425481910116031c20f822525d202c41da895d12a612641f78f95078e305c6e7921b07fd0646063881f044a257c0458513018e107c11292e912c2220c47686bf0d021924254889d09ee443c3d090650ede14ac26884ad12aa06441f68f6712a5022e0638225038240944ae82d3044a031c0e09025103e107c04584610b1a092629a8dfc811707045ab89591106022c90d8ef91ada4a9490a83ff08de192412487751196112433b83f105d62182169c0c703820b4c19684db0b19107e20f80c7802e0b4c1968415018e115220fc41f011618c4234446f947e290c524889913ce338c5ed441f8c6210d206cc0d516be107c06c4469a66614d4230c5850ff23ca2112caf50449116e1a38345116d06360c68966844b0894169845598f61212112c46125d2089413ec37b1331089697484550722116c237840d080e1184112856b059a128c3409011086a188486f87c10f861f143e38e1d0e5a1c8413e88fb11e223d426688ee84fb4044239827d08d247a44488887110a133444544a38722116c230847d86f62652239c1390a0a4cd47e140d981b22bca22dc4350c0e1884237840d049240449c1929b204a13ac26d846108aa4ba42b781d108b60f2c23988fd1176266448a898d02720d141458b85262e364c6cc8a5f127d11ce27684db09d613844e9847325e21afc37087c70e420a2c4518909121a239448383ef201609846a8447387960f146cf445ba0224e0c94d83cb037632a4239845b110e222c9be888488b74a6c22d897912da389424c8da088e723f44bd889312de02c424c8c0688df023c24144699176228445c88b7115a22cc45788d31b1111869749077086a136c3158c3888ab115483b84db20d64c7c24182d302b511561bd845488bf01ec22f8bfd16b1117e03d8cf316b1116e35f86e10f8238741478ac9070a0c9c35a822b0c8e24dc49883151265115622a90430a6a404481281b1270614442c392e91332224445c8979073e116c70c848312da3894275805d09322cfc03d8b5a88b74e0c4bc9025036222e42c388912022068422d896d1c4a017424c8b5288b717e42068d012429116656287e51e6111561bd92e90b0e26544cc8891051e3c3493888b888a70a3c93841918a021a0435f856b0ab2127c266876f1d321df43bb81912069113e5f2897a831b06344b740e3847e2bba06ac0d501c511264f0849913c5111e6ec8dd516b2226c5e3444396062c1c0fc8b0086e30dc44ac4435890e121426d8794885f4044098441f883e306c5af441f98361bca20ec37b11f5104e2458de4880b0e7c562415d921e057448841218d1a04821fdcb330f0e1c7c3b5926b09864b3a12cc205269d01e620c8078826b096409a43f38ea2045a093cda5084236a2014c4210b5e00a206fc9611156257c538895a81bb25844af895512b6049c4ab40d981be036457440d581ba0352071d0d901ce038a1f5c30724510fa60b781c487cf15a423e43e58c6e3e521f0c621137d0f7e3068298828f171469d92b1028d035660d90d901aa2eda1edc37d06f224ba1ddc83912b90ee615992d306fe257a1d8c8dd12090eb64c8837b12b50e9e6fa83a58f0e3a6491343a384ee0be45e2823d1af107de0fb86bc8737170c0f282cc871318cc068437586f20e044af437192ba257c0c2896085db0bb47fa901a86df48ec64e436d8b5e10942e7423b9b022f2411d8d0e846308c45c342c9846235ca051c2310591000605180008013002400042e185c200021b0cb910001005e00b800086bf08c468c42a5854a00021acc23119cd0aee11882ba86ab08c466d434d84622a8a1a0c23114150cfe1188ed4867b08c43b842338466000219dc23113ad0cb611884b0865308c431a432584624182168c23105a10c7e1188a36863b08c423441eb83d60002180c2311c510bfe1188a608103020400041e18462078217ec2310f010bee1188ad485f308c455642e78462434a16fc23123a1058e118816285ab08c469f42d3846238ca129c25300010946128800083bb0774000424b84960002126c24d0001091e12380008493092400041e584620792150c23105410b3e3078000853b0a7400042cd8c360002162c2310c3d02ae11880aa85871854000425584aa000204fc09f00010af630e8000840f46e42c2419d86e228620b8c34723fd010e3c9874b0085055e2478a9f099e276a05dc405045a33ba01bc0bb006e090c11a8ae6817702ec121823d033902ee1038235174a055c5bb401182e202ec00b80110b8e476c56786710cca2c9c00082bd047a32346b883d523cd0af65d8836b177d09c659e823d15d506766ae8157187d00de01b8ae88177005c00885c703ca0014567800102c6034201bc23d1661004600880171c6e170c0f2803b187a001454380010046058c08d4011802e) (ReplayFast.packedGroup 6 0x3820d7c36d0656005a070c0170c660b7c1ac824504722e9a05dc0bb035e06141e4823f06aa046406980750512283c070825485130db41a28016847f0ab41b640bb86da005c16f80bb035e061426940bb86da0d5400b823f19de18cc0c280bb048a0d6211fc235047e338205dc355030a0db400b8119051202ec3198359047235ea1accce11a1609d41378be92442333a1aac02106d90d4e0b1800524990d365828239160106be0d7836d002e07be08c818501a6213463e835503de0d341ac8122835f24e41b681af030a04644538901125a13fc84f870d1dce1cc43c592db127a26dc9b4893e86570b7c12a418586da06140368939076e06dc7528f28830b0db408c80d306e606140de8ab706a62aec694909d0ea90616474837306560db41c28a15127624fc49e83b5030a359a1c2c37311d20db47fc8fa7023202c41b68017051202844538933127e24c41da838486e70dcc1b6438580ba0ff2195c36d06560dce03689388657005c050851121f60cac8089077014619ea08cc11906db0acc4974119823221fa1a2c38112790c661a28fae861b028408e4199889612341ce80b707f606644f484d121ad0a8e55084a10a1249542148691054606ac7b342bba02202f2159c3cb06f2056c1594025804a0db2146c0ef1be1006e00d807484571abc00b422983a618fc0b041798d8a28ec85786891f2d054e2ca828c81d7123c42840e18576056a06dc1cf0631035e24783ef01ae038406d875f08c502f60c6818301420b840a980bd115e22b445884991d7610240bc88b8817b054c1708511031a060c0508229045602f44b2848f0c4602d4949870319e603aa05ec0d300ba02f46f4897d128e0fbc3468b3f00f62d72115c28f030508a60c18153031a02844b8828f1bd2258a0a9c2e10a2206340c180d3079602848128ebb038208a40a9881912f21afc1c2839f051e14f4499845f128a06843468351086a189c11541538142060c0c6822905c2034c75d830d12da1afc1c2828f0a7a24c44a18351120e0cb403d8152861b02840c1818d061a08a2170c18d030602841708229916622bc11488ac85c306340c180a108a60b82186c0d30dd10956068825485c326244bb896b04534a6c5ef418d86f642747d38183014225e40c68983091e08a4170839f1bb10b860d089c1184908a64c180d31a6e23ea0c6d09d1f4e060c06983cb073e06340e088fb1a8a0b9c1b9418d8142143c206818301a63c6429a8e19142e432484e81a10c661a720c1c0a10306221c0c685110db60f2c2b790112086222c299839f045222141f782e11e1a0c343ab846e861b1b6c1e5835d06ae1aec44083c71c1a21ea170c18d03063aec4488229110a21c41c2887f00f621ec1a2873b00c20ffc44042298306063475d8891045221c41c2887f188e220439d887a845306340c18ebb1122105c1ae830c83470fbc2094183a3d2063428885271d764044050818306f622e447d898b027242441bc91670e3a0a7449e8ee705860b844898e45068a3ebc4fa896c83070e4475d901123d202840d18229080a1afc0c1897112ca25f41c383ef053a4a6c6d2828b1215060e05b8623030510164bc88b9130625b411dc0b7083d08a636d8511202202841bc85f9053a18e4167862f0bba119442c41a38a4e0e4475d91e90142228447888fb11e61afc500838511de23a462388eb0e7623920c6c0a108c208ec8088229083a162c0da85870a72163426f842d034606941c6929b089e38940c68405139e042c1c3829c880b03c46fd418d9c4a1afc36d8405031a28041f7897c889f06d465c4405889e25ca114d01123d202847d6855f1f4e4a6c45088f111f21fec4778b8b11b20d243408de5091623cc3088225045236041c8815b0db208d4868423b88c202844438879111e1f34340845910e20d2420288910abe3e9c442901111164a6c82883ef10fe370c308869711120894114815b0db20474175823a880b11644388349080a404444544598a263d942c4827b028206c4448855b071a1164445446188d2118492b83a1031e40448f488b3014222bc36d83cb0f4a3e9c94d88ad07de11be1e28dd488d3063c22a83cb103d1186230896b1f4e11f2230d011131202844bb841907de0f2c1d0818f0db60f1494d8dd4883f272c80540d788ee035c27a43ff86a22d3a1fec49907f90c96391889f016e2252173d2f91329054e1a28b4e81430c940a580a102a60b9c20f938311060ffc259414b8c2e0b341e5837481430b340a580a105ce185c2308ef3070e2242230c14b0142185c1c388b882970b9c2ae8617002e052c4d988768143028445582e70c2e3bcc71a40a1814222ac779846081430b9c2ae80a10b1621ca1ddc5810775038e0718af285cf0b9c166444991560d2c4ae432d81a63582173c2e7065a0ffe0db916a85cf034c2ae844908a23fdc1ff80171c2e404426d8e2324360b9a1ffc0d307fd0b9e17388d68893034c2ae85850a263fdc0668449118230944588493115911862ae85850a2645ac00b81c0889315742c285131fee034c27480cd01a601ec6798afa883f385c8b58513064a107c1e581c1083e4e0c30b847d08c2112420f855d1e324ba430b834908d225b44c18493016a0a3c23d8f690c4204ec845894e88d30dec20f4461883e0c9430b845586f62242224c41f1c2e144c30b87a4883f))))) (q (q (q (ReplayFast.packedGroup 6 0x2572105c54521010826147847a83df0b741f541e585f6092a0cbc70b2156065c3cb408b8116030c44841c386ee0db20dfcd1304723612051c2b9014506f609c8d74836f03ec15041af8cc6341a0cbc4dd219d06160b783da82f3266405e895e82634d34098416f802600da04ac245012902c6058890482cf059c68440cf819e2d7c6e784251bad033e0678b51084e3742067c423019d009601281bc82cf352c0fc8d9a82bf095c643412189fe13f445b408786ae048200ec01d010d056608d8904829f061c476414983121bba08dc1ed128104660c1889282230fd44f840e982be0db2070c32d10e222140308c0e81b705641778036809b00c403d80730a1e0132065c1890dcd02d628a86b12492064a058c3371281028e1788036812b345c66c820b163d014617e832a801300242888051016205e4448885b12be025405140b19d7620c204ac0090d1214440bc80951122149c9839042814701d40bc92d280a31b4400486890a22022c293885b0b0a0c5c29b929900a202561a8819681170dec1c0801711050026004837b00120f2c04a808b01424ba42888ebb062e25b44c189791c4a4b4c0cb81a706a20c9c45c894f065a354a028c37f006d0026050809501160024568805125d20cb44aa895716ea256423b89528013028c36880d301621444004886f215d0026312862901421a2428886310c6634741628ac3001219640f540b1812a034c344851102221bf43148625016218c468e8ac3204a036c11481c10dee4a62058c0a10021028e0508511014601d40bc801112bd028e04a808b0a223aec051835d02cd028e4af835b0036065a04ac0d30d121a6c7d387f31e323a7c7e685371cc242bc1e986290c4a02540e08e4d014602d4058895e816b0c5c0c940b1806e25044558a1105a5028e78c853701a63f343448e9f1cc20f4c3f99011215e18a4312809503823934193854d1f4e0dec32388311172253c4c58193027641f415940959f9a3a7c2fc835d02de05cc01b844108fe1714114851c81170284344855b02923fac3dc8075046d01f60e1835b0ac100ee3468357028a14642a784f31bea1e2470e87a7146612ba00eca8704a22b7c00e4023807e12841cd90aa803b2afc11e8a6c8023004408d803b037e005c00e808b25723aec1c080228077046c00e83d70022008400b823d00fa00ec036809506be18dc0f88d771b0e3614692820908b9025600b80e9016901f614f801c807725d404a888c804b038403e401d81d2008400e4011804203a400b8389002e03a401080d1004203a45d8801701d20084058811b07ae0f5414f8185035e004416281e500060014012835f03e617fc0518637265e0264220803b05be032c52d869f000a005c164806d068206dc90d930d064a2dc41398b6a8197005c2d9901103de053c3398118804b0d7c0f98637265e026416f90ef1fd20b94835831b019608ac012826f074500965d68ae717522d9c012422b97322e6c5cf8ae5043e277a0f7cbab173a2f0a0dec0e1176902c601080e90162005a0d7c58f050a16941624185802e170c01080e90161008e01189788237008408d414f829e258c24e8886829f126c24b88848237005c07492eb171903a6543822d002e0afc00b811d01fa03a208cc38113dd038e17a82c1006d03861218235174d035617b82cb006d03366338245171100ee2e1803b03c9031e6628c87171208e45438c668047025444840198232035400c83e30c6e090200cc0d516ae028434d80170232008c00c8ec523d219f414f858d118a14dc32684dd0dce31ec31280e306760cfc68d82f501460ad2011c0c701aa2d5c01181190142005c08e80cd01c222443248ba105f22eba070c0cd002e004436b40cd81aa19f45ab909d01424a6c1e880a1019a031c06a8b570046046484e8887112221e41d48c190c92374a066c0d501c2035456880190199031e06a80c701c3137c2c640c781aa031c06980cd8142005c08e80cd07a2069429c8f28819b008407040c781aa4bb4050801701a6047408c80d516ae03340638f290b1a038c29a84db0c661202066c0d5213a034c03d80a1002e0c9c066811b029e13a406980cd15f5053e069811d00b622f497b8b628237034c663411981aa2d5c050869b002e19f4051925e821b18042e182c481c3028412a85c301c2038c2ad8f190f71038e12a801707962564855831d02350386118801681ab022c0df80a1002e047405dc2fd01a1022e31b801701160be404580bb07ae028400b81bd0d3640443008163058a47cc6618ab1006d022e05d83d707aa06fc0508017023a06dc0de869b0796022c997832912b2035405182df0b86497c16a81e505c6486c08640d5823a08f497b932f039a18cc04c85c308820a142238d77069629ca045c1bf0142005c08e808a817706fc0508017023a02d600880210117022c058d1cf1761022e0a78016806f0db400b81ef01c202ec050836d002e046406981bd07aa047401b82550116289405a408b86da03841ea811901a602ec0508017023a00dc12a81bd036e022c72180d50162038a01bc36d01c2046405d801703c2001405a8031037a0cf409880d3014204741e983d5006e229a05ac601045502c605880b5136103861b680bb030a03841ee858d0a22144c1b140e186da02ec0db811901a6028400b811d05fa06141b681af09a6) (ReplayFast.packedGroup 6 0x11c076802d01420b0c18680f90b1a02ac26d8700808f028404e8093059e0b0c808909b008e01ec28992ed0b0a05cc0b6853501aa036c7248228808f024c16180a12022426c61d809d0062013428985850276011c03b413b8a6a00c4241841500ed024e050813b0126073404c80310c7217f4315816503260b12049c13b0142075c31985fd0126095209dc5c30276075e21a863900c6478a09dc5c3027505e630086af0602001400a8a68813b02742e182c3027610d407a8638827718cc36b409da3d202848088c3b25d2426c120809d039a026401886390bfa18ac0b0819302f202f409d897b132e26346f3823882f318e4315862102f1064e0e6815b03c21b1c2af81d70db105e60e6816120224ba413e90430a2214dc0a98cfe8127024c162409d80224044050909b23d230ec02c92e9049203cc07f84350562023412a86210bfa089404982c504fa08cc28886b90d620c9c0c9803702f20a1c04e8958850f0044455427d92b201ac008822712be1a0432485570d7e2a6c83d424983020902076c27d01da03e42c682491e5109f680880a121361dca13dc01106e901d603a803704ae09ca03ac5f90a2a0adc03a85c10c2e18343088299081e119422242738bf2145433286111eb20f7a137c5e7143a08e2113c01112c10826008903083bf01c412041c985d61e3419041bd888209020d4c2611aad06066608cbd084232e209dc2bb0012144483b827c818721ac027406b8276030c035413b932a0dec03540a9808202a206bc04f1e3214dc726406b8022257202ec85f047100ae027802b048101160088044805700440508955202225642aa92e912ae122c476800912ba204c02e91e9115606f401b81b318ca00aa02ec0110aaa255c4768883164a035c3828238809f004402792e90142018400481df0482257c4ae895512ae01ac4a0813b0ab61fc42c48883115601747c8870d0eca2dd4503413b802225743418b1d12b20c5441d876f02761d944558475140d01ae0088061009e4ba44ab80a112aa00244ae81df12be090484590110c420fe44ac406186f6018402781df0482253c0358823112101ae1de92e9211609ec4c18621041222e2030c1df06f601844c5804f04820284974897913064a6c0d1406186f6077c027824116ae0e3c0da81b11122196c45c404f8022077c1d681df00c2013c97f81df00c2089c11c82410bd214047c787b51d8e078c1bc806b024b0b344bc406b86f601860088239009e077c1208237128204942a9806b00c217a419b8151093a124424b8883047a1c6408f406b8022049440981df046e154c0278941047209040d388ab066a04ec2bc888300d60abc11e41258022077c1d6409b8022231c137404f83be090404d81a900c2013c2f4823880c30044113895c809f00441d684fb07720dd41de8273046e0a1c8d5878b0eb2013c11e8f7f04723d6c0308883129222aa027c011013606a41de814d030218b4367908124d214dc0e4834f0552208400581dd009e049406a8bd31c810a1e008849d0922220c0c0823c84e70ef41bd8273093a12444488181130509ce98c87870eca09ca142c3911e9608e2139c38b211602bc310862d204e260a137c941067222aa12bc0111025077e12b86c51e2201d40ef4257848209bc12b80c312b109be30b80c3023d095e06182570c4218b44df823c84af00444098292847b00444ab410f802208e40ac810e844f0dec120822704ae26544c78fdb1eca253445b823d111e06d48b585870fda2d5c4bb89810c4226fc4c4423da5ce191c11e870f06f2235470e82bd0ce225dc18a898884af00244c880091ff6252c4ff89870d8a090403686650db208e4349856503da25d494d83ef1aa1089e12b8995048220b430b8977092e056c5078227050e0bf46b1425784ae030c41881a9129d095e34482570386069c3cd883084af0e3c06188b9066204ec45c8241147a022c035898309224bc471341a983860ef41a881a8849700441e0424184960dec120424b8022254a021c39f1bea0a3c0214245873e0a3c2e84241818625b211fc011039108e611c80c3047d069e0d381c2847f0044482423d8276271a11cc011076108de008895e81c7190c31e80e28463064c35941d5981a30a41028bf8838700dc0ae837d02b5057600883b8827f1fcc31486250325047e008895481d3004407440c1827e047c0bf406d8022070a009c2870026056c13e4013802600440c781c7050e17ac0ad8cad12250076008829d1b7a011400e806d1b2e4b1c3a6834f05b60db2036c347121e0e84264815b05cd0076464801787420f3c3de84cb027a252a009c013079a00441d08dbd002e13f42268045031e0074010c011078900760088dc107d20d3c62a86d506d9005e145890e8027063c145815c8023004405080130022005c11882370042030449e899103aa01b414f8891003a06fc24a823908a2260a0dfcd85047a2f2a00ec46708d60b444488239037e36ec2a0801c8473125424e898312da18cc8644237802e0bf400b82bf002e0bf411aca8701a108c630b8010845703f48f1416f88b6112208cc3090626036a03ecd87047a2f3200cc0a100320464974816f1f4e221444387cd1112077c14983e11115006600c807d02df02840b780110232002444741198232220a0b7c4550032220a03ec16f00fa223a058c8c90162)) (q (ReplayFast.packedGroup 6 0x5603e8014802f13f427b8986802b00ac14e813f003600540318383006e01d411c8283002e209c4a58993027a0cbc2eb87af00d61ce413981b9086e090418c88b4802f0094141808900d623241cc801712a102261c8936706ba054a03ac06300560e4400a8025027e185c00d823911ee23ac47888fd1eaa07b4479816b1a9d00ae0318035027e185c00d80150472018c05682570236024c08f83af005600941139159011201ac05b85c100ea08f44ac8241253605ac1f78d48811345644e6806b166601d43c381e3048100ae12b8a0f027d006e09f800723d2018c80880a1002a0a740698fa71d760904016819100360224015809881133e9c00380a103060e0c01b81b3004a0e445dd8dbe802b08e4031829d01a6005405091e92022001c03e80951f4e090404c818312f623f44c68b85130a22ec09c80888133195c1438035023e08ec11e4095800e404405080e9012a195c1138959023e08f43118019137e311c120409583060e1c4cc407d80c60a7413d863302c9005614e801500fa01ac13d86d106f204ca03ec1c306a2089200ac23900c60a7431b8095002a4cbc20580990882090407a83e501aa060200ac0950c6e018c32b8239053a005407f814323be04c403e4015853a018c31b809523c6058c00a80050c6607440bc83010cae08e408180a71992031c3468e9f188e00dc09681d6818f01ac022884111e5029e7ca807100d609042f480cc812b18dc319829d01fa06dc0788a87045a031a031c29d05fa018a03ec095026d018e31b829d00c603fc07e80a7265e1104120807d037e109c13840f580d617a403e40a7853a08ac031c29d00c618cc31b80a701ea06dc07880c784720d3407d8217018d03ee5e88c6904ea316a07ac0a700c6048c14e40a780c60a74180822d014d018e543829d05be0a7407d80f5265e18dc03184410482079c1038225a6ce09ea103c2070471079e07d80f5053a4cbc31b84410482018c11c81e706a2081e03585e9018d079e07a829d265e18dc220804f048209dc12580ce81f7026408140a7820603ec053829c83c3096c12e8af883bb36842128da683b70bac1d941d7985a0c1463182d7186504060808a1f0101074e2f4806a811710341204081811602020e3c50f0481054678c8240826708dc0998695200608f2099c23702663e9c0154133846e3f6c01a82371fb6185c0a7811f015a13f42a88132827718b4864840d0a7e2ca409d4133a4d61e1c3c48765091a02dc98192cf149604ca02bc1291375000602780010386056411c809304ae015c1438335016a00b496081591a8e29ec3498639027f09ec14e40b58bf21fcc344851526aa04fc33480b50b3609fa000c00106f2056c97f400180da0de40e3829d085a06b40a08c011f56145c03880570002230c193835d02520ba42a18827103a206411c806b135e2c5c2468150838f0a740e3823903a6073c0e8828b03da349a0e3c29d03ae04fc0e341d79d22071e0358333047200b4329414b829625e20e2c29d010107062b782068023004490341b7802206da0b7c01102dd02c600880b0829f00440a741598022056208dc0110235064e0088b7481bb004406e40df8022037a0c8c01107750616008922282db00441d640a5802202920b2c011077d054e0088cb4827700446de413180222aaa097c011133d044e0088b7a81ef004494c40978022025a076c011038d036600882a081ab00440e240bf80220702056c01112b5024e0088940810300444414035802223b2016c01106c9009600883c2800f00440168631012610d400381a117a9001e0088007006900660088370800f00440128007005a18c429a848109d6392404985830abe4a542db85fb00321ad414d8375059d006601685b7000e14d47248631252a17ec00c848109d6024c2c1855f0a6e14cc31b856f06a228d411c801106ea0c5c16781eb02a6088201ac0070abe0ee2012c0070a6a39240168631252a10d480885b70c6e17ec0128185026210bc0408f0d261900960168637014218c421a8093051a14d424084eb0b06009412a82e903b50096016863115ea10d200cc02d0c6210d4050913d012603cc29a8481082a4a5431b807700f600c4786819104a9001e016863101264a5421a85850a26001c079807a800f004401686310b0a136c24084570a8e1514835851309be137426b904301264a5421a85b70c6e4ba42b780ad0032161c05f80ef138a023412a802502b60ee40ee812f04722b1c00f800706460eec6a08d9104062d2a00cc56f005a161426b863109b612042a280ad0a26410c94a90110c6e4ba40088019014200d445f837105c233445ac403582b60474068402d80224ba4050802d242a0904808929b006a18cc21a809301ee22fc06740ab802222fa049c58d1e52136c5ee4035805a18e401a85350126011c37f920c8127004401a855f0a6e00b404e80930c7218ac2fe80a120224ba42e18d1b02c20b141e283c10772161c83a81dd05da006400580d8806b004404992e9078a00d47948093005a02842c381a10032036408e8252806b00b480886390b0a136c28980930c564ba40238c3900224ba40508255078a0f042c38035023102760e781cd008d024e050802d242a404494d8241019e004497488be809b18ac12f400780224a5c00381e725f60b7481681131c21011e1f88238805b) (ReplayFast.packedGroup 6 0x9445c802f12f22c8c11c402f8026002c4cc800911f6013c84e8991003a000404087171306125465e40258026002c4cc800911f6013c84e8991003a0004040894f046e20c40d3806b09fa0e3c11c92ab052a1d243528ec70c8e37d4915898b097225e2005c00911f6004c11b800b132202840c68b57017a00f47128cb880171b6c00e80650016260c00e894f0d0a08dc4188213098a1b8c5d1808112f21f1c1208ec700823c0a005c2370db6002447d801d129e004c41880370102288c147806b0cf222e40a0820900da05048278025189a00bc00540378db6002447d801d106200540f480648013007402f801d129e004c01b89910012001c84e806b130609040cd8045010100de0098237006e016c04040378aee00744a78237027a063c957920b064e010c035401d806e23ec0c38013046e018400e80070142260c4bc909d13a20902030c037002605741a89025008723ec00982370086020400a8e6a8087264411b877916664b4c3c38df5256e44d44c589790fa2090201bc013046e20c40a680611306001c4c88071133201ec1518e2b131602042a78abd008601ac623803680f709040308983002608dc003899125e2327400a8081093a32f2038c0b5009d018600980610a922662030c061010208dc36183950426055c4c880a112f10186009823700b700549788c9c802701844cc8013129e3e7c02d807111f606c44c8823700c22664009894f035a0204511806b0426260c6fa92b7226a262c4bc8111048101c6009806100bf3cbc4cc403b83760202009c05b002602040dd89910076090411b805f092e052a02fc05b002602040dd899100c2266411b81ad165a23ea009c061133208dc009898300be084c4c8405f8076090400989830926016c0308999046e06c447d83a10166407c38190930471004e003801300760904030899900b608dc4c884fb226a12743c3878b0f263a643ac87090472424c02f80af0d860e5491386df0c42133c969842b108e32dc71240138076090402d8061133208dc0358013010201c447d81b1132212743d6407180260204030899900d61a040389095130501c6009818f000e03b2009c06b00c2266411b805b037606b44c888fb0996004c1d0807c8077016c0308999046e01ec47d83a1007601ac038808103762644265801300fb3e0411c4071846e018403d899901a601c201dc23700c2266403d803b00e30634076403b8d1a01ec47d805b028a08dc41881bb132200ec4c5804124aa25e40cc8982807701f401b805b03762644038803b07da42a203ec05b03762644038835700f623ec28b8061133208dc41888470e2603044c58e950c42188c2e9898280f701f4346807b0c42016c0d88991035a02040a28061133208dc1cf8213130649541d3898a80fb016c0d8807d132101ee02d81b1132201ec03ec06b00c226640d68081046e0b9c122407b80b606c44c881ad010205140308999046e1a3403d807d22b6084c4c1407d806e016c0d88991035a02040308999046e1284021898a80f7016c0d88991035a020428b814500c2266411b883105521c4c1098983081a3f54005848880c3016c418807d00b601ec47d81b1132206b404080a9129e08dc03080b51306125498c87930e960a1205ac62d0416312203dc05b046e02d403d81bb003901ee0c780ed00b608dc00380a1130601ec4bc40b59062069c02d40a980b608dc0548991037606c4004808111f6482c03540a980b608dc41880a9051e02d2054c5770ae6016c11b8831017e034c0768061034e01ac59b87491d8e37d495b898b015225e205fc23700b620c405ac081035a23ec1cc807d834e01aa02dc07d00b6264406a823f0002019645c8237129e2664978867880b701f44a7806500fa016c05a88fa80b702844bc800713060024035823700fa253c1cb88b9036a0204383805b0471019611b8999000e02840c1898300ca25e203ec07d017e08dc1bc88b9132208dc4cc84ff059a25e42a8857d0f261d2c4f98238817f01f406a823706f20a9203ec237000e02844c1897900fa26640c686c3072a2804120407d81ae23ec0c780bf01a6035445c82371062061c76080c70e3e1dac00380a1002a060c4c189791332274405b824122fa188403e40c7846e4bc406982371062001c05080150306260c4bc89990916112c1208f1900fa0e4c0c38ec1016e1534310819d07cd02d60c780d5117208dc4a780c7031e035405f828301a608dc0c18999001202d2063cdf700d600247498998816b08dc03588b9069200b46cb92f1046d01ee225818f23d2144c040848f0166475c38f876b229e281c23c84070482188478c84e30a6e28bc07b81130dd50076035899100f602041cc894f003a02d44c18379016e475c1fd8124816b264409d80b5048202bc8eb8b3306f21e1c16681e312f1007603d808100d626640098379003902d60c383930b9a25e42a887bf1f0a08e203dc06b07263f743a292d10471014603d866502b602d4028809902b502d60ad8a87014f1b5c04cc01501b101ee0ad86170132047404c815b01b202640ad86d701a2023464483530d660d74139807a8133056c04ac0150dae2a1c095407b80f603640408239047e038414840898a2e090203ed2bb0c721b2c36681aa80eb070c05a804e80c7059c12c903e80570d0c11c402586ba381200dc0cf0379))) (q (q (ReplayFast.packedGroup 6 0x19b4024818b023618e2048c03d022242ac00581410b9200fc200807b012e008c6d98539015e0244920824f0b9200fc08884010016050401e90ab00f6010404b81cd01820b3c0c48106815f002c0a08111215604a42e4803f080201ec04b8023039a39d40bd81a501f2012412582cf0311024600580cf022242ac6d985370a6a050409485c9007e100403d8041012e008c04880af09d6190405e817305e502be04b803f00460434024817e807b04448558a030017044401e8239015e034c143800b0242010400090ab0cd6172401f840100f6025c01181cd02560494346814d0239049609282388257000411c81cd06a20496049873b00ea089a005c1c501e2002c65e40d38082034a057c111184500f608880af007a308c078403d84720444057812504a200f2092d0ab0b9200fc200807b1e91046e30285db02c102be08890ab0b9200fc2008041012e008c057811a82430354039411b80f60494808823902de000403580d502da04841bd812b044e1fd408d412ba5b61e2c3bf87871d321a0483386a9038a18842f38638824b08e40b78cae823708e4946811b1a8d02be11c80af04a201ca057c1112156076c29b803f25f6172494b8e4f005a08e406a8e4d015600fc08890ab0b92076c29b92cb0a6a100403d8041012e008c00a8091010a02bc0ec830b1b3e2d641018d4e8123073431c8253018207ac2ee85db0121048e61382e52035047635b80af09e1044e1bd823c822300fc1cd41078b92008c0e68eed049e05840fa86410496041a086d2fb199500f60788072806f06f401e803681cf047c005848f01cd042e08580ad13260a2c0b8410b935e15f43b0879302aa089a083caff06d20d9c6b8410580ca492a037c0ed197901a6078801c803f01bc034801e820703b4074410180ca02f2077c4df09da02ea00ec0ef003a0b3207fc11f091608f2077c0b900b6005465e80e50936123c1bd80ad01cf001c11e40e586f6047a05cc23900e701cc07780ff01ca016408181010172080c6378c7701ce0204082826a817303fc63f810101ca040c05c9184820b0b741b58c7281cb03fc0778073020e2c140828b0716060394100826b16160b7474d410781de3254039932d01fe323408082dd05b103fe07f8107162903965718b0701020394587410781de31f41018c9c820b110c081c10303fa080c62e410381de4d4c63840ff81fe03bc64a410181de219a07fca2900e503be039872f00e617647208073020203bc0f289d881df01cc2ec8a8125a901ce08380ef01fe316403980ef09f2041c07f8c59020630ac077810701fe316408282c681ff08140fc8c6680e703bc27c81031856041407780ff06ce01ca077c10d02162a1c2e180ef06de0c7c17f810081df0934077410b820e043408585c305fe0934088820502bd0446639836b18dd0436083810305ba07bc136810b82160874731410b98f2080c58841078206325c08387eb18e207fc62e803108164a1c16e918481730b7405c8369060a324a083c103020a323c083830906ce324a083c1051342488427c81010b264612082c103060e07bc4d084f8820731840818105192e324410f8b070096170c17f824d134200c4083878d2309041e6488c9b07e601aa082c10318c22a1c082821b04322e24588824300960934643920d04ba32fa082cc61150e2e0c121824d1472320a081c1031b2a32ac1028c748207325c1408c9081df387c0398c81191e03bc12d8bd881df47bc12e8ca480e733a464780ef0206328c03982391942086c6158c9e82071cbc077c239191e2c24080820f0b26317a039c38d058e00941b3823901de091c62f8215193e01cc10b8b0880e72a2c544804b1502268439f85e3045e001400a81d902ee01ca077c23906ce323c10d8c9f025e0d9c6478a8b15120e341638311061e08e44e9821d04222c2462f804b0e7e05dc0188593263e01cc07740ff9962318c1088c9281fb0d840214095812a03d2059c08b224901de324849f0d0637e438a8a210f56016420d83ed0fbe101c05a4049809213c403b80b281f702a407b40578a1a015a07cc08901d205ea07bc08b017503d603280ba81e7018404580bc81a70dec000407781a601da039c0d300e503b606980ec81e3034c11f408182160202077c1070101019e033808081d3077c04040e181de020206cc1b50101027e04f808081a303e404040cf835a0202066c0f30101005600a80808193072493140c795ee06f203ac66100e90306086824c802300440c24025804a09ea03bc41900ed02fe20c8402817b111412040bb887a090205ac43f048102ce2198240815f10c412040a98bf20902053c5ef048102861fb8240813317d412040958be20902042c43b048101f621c824080cf019c120406980d20902037c06f048101ee284824080db10441204065881e0902030c5150481004e0098b5e80bf1afc02dc0410001013e247926c808b0eac0ab4043820a0202020c15b004b029c04a80410d5a0092020c099046900f66be8421084e2cd201bcd831afe108c59c402f88820904017803703ba2d1201bc421084e2d0a017c4410482369c5a384231b450076017801d005e2a1c064402f81320bf431d4025813202ea00ec08502c5004e6f684251bc9002e08f849b015900260c786568003004c00e894f001223ec0058999009e000484e80811322) (ReplayFast.packedGroup 6 0x1d4073857301120034045862d018602cc83581a1018a14fc2a28149233e026405e80b102b205cc6a1400d8092002c049800904ae01d403580ad09fa047c00180e7237e1a0c3c387650e62064c11e92cf09a202c40ac812f0605002e024811f0006039c004825700ea01ac05684fd237e1e1c3b283bd029a1a540388193047a45f450392cf0c42101c934853b011203c2004c0490006002400384e90e4e29fc02080010d820dec08f8035029e08f42ac80ea80130074001c239002a000c039400580c203ea001c0250006404400380d90076010400086c1000a0dec0044005800a0002004c287006a053c11e895907b23ad2002c04901c9000e0248003000a005400480d3023e095c056800b009201040f580c1014e125c111400b802a00140698257000600242f3804103d600042f680a7047201ac2808095015e088400f8f41010203341c582268013002400280030b2a16842d4801501a60104318840b02ba002c36580ca801702ac01e813500d6092c0528029004100260248005000616542d085a9002a18c402080010d8208e404a80af044205b41bd817300b203440668553023e0a1c041825509fe0454047857d01c612143c380cb047a3f3c1134003800a005400680050bb207cc02a800303e22a047208239001e005400480110026005c00c84a100f602d40ec800b0ca9005e024806b047200148bc8017003200fc06a838b0156042a00cc5b719bd004e02480110bb207cc029800303e2014405485f30d1a371400080bf06f6047c11e81a312b1002600285d903e6014c02a81f10076036480880090d1a14440e040098bb207cc8f681f1008218c4129800902321bb2007c005002a0034070809f0bb2073c0f9800f0c6229a2006c5d91c822a040214005802a004c00280d104aa4a140068019241a0054009800501a200643108255011e010400d80070c5a392405580310045006e02480150026024400c862100820004360801b01b2404444e837b023e08f41438035029e112c75a80b707cd006e00a80130122017400280d10082000404680cd01aa009c1c580750059006600a8638800b01240098005094a165400a80470056010400080fd045a038404f8019007206f4017803706f60da400d825b0612031c125862d01fd00e602485a10b2a00e4200806d0116041480c86cb0b9500660248015045a011c00c82790072100403d84ed09d613944e94019802a06f401781e1006d004e0098019001600541268253006e0da4025403d809202e2018c00102da0dec2a984fb0afa0e9411340138092002c00c81bd002a01040098639000218b405d40238c0e18bc0458c388033008c11c806701d200c4066800b039a00541678639058601041269287241a000400c837b007a1b2c0c4810d10d205bc084403d8b3a03bc317800701ee022c24180df09ba151415580c90c89008e00a80230c7100a60cf82ab2411008e0248031019a002c0e68015059e01041618001038600642ce823915020dec08f80230c5e001c0b6803d03aa125c0d44023809208e42ce81cd0d960624316810d01fe08c40e98a8c800b034c00a809d03d601040ae8015013a001401180ab0052002c129804b8036015c0104029844e010400a804704aa177c2f180e10072121c01486230479008e2c88015013a295c31c4019800a00540688255008207ac000837b003218a431c4019801600c40208023003208cc62740198092089c0558001023e156403580190ec21f742ad80ac8047010405580230062136c0ba80790096097c02686210051008e01180f500f60062002c2c3000a181c52b816100b6177c315824d004d00a6024811f047a089c06e8aa70109009e02480ab002a0dec08f823d0472218c031848d0042036405640058092033c06680d1002a0b0c02081eb250a0304000800500fe0194024808f090a0adc00a807d005216c4013809704d2072c05d8b6c812f2edc0808b68805300a4678810117cd00a6024826904c6099c5f68be916ca2f8c61587a30052036c05184b717d501f600a82b70472025c67a8bf104c2099403e4097842216c40138bb880fb086c1088d0319aa30ac6854065811e121415b80f900ca08e403e81031b5634541308265041a35646ed8c2b1b9101f604b82b717de29e460480ed03f2083403e8bf51822076414b410384d2369c080c471022503e6024840101da03e41348049017637aa07cc0490176369a076cbef183e2dbc2da8026819f005457a822d008502ee1bd80fe8173047c113819501590026004841d00690026000800906f60062057c095035e365a04ac1fb19ee080466c402d82e600b2048c05d02e6011a00ec0ed003902160e380ba810305cc06a4057808606840404049804a0b3201fc08901d202d201ec1271b59008e0308094801711fc12881112156172401f84010016156c0a8401f815a024c27e8f4d25c9002e01e800b022242ac2e4803f0802010400f80230bce021402b823900d6000402480ad012600d427e82a68093012447b894b21063d8441f404989fa4b943c587930efe1d2c5358f8511d5008e05c801f0016044485585c9007e100403d8097004607340818057251a08e443081db02d214dc0cb810109d604340f5401f822242ac00581290b9200fc200807b012e008c0e6814101220bac32f84b5024605f40bf801f019e)) (q (ReplayFast.packedGroup 3 0x504045906b000a46fc3c38e99011200241138051001600047788092800b022c0698007015a15c412b84fd09e601ac4ac8005014207da006c0490006034c0348007047a0024113805f008a047a005c049028a022c2b8805101520014079868d06ae045c01986bd17f6051a004c04100020dec02480090006047c12b807500d6002c003804101ae000411e8093001a210c3b387691c3a13344ac8b570a0e156c0d88fbb050d00360058007047a15a400480d701260104000825700ea01ac0e390111e1a256404d8077050d002e024800301ce32f400580930012095c03a806b0006043c0248009000603c40a0800b04ae) (q (ReplayFast.packedGroup 2 0x124069800d0012089c08f8003000e02b400281e309f61e1c3c4878b1d3238743ac800b00a2000477880931e7e133c13780870c8e0c540ae866b12b1002e02480d3000e02b408f85510012002c11340058092001c069811f015a15440048227000a002e3fb806a800b01240698007015a047c006800300de) (ReplayFast.packedGroup 1 0x2012406980e7000500060698001047a0124069811f0012089c001804f0ed61f1402f846c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30291 : (runProg 6 (evenMask 217) (s30291,get4 s30291 0) p30291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h84 h87 h93 h104 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30291 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z994,Z5473,Z994,Z994⟩,⟨Z1780,Z7104,Z1780,Z1780⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨(R u65 Z221 65),(R (R Z4756 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1174 23),(R (R Z6168 u64 64) u128 128),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R Z2043 u104 104),(R Z7321 u16 16),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u43 Z3005 43)⟩,⟨⟨Z400,(R (R (R Z5075 u14 14) u78 78) u84 84),Z400,Z400⟩,⟨Z1383,(R Z6764 u16 16),Z1383,Z1383⟩,⟨(R u43 Z2250 43),Z7448,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩,⟨⟨Z616,(R (R Z5175 u14 14) u78 78),Z616,Z616⟩,⟨(R u30 (R u29 Z1528 29) 30),(R Z6920 u16 16),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7617 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4166 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1013,Z5616,Z1013,Z1013⟩,⟨Z1849,Z7155,Z1849,Z1849⟩,Z2787⟩,⟨⟨Z286,(R (R Z4904 u14 14) u78 78),Z286,Z286⟩,⟨(R (R Z1248 u84 84) u87 87),Z6320,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7345 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z489,(R (R Z5095 u14 14) u78 78),Z489,Z489⟩,⟨Z1410,Z6793,Z1410,Z1410⟩,⟨(R u45 Z2300 45),Z7493,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3465⟩,⟨⟨Z758,(R Z5201 u84 84),Z758,Z758⟩,⟨Z1582,Z6959,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z7667 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3830⟩⟩,⟨⟨⟨Z87,Z4236,Z87,Z87⟩,⟨Z1107,Z5762,Z1107,Z1107⟩,⟨(R Z1886 u104 104),(R (R Z7226 u64 64) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z335,Z4930,Z335,Z335⟩,⟨(R u30 Z1312 30),(R (R Z6448 u64 64) u128 128),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2206,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2206,Z2206⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u107 Z545 107),(R (R Z5128 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1428,Z6821,Z1428,Z1428⟩,⟨(R u109 Z2323 109),Z7523,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3602⟩,⟨⟨(R Z824 u78 78),Z5271,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z7000 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7747 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3882⟩⟩,⟨⟨⟨Z161,Z4600,Z161,Z161⟩,⟨(R u23 Z1154 23),Z6012,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1964 u54 54),(R Z7297 u16 16),(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z2983⟩,⟨⟨Z365,Z5044,Z365,Z365⟩,⟨Z1337,Z6713,Z1337,Z1337⟩,⟨(R u107 Z2232 107),Z7415,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z5156 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1461 u84 84),(R (R Z6877 u64 64) u128 128),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2360 109),Z7571,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3672⟩,⟨⟨(R Z930 u84 84),(R Z5373 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1676 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2616 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4050 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4132 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,Z5481,Z998,Z998⟩,⟨(R u43 Z1789 43),Z7113,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4761 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1204 23),(R Z6250 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2048,(R Z7329 u16 16),Z2048,Z2048⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z404 u104 104),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1391,(R Z6768 u16 16),Z1391,Z1391⟩,⟨(R u107 Z2270 107),Z7463,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3399⟩,⟨⟨(R u109 Z657 109),(R (R Z5180 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1537 30),(R Z6927 u16 16),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R Z2484 u128 128),(R (R Z7631 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4171 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5645,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1858,(R (R Z7166 u64 64) u128 128),Z1858,Z1858⟩,(R u120 Z2818 120)⟩,⟨⟨(R Z297 u78 78),(R (R Z4909 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1283,Z6356,Z1283,Z1283⟩,⟨Z2155,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2155,Z2155⟩,(R Z3077 u64 64)⟩,⟨⟨Z501,(R (R Z5100 u14 14) u78 78),Z501,Z501⟩,⟨Z1415,(R Z6800 u104 104),Z1415,Z1415⟩,⟨(R u45 Z2309 45),Z7502,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3512⟩,⟨⟨Z775,(R Z5207 u84 84),Z775,Z775⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6964,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4274 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 Z1125 118),Z5777,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1890,Z7238,Z1890,Z1890⟩,Z2958⟩,⟨⟨Z348,(R Z4942 u84 84),Z348,Z348⟩,⟨Z1317,Z6476,Z1317,Z1317⟩,⟨(R u43 Z2216 43),Z7399,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z5132 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,(R (R Z6828 u64 64) u128 128),Z1432,Z1432⟩,⟨(R u109 Z2327 109),Z7539,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3618⟩,⟨⟨(R Z829 u78 78),Z5290,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7021 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2558 113),Z7760,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3886⟩⟩,⟨⟨⟨Z176,Z4692,Z176,Z176⟩,⟨(R u23 Z1158 23),Z6056,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u118 Z1988 118),(R Z7304 u16 16),(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z2987⟩,⟨⟨(R Z375 u16 16),(R (R Z5060 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1347,Z6719,Z1347,Z1347⟩,⟨(R u107 Z2237 107),Z7420,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3260 u128 128)⟩,⟨⟨Z597,(R (R Z5160 u14 14) u78 78),Z597,Z597⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6889,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7576,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3683⟩,⟨⟨Z934,(R Z5381 u84 84),Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7074,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,(R (R Z7832 u64 64) u128 128),Z2648,Z2648⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4144 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z5494,Z1002,Z1002⟩,⟨(R u107 Z1819 107),Z7132,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u120 (R u118 Z2771 118) 120)⟩,⟨⟨Z244,(R (R Z4766 u14 14) u78 78),Z244,Z244⟩,⟨Z1213,(R Z6276 u16 16),Z1213,Z1213⟩,⟨Z2054,(R Z7333 u16 16),Z2054,Z2054⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R Z6774 u16 16),Z1395,Z1395⟩,⟨(R u107 Z2274 107),(R Z7474 u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3434⟩,⟨⟨Z736,(R (R Z5185 u14 14) u78 78),Z736,Z736⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6934,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u113 Z2506 113),Z7644,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4182 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z5671,Z1095,Z1095⟩,⟨Z1866,(R Z7177 u16 16),Z1866,Z1866⟩,(R u120 (R u118 Z2867 118) 120)⟩,⟨⟨(R u23 Z308 23),(R (R Z4914 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1304,Z6384,Z1304,Z1304⟩,⟨Z2178,(R Z7372 u16 16),Z2178,Z2178⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z508 u78 78),(R (R Z5118 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1419,Z6806,Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z7509,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3572⟩,⟨⟨Z810,Z5240,Z810,Z810⟩,⟨(R u23 Z1590 23),(R (R Z6970 u64 64) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2526 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4430,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1134 118),Z5960,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u109 Z1918 109),Z7255,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2965⟩,⟨⟨(R Z352 u87 87),Z4963,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1321,Z6552,Z1321,Z1321⟩,⟨(R u43 Z2223 43),(R Z7405 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3158⟩,⟨⟨Z559,(R (R Z5137 u14 14) u78 78),Z559,Z559⟩,⟨Z1443,Z6856,Z1443,Z1443⟩,⟨(R u45 Z2331 45),(R (R Z7551 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5305,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1656,(R Z7053 u16 16),Z1656,Z1656⟩,⟨(R u49 Z2591 49),Z7798,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3984⟩⟩,⟨⟨⟨Z185,(R (R Z4733 u14 14) u78 78),Z185,Z185⟩,⟨(R u23 Z1162 23),Z6112,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2006,(R Z7308 u16 16),Z2006,Z2006⟩,Z2991⟩,⟨⟨Z382,(R (R Z5065 u14 14) u78 78),Z382,Z382⟩,⟨(R Z1355 u94 94),Z6735,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2241 107),(R Z7428 u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩,⟨⟨Z605,(R (R Z5165 u14 14) u78 78),Z605,Z605⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6898,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3708⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5431,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1754,Z7079,Z1754,Z1754⟩,Z2662,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4158 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,Z5609,Z1006,Z1006⟩,⟨Z1837,Z7149,Z1837,Z1837⟩,(R u120 (R u118 Z2775 118) 120)⟩,⟨⟨(R Z273 u14 14),Z4866,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1241,Z6296,Z1241,Z1241⟩,⟨Z2062,(R Z7340 u16 16),Z2062,Z2062⟩,Z3047⟩,⟨⟨Z474,(R (R Z5090 u14 14) u78 78),Z474,Z474⟩,⟨Z1403,Z6780,Z1403,Z1403⟩,⟨(R u107 Z2278 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3460⟩,⟨⟨(R Z749 u16 16),(R (R Z5192 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z6949,Z1578,Z1578⟩,⟨(R u113 Z2510 113),Z7660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1100 30),Z5699,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1878,Z7192,Z1878,Z1878⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩,⟨⟨Z328,(R (R Z4919 u14 14) u78 78),Z328,Z328⟩,⟨(R u30 Z1308 30),Z6420,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2202,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2202,Z2202⟩,(R Z3103 u128 128)⟩,⟨⟨(R u43 Z519 43),(R (R Z5122 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,Z6813,Z1423,Z1423⟩,⟨(R u109 Z2317 109),Z7514,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3578⟩,⟨⟨Z820,Z5255,Z820,Z820⟩,⟨Z1605,Z6979,Z1605,Z1605⟩,⟨(R u113 Z2550 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4572,Z141,Z141⟩,⟨(R u23 Z1150 23),Z5980,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1939,(R Z7293 u16 16),Z1939,Z1939⟩,Z2976⟩,⟨⟨Z357,Z5023,Z357,Z357⟩,⟨(R u30 Z1325 30),(R (R Z6628 u64 64) u128 128),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2227 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z586 u16 16),(R (R Z5151 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,(R (R Z6862 u64 64) u128 128),Z1451,Z1451⟩,⟨(R u45 Z2337 45),Z7558,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3654⟩,⟨⟨Z905,(R Z5351 u84 84),Z905,Z905⟩,⟨(R Z1672 u94 94),(R Z7057 u16 16),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2605 113),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4016⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4751 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1168 23),Z6150,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2020,(R Z7315 u16 16),Z2020,Z2020⟩,Z2996⟩,⟨⟨Z390,(R (R Z5070 u14 14) u78 78),Z390,Z390⟩,⟨Z1360,Z6745,Z1360,Z1360⟩,⟨(R u43 Z2246 43),Z7434,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3339⟩,⟨⟨Z612,(R (R Z5170 u14 14) u78 78),Z612,Z612⟩,⟨(R u30 (R u29 Z1521 29) 30),Z6905,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R Z2456 u64 64),Z7609,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3718⟩,⟨⟨Z990,Z5438,Z990,Z990⟩,⟨Z1772,(R (R Z7094 u64 64) u128 128),Z1772,Z1772⟩,(R u120 Z2671 120),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4129 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,Z5474,Z995,Z995⟩,⟨Z1781,Z7108,Z1781,Z1781⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4758 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1201,(R Z6240 u16 16),Z1201,Z1201⟩,⟨(R Z2044 u104 104),(R Z7322 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1385,(R Z6765 u16 16),Z1385,Z1385⟩,⟨(R u43 Z2251 43),Z7450,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3392⟩,⟨⟨Z617,(R (R Z5176 u14 14) u78 78),Z617,Z617⟩,⟨(R u30 Z1530 30),(R Z6922 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨Z2474,(R Z7618 u104 104),Z2474,Z2474⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4168 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1014,Z5620,Z1014,Z1014⟩,⟨Z1850,(R Z7158 u104 104),Z1850,Z1850⟩,(R u23 Z2807 23)⟩,⟨⟨Z289,(R (R (R Z4905 u14 14) u78 78) u84 84),Z289,Z289⟩,⟨Z1254,Z6332,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z495,(R (R Z5096 u14 14) u78 78),Z495,Z495⟩,⟨Z1411,Z6794,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z7498,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩,⟨⟨Z772,(R Z5203 u84 84),Z772,Z772⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6960,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2516 113),Z7668,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4252,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1109 30),Z5766,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1887,Z7230,Z1887,Z1887⟩,(R u113 Z2937 113)⟩,⟨⟨Z341,Z4936,Z341,Z341⟩,⟨(R u30 Z1313 30),Z6450,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2212 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u107 Z547 107),(R (R Z5129 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1429,Z6822,Z1429,Z1429⟩,⟨(R u109 Z2324 109),(R Z7525 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3613⟩,⟨⟨(R Z825 u78 78),Z5274,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1621 u93 93),(R Z7010 u104 104),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7753 u64 64) u128 128),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3883⟩⟩,⟨⟨⟨Z164,Z4632,Z164,Z164⟩,⟨(R u23 Z1155 23),(R (R Z6028 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1965,(R Z7299 u16 16),Z1965,Z1965⟩,Z2984⟩,⟨⟨Z366,Z5048,Z366,Z366⟩,⟨Z1341,(R Z6715 u16 16),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z7416,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5157 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1463 u84 84),(R Z6885 u16 16),(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u109 Z2361 109),(R Z7572 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3675⟩,⟨⟨(R Z931 u84 84),(R Z5374 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z7068,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2617 113),(R Z7821 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4052 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4138 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5483,Z999,Z999⟩,⟨Z1807,Z7115,Z1807,Z1807⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4762 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1206 23),(R Z6252 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2050,(R Z7330 u16 16),Z2050,Z2050⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z405 u104 104),(R (R (R Z5081 u14 14) u78 78) u84 84),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1392,(R Z6769 u16 16),Z1392,Z1392⟩,⟨(R u107 Z2271 107),Z7465,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3418⟩,⟨⟨(R u109 Z659 109),(R (R Z5181 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R Z6930 u16 16),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4172 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u87 87),Z5663,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (R Z7172 u64 64) u128 128),Z1859,Z1859⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z298 u78 78),(R (R Z4911 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1284,Z6360,Z1284,Z1284⟩,⟨Z2175,(R Z7357 u16 16),Z2175,Z2175⟩,(R Z3078 u64 64)⟩,⟨⟨Z505,(R (R Z5101 u14 14) u78 78),Z505,Z505⟩,⟨Z1416,Z6801,Z1416,Z1416⟩,⟨(R u45 Z2310 45),Z7504,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3536⟩,⟨⟨Z776,Z5221,Z776,Z776⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z6965 u104 104),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2521 113),Z7679,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,Z5778,Z1127,Z1127⟩,⟨(R u45 Z1892 45),Z7240,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2959⟩,⟨⟨(R Z349 u87 87),(R Z4949 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1318 30),(R (R Z6490 u64 64) u128 128),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2219 43),Z7400,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),(R (R Z5133 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1433,Z6840,Z1433,Z1433⟩,⟨(R u109 Z2328 109),Z7541,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5295,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1625,Z1625⟩,⟨(R u49 Z2576 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3976⟩⟩,⟨⟨⟨Z178,Z4704,Z178,Z178⟩,⟨(R u23 Z1159 23),Z6092,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u118 Z1989 118),(R Z7305 u16 16),(R u118 Z1989 118),(R u118 Z1989 118)⟩,Z2988⟩,⟨⟨(R Z378 u16 16),(R (R Z5061 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,(R (R Z6730 u64 64) u128 128),Z1348,Z1348⟩,⟨(R u107 Z2238 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3261 u128 128)⟩,⟨⟨Z599,(R (R Z5162 u14 14) u78 78),Z599,Z599⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6893,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7577 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3684⟩,⟨⟨Z936,(R Z5383 u84 84),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7075,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2651 u56 56),(R Z7834 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4150 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z5500,Z1003,Z1003⟩,⟨(R u107 Z1827 107),Z7134,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 (R u118 Z2772 118) 120)⟩,⟨⟨Z247,(R (R Z4767 u14 14) u78 78),Z247,Z247⟩,⟨Z1215,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1215,Z1215⟩,⟨Z2056,(R Z7335 u16 16),Z2056,Z2056⟩,(R u107 Z3042 107)⟩,⟨⟨Z455,(R (R (R Z5086 u14 14) u78 78) u84 84),Z455,Z455⟩,⟨Z1397,(R Z6777 u16 16),Z1397,Z1397⟩,⟨(R u107 Z2275 107),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3436⟩,⟨⟨(R Z746 u16 16),(R (R Z5186 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1575 29),Z6935,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2507 113),Z7645,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4184 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,Z5684,Z1096,Z1096⟩,⟨Z1867,(R Z7180 u16 16),Z1867,Z1867⟩,(R u120 (R u118 Z2870 118) 120)⟩,⟨⟨Z309,(R (R Z4915 u14 14) u78 78),Z309,Z309⟩,⟨(R Z1305 u93 93),(R (R Z6400 u64 64) u128 128),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2197,(R Z7374 u16 16),Z2197,Z2197⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z510 u78 78),(R (R Z5119 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1420,Z6810,Z1420,Z1420⟩,⟨(R u109 Z2314 109),Z7510,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3574⟩,⟨⟨Z811,Z5242,Z811,Z811⟩,⟨Z1591,Z6972,Z1591,Z1591⟩,⟨(R u49 Z2530 49),Z7695,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4432,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1140 118),(R Z5968 u16 16),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1925 109),(R (R Z7256 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2971⟩,⟨⟨Z353,Z4992,Z353,Z353⟩,⟨Z1322,(R (R Z6568 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u43 Z2224 43),Z7406,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z565,(R (R Z5148 u14 14) u78 78),Z565,Z565⟩,⟨Z1445,(R Z6857 u104 104),Z1445,Z1445⟩,⟨(R u45 Z2332 45),(R Z7552 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5342 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1657,(R Z7054 u16 16),Z1657,Z1657⟩,⟨(R u113 Z2602 113),Z7801,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4741,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1163 23),Z6120,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2008,(R Z7309 u16 16),Z2008,Z2008⟩,Z2993⟩,⟨⟨Z384,(R (R Z5066 u14 14) u78 78),Z384,Z384⟩,⟨(R Z1356 u94 94),Z6736,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2243 43),Z7429,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3326⟩,⟨⟨Z608,(R (R Z5166 u14 14) u78 78),Z608,Z608⟩,⟨(R u29 Z1477 29),(R (R Z6900 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7592,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3712⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5434,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,Z7085,Z1756,Z1756⟩,(R u120 Z2665 120),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4160 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,Z5610,Z1007,Z1007⟩,⟨Z1841,Z7150,Z1841,Z1841⟩,(R u120 (R u118 Z2776 118) 120)⟩,⟨⟨Z276,Z4868,Z276,Z276⟩,⟨(R u120 Z1242 120),Z6300,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2064,(R Z7341 u16 16),Z2064,Z2064⟩,Z3052⟩,⟨⟨Z475,(R (R Z5092 u14 14) u78 78),Z475,Z475⟩,⟨Z1407,Z6781,Z1407,Z1407⟩,⟨Z2294,Z7489,Z2294,Z2294⟩,Z3462⟩,⟨⟨Z750,(R Z5195 u84 84),Z750,Z750⟩,⟨Z1579,Z6951,Z1579,Z1579⟩,⟨(R u113 Z2511 113),Z7662,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z5701,Z1101,Z1101⟩,⟨Z1879,Z7200,Z1879,Z1879⟩,(R u49 Z2902 49)⟩,⟨⟨Z330,(R (R Z4920 u14 14) u78 78),Z330,Z330⟩,⟨Z1309,Z6432,Z1309,Z1309⟩,⟨Z2203,(R (R Z7386 u16 16) u104 104),Z2203,Z2203⟩,(R Z3104 u128 128)⟩,⟨⟨(R u43 Z522 43),(R (R Z5124 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1425,Z6815,Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z7517,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3579⟩,⟨⟨Z821,Z5256,Z821,Z821⟩,⟨Z1608,Z6980,Z1608,Z1608⟩,⟨(R u113 Z2551 113),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3875⟩⟩,⟨⟨⟨Z158,Z4584,Z158,Z158⟩,⟨(R u23 Z1151 23),Z5984,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1943,(R Z7294 u16 16),Z1943,Z1943⟩,Z2978⟩,⟨⟨Z359,Z5026,Z359,Z359⟩,⟨(R u30 Z1326 30),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2228 107),Z7411,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3211⟩,⟨⟨(R Z587 u16 16),(R (R Z5152 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1452,(R Z6863 u104 104),Z1452,Z1452⟩,⟨(R u109 Z2356 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3656⟩,⟨⟨Z908,(R Z5353 u84 84),Z908,Z908⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z7058 u16 16),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2612 113),Z7809,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4020⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u23 Z1171 23),Z6152,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2021,(R Z7317 u16 16),Z2021,Z2021⟩,Z2997⟩,⟨⟨Z391,(R (R Z5071 u14 14) u78 78),Z391,Z391⟩,⟨Z1362,(R (R Z6747 u64 64) u128 128),Z1362,Z1362⟩,⟨(R u43 Z2247 43),Z7436,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3352⟩,⟨⟨Z613,(R (R Z5171 u14 14) u78 78),Z613,Z613⟩,⟨(R u30 (R u29 Z1523 29) 30),(R (R Z6916 u64 64) u128 128),(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R Z2457 u16 16),(R (R Z7611 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3719⟩,⟨⟨Z991,Z5440,Z991,Z991⟩,⟨Z1775,Z7095,Z1775,Z1775⟩,(R Z2678 u84 84),(R (R Z4122 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4130 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,Z5476,Z996,Z996⟩,⟨Z1782,Z7110,Z1782,Z1782⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4759 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1202 23),(R Z6244 u16 16),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z2046 u104 104),(R Z7325 u16 16),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z402 u104 104),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1387,(R Z6766 u16 16),Z1387,Z1387⟩,⟨(R u43 Z2252 43),Z7451,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3394⟩,⟨⟨Z618,(R (R Z5177 u14 14) u78 78),Z618,Z618⟩,⟨(R u30 Z1532 30),(R Z6925 u16 16),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4169 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,Z5638,Z1042,Z1042⟩,⟨Z1853,(R (R (R Z7162 u64 64) u104 104) u128 128),Z1853,Z1853⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z294 u78 78),(R (R Z4906 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1255 29),Z6340,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7350 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z499,(R (R Z5097 u14 14) u78 78),Z499,Z499⟩,⟨Z1412,Z6796,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3491⟩,⟨⟨Z773,(R Z5205 u84 84),Z773,Z773⟩,⟨(R u29 Z1584 29),Z6961,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2517 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4264 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1112 30),Z5774,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z1888 u104 104),Z7236,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2942⟩,⟨⟨Z344,(R Z4939 u84 84),Z344,Z344⟩,⟨(R u30 Z1314 30),Z6454,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2213 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z548 107),(R (R Z5130 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,(R Z6823 u104 104),Z1430,Z1430⟩,⟨(R u109 Z2325 109),Z7526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3614⟩,⟨⟨(R Z826 u78 78),Z5276,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),Z7013,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),(R Z7754 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3884⟩⟩,⟨⟨⟨Z172,Z4676,Z172,Z172⟩,⟨(R u23 Z1156 23),(R Z6040 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z1967 u54 54),(R (R Z7301 u16 16) u104 104),(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z2985⟩,⟨⟨Z369,(R (R (R Z5057 u14 14) u78 78) u84 84),Z369,Z369⟩,⟨Z1342,Z6717,Z1342,Z1342⟩,⟨(R u107 Z2235 107),(R Z7417 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3237⟩,⟨⟨Z592,(R (R Z5158 u14 14) u78 78),Z592,Z592⟩,⟨(R Z1464 u84 84),Z6886,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2363 109),Z7573,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3680⟩,⟨⟨(R Z932 u84 84),(R Z5379 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7069,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2626,Z2626⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4140 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,Z5485,Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R (R Z7117 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 (R u118 Z2762 118) 120)⟩,⟨⟨(R u65 Z237 65),(R (R Z4763 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1207 23),(R Z6256 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2051,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2051,Z2051⟩,(R u107 Z3035 107)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R Z6772 u16 16),Z1393,Z1393⟩,⟨(R u107 Z2272 107),(R (R Z7467 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3432⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5182 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1572,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1572,Z1572⟩,⟨(R (R Z2486 u104 104) u128 128),Z7640,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4178 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u93 93),Z5666,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1862,(R Z7173 u16 16),Z1862,Z1862⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z299 u78 78),(R (R Z4912 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1301 u93 93),Z6364,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2176,(R Z7359 u16 16),Z2176,Z2176⟩,Z3080⟩,⟨⟨(R Z506 u78 78),(R (R Z5115 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1417,Z6804,Z1417,Z1417⟩,⟨(R u45 Z2311 45),(R Z7506 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3540⟩,⟨⟨Z808,Z5235,Z808,Z808⟩,⟨(R u29 Z1588 29),Z6966,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2524 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4336,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1128 118),Z5802,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u45 Z1898 45),Z7246,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2960⟩,⟨⟨(R Z350 u87 87),Z4960,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1319 30),(R (R Z6492 u64 64) u128 128),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2221 43),Z7401,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5135 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1440,Z6843,Z1440,Z1440⟩,⟨Z2329,Z7543,Z2329,Z2329⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5296,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u30 Z1636 30),(R (R Z7030 u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2578 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨Z180,Z4708,Z180,Z180⟩,⟨(R u23 Z1160 23),(R (R Z6098 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z1991 u104 104),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2989⟩,⟨⟨Z380,(R (R Z5063 u14 14) u78 78),Z380,Z380⟩,⟨Z1353,(R Z6732 u16 16),Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z7424,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3262 u128 128)⟩,⟨⟨Z602,(R (R Z5163 u14 14) u78 78),Z602,Z602⟩,⟨(R u30 (R u29 Z1472 29) 30),(R Z6895 u104 104),(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7583,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3688⟩,⟨⟨(R u23 Z941 23),(R Z5387 u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1731,(R Z7076 u104 104),Z1731,Z1731⟩,⟨(R u120 Z2659 120),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4152 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z5588,Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R (R Z7136 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 (R u118 Z2773 118) 120)⟩,⟨⟨Z263,Z4781,Z263,Z263⟩,⟨Z1218,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1218,Z1218⟩,⟨Z2058,(R (R Z7337 u16 16) u104 104),Z2058,Z2058⟩,(R u107 Z3044 107)⟩,⟨⟨Z459,(R (R (R Z5087 u14 14) u78 78) u84 84),Z459,Z459⟩,⟨Z1398,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1398,Z1398⟩,⟨(R u107 Z2276 107),Z7480,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3437⟩,⟨⟨(R Z747 u16 16),(R (R Z5190 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1576 29),Z6938,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2508 113),Z7647,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4186 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1097 30),Z5690,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1873,(R Z7186 u16 16),Z1873,Z1873⟩,(R u120 Z2873 120)⟩,⟨⟨(R u23 Z310 23),(R (R Z4916 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1306 u93 93),Z6404,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2198,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2198,Z2198⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z511 u78 78),(R (R Z5120 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1421,Z6811,Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R (R Z7511 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3575⟩,⟨⟨Z812,Z5244,Z812,Z812⟩,⟨(R u23 Z1592 23),Z6974,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2532 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4476,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u94 94),Z5972,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1930 109),(R (R Z7271 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2973⟩,⟨⟨Z354,Z4999,Z354,Z354⟩,⟨Z1323,Z6612,Z1323,Z1323⟩,⟨(R u43 Z2225 43),Z7408,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u118 Z3189 118)⟩,⟨⟨Z573,(R (R Z5149 u14 14) u78 78),Z573,Z573⟩,⟨Z1446,Z6858,Z1446,Z1446⟩,⟨(R u45 Z2334 45),(R Z7555 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3652⟩,⟨⟨Z883,(R Z5347 u84 84),Z883,Z883⟩,⟨Z1659,(R Z7055 u16 16),Z1659,Z1659⟩,⟨(R u113 Z2603 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4004⟩⟩,⟨⟨⟨Z189,Z4748,Z189,Z189⟩,⟨(R u23 Z1164 23),Z6132,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2017,(R Z7310 u16 16),Z2017,Z2017⟩,Z2994⟩,⟨⟨Z385,(R (R Z5067 u14 14) u78 78),Z385,Z385⟩,⟨(R Z1358 u94 94),Z6740,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2244 43),Z7431,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3335⟩,⟨⟨Z609,(R (R Z5167 u14 14) u78 78),Z609,Z609⟩,⟨(R u29 Z1492 29),(R Z6901 u16 16),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7594,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3715⟩,⟨⟨(R Z986 u84 84),Z5435,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,Z7090,Z1768,Z1768⟩,(R u120 Z2666 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4162 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,Z5611,Z1008,Z1008⟩,⟨Z1843,(R Z7152 u104 104),Z1843,Z1843⟩,(R u118 Z2780 118)⟩,⟨⟨Z277,Z4873,Z277,Z277⟩,⟨(R u120 Z1243 120),Z6304,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2067,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2067,Z2067⟩,Z3061⟩,⟨⟨(R Z484 u14 14),(R (R Z5093 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1408,Z6788,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z7490,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3463⟩,⟨⟨Z755,(R Z5198 u84 84),Z755,Z755⟩,⟨(R u23 Z1580 23),(R Z6953 u104 104),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2512 113),Z7664,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1103 30),Z5754,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1884 u104 104),(R (R Z7201 u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2924 113)⟩,⟨⟨Z331,(R Z4921 u84 84),Z331,Z331⟩,⟨Z1310,Z6440,Z1310,Z1310⟩,⟨Z2204,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2204,Z2204⟩,Z3105⟩,⟨⟨(R u43 Z531 43),(R (R Z5125 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1426,(R (R Z6817 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u109 Z2321 109),Z7519,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3591⟩,⟨⟨Z822,Z5257,Z822,Z822⟩,⟨Z1617,(R (R Z6981 u64 64) u128 128),Z1617,Z1617⟩,⟨(R u113 Z2552 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3880⟩⟩,⟨⟨⟨Z159,Z4588,Z159,Z159⟩,⟨(R u23 Z1152 23),Z5992,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1956,(R Z7295 u16 16),Z1956,Z1956⟩,Z2979⟩,⟨⟨Z360,Z5040,Z360,Z360⟩,⟨Z1335,(R (R Z6688 u64 64) u128 128),Z1335,Z1335⟩,⟨(R u107 Z2229 107),Z7412,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z5154 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1455,(R (R Z6868 u64 64) u128 128),Z1455,Z1455⟩,⟨(R u109 Z2357 109),Z7568,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3660⟩,⟨⟨Z926,(R Z5360 u84 84),Z926,Z926⟩,⟨(R (R Z1674 u94 94) u128 128),(R (R Z7062 u16 16) u104 104),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2613 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4032⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z4753 u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1172 23),Z6160,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2022,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2022,Z2022⟩,Z2998⟩,⟨⟨Z393,(R (R Z5072 u14 14) u78 78),Z393,Z393⟩,⟨Z1381,Z6754,Z1381,Z1381⟩,⟨(R u43 Z2248 43),Z7442,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3357⟩,⟨⟨Z614,(R (R Z5172 u14 14) u78 78),Z614,Z614⟩,⟨(R u30 (R u29 Z1524 29) 30),(R Z6917 u16 16),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7612 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3722⟩,⟨⟨Z992,Z5442,Z992,Z992⟩,⟨Z1778,Z7097,Z1778,Z1778⟩,(R u118 (R u113 Z2708 113) 118),(R (R Z4124 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4131 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,Z5478,Z997,Z997⟩,⟨Z1784,(R Z7112 u104 104),Z1784,Z1784⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4760 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1203 23),(R Z6248 u16 16),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R Z2047 u104 104),(R Z7327 u16 16),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z403 u104 104),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1388,(R Z6767 u16 16),Z1388,Z1388⟩,⟨(R u107 Z2269 107),(R (R Z7452 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5178 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u30 Z1534 30),(R (R Z6926 u16 16) u104 104),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R Z2483 u104 104),(R (R Z7626 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4170 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5644,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1856,Z7164,Z1856,Z1856⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z295 u78 78),(R (R Z4908 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1267 29),Z6354,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7351 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3076⟩,⟨⟨Z500,(R (R Z5099 u14 14) u78 78),Z500,Z500⟩,⟨Z1413,Z6798,Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z7501,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3496⟩,⟨⟨Z774,(R Z5206 u84 84),Z774,Z774⟩,⟨(R u29 Z1585 29),Z6963,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2518 113),(R Z7673 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4266 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z5776,Z1122,Z1122⟩,⟨(R Z1889 u104 104),(R (R Z7237 u64 64) u128 128),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2946⟩,⟨⟨(R Z347 u87 87),(R Z4940 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1315,Z6456,Z1315,Z1315⟩,⟨(R u43 Z2214 43),Z7398,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z551 107),(R (R Z5131 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1431,Z6824,Z1431,Z1431⟩,⟨(R u109 Z2326 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3616⟩,⟨⟨(R Z827 u78 78),Z5289,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1623 u87 87),(R (R Z7015 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2557 113),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3885⟩⟩,⟨⟨⟨Z174,Z4688,Z174,Z174⟩,⟨(R u23 Z1157 23),Z6044,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u118 Z1979 118),(R Z7302 u16 16),(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z2986⟩,⟨⟨Z372,(R (R Z5058 u14 14) u78 78),Z372,Z372⟩,⟨Z1343,Z6718,Z1343,Z1343⟩,⟨(R u107 Z2236 107),Z7418,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z596,(R (R Z5159 u14 14) u78 78),Z596,Z596⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6888,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7575,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3682⟩,⟨⟨(R Z933 u84 84),(R Z5380 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7070,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,(R (R Z7826 u64 64) u128 128),Z2628,Z2628⟩,(R Z4060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4142 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z5489,Z1001,Z1001⟩,⟨(R u107 Z1818 107),Z7125,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 (R u118 Z2764 118) 120)⟩,⟨⟨(R u65 Z239 65),(R (R Z4765 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1209 23),(R Z6264 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2053,(R Z7332 u16 16),Z2053,Z2053⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z6773 u16 16) u104 104),Z1394,Z1394⟩,⟨(R u107 Z2273 107),(R (R Z7473 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3433⟩,⟨⟨Z724,(R (R Z5184 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1573 29),Z6933,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2505 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4180 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5669,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1863,(R Z7175 u16 16),Z1863,Z1863⟩,(R Z2839 u87 87)⟩,⟨⟨Z300,(R (R Z4913 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1302 u93 93),Z6372,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2177,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2177,Z2177⟩,Z3092⟩,⟨⟨(R Z507 u78 78),(R (R Z5117 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1418,(R (R Z6805 u64 64) u128 128),Z1418,Z1418⟩,⟨(R u45 Z2312 45),Z7507,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3548⟩,⟨⟨Z809,Z5239,Z809,Z809⟩,⟨(R u23 Z1589 23),Z6969,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2525 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4360,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1131 118),Z5854,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u45 Z1905 45),(R (R Z7247 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2962⟩,⟨⟨(R Z351 u87 87),Z4961,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1320 30),Z6540,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2222 43),Z7403,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u107 Z558 107),(R (R Z5136 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1442,(R (R Z6847 u64 64) u128 128),Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5304,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7797 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z182,Z4732,Z182,Z182⟩,⟨(R u23 Z1161 23),(R Z6108 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1997,(R Z7307 u16 16),Z1997,Z1997⟩,Z2990⟩,⟨⟨Z381,(R (R Z5064 u14 14) u78 78),Z381,Z381⟩,⟨(R Z1354 u94 94),Z6733,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2240 107),Z7426,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3263⟩,⟨⟨Z603,(R (R Z5164 u14 14) u78 78),Z603,Z603⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6896,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7585,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3707⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5410 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1742,Z7077,Z1742,Z1742⟩,⟨(R u120 Z2660 120),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4156 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,Z5593,Z1005,Z1005⟩,⟨Z1833,(R Z7146 u104 104),Z1833,Z1833⟩,(R u120 (R u118 Z2774 118) 120)⟩,⟨⟨(R Z268 u14 14),(R Z4796 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1227 u56 56),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2060,(R Z7338 u16 16),Z2060,Z2060⟩,(R u107 Z3045 107)⟩,⟨⟨Z463,(R (R Z5089 u14 14) u78 78),Z463,Z463⟩,⟨Z1399,Z6779,Z1399,Z1399⟩,⟨(R u107 Z2277 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3439⟩,⟨⟨(R Z748 u16 16),(R (R Z5191 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1577 23),(R (R Z6945 u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2509 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4188 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1098,Z5697,Z1098,Z1098⟩,⟨Z1877,Z7191,Z1877,Z1877⟩,(R u120 (R u118 Z2879 118) 120)⟩,⟨⟨(R u23 Z320 23),(R (R Z4918 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1307,Z6412,Z1307,Z1307⟩,⟨Z2201,(R (R Z7377 u16 16) u104 104),Z2201,Z2201⟩,Z3102⟩,⟨⟨Z512,(R (R Z5121 u14 14) u78 78),Z512,Z512⟩,⟨Z1422,(R Z6812 u104 104),Z1422,Z1422⟩,⟨(R u109 Z2316 109),Z7512,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3577⟩,⟨⟨Z813,Z5253,Z813,Z813⟩,⟨Z1604,(R Z6976 u104 104),Z1604,Z1604⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7707,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4568,Z139,Z139⟩,⟨(R u23 Z1149 23),Z5976,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1931 109),Z7276,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2975⟩,⟨⟨Z356,Z5000,Z356,Z356⟩,⟨(R u30 Z1324 30),Z6620,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2226 107),Z7409,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u118 Z3201 118)⟩,⟨⟨Z579,(R (R Z5150 u14 14) u78 78),Z579,Z579⟩,⟨Z1449,Z6860,Z1449,Z1449⟩,⟨(R u45 Z2335 45),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3653⟩,⟨⟨Z894,(R Z5349 u84 84),Z894,Z894⟩,⟨Z1668,(R Z7056 u16 16),Z1668,Z1668⟩,⟨(R u113 Z2604 113),(R Z7803 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4012⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4749,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1167 23),Z6140,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2018,(R (R Z7314 u16 16) u104 104),Z2018,Z2018⟩,Z2995⟩,⟨⟨Z387,(R (R Z5068 u14 14) u78 78),Z387,Z387⟩,⟨(R Z1359 u94 94),(R Z6742 u104 104),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3337⟩,⟨⟨Z611,(R (R Z5169 u14 14) u78 78),Z611,Z611⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6904,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨Z2435,(R (R Z7596 u64 64) u128 128),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R Z988 u87 87),Z5437,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,Z7092,Z1771,Z1771⟩,Z2668,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4164 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,Z5615,Z1009,Z1009⟩,⟨Z1847,Z7153,Z1847,Z1847⟩,(R u118 Z2785 118)⟩,⟨⟨Z285,Z4886,Z285,Z285⟩,⟨(R u120 Z1247 120),Z6312,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7343 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3067⟩,⟨⟨Z488,(R (R Z5094 u14 14) u78 78),Z488,Z488⟩,⟨Z1409,(R (R Z6792 u64 64) u128 128),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z7491,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3464⟩,⟨⟨Z756,(R Z5199 u84 84),Z756,Z756⟩,⟨(R u23 Z1581 23),Z6954,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2513 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1106 30),Z5759,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z1885 u104 104),Z7215,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z333,Z4928,Z333,Z333⟩,⟨Z1311,(R (R Z6446 u64 64) u128 128),Z1311,Z1311⟩,⟨Z2205,(R Z7389 u16 16),Z2205,Z2205⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z5126 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1427,Z6819,Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R (R Z7521 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3601⟩,⟨⟨Z823,Z5268,Z823,Z823⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z6991 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7742 u104 104),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3881⟩⟩,⟨⟨⟨Z160,Z4592,Z160,Z160⟩,⟨(R u23 Z1153 23),Z6000,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1961,(R Z7296 u16 16),Z1961,Z1961⟩,Z2982⟩,⟨⟨Z363,Z5042,Z363,Z363⟩,⟨Z1336,(R (R Z6708 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u107 Z2230 107),Z7413,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z589,(R (R Z5155 u14 14) u78 78),Z589,Z589⟩,⟨Z1458,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1458,Z1458⟩,⟨(R u109 Z2358 109),Z7570,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3671⟩,⟨⟨Z927,(R Z5362 u84 84),Z927,Z927⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z7065 u16 16),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2614 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4048⟩⟩,⟨⟨⟨Z194,(R (R Z4755 u14 14) u78 78),Z194,Z194⟩,⟨(R u23 Z1173 23),(R (R Z6165 u64 64) u128 128),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2041,(R Z7320 u16 16),Z2041,Z2041⟩,Z2999⟩,⟨⟨Z396,(R (R (R Z5073 u14 14) u78 78) u84 84),Z396,Z396⟩,⟨Z1382,Z6762,Z1382,Z1382⟩,⟨(R u43 Z2249 43),(R (R Z7443 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3359⟩,⟨⟨Z615,(R (R Z5173 u14 14) u78 78),Z615,Z615⟩,⟨(R u30 (R u29 Z1526 29) 30),(R Z6919 u16 16),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7613,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z993,Z5451,Z993,Z993⟩,⟨Z1779,(R Z7101 u104 104),Z1779,Z1779⟩,(R u118 (R u113 Z2713 113) 118),(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30291 ok30291)
