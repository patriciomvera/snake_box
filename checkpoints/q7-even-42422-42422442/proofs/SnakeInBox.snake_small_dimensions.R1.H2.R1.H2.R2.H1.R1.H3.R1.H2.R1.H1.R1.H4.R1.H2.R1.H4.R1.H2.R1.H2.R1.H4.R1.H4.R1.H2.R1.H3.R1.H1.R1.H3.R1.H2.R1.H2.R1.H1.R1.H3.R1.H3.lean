import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s32654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002337) (lf 57349) (lf 57349)) (node (lf 12550627475) (lf 13691805772) (lf 12550627475) (lf 12550627475)) (node (lf 17114341567) (lf 9298113868637915480104) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 1153049057351761932) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869320014209030) (lf 3244331) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 9371810759746200797200) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 139651399532616) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 1044931881311469616) (lf 1876163) (lf 1876163))) (node (node (lf 113810124972175) (lf 3228009) (lf 113810124972175) (lf 113810124972175)) (node (lf 1351821) (lf 7822338305145354944536) (lf 1351821) (lf 1351821)) (node (lf 130306960629957) (lf 127557510103144) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 1153049059096592422) (lf 16040943819) (lf 16040943819))) (node (node (lf 83572884127876) (lf 1134996726496591896) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416606375) (lf 1135030259721961500) (lf 12416606375) (lf 12416606375)) (node (lf 134705007206597) (lf 855771899257929736) (lf 134705007206597) (lf 134705007206597)) (lf 2023655))) (node (node (node (lf 1597579) (lf 3293443) (lf 1597579) (lf 1597579)) (node (lf 105014166282383) (lf 1135030259721961539) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 8265060181606887161914) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389402717) (lf 1153022669206519822) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261243017) (lf 3506491) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061833) (lf 711652306021744664) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 9298167932724164952142) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 140751448309840) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175837705) (lf 3424633) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040419495) (lf 756691601501437980) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 140751649685542) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1153019372953288752) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546515) (lf 548892) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 102265185058846) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 6789194527430081380360) (lf 974919) (lf 974919)) (lf 8523833403))) (node (node (node (lf 10000343173) (lf 3457297) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 9297843639466133225488) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 9298059838636526469184) (lf 141300197630113) (lf 141300197630113)) (node (lf 778319) (lf 1153011674492731412) (lf 778319) (lf 778319))) (node (node (lf 11476885643) (lf 3424585) (lf 11476885643) (lf 11476885643)) (node (lf 101716705222793) (lf 7526983234382605828120) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769480) (lf 950352988990685192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449944167) (lf 6789194542823244169252) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559503) (lf 3441023) (lf 114910844559503) (lf 114910844559503)) (node (lf 167130062790696) (lf 1008898681950502940) (lf 167130062790696) (lf 167130062790696)) (node (lf 53331750395977) (lf 950360688390766642) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 1153049059901898802) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 900812289283219496) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 9298086841542593069086) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 9002947931467330224136) (lf 2023575) (lf 2023575)) (lf 1711436585663037532))) (node (node (node (lf 10134560903) (lf 3408159) (lf 10134560903) (lf 10134560903)) (node (lf 11342749829) (lf 7600815242275805528080) (lf 11342749829) (lf 11342749829)) (node (lf 125908377247941) (lf 9371954901322555981888) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345375905) (lf 1153035863748902932) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13758472331) (lf 3408215) (lf 13758472331) (lf 13758472331)) (node (lf 1400971) (lf 7822257240352062128152) (lf 1400971) (lf 1400971)) (node (lf 59928820162629) (lf 116009215361044) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 1153022670682914852) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3422724115) (lf 1144003925214478352) (lf 3422724115) (lf 3422724115)) (node (lf 16308920467) (lf 1008911876090232860) (lf 16308920467) (lf 16308920467)) (node (lf 1008921229322190992) (lf 140753462091886) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139104664461525) (lf 9002947964452679057476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969822190145161576596) (lf 12885426211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16913006778) (lf 7822284270745919422504) (lf 16913006778) (lf 16913006778)) (node (lf 15101272217) (lf 9002749775282748817420) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902398014)))) (node (node (node (node (lf 155655) (lf 141304291885280) (lf 155655) (lf 155655)) (node (lf 10478164980977407000588) (lf 1008922871206674499) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 138549740404776) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 1153002877996924942) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499207) (lf 3211569) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061863) (lf 9298077826646756917264) (lf 31339370061863) (lf 31339370061863)) (node (lf 40136939708425) (lf 116561923440716) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 1098976176351641650) (lf 1892547) (lf 1892547))) (node (node (lf 10671480967) (lf 3195245) (lf 10671480967) (lf 10671480967)) (node (lf 1062946280492531852) (lf 113259898847256) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707800064226900869260) (lf 134155385176180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792429645) (lf 6789203553321033809962) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 116558232961156) (lf 102265520603164) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819308695) (lf 1144052852273938460) (lf 12819308695) (lf 12819308695)) (node (lf 9003002018649834406084) (lf 140748226887688) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693418338862825528))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104910) (lf 16912769148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559295) (lf 9298086856935755857978) (lf 17248559295) (lf 17248559295)) (node (lf 6241820701) (lf 1153052356020912142) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 900803493189877784) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 123159530176596) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 140753461575790) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819161231) (lf 918821190502694940) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 950360687853895722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 1153029268558086192) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237127) (lf 139651063988252) (lf 1237127) (lf 1237127)) (node (lf 3825541145) (lf 7527136360068471586846) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 7674647250169005228040) (lf 1777875) (lf 1777875)) (lf 16980598971))) (node (node (node (lf 11074117765) (lf 3408153) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453079184) (lf 837748699420655632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630403) (lf 9298077853035035983936) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 6789203541226405904404) (lf 1827023) (lf 1827023))) (node (node (lf 15944059559947) (lf 3359055) (lf 15944059559947) (lf 15944059559947)) (node (lf 6789194545579406164104) (lf 9297870665461944008728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996939) (lf 140751649439752) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 6789203550022498926628) (lf 16577798375) (lf 16577798375))) (node (node (lf 114909770817677) (lf 139651063988259) (lf 114909770817677) (lf 114909770817677)) (node (lf 1581233) (lf 864793387331960860) (lf 1581233) (lf 1581233)) (node (lf 114912858317001) (lf 140752455090226) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 1153025970560024632) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 864793393975787578) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325099) (lf 123155906297886) (lf 12819325099) (lf 12819325099)) (node (lf 729173) (lf 720654015100207116) (lf 729173) (lf 729173)) (lf 141304224719085))) (node (node (node (lf 13355835527) (lf 3522847) (lf 13355835527) (lf 13355835527)) (node (lf 1324114368224616482) (lf 7084387473004291375120) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 7822338331541218279556) (lf 112163608428616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 792723705108496420) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13758472325) (lf 3318163) (lf 13758472325) (lf 13758472325)) (node (lf 11879669925) (lf 9371783742546483036184) (lf 11879669925) (lf 11879669925)) (node (lf 100344827939109294114947140) (lf 1098994317488193556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542568) (lf 1153035864822644772) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 12013723795) (lf 12013723795)) (node (lf 7852204083) (lf 13422362652) (lf 7852204083) (lf 7852204083)) (node (lf 1745107) (lf 6789032397843495747592) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 1153049061915164752) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 9371810772940340330536) (lf 69823350956063) (lf 69823350956063)) (node (lf 761939) (lf 6789194529629104635916) (lf 761939) (lf 761939)) (lf 141304358985975)))) (node (node (node (node (lf 1138821) (lf 141304291655872) (lf 1138821) (lf 1138821)) (node (lf 1279072873654419468) (lf 14227767363) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564831) (lf 8265006138411358617658) (lf 1564831) (lf 1564831)) (node (lf 1728667) (lf 140748226936846) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3195187) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 9371873810140984098832) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 9298167931624653324364) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1098979474886524984) (lf 1990819) (lf 1990819))) (node (node (lf 7600770206283894702214) (lf 3162479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819243175) (lf 116558433779736) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 950352990869733412) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590604) (lf 1153022671085568042) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2080579607) (lf 112163272884252) (lf 2080579607) (lf 2080579607)) (node (lf 12819259559) (lf 8264898036627138740254) (lf 12819259559) (lf 12819259559)) (node (lf 9003002017000365523092) (lf 7674584199774221926408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693417238545760312))) (node (node (node (lf 4630585349) (lf 3178765) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 1144052852273938467) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526433) (lf 9371900854828492554298) (lf 12953526433) (lf 12953526433)) (node (lf 15101305045) (lf 855771900063236116) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885787659) (lf 3506497) (lf 2885787659) (lf 2885787659)) (node (lf 97318121824393) (lf 1008889885857382424) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668971721) (lf 139652204838996) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 6789149506826970382372) (lf 15638241445) (lf 15638241445))) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780697633505422) (lf 10603446300) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092016033906830) (lf 1044951123436044330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 1153055656837546032) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330428896601853558792) (lf 1008895937332641822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 9298023791147809767454) (lf 4362543129) (lf 4362543129)) (node (lf 1777815) (lf 9002839845076273135624) (lf 1777815) (lf 1777815)) (lf 16846315707))) (node (node (node (lf 13221798021) (lf 3522841) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 9663905808) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 9298086860234290741312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 7674674278363839266836) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887580933094851559428) (lf 3539279) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8560118009301034107016) (lf 7527028270378879615000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772262603) (lf 950352989259120652) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8560090981101837107236) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844690577) (lf 900827137522073616) (lf 114910844690577) (lf 114910844690577)) (node (lf 12953460905) (lf 1008908577555300380) (lf 12953460905) (lf 12953460905)) (node (lf 123709085573265) (lf 140752455188542) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566579) (lf 1153049060304551992) (lf 8389566579) (lf 8389566579))) (node (node (lf 119307280490633) (lf 12483584058) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824091) (lf 139648580960286) (lf 12550824091) (lf 12550824091)) (node (lf 6510288921) (lf 828750301762093068) (lf 6510288921) (lf 6510288921)) (lf 16980549869))) (node (node (node (lf 40134925950981) (lf 3309861) (lf 40134925950981) (lf 40134925950981)) (node (lf 1384615) (lf 9297996761853464100880) (lf 1384615) (lf 1384615)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 827459) (lf 1044925284241702948) (lf 827459) (lf 827459))) (node (node (lf 9961376916589078724614) (lf 3490145) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1400973) (lf 105563317338136) (lf 1400973) (lf 1400973)) (node (lf 114912724082829) (lf 116009618112550) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108407095464) (lf 1153055656032239652) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1946329107) (lf 900827138058944536) (lf 1946329107) (lf 1946329107)) (node (lf 3825508373) (lf 1135019264605519900) (lf 3825508373) (lf 3825508373)) (node (lf 1744981) (lf 6051171642093026263048) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 1153051262549065832) (lf 974963) (lf 974963))) (node (node (lf 3959660571) (lf 1008916280780783688) (lf 3959660571) (lf 3959660571)) (node (lf 1432213954964701214) (lf 8265060171711282511912) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1007699) (lf 9002812825677532119052) (lf 1007699) (lf 1007699)) (lf 141304358887615)))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 1144030866671910996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8265042167208377647162) (lf 1581121) (lf 1581121)) (node (lf 9224371956932425629850) (lf 1153014972625010702) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110512261111941) (lf 3506485) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128485) (lf 9371954874934276915216) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 9372081008709192351820) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852597349) (lf 140750240350270) (lf 7852597349) (lf 7852597349))) (node (node (lf 44531361898509) (lf 3482023) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040583345) (lf 9371954879332323426328) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 1098994318561935396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726093) (lf 1153051258388316202) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268893331) (lf 123156241842204) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974287270038) (lf 7084387480700872769566) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 974937) (lf 7674593206973476683784) (lf 974937) (lf 974937)) (lf 8389615723))) (node (node (node (lf 2483200005) (lf 3326221) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 5829855753602429288464) (lf 123708011454623) (lf 123708011454623)) (node (lf 17248559265) (lf 138550948364346) (lf 17248559265) (lf 17248559265)) (node (lf 16980353237) (lf 6567779561946705330196) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624254603) (lf 3227973) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 6198817661073102192664) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 9372081019704308629600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 6789167521225479897124) (lf 16443547845) (lf 16443547845))) (node (node (lf 97316511015049) (lf 3539325) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071961176731336846) (lf 864783491727163420) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523155985) (lf 140751649718314) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 9002866889763781591090) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573028832560988168) (lf 1144001175226966046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416524441) (lf 8265060166213724373022) (lf 12416524441) (lf 12416524441)) (node (lf 1827015) (lf 7674728314962298044424) (lf 1827015) (lf 1827015)) (lf 14020088513050675347548))) (node (node (node (lf 2617319431) (lf 3473693) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 9298113881832055013440) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474209) (lf 9002893894868871446548) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9887797112474035109892) (lf 3473749) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1342130965958639626) (lf 7084387477402337886232) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8634004080183119200394) (lf 140751649472524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1153019372147982372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252850316) (lf 13087408144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 900825483422728220) (lf 3959840787) (lf 3959840787)) (node (lf 123709085524113) (lf 140753059438696) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 1153035866567475262) (lf 958549) (lf 958549))) (node (node (lf 119309428072601) (lf 1008911876090232867) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581243) (lf 8264979106917989695528) (lf 1581243) (lf 1581243)) (node (lf 15101272277) (lf 140748226920460) (lf 15101272277) (lf 15101272277)) (lf 2089087))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368199) (lf 7600923328666862616592) (lf 1368199) (lf 1368199)) (node (lf 13893181639) (lf 123158724870216) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 140748629737510) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365063) (lf 3228003) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906250917) (lf 109961363914776) (lf 15906250917) (lf 15906250917)) (node (lf 130306155323589) (lf 116010423418930) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1153018272770555942) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946329093) (lf 1008895936929988632) (lf 1946329093) (lf 1946329093)) (node (lf 1387172460663029796) (lf 14227767324) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 102762974726248130400632852) (lf 9002677715489687502856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783987)) (node (node (lf 3959644171) (lf 1135017065582231587) (lf 3959644171) (lf 3959644171)) (node (lf 1581247) (lf 113260972589096) (lf 1581247) (lf 1581247)) (node (lf 1007643) (lf 1153022669072302092) (lf 1007643) (lf 1007643)) (lf 9445881521099733975230))))) (node (node (node (node (node (lf 90117) (lf 141304359002305) (lf 90117) (lf 90117)) (node (lf 12550627467) (lf 1135019269370642508) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117023) (lf 123156577386536) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1153051256375050252) (lf 2056413) (lf 2056413))) (node (node (lf 79791760605869320014209028) (lf 3309867) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876131) (lf 1098975076840013872) (lf 1876131) (lf 1876131))) (node (node (lf 13892722831) (lf 3309929) (lf 13892722831) (lf 13892722831)) (node (lf 1941669) (lf 112160387203096) (lf 1941669) (lf 1941669)) (node (lf 130305886822541) (lf 127558315409512) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 1153051258119880742) (lf 15772246187) (lf 15772246187))) (node (node (lf 954846693886673028) (lf 1135014318682636312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416606359) (lf 1144037459110920220) (lf 12416606359) (lf 12416606359)) (node (lf 121510330671253) (lf 936836692550746120) (lf 121510330671253) (lf 121510330671253)) (lf 7852597337))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 105014032031887) (lf 1135030264486920288) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926222979120) (lf 112162668904506) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321693) (lf 1153035863346249742) (lf 6510321693) (lf 6510321693))) (node (node (lf 6198790635083801870468) (lf 3211583) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 756688302966538264) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035271) (lf 9371954909019137376334) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1099005863165591656) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3449251) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819193999) (lf 837756396002066460) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717255) (lf 140752454991910) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930598604) (lf 8560118009296671146032) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1237139) (lf 1597468) (lf 1237139) (lf 1237139)) (node (lf 4362543145) (lf 9297996769550045495326) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 7674638242969750470664) (lf 581655) (lf 581655)) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3490065) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745617040) (lf 9371630615761105649680) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9445602264933327044768) (lf 7822338327135587500096) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1040479) (lf 1153012774004375572) (lf 1040479) (lf 1040479))) (node (node (lf 13624500363) (lf 3457353) (lf 13624500363) (lf 13624500363)) (node (lf 128105521225897) (lf 7822131139562495524888) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443753096) (lf 950373879711924232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 8560081973902582349860) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417976457) (lf 3473791) (lf 88520417976457) (lf 88520417976457)) (node (lf 167129056083984) (lf 11274616860) (lf 167129056083984) (lf 167129056083984)) (node (lf 44535388905489) (lf 950367285460631602) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846332147) (lf 9003074055346641010738) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954929289) (lf 11274616867) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751532957909018) (lf 116558836432926) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076798002143725928598) (lf 1153035862943596552) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17249050875))) (node (node (node (lf 11208302727) (lf 3440927) (lf 11208302727) (lf 11208302727)) (node (lf 15369314469) (lf 8264898028930557345808) (lf 15369314469) (lf 15369314469)) (node (lf 117111747289221) (lf 138551351017536) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191888) (lf 1153049057888632852) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9731940485) (lf 3424599) (lf 9731940485) (lf 9731940485)) (node (lf 1925291) (lf 8264979098121896673304) (lf 1925291) (lf 1925291)) (node (lf 44535388872717) (lf 950352989795991572) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 1153025969217847332) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 1143993478645571600) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 12885426204) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008921229322158224) (lf 140753864646772) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1135041812513980628) (lf 1153035866970128452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822186296669536392) (lf 12886237248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 8265006128515753967656) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1153011673955860492) (lf 14564270233) (lf 14564270233)) (lf 14093884496544365527102)))) (node (node (node (node (lf 155659) (lf 141304291885248) (lf 155659) (lf 155659)) (node (lf 1279072873654468628) (lf 1008922877850550356) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12819325087) (lf 139649252048936) (lf 12819325087) (lf 12819325087)) (node (lf 1826971) (lf 792721504877281294) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325703) (lf 3244337) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663433) (lf 9371864802941729341456) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 9298113888429124780108) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 140749435043890) (lf 1990891) (lf 1990891))) (node (node (lf 113810124955783) (lf 3244397) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879669927) (lf 9298086838244058185752) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898132620) (lf 17181179987) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441399517284) (lf 9002812842170206535722) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 116558434312324) (lf 107214866432028) (lf 116558434312324) (lf 116558434312324)) (node (lf 16577454265) (lf 6862945487022662680606) (lf 16577454265) (lf 16577454265)) (node (lf 8117540287063797563540) (lf 6125057697579801018376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693418338862694456))) (node (node (node (lf 872488965) (lf 3178761) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 16913031292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197744825) (lf 8265096210403906191418) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389369933) (lf 738678309751390228) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 918817891967795224) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 9298167936022699835476) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 140753864228980) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583335) (lf 927828389891653660) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 950363986388828202) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740300103782) (lf 1153035865627951152) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1253401) (lf 864780749256523806) (lf 1253401) (lf 1253401)) (node (lf 466985) (lf 7822284265248361283614) (lf 466985) (lf 466985)) (node (lf 1827033) (lf 9002812823478508863496) (lf 1827033) (lf 1827033)) (lf 17114816755))) (node (node (node (lf 13221601413) (lf 3424537) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 864770297587531792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1663171) (lf 9371864829330008408128) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 7674647256766074994708) (lf 2089183) (lf 2089183))) (node (node (lf 42333143932939) (lf 3408207) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118009301034123428) (lf 9371657641756916432920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7181295691) (lf 140752454746120) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 7010564478907416199204) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773257) (lf 878285499884830736) (lf 97317584773257) (lf 97317584773257)) (node (lf 1450129) (lf 918836583665713180) (lf 1450129) (lf 1450129)) (node (lf 123709085573325) (lf 1098994319904112696) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 1153029269094957112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715631349909) (lf 900827140340645946) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325083) (lf 9298167906335885885470) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 7674512144379207122956) (lf 5973385241) (lf 5973385241)) (lf 17249050869))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 10847144904496058220550) (lf 7600896307069098344464) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397715736690848) (lf 801730904363253796) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 918813498284261508) (lf 3375457) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450155) (lf 7527136356769936703512) (lf 1450155) (lf 1450155)) (node (lf 100344237589254090412032012) (lf 140751649538068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 1153049058962374692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 12013756563) (lf 12013756563)) (node (lf 3422855189) (lf 1144024264971190300) (lf 3422855189) (lf 3422855189)) (node (lf 1728707) (lf 7674476113383164837896) (lf 1728707) (lf 1728707)) (node (lf 1135041812513980628) (lf 1153051260938453072) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080612379) (lf 1135014321366990912) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 7527172394363048755240) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 1153018271025725452) (lf 761931) (lf 761931)) (lf 141304358985967)))) (node (node (node (node (lf 1204357) (lf 141304157438144) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 2089151) (lf 105565599039546) (lf 2089151) (lf 2089151)) (node (lf 2056395) (lf 6567779558648170446862) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454789) (lf 3227955) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 116557896908816) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 9371954907919625748556) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 140749837697080) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (node (lf 11879637135) (lf 9298113859841822457880) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 950357388916310052) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639378441399468108) (lf 1153029268155433002) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 1677910023) (lf 116553869975580) (lf 1677910023) (lf 1677910023)) (node (lf 16577355943) (lf 92369580261406) (lf 16577355943) (lf 16577355943)) (node (lf 729171) (lf 8560027915313891016712) (lf 729171) (lf 729171)) (lf 2056315))) (node (node (node (lf 1409392645) (lf 3195149) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 1144052852273938499) (lf 123705863954585) (lf 123705863954585)) (node (lf 17248559289) (lf 123157785346106) (lf 17248559289) (lf 17248559289)) (node (lf 15101305037) (lf 936836693356052500) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885804043) (lf 3522881) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289447) (lf 10200776728) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013001) (lf 9372081013107238862932) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 8560036937906308562980) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992845) (lf 3416479) (lf 88520417992845) (lf 88520417992845)) (node (lf 1071961176731369638) (lf 1134993975837704220) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1712209) (lf 1062965521945559082) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 7674674294856513683506) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330573011789929414664) (lf 10940039198) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825541145) (lf 9371810767442782191646) (lf 3825541145) (lf 3825541145)) (node (lf 1728711) (lf 1153022668803866632) (lf 1728711) (lf 1728711)) (lf 16846250171))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 1134986279256293392) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 9371873836529263165504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 9002839851673342902292) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8264898033328603856920) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 950357387305697292) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 8707664933691781955620) (lf 16040911015) (lf 16040911015))) (node (node (lf 6493974569610265067656) (lf 918841536031588368) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879653521) (lf 12482723868) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556937) (lf 1098994320709419076) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566549) (lf 1153051259327840312) (lf 8389566549) (lf 8389566549))) (node (node (lf 119309428007061) (lf 13087752250) (lf 119309428007061) (lf 119309428007061)) (node (lf 16845856947) (lf 9372080983420424912926) (lf 16845856947) (lf 16845856947)) (node (lf 729161) (lf 855771899526365196) (lf 729161) (lf 729161)) (lf 16980549853))) (node (node (node (lf 22541666230281) (lf 3326245) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766215) (lf 9371783738148436525072) (lf 11342766215) (lf 11342766215)) (node (lf 5302198343) (lf 116561655005256) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 1098968479770247204) (lf 876647) (lf 876647))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1941675) (lf 9298023787849274884120) (lf 1941675) (lf 1941675)) (node (lf 130305886871749) (lf 122606687879206) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1153014974235623462) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946361877) (lf 918841536568459288) (lf 1946361877) (lf 1946361877)) (node (lf 7852204069) (lf 1144026463994478620) (lf 7852204069) (lf 7852204069)) (node (lf 64327135043605) (lf 6567680476157833232392) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040503) (lf 1153055660595642472) (lf 1040503) (lf 1040503))) (node (node (lf 2080595987) (lf 13422362659) (lf 2080595987) (lf 2080595987)) (node (lf 12953575611) (lf 112161460944936) (lf 12953575611) (lf 12953575611)) (node (lf 679963) (lf 1153019370537369612) (lf 679963) (lf 679963)) (lf 140204578889967)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 109963645616186) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810525) (lf 1153018271159943182) (lf 1810525) (lf 1810525))) (node (node (lf 92919001391241) (lf 3522869) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 116562057658446) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 140750643003460) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854089) (lf 3252619) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468623) (lf 138548666662936) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929432590) (lf 140751649669156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 1153055656434892842) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671562903) (lf 123158389325852) (lf 10671562903) (lf 10671562903)) (node (lf 1107986675349635222) (lf 7527109338470707314718) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 729111) (lf 8560036922513145774088) (lf 729111) (lf 729111)) (lf 8389615675))) (node (node (node (lf 4630683653) (lf 3293455) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 6862873421732043227152) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 139650460008506) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353229) (lf 6789140490831622602772) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403045515) (lf 3293509) (lf 10403045515) (lf 10403045515)) (node (lf 101716168319113) (lf 6862900447727854010392) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 139654889193596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 9002776810074652622884) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059465) (lf 3359103) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 900812289282998300) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 140752455024682) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 1153025970157371442) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028832560971784) (lf 837761900606865448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288604825) (lf 112160789856286) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826967) (lf 8560226073697495678984) (lf 1826967) (lf 1826967)) (lf 1711436586065756268))) (node (node (node (lf 4764803079) (lf 3490077) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 7526983229984559317008) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 9371900858127027437632) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345441489) (lf 1153029266679037972) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9887797112474236461060) (lf 3490133) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10994736881380117200906) (lf 7379535382582227583000) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 140746884374540) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7674674287159932289060) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850312) (lf 1134996725959720976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11289920815357025861650) (lf 918839882200645660) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322191048) (lf 1099008065611399276) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566565) (lf 1153049060707205182) (lf 8389566565) (lf 8389566565))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980123835) (lf 102265856147496) (lf 16980123835) (lf 16980123835)) (node (lf 14564368585) (lf 6567779557548658819084) (lf 14564368585) (lf 14564368585)) (lf 69827243663423))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1892519) (lf 8265006115321614434320) (lf 1892519) (lf 1892519)) (node (lf 15503794375) (lf 9298167929425630068808) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 140748898172970) (lf 1892581) (lf 1892581))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 1450125) (lf 9298059816646293913624) (lf 1450125) (lf 1450125)) (node (lf 114912724033677) (lf 116010826072120) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 8560118003799113007142) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704491029) (lf 1008913529116033048) (lf 5704491029) (lf 5704491029)) (node (lf 1387172460663029780) (lf 1135023662652096540) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 102762974708232082422267924) (lf 1153002877594271752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023667)) (node (node (lf 10671579283) (lf 1135017065582231619) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 9371873823335123632168) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825608356753915930) (lf 1153025967607234572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099197104318))))) (node (node (node (node (node (lf 155653) (lf 141304358772929) (lf 155653) (lf 155653)) (node (lf 837756402512576650) (lf 13826023502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564859) (lf 9298167911833444024360) (lf 1564859) (lf 1564859)) (node (lf 1810587) (lf 1153052355886694412) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432583) (lf 3326251) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 9298059812248247402512) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 113263388508236) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 140749300826160) (lf 1925351) (lf 1925351))) (node (node (lf 10671480971) (lf 3342697) (lf 10671480971) (lf 10671480971)) (node (lf 15906152589) (lf 9298077831044803428376) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132676) (lf 129756533358700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1153055656166457382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 116558434312338) (lf 1143997876692082712) (lf 116558434312338) (lf 116558434312338)) (node (lf 16577405107) (lf 16912449564) (lf 16577405107) (lf 16577405107)) (node (lf 134705007206549) (lf 1044923083607834632) (lf 134705007206549) (lf 134705007206549)) (lf 7852597305))) (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 1144037461594194016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575609) (lf 8265069188806141919290) (lf 12953575609) (lf 12953575609)) (node (lf 6241820749) (lf 1153049057485979662) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3244351) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 837753097467166744) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 138552290541646) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 140753058922600) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3473785) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040583339) (lf 864777994168942620) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717199) (lf 950356289807319082) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 9002839867066505691184) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 138551552344092) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 9371783745845017919518) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 8560081958509419560968) (lf 974871) (lf 974871)) (lf 16980599027))) (node (node (node (lf 13221568645) (lf 3522833) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821472912) (lf 711647907975233552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 778271) (lf 1153014973027663892) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104984289417) (lf 8264852997332330070040) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 1004417075240370184) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 9002803831672416895012) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 167130062790672) (lf 1134999473395925020) (lf 167130062790672) (lf 167130062790672)) (node (lf 53331750395921) (lf 1062965522482430002) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 1153052358436831282) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349911) (lf 11274838056) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104751532957843482) (lf 9298113863140357341214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777753) (lf 1153049057083326472) (lf 1777753) (lf 1777753)) (lf 16980599029))) (node (node (node (lf 13355786375) (lf 3473695) (lf 13355786375) (lf 13355786375)) (node (lf 1026913085091496068) (lf 92368640737296) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125908377182341) (lf 139650862661696) (lf 125908377182341) (lf 125908377182341)) (node (lf 8302034753247350751392) (lf 1153051256911921172) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112709673787525) (lf 3359067) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550758539) (lf 102264782405656) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162573) (lf 950367283447365652) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 1153029267752779812) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 1144021517400522768) (lf 10403094675) (lf 10403094675)) (node (lf 3825623077) (lf 1135012667535654940) (lf 3825623077) (lf 3825623077)) (node (lf 1008921229187940496) (lf 140753864745076) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 138554908754148) (lf 1153051260133146692) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7969822190145161576584) (lf 12885450816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244511) (lf 105564391079976) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008925627771322520) (lf 1153012773467504652) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 14093884494345342271550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124213952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 14227767331) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 828750301896310798) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370119) (lf 3326257) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128487) (lf 113259361976336) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 9371900864724097204300) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 855785095008075832) (lf 1925283) (lf 1925283))) (node (node (lf 13892706439) (lf 3309933) (lf 13892706439) (lf 13892706439)) (node (lf 12819243179) (lf 9371873814539030609944) (lf 12819243179) (lf 12819243179)) (node (lf 8707854107422429315212) (lf 17181597856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194860933196) (lf 1153019372550635562) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1237015) (lf 105564055535644) (lf 1237015) (lf 1237015)) (node (lf 12416508055) (lf 7084306415907579953182) (lf 12416508055) (lf 12416508055)) (node (lf 9003002018649834406036) (lf 6493992579054663139336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872483031964266987576))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 17046986878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 116560715481146) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241755165) (lf 801728704534691860) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 927825091356753944) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 9371954912317672259668) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 6494001601647080685604) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3219847) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040386703) (lf 954849988058529820) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 950367284923760682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648378493627318350) (lf 1153049059767681072) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 31337759301653) (lf 954849988058570782) (lf 31337759301653) (lf 31337759301653)) (node (lf 466969) (lf 8265006123018195828766) (lf 466969) (lf 466969)) (node (lf 1777863) (lf 1153019370268934152) (lf 1777863) (lf 1777863)) (lf 17114816747))) (node (node (node (lf 11074183301) (lf 3473689) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453030032) (lf 918813493921284112) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 8265069192104676802624) (lf 1613893) (lf 1613893)) (node (lf 1826975) (lf 9002812830075578630164) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559941) (lf 3440975) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560081976655523119240) (lf 6862945483724127797272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302214667) (lf 950340894631034892) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 7231925407792333471780) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817673) (lf 107212047613968) (lf 114909770817673) (lf 114909770817673)) (node (lf 12953460905) (lf 927843783054671900) (lf 12953460905) (lf 12953460905)) (node (lf 114912858316945) (lf 140751649833016) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 9002947957855609290808) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394325) (lf 1008908582051905594) (lf 119307817394325) (lf 119307817394325)) (node (lf 16845889723) (lf 9371954882630858309662) (lf 16845889723) (lf 16845889723)) (node (lf 6510288969) (lf 1153002877862707212) (lf 6510288969) (lf 6510288969)) (lf 17249050861))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 8264979093723850162192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 113263120072776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 828752502127525924) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 15906250923) (lf 7822284261949826400280) (lf 15906250923) (lf 15906250923)) (node (lf 114912724082885) (lf 140752454844436) (lf 114912724082885) (lf 114912724082885)) (node (lf 1049465172316979368) (lf 1153051257985663012) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852154917) (lf 1008918473160097820) (lf 7852154917) (lf 7852154917)) (node (lf 1990867) (lf 5460875831733246869512) (lf 1990867) (lf 1990867)) (node (lf 138554908639444) (lf 1153052360450097232) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1946378259) (lf 1144019869408149568) (lf 1946378259) (lf 1946378259)) (node (lf 1432179870104240158) (lf 109962437656616) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1007709) (lf 6789203536828359393292) (lf 1007709) (lf 1007709)) (lf 141304358985919)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 1135023667417153620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 9298023806540972556346) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 1153011674090078222) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061861) (lf 123154966773776) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 138552156323916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 1044939577892864062) (lf 1876069) (lf 1876069))) (node (node (lf 9346855575561) (lf 3244399) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040468647) (lf 123155503644696) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 1004400584444756004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 1153035865225297962) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080563219) (lf 116553870237724) (lf 2080563219) (lf 2080563219)) (node (lf 855785096216887446) (lf 9297915704756752678942) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 778329) (lf 1153011673687425032) (lf 778329) (lf 778329)) (lf 8523849851))) (node (node (node (lf 2483134469) (lf 3244301) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910161) (lf 1144052856904466556) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460897) (lf 9298167921729048674362) (lf 12953460897) (lf 12953460897)) (node (lf 16980386013) (lf 1098966279941685268) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335497) (lf 1134990677302804504) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 138553498501216) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 1153012775078117412) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059469) (lf 3441021) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071953479747289230) (lf 1144001175226662940) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523156041) (lf 1071972721200316458) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 9002839868166017318962) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573028832560988180) (lf 13087522846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526441) (lf 109961766567966) (lf 12953526441) (lf 12953526441)) (node (lf 2023635) (lf 7674701293364533772296) (lf 2023635) (lf 2023635)) (lf 9372081034555501134010))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 1143993478645252112) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 8265096213702441074752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 1153022669609173012) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887797105876965343236) (lf 3391829) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1342104577679573002) (lf 92369177608216) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15772278987) (lf 1098994316951322636) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 8781451909986754379812) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674566190327676371080) (lf 1008913528579162128) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106114751733905) (lf 1135009369000722460) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724066449) (lf 140750642372676) (lf 114912724066449) (lf 114912724066449)) (node (lf 1024117) (lf 1153052358839484472) (lf 1024117) (lf 1024117))) (node (node (lf 101715631349897) (lf 900825489529700416) (lf 101715631349897) (lf 101715631349897)) (node (lf 102816351084699) (lf 7084387486198430908456) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 1044923083876270092) (lf 5973286937) (lf 5973286937)) (lf 16980484317))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766215) (lf 7379562399781945344016) (lf 11342766215) (lf 11342766215)) (node (lf 4899528711) (lf 9298113886230101524552) (lf 4899528711) (lf 4899528711)) (node (lf 942183) (lf 140748495519780) (lf 942183) (lf 942183))) (node (node (lf 87420906365067) (lf 3539297) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450149) (lf 7600959361861928157208) (lf 1450149) (lf 1450149)) (node (lf 112713566560397) (lf 116009886548010) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 6789194543922755797030) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190542357) (lf 954852741401444376) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852204053) (lf 13825064988) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632900) (lf 7674485120582419595272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974951) (lf 1153055660864077932) (lf 974951) (lf 974951))) (node (node (lf 2080595979) (lf 13422362691) (lf 2080595979) (lf 2080595979)) (node (lf 106115691405471) (lf 9298077839840896450600) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 7674674273965792755724) (lf 1007691) (lf 1007691)) (lf 140204578824383)))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 88521357615247) (lf 15033983072) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028280) (lf 9298059835337991585850) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321749) (lf 9002812826777043746830) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 139647641436176) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 9298113889528636407886) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 1044949473497514064) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898505) (lf 3375481) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819194023) (lf 139648178307096) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644899552838074382) (lf 140752454975524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484325) (lf 6789203556619568693296) (lf 16980484325) (lf 16980484325))) (node (node (lf 10268893319) (lf 286748) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974287171734) (lf 7600896314765679738910) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 680007) (lf 1153012773199069192) (lf 680007) (lf 680007)) (lf 8523833459))) (node (node (node (lf 4630814725) (lf 3326223) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 7084234350616960499728) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695665) (lf 7527172407557188288576) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135030266232471756) (lf 7674584206371291693076) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 11476787339) (lf 3342661) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160357) (lf 7084261376612771282968) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 116009215262728) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1153014974101405732) (lf 15369543845) (lf 15369543845))) (node (node (lf 97317584773263) (lf 3383707) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416572945) (lf 918826688060915740) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523123217) (lf 140751649767472) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 9002947954557074407474) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520954929301) (lf 878304193193394216) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565532782744) (lf 9298077834343338311710) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023623) (lf 8707800026287440527368) (lf 2023623) (lf 2023623)) (lf 1711436586065756252))) (node (node (node (lf 2617368583) (lf 3522845) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 8264852992934283558928) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709622460577) (lf 8560226080294565445652) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731940491) (lf 3539285) (lf 9731940491) (lf 9731940491)) (node (lf 10994736881380117200906) (lf 7527109335172172431384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 42336231399437) (lf 140752454778892) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047258185) (lf 8560118002699601379364) (lf 7047258185) (lf 7047258185))) (node (node (lf 7674638256168252833928) (lf 1135014318145765392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 927847081589604380) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 140753327874156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566549) (lf 1153051259730493502) (lf 8389566549) (lf 8389566549))) (node (node (lf 6789122479188201341064) (lf 1008911876090257472) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2072763) (lf 9297996775047603634216) (lf 2072763) (lf 2072763)) (node (lf 14564368537) (lf 6789140486433576091660) (lf 14564368537) (lf 14564368537)) (lf 69826975227967))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503515783) (lf 105562780467216) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 9371954905720602493000) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 828759099197292592) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431687) (lf 3342691) (lf 113809185431687) (lf 113809185431687)) (node (lf 1941681) (lf 9371846792941266337816) (lf 1941681) (lf 1941681)) (node (lf 130306960662733) (lf 107762877620292) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 1153022670817132582) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460662915092) (lf 1144030862041055260) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 134704738771141) (lf 792721504474628104) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975)) (node (node (lf 10671579275) (lf 954875284275494988) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 8265096200508301541416) (lf 17114341567) (lf 17114341567)) (node (lf 1827037) (lf 1153029266142167052) (lf 1827037) (lf 1827037)) (lf 9445881518900173848766))))) (node (node (node (node (node (lf 90119) (lf 141304224555201) (lf 90119) (lf 90119)) (node (lf 1279038238836817932) (lf 1008922871206674467) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 1153055654421626892) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454791) (lf 3178801) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 112159850332176) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 9298086866831360507980) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 828760198708920370) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955787) (lf 3178861) (lf 113810124955787) (lf 113810124955787)) (node (lf 1941645) (lf 9371864807339775852568) (lf 1941645) (lf 1941645)) (node (lf 8117504253868195217548) (lf 134154579869812) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1153018273038991402) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819308711) (lf 17046683676) (lf 12819308711) (lf 12819308711)) (node (lf 134704470204565) (lf 1098966279136378888) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338862825560))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 1144037463741677664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575585) (lf 113262180548666) (lf 12953575585) (lf 12953575585)) (node (lf 8389369941) (lf 1153051256509267982) (lf 8389369941) (lf 8389369941))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 864774695634042904) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 139651802185806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 140753327358060) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3506553) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040419471) (lf 900806791724777500) (lf 16040419471) (lf 16040419471)) (node (lf 131405532684431) (lf 950357389318963242) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 1153022671488221232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302679) (lf 139646432993308) (lf 1302679) (lf 1302679)) (node (lf 532537) (lf 7379562407478526738462) (lf 532537) (lf 532537)) (node (lf 103367511432038938879508502) (lf 1153018270757289992) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599019))) (node (node (node (lf 10000375941) (lf 3375385) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079192) (lf 756683904920027152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 112163071557696) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1153018271562596372) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 128105521160329) (lf 86871619387416) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 1098994316682887176) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 1153018272636338212) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697043081) (lf 3539327) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450153) (lf 1144006672784883740) (lf 1450153) (lf 1450153)) (node (lf 53331750363153) (lf 1098994319501459506) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1153055656971763762) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 1134999476013858856) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325107) (lf 9371900839435329765406) (lf 12819325107) (lf 12819325107)) (node (lf 6510288981) (lf 1153055654153191432) (lf 6510288981) (lf 6510288981)) (lf 16980599021))) (node (node (node (lf 11208351879) (lf 3490079) (lf 11208351879) (lf 11208351879)) (node (lf 1324080283297005574) (lf 9297915697060171284496) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8412670172896167502018) (lf 9372081002112122585152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191840) (lf 1153055654958497812) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13758505101) (lf 3490139) (lf 13758505101) (lf 13758505101)) (node (lf 12550758539) (lf 9297996766251510611992) (lf 12550758539) (lf 12550758539)) (node (lf 59928551661581) (lf 1062965520469164052) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108541542600) (lf 9002947946860493013028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 107212584484888) (lf 12013707411) (lf 12013707411)) (node (lf 3825623061) (lf 1144019866924613660) (lf 3825623061) (lf 3825623061)) (node (lf 696403) (lf 720652915320127496) (lf 696403) (lf 696403)) (node (lf 138554908754132) (lf 1153055658179723332) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7969822190145161560200) (lf 13087801408) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956091) (lf 9298023796645367906344) (lf 69823350956091) (lf 69823350956091)) (node (lf 778333) (lf 1153014972490792972) (lf 778333) (lf 778333)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1106053) (lf 1157564759124213952) (lf 1106053) (lf 1106053)) (node (lf 10478164980977407000588) (lf 14228414548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 7822284280641524072506) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 1044923084010487822) (lf 2056403) (lf 2056403))) (node (node (lf 110512261111943) (lf 3162419) (lf 110512261111943) (lf 110512261111943)) (node (lf 31338833174537) (lf 9298086833846011674640) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 123158993305676) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1044936279357980728) (lf 1990851) (lf 1990851))) (node (node (lf 13892837519) (lf 3342701) (lf 13892837519) (lf 13892837519)) (node (lf 16040468651) (lf 8265096191712208519192) (lf 16040468651) (lf 16040468651)) (node (lf 8707854109071898083468) (lf 17181696160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441399517260) (lf 9002839863767970807850) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 1677910035) (lf 109964249595932) (lf 1677910035) (lf 1677910035)) (node (lf 16577405095) (lf 7822176178857304195102) (lf 16577405095) (lf 16577405095)) (node (lf 9002984002601856041108) (lf 6567779555349635563528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693418338057388088))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 17047249022) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526449) (lf 9298113878533520130106) (lf 12953526449) (lf 12953526449)) (node (lf 8389369885) (lf 828750302298963988) (lf 8389369885) (lf 8389369885))) (node (node (lf 1006739467) (lf 3473729) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222823) (lf 954846689523630104) (lf 101716705222823) (lf 101716705222823)) (node (lf 128106595131529) (lf 138552693194836) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 6567788577942053109796) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605734408) (lf 3375485) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040583311) (lf 1008893184392282140) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 950373881993625642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 1153051258790969392) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759285257) (lf 954849988058832926) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 105563719991326) (lf 4362543145) (lf 4362543145)) (node (lf 2023641) (lf 7674674271766769500168) (lf 2023641) (lf 2023641)) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3490073) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 1008885487810871312) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 113262583201856) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1153019371074240532) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3457359) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034123400) (lf 7084306412609045069848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893214411) (lf 116009215295500) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 7674647265562168016932) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559497) (lf 878304191582781456) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879653521) (lf 954865381221548060) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573321) (lf 140752455139384) (lf 123709085573321) (lf 123709085573321)) (node (lf 958579) (lf 1153035866164822072) (lf 958579) (lf 958579))) (node (node (lf 101715094446217) (lf 1008913531397734458) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824107) (lf 138549069316126) (lf 12550824107) (lf 12550824107)) (node (lf 794713) (lf 792721504743063564) (lf 794713) (lf 794713)) (lf 17249050845))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 1324114368157466630) (lf 102264245534736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412670172895966150788) (lf 9371873840927309676616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 936838893184614436) (lf 876645) (lf 876645))) (node (node (lf 43432789811215) (lf 3440993) (lf 43432789811215) (lf 43432789811215)) (node (lf 1400997) (lf 8265006119719660945432) (lf 1400997) (lf 1400997)) (node (lf 130306155323595) (lf 122606553661476) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541313192) (lf 1153052357497307172) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1220629) (lf 1220629)) (node (lf 7852154901) (lf 13690830876) (lf 7852154901) (lf 7852154901)) (node (lf 1728659) (lf 720654014831771656) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 1153055658985029712) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 1144021520621748288) (lf 1946378251) (lf 1946378251)) (node (lf 1432213955031851066) (lf 7822338313941447966760) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 761883) (lf 7674647252368028483596) (lf 761883) (lf 761883)) (lf 141304358953199)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 1144030862041055299) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 9371810782835944980538) (lf 17114325151) (lf 17114325151)) (node (lf 2056347) (lf 1153012773601722382) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370117) (lf 3424565) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786647049) (lf 9298167898639304491024) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 139651667968076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 1098982773421408318) (lf 7315726437) (lf 7315726437))) (node (node (lf 26939175854093) (lf 3342703) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819243151) (lf 9298167903037351002136) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 950360687451242532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484331) (lf 1153049059365027882) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080563207) (lf 116561319460892) (lf 2080563207) (lf 2080563207)) (node (lf 1107989974287270054) (lf 9371702681051725103134) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 729159) (lf 6494001586253917896712) (lf 729159) (lf 729159)) (lf 8389615731))) (node (node (node (lf 4630618117) (lf 3293453) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954577) (lf 684626310076760080) (lf 123705863954577) (lf 123705863954577)) (node (lf 17248559281) (lf 9371954898024021098554) (lf 17248559281) (lf 17248559281)) (node (lf 14832804045) (lf 140748226986004) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403029131) (lf 3178821) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160359) (lf 1143997876691763224) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 139653010145376) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 6567806592340562624548) (lf 15906676901) (lf 15906676901))) (node (node (lf 88520417992841) (lf 3506557) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176731369614) (lf 837761893560287260) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750412365) (lf 1098994318964588586) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1153022671622438962) (lf 17114718439) (lf 17114718439))) (node (node (lf 84628054252196339615170568) (lf 1144001175226703902) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526425) (lf 9298059819944828796958) (lf 12953526425) (lf 12953526425)) (node (lf 1728663) (lf 1153025967338799112) (lf 1728663) (lf 1728663)) (lf 2072701))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 6862900443329807499280) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 1153025968144105492) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797112474236461066) (lf 3424597) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1342130966965346338) (lf 9297915701458217795608) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772246155) (lf 140746884276236) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 9002812838871671652388) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 10939924496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 1144016568389681180) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 140752455237700) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 1153055657374416952) (lf 958565) (lf 958565))) (node (node (lf 119307817394313) (lf 954868685058244672) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227823600260169882) (lf 7822257249148155150376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729113) (lf 1098966279404814348) (lf 729113) (lf 729113)) (lf 9445872513900345131228))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503532199) (lf 7527136352371890192400) (lf 15503532199) (lf 15503532199)) (node (lf 6912860231) (lf 9371900862525073948744) (lf 6912860231) (lf 6912860231)) (node (lf 942187) (lf 855775199403425830) (lf 942187) (lf 942187))) (node (node (lf 9731956875) (lf 3162467) (lf 9731956875) (lf 9731956875)) (node (lf 11879620749) (lf 7822320290746845429784) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 97867272970290) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 8560081975002093977638) (lf 7449960491) (lf 7449960491))) (node (node (lf 5704458261) (lf 954870333587488792) (lf 5704458261) (lf 5704458261)) (node (lf 7852040213) (lf 1135020364117164060) (lf 7852040213) (lf 7852040213)) (node (lf 102762089264516544363790356) (lf 7674512142180183867400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800679)) (node (node (lf 3959676955) (lf 13423370312) (lf 3959676955) (lf 3959676955)) (node (lf 140200686117051) (lf 8265069178910537269288) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 9002839847275296391180) (lf 614427) (lf 614427)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 105014166282395) (lf 1135030259721961507) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028272) (lf 9371846811632964010042) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321741) (lf 1153019370671587342) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261177481) (lf 3391803) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112224777) (lf 9372080975723843518480) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 123159127523406) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 1098992669026058320) (lf 7852630117) (lf 7852630117))) (node (node (lf 44533509398543) (lf 3408249) (lf 44533509398543) (lf 44533509398543)) (node (lf 11476983951) (lf 9372080980121890029592) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967751) (lf 950352991003951142) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906676941) (lf 9002812845468741419056) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253527) (lf 1335324) (lf 1253527) (lf 1253527)) (node (lf 1107989973884518550) (lf 8264979101420431556638) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 679959) (lf 7674611221371986198536) (lf 679959) (lf 679959)) (lf 8523833451))) (node (node (node (lf 9463472261) (lf 3440913) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 83572547584016) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 109964048269376) (lf 141300197695649) (lf 141300197695649)) (node (lf 794719) (lf 9002749779680795328532) (lf 794719) (lf 794719))) (node (node (lf 13624270987) (lf 3375433) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 7379409281792660979736) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 122606285029384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892455) (lf 6567833613938326896676) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817679) (lf 3408255) (lf 114909770817679) (lf 114909770817679)) (node (lf 1369129474381381648) (lf 954855485616750620) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750412305) (lf 140752455073840) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 1153035865762168882) (lf 1990771) (lf 1990771))) (node (node (lf 84122774184073) (lf 900812289282998307) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 113260301500446) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 8781587002582412951560) (lf 1630359) (lf 1630359)) (lf 1711436586065690716))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9597689991) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 86871082516496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 9298167925027583557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441441) (lf 9002947938064399990804) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 112709673787531) (lf 3359063) (lf 112709673787531) (lf 112709673787531)) (node (lf 1532075) (lf 7600896311467144855576) (lf 1532075) (lf 1532075)) (node (lf 59928551710733) (lf 950352989393338382) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047028777) (lf 9002839860469435924516) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 1143993478645309456) (lf 1204243) (lf 1204243)) (node (lf 16308986035) (lf 954868679756480540) (lf 16308986035) (lf 16308986035)) (node (lf 941365585509941392) (lf 140753461993582) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104664576213) (lf 1153052359242137662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969714099905612644488) (lf 1008913531800387648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2072769) (lf 9371783751342576058408) (lf 2072769) (lf 2072769)) (node (lf 15101272265) (lf 7674584201973245181964) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118))) (node (node (node (lf 79791760605869319544422404) (lf 3195179) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 9298023783451228373008) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 138551887888456) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 855780696961564720) (lf 1990885) (lf 1990885))) (node (node (lf 10671497359) (lf 3211625) (lf 10671497359) (lf 10671497359)) (node (lf 15906250893) (lf 7600977376260437671960) (lf 15906250893) (lf 15906250893)) (node (lf 121510062301325) (lf 116011631378500) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 1153035864956862502) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819308723) (lf 15033171996) (lf 12819308723) (lf 12819308723)) (node (lf 134704738771093) (lf 828750301493657608) (lf 134704738771093) (lf 134704738771093)) (lf 2089207)) (node (node (lf 12550660251) (lf 1008918479804039244) (lf 12550660251) (lf 12550660251)) (node (lf 12953575583) (lf 116559507521576) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 1153035863212032012) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054))))))
set_option maxRecDepth 524288 in
private def p32654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127c2e186cb0dd940fe6cc80551b2221ac01a86a31ef20a1c6dd82831b5e09fc6618cc50d5a0ef40cf90451b520e7c1b587810ef635dc81f87690b0e36e2822c19f0d5a1d141c287690bba170c81bc6cb0dd140c602a8d91049e40c47bc866d04d140c602a90311b2140d62ed85c2a0630a0417e8da2a04f21ac02a8d91006a095c8138dbb0d9a40c46d490351ef240dc6dc903f1b7a410e13f90418d561ba281fc44500aa364443580351ef209fc48388b70dea139c41b84511b82121481ec6ad0dd540de02a8d91206e37041c08daf06e235dc0b3903b809e161c0c4503780aa40dc6c85039893e1baa81bc373070236ba81ac0551b221a5435186a70d5236f46e08db90e8a111c7c08764a06709fc3745031a04e36ec36680551b220d941b68daf1b8240be15b902d8d5a1ba2815c7d10ed9409e483886b00aa364401a869d1ef20a6414e8da31b5e0bf48138dbca05340946dc50278dea1c3418284db1b7240941c08da8a04b01546c8836b06da35dc6e09023809e3eba810c2030402009a80fc4331b8520ce4968832a03b1bdc6df4815902a003280dc8870681406608b833ea02b09c416745039236242a237c50308dd404e22286a50ae61152280c50109e61862428c1b9105320a4428500f8c26142a7fdcffb0779401e223846ea0031b1c37543058dea094c1824ff990fa24ac45b4fd3868a208e4198391925a222202ac0551046370418183909047015412a8ff904ca01346bb80491ad600a47fe8db9088a400435282ef0606367c6de88230162139c16c8fe51fa53fe680780550d6e0bbc6cf8dbd10461a547fe8db920020c1605884e72031015680082ef1b3e01546d78301060635ac6de80b10dea404a02ac055060636f202ac3a1200e36a41778d9f20020c141df86f5060235ac0588ff91b820dd46bb805505b13fe68038da904c63fe2803c2ef1b3e400418083031ad636f405886f5202636bc1b48dc106ce35dc80082ef060a367c1808d6b01620c0c6de86f5078236d41309007202a0ab46dd869720331c344838817902e21f416c5017890a11b280acd9f0dea09fc6cc82d910fe206c43b826904ce1b1402e8dbf065e35d2809cd9f04fe0aa415e8d991b761b0c1348ff305b1209e413890ea02324ac43a500184a64002182c303060a0e446e082ef1b3e208c6de869f1ffa36e4806900f860235aa806c0b109ce3f4416d4ffd84aa014435e8264906f1a7c222803709ce11543ae87109047208c6de43919b7a095435d826500520124028804d1ad636e46bb839110471bd4800481f8d8e1ba21c8cdbd0d42139c222870d1216243440f8823117220dc22a817b01b202c4800430584fe0e446d48ffd1b5e0d9c1b482ef1aee37046cf826106020c0c1828d6b1b7a21f443f86f5102e206c4838877200e1c34336869704d236ec1568d9880130d6c00482669ffb0bbc7fe500b920e1c32804c81f10f123f637d86f5110a19e441388fca00f136c2738faf1b713fee0e58d828a4f112403485270da2120a451c3cf1b3d1bee37a82d687230bbc1c88ffd1b5d0fbe39186fb0dfa18621c8c2ef1b3e0bd4182887f1036228c1c88da3078e0f641ee8db508360fbc3ec880b1b850e461778d9f1ff635dc7fe8301060635ac6de80b10dea0b6c02ac87d10fe205c40d888710ee36bc0b3825506c61d243a3868f009a09fc17a8da300aa0e446da841b068101566618cc51b32099c02a805d004e35d405f80bb0c3206040c4819f0bba18e41ce81e5084e0f827fecd9f04fe3ff2802c8751256221a801c1a907393fee7fd900185de367a7ffc7450ec93fee13f8ffb1b5e3ff615482bd1b3236ec361826910ee206c43f83059fea0b5c6b586f5060a36f27fdc26306ea37047fcc7451b863fde3e587649feb02c416a4ff390ee3fc6496887e9fdf3f944184fed888e014435e846a9fd71fc44084fe9888e014435e846c9fcf09441344fe5925621f2287c5b10739142628786010a113f8e3888fe181b23f7e4868fdd91d220da7edc8351fb3246c45c4fd78e8a0d8a7eac91b10dd3f4e41888b701b205ec22a48f9903e23e433c4fd18e1a3f3e43e892b120d3f3631885d90cc93f2e49e885e9f931abc3734fc78d6a1f5a7e2c7450ed1130e02c84c29f871ac43734fc1818618627dfc4211242248c45646f18de22ed27dec9251f7724644614fb98c8e177c2ac86648de31b7c5c946ef8de219ec3774fb78c8e15a42ec85c29b270a341408d929f33191c2a584cf0a5512b63248f98893f12b424f85c29f6b1bfc39e47b38f661ec43494fb39f0a08b47d8c1fd004d130e361826c897b130c2d684bc9f5f111c2c386b908dd1bfe38086ff0c313eb626a86190dfe14c27d5c5e303c53ea62f181e49f4f23b47d2c93311a93e8e46b892310ad3e8642a8f9f926623b27cec4c709d53e6e3248479099e15242954f9988f214ba7cbc4790c8e153c2954f958f5e1fea7c9c6470aa618cc3314f9183723e3e42f893d108d3e3632281f70f4208647c5c7e110ce23cc4a24f898f021a4a0f3c7030c3107760f385b103b93e1e37a870a9f0b06840fd822c9f071ab4373471b874e107238ac7150e361a4a7c0c7170e3a1a4a2f3c1ff044d16562b385950bce15e27bfc63f0b8e18743294f7d844e07ec0c04f7b8c3e151427540b9816e02e430c4f79849e097a7bbc04701d5) (ReplayFast.packedGroup 6 0x109481240099b860b4c6d480551b220db46e086ad02c2368c140836b1aee09bc12787cb1fee0c2c39f8db90d5200f412f886b125621d4447800886b30b4c6d480551b220dac1de81cb1aed0c3e13d902e86171ae42c3876c85bb1b34820426f82c2368c02a8d9106160a546d7901f04d636d41698da90782367c13783211b7e0c7c0b082dd1b4601546c88d6b1aea045c1878dbd0de61a8c1df8359068a222449689090e1611063db83e086b301546c8826b04de36d41698da90782367c18f816105ba055c6d18d6b1aea045c185827f052a36bc14c8dbb061e0c841f283e71b7a1b346b58cc3198a0e341c784411b7214242738a5b06b22a2a220c6af20710d663ff861704590c3e6da82d31b520f04186c2f31b3d0c2e1358db505a636a41e08d9f05ba35ac02a8d91006a093c185825f0d460bcc6de430b82c2368c1358db505a636a41e08d9f04de0c7c6ba82dd1ad6045c176c86d125a22241a142dd84d636d41698da907820bc46cf426f84d636d41698da90782367c0b08da300aa36441278d99050209bc6ba83271b7e1b141348875125621ac16e82f11ad50b7602a8d9105020b4c6d4824f006a097c1b5836d0d2a1aa43518d771f5e3702137c1611b4601546c88d9905020b4c6d4826b1b6a0f046cf824f00ba099c43a8877125624b4435881906b20bc46b58035015e097c338800c82c30b4c6d480551b2205841b68dc082c305841358db505a636a402a8d91049e19cc16e8d9905da36fc187831b1b3e35d41e0805d0166411c13742ed8dee1bcc6cf82ed1b790b761858315203a367a0b0c30d0d7e09ac6da82d31b5201546c8824f02c236fc18783150636367c6cc8d7507821b0c02e80b31b760b743568881123621e4819826682c319d41358db505a636a402a8d91049e1b143608d991b760c2c18982b31b3e35d41e080b305ba220448d889306b611040b083651aee3fec6d7430d85fa36f418688a31b7d0c361358db505a636a402a8d91049e0c3c18a831b1b3e36646ba890f00ba0c32451c2fd1b7a09ac6da82d31b5201546c888a3125a21fc48782eb1b3d243e12783c10df5228e6e189130e561f643e5843710150c76345876484d709ac4518d9e861b220448d887904dd09ae13580551b220c3418e8da305023662451c26b00aa364412788a31236220482e8da305023664195832920c1228e02a8d91049e21e44518311062e0c646cc8d751b7e0174362826e914709ac02a8d911b460a541408daf070e3662135c2d31b5201546c8824f04d6366418e832b0652367c6df8d750dee412444088851236229c437890f06d60db46bb8dc111461a5435486a31f5f36e46de85872055228e1698da900aa36441b68dc106d635dc127825f005200f42378db91b7a3ebc212c4db0e1909ae02a8d91049e228c6cf826b1b7a1a8c37a83cd1236220416c8003000e097c40d8266879b093c437887904be0004133426b884a0f341e583bf1146367c1698da900aa3644127826b06d60db44958d771b8221ac833846f04bd10961698da900aa36441b683651b8236bc3e8842507c1228e1928dbf0d8a3f9c43a892b120e21ac6df82d31b5201546c8824f05e636f435186f30e1a097c26d803d20510b4e1699064902f0cfc1c8886c85a7228c1df83d307a20b4c6d180551b22205c6d78295049e0dc41b98d771b8240fc833825f10d624ac43e8ff50df635ac1838dbca0cf01546c88cc3198a419a82ec319203a01546c8824f062e4172833c6a90d4636e46de804f0a023eba220cd830882370a82ed05d1ae9419640b8daf00aa36441b883731aee370482fc25b20bd418e35c8764a0c336fc6ba90498dee4172169d0491b320bac6cf831105a541261758d9f102e36bc02a8d9105060b4c18b8d75016601741b883731aee37043a2904885a701546c8824f05fa0bec6de82d31ad5417e0b38fd6a0bb02cc16c505b8c62163282cc44509ce115282bcfe510d522ee47488ba903740444354817903601546c8824f06fe0bec17582fd1ad6367c6de82d38dea02c440b82d2a0ab072c1de505382ce41460238180a09f1bd4388504d8d921a4a825c47d004d20de05880d8903701546c88da3106e0a0440d4837870220da822c0b3116d20de6cc825b00aa36441278cc3198a20dc495886b208a097c0148001000600f401c80351b7235dc6b5844702ce06040c481d30382072c2c190490cfe1d243a380b90b86009c23e806908d613d430c83d1040a0dfc115504982ce096c02a8d91049e0d8c1df83cf04ce367c823c8771fe20b52822c0551b221a9c6e0874500aa364434a86a31b7a1f443b2503f80aa3644014803d007236e46bb858702ce0622237c6b300aa3644014803d007200d46dc8d771ad6111c2c3846e906f366441b8da2a0631bcc3855027815e045c068483790fa21d402a8d91049e20dc13386730d8a001c02e8dbf1aea0b641938d9e84d721f443a82d705aa19cc003826a916f093c16a483780aa364412783811b320a0413442d3816201546c880351b6a093c43582d305b20b5433786f507823de46de8da905fa368c14a82811b5e206e1c08d9885a7409c6cc887f103621dc48388b710d60b4c02a8d91006a031c6618cc5206236f418486f50d463de413f8283050e36bc6dd842f207e37041b68377106e36a46bb8db90d5e0ef41c1838503a6)) (q (ReplayFast.packedGroup 6 0x89a890c0e5004d447e07f822aa23b05cc87ad0f5084543a60dc90e91095446e0b9862922331d6446a50b58c8a42d288bc5a50f1d20fe2028e94825b43bc09688c1124620fa88ac4730935433631690cca22705ec105488f82f6223a410c00d11d22082888c191036916362b486390b19443e1f4841ca21b0fa42028e8ca217031c0ab42a7854e365285dc64b21754426476893310aa0832883c19f1f5144160cf85c2a20702742f19101833e077a87fc0c7041143f62df81dea1f72484874c92321d1236e47988da908b22d442248c9908e06ee49e88c8836306ec2cd81b0a0e7191c1199072a1f317e42f6820aa1ef0dbc10550f5836a43ce83c88aca1e3159c2e4817b0eb218a42bc50658ad24192095c0cf0a7204aa169c56905a543be36f85d300ee11cc29e849a9b7318fc8498db90e3543b631d87d6a1d711742c450e9915a108a2f3c407034e07fc32685e7204a08b284bc5cb212d439e47888f31162108a872c1910d1b191434650e388de43863c58397872e24c233bc3e50322107433b8cc2a1bf35ac45550398c5e05cc81c50dda05e06d286dc3eb1007190c40150c78bae431a86cd0ab0f1536463218d90a1af1e5486950bd8ace05d485e50d58c9a069c0ff822ca1a71d5443e50d183e24212867c5bf0b7a0e62866c0cf041109a63258268a197133c30c42698812204c13450c98b9e3dfc3ac86d6a18f06d4005878aa18b05ec3148759111d430e1f98647100a09a21cbc933123d0e561ca85c1072d430642d88f3126d3e2e3cd887f8eaa1ef2401cf8b042d0e463bf8802867f21fc1c8833ea137067c2ee81e09007192c401909aa17f159c85ec7530af142ee2048268a17318bc2eb8753202d42de3b983e71b2142d610b90b38cee1082858c5d70c5205d481c46758cea107a857c5dd20d13e7e30285fd1f3d206631f8819212542b604e8fa8a1573e9448f50a98122021401350a78eb21e2a852c773121d21f631f85cf0c4221f244fc933113d428e48f878aa1431cc484f4cc58ace18747bf87591989237e49e88df0b4d427e3bc877d0d2516362ee858ca13b1d343c548b3916a22ca4a1c943119f24644674f7b9ef617dc106509b8f461fe284cc0750371425e0ba81b4a12b1d543c550938b9e188c3295091900e422a847c64d081e179a846c801211718d4333508986ea06ca843c56d0c3142160b9820aa10701d40d9489383d61e541f583cd84160f3444943f58c9a0fd2186c64d07f60c3402f822a861b19341fd8faf061a07ec01343f587ea179a840c6231b31409607f824c90bf22a4458893d11e6217c4789025042d416e2b4905a90d322d4434507f8c66155c332507d8c4617446cc81b520f723bc83cc92310951a3634682168ceb19d449d50778c9a102c2f350758c9a41ce205835aa0e3192c20182270c2e1fe27e6cfcd10bd41be3d687ab0d2541b62b687ab0e9541a62b49068a0d711c42e150698c6e1632833c5690b19419622b8588a0c308340638152a0bb15a42c4504791e623c281fc1f1041540e60da9033841640be39f8848884b07ac0c88425042d3e3e7c781b4a0570f8c20f40ad834a11f42e140ab8156003c056502990be24f4454841ea04b166c329501f8e621cdc349501d88261fe280bc175111f159c4474ffb8f361ef26e1c6431b853f3649e88ea9127190c4494faf8c9a0fec7cfc1a7044d370e32988eb127a224e42f893b1125228e31788a29b8323cc42d820a9b7f07f407a822491ab172c2b388d49b7b3dfc6ddc41d1b7323c447988b09b5318746d44db591d636be49e893a9b5305dc4894da3880e19340d385e691470fa44514d9f84f60e7a6ccc5d10ca536463f0893b127a360e454841c9aef10441cc4d7588f213026b5c933126133167d38578998719141f281f7042d2a2e49a88d70af1296e46d88f3126e1ef248ac0cf00ea359a46bc92311ad244e2b385c70af23e9c7bf490f8c861e5423787e1120324c4499893e91ab15e40da88b791aa24cc42448a38c861e5423789311266218449f8893842e16943f0489188121fe2447c57911ae248c42b820a90fb1ef432988799f3e24c243ac5f90f7921be3a687bc90cf23cc43348199f42082a39fc93310a91b5e3c586d591e223cc493468d883a19de42f8675927a22a2338c19f0efe0e62237c7950f791096105885f079b24f4429435b8336179a1acc4d70c310c3e3238fcc861b07f4113425f807a097a169c63708ae162a137c3b10bae06e2135c6d70daa170a134c7af02c31dfc3fc40558d161a340b583628017249c004c8f3109d00160048d9905a636a402a8d9106ca36bc1b68dc104de05846d1824f000a11bc3e886b3061e36ec14c869d04be21ac495887d111e1d9439f835b001622dc1864005801236641698da900aa36441b28daf000a0adc6c1843106b1001602a8d911b7a1a8c1698da906da37041b58d7704de05846d1824f1b760a64134891b10de224c480825f0052001401e835b1b7219d422386b90b0e405c370426982c2368c6de8dbb00aa364414c80091b320b4c6d4836d1b8209ac6da88811116245448783411b3e10641908dc31b7e1f2c37986c10e561f64405400985a636a402a8d9106da370413781611b46093c14080091b761a7436183cd04d2246c43a8877121624ac496886b1122097c002803d08de0d6c6dc8dbd0cee) (ReplayFast.packedGroup 6 0x3eb28ddc74d20cd46e62eb83ad229123fe47b88fea36f1e548dac7730fbd46ce0ff822ca363010405251af803e06028d6c73b0a5946ae43188cd1ef946a63d091a78ee61f827d1c74d1f45469637f852509b1468e238851aa343134c283519f88e6145a8c2cfcb23093e360d48f8ca2af419422b9156a33b06440f58214a3371f1c30c4db59b6a194a8ccc61d0eb23e9a8cbc8ed0ca125162fd8944a32b068401351938ee61e543f051918c2a14c28c7d0f90f79463635c846aa31742ac2ba476d899e14a23b3c76d0cfe1d9a851c5cb0ea6189c2bc88d51f4a16948514817902e3de28c4c4c70a2d461e2fb8516a30b03b410a51838d3a3de27d3c6511f4e15e28c0c1a102d945fe34e917d9faa3de2410c82111c545ae400916aa2f71dfc3fc5179900242ea88bc6af08d5425e83c88e90bae445c84b51778c5e3fea8bac137012624aa8b9c271067145c6138839ca00709d4801516b8efe45863d187f8a24f1e8c3fb511d898e1452849c73f12354206311916a89d313a42fa87bea0fb417482cc04f08d5415607f90d4a06309c41ca501782de41a2806c041008a162a7fac1a91f6701942e14fad8c62198a7c6c1a3004d3df632091609b271774840493d874a447247ec25311f924ce350900c825b14f4096488f8c52223a186c1a70619224e31788928c7f18fc83e44258c8a1092496c629202d217e31f885e925719347d949238c9a3df2490c1f7224d244e30e8912923718bc84249198c923eb248bc3eb1f19097e354825e922318fc84940ad8c9a02b2484c69720612416350905891f710c482a48f38516364a261c293098522d61298ff48df7094c37d42198c8a0862133c25104cd195e31f865685b3094c16c42d584a60b5216dc25305b50b5e12982d688a311142284453888a114a22ac44508a915ee2b3857a8a2f190428b45798ace15e22bac5670ae9195631f86548fc3190c3f042158c8a085210dc64504351f8e32187e28fbf190c3ef47e78c861f9a28ec6410a39146e320851a8a2b190428a45198c82146244dc8b5113517ee47985fa908723cc421485b91e6216a40ec91b103921b6496886c91ef24b448448c79232231a420c9191081169e49185a691d3248c49048979246225a462c93311892256499889491c324f4470489d927a2272453c8a7122d239e4538904917b229c45e483b91d220ea416c8e9105919e64958678902b24ac40a48e59256244233cc8f70cf1238e47d86788bf7239c2fd48e191ca17ea2d3c8e30b4d209647085a6801b2094006481d903a00328b7c77321b71e840fb90daa2db1b0c136c25104d93fde3568ff6842f191410b516b8ba2194631f8650a0cb176c31b9064a2d3066c11347e58c861f92875c63921d541fe323907ea11b192c84650918c8e4242809c03b2025412612990489f8b1aec7e24fd784b63f5a7cac64b1f29099612a826488cf111c233446d888e11b23a5c56d0e9505b62b7816c8cd3191c33446678c8e199a332c6470cc9198e32386628b2315a42c8458b8ad2162a2c7c5690b1d136622584d888d3111c234446b888e11aa295c6490a5519ae323866a89071124241452d8c9214b2294c6490a5114be324852e8a63192429847ff8c961ffa3fbc64b0fed1fee32587fa86c7096c1b1422b8c9a08aa112c64d0449089e32682268453193411447f98c961fe23fec64b0ff936662ef8d98a1ab101c86a439187fa0e42836c77920d93e4e2ef8f929f0b19347c251678332077a8b2c1a7082208b6326822ca2c711ec2e15161842a17dc28b515f8036061a8aec4cf0a15214642888f4a2b709ec36c5159807e028a8abc7c90a11455634386e8926318843ca8773126143ae2b4876121d544660bb911880171b7c00551338c9211e42e1508183c207940be90a89b7f19346df484b8eba212a6ccc6470c66154c33248b9833e3eaa281c50311712a2e317903e91e31d748aa484b8ace18bc42548c391b624da448c1eb0415213e3ca862f0f79212e3de817b1515162632587af112103e631f8d9911e223bc4798923124e212c89940798c7e4202005c56900f2175c1d9800b0b4a16840dc884d109e246447988c3124e12643c8844d0e9a162207ac0f501f2009a85ec5d70c5e42f2899c5d7076601e436f9132a06f12f425d86ad206d4556317888ea2a7066c84746538c7e194a498c5cf126145463cd887ca29f40cc0d8400b8ad2175c1d986df00161e3c2d18925124e246447988c3109e12640d8844d02de162a005c5d7076601e436f81b900161e3a8a6c23303c1452e319854b0a090d6e323823306b545263b987950c5e1d5449851478ee61e5431791458b921d4c498c78b123e24cc49887bca287247c3c351418c8a064410b513f8c5205d481f513d8a76445242ac8ed12662154868513b91e223cc4589139875e108a7d1c16f20cd1e9e3d387a50d25230649188c08aef159c0ba903f1f4615da83dd07b036144de47a903f10bb22d442e51358c5205d40d8902f207d44ce88b81b8a16f190c3d090b6a2631e3c48e893b927a190c49d87e0a117191c845512f8c461e840f883eb1b87370c2cd8599100544b60fd8fb0a2571dfc325872508261ffa096c077025944a63d1901d8c961dfc80e51278b9e1e841f58dc2a23f066c117864d082a447a891c64d224544963d181618c9a10540b05123882e))) (q (q (ReplayFast.packedGroup 6 0xdc47a741bf80c206fc98e51cf8c76473a993c5cd0a761942992c1650176009a979c5cd25e54c8e2e686569e6b1774048817f03bd365e3118dbb0ca5363602286af095e11aa6c5cd8d05320a341528d8a9b1b363414f82871b2d363679a8d8ca6431aec3b4531f802603aa98ec04101514c6e0e480a29f4f171c7d353198462089a097c0cf025d4c5e2a58662a12308fc848489b8eb2226a7e3c6390ec23f1c82e531590921cfc103531383e2223a8cbc73f232d226e878817b11ba226c1be52b986da399a934c3651ce91b5636a878e9e6b0a4c7564e4da4d24342724c5d1257122661bd8dc1113138e67248e4d1dae0dd471c4e4d86e60dc47264e499e6a39241bb8ec8a623011c0c442118c6217643334207840e17bc108530f8eaa2b9a986ca3f0a8a2c0a985c4b9058e12ea984c5cf0ca54c1e28c85eb0ca14c1630f8650a607012c980c0b501d53dee47688c50e7e188c7bd52ff84ae095416652fd809a164297dc04d00a2162a97cc6870dcd4bde34180150d2206043b29066a5eb3f9416b52f38c421942978c5d703694bbe3a292ed8d661d92973d05d25ce419a946c43125194bae3b286b90b154ba6833905d02ce4b9e0278180a5cb1e9c916452d8a5e14b42df92e38c2a08b2169c5db05a5427684e858ea5c3011c025858aa5bf021c07d815281eb4b0c07a52dd84e60cc207ac0f51f634b0c1158229034a3ec296dd09f0ff94b6607b80fb004d4b5e0498087004d4b5683790a18ff242843fd52d38ba2194a968c6e111ce21ca8f8c23523e14b3e0ff8228a59b16c42df84bea597155425e40fd890203f429552c9903609b2963c7591d554b163458768a58707ec0d08226a5831cd4228518183f6460295fc19125094af6390850ca57723b403c52b982e6188c86ed0dd21a14ade2908560a56b00fc07552b3898e1462958c73b193947062e491c0a55f172486248d582ee23528cac1a523294ab607f8228a54b18cc95252ab8b92174c57b5071900a41c28f8c3ff01fe08aa838d1f10cce16bc2d89070a5174a2c1bd51f18c0a180c20191f108061fe2954c3ff045519ae2ef85590cd54a9e474878ea54b155c33452a3819e18b410652a189b2186294fc4010ff947d63aa91508f1b18843c648d58c4e23528afc7671d55438623991f494b71d4c52d85789f1f3dbc79f836d1dd124c67ea88348f1b1d5487045958eaa24c2243c00f22bd06de2b3848711a623747d288df1052247c0db848b0f1912260c88f8f2281121e2b385950af612240db88471052237c49484868913122424888df123a1e328fac07523e94a762f68652a53712c425185c2a5331b2c36485c2a52f094c12f52958eb2189486c5293918611ba948c39708dd1b5636a8650a51f175c47490790f1e16940da528d8866199a945c89b12514a262ef8666a50f1d643aa8b12a1c343847c54ff19fe22222705c1f10c5e08326e4cdc91ade0484705522f8b9e48ba448c6231121499e31192671221441e05083b9220d4a160b9863ea507209c38652818e1a3f3e7e782d8a4ff07c410643b38f2a0fac8bb89010fc1062e1d98073036106160c58013030949f62bc88dd11360dea93dcf7f24f323b47d290f0a4ef01cc8a752758c52499c7bf52738ea61ef285cc1f1217149c60b983ad0c7d40561a69014817b02f4013526f8a42158a936c795109549ae54592699f4201e2933c8ed0e7e22428acc06322b149962258618a3f71d548fd4487890e1e32931c61d0ca149863ae8ffaa4bf100439d87fca4bb1704116500384e2400c1ca835d004d496e13c8026a4b31dcc3c55257869a495613882ca8dcb023c04c80268dc71b8c3728692a4a709cc164525191c622ec228524f9fb61142926c73b0ffd47fe07791ff0a31492e0778214a4930a5c7934735917a21ca397c7350e5e1a4a923d06720ba1f5c0bf92458d6a11aa921c1fd020e0892920c1eb042d48fe24185c2a47b15d48558786904b35ac41252258742489291dc5a7128148e64298fcb0376481e9038214821b12040868f98a46f3f2c10c52358d5a3e0c919c6870ec948c6448922f9f42194a916c7430ec948ae0ce80a6a45323a43c552278f5e1ffa912c06f03c9488e0cf81e48a5311e429448b981420ee445c522191da463e39f8d6b231d487e26388e0a43b012c234521b8b82078290cc6b908d9485e239911ca42b11b435a850aa42708b4805c1050212009a33cc6792015484620487fea41f09cc036520d81360772905c35f0e95401e35e9006a413066c0f252078b46145a902c5372239480e2d08516a403113425f51ff8bee08528fec44d0e9a41728e3d1c7109144964009124a38f033c8e351fb875a1e2a8fcc0ef122d436686c8578a3ef14544a187dea3eb064407781b3235741e48d551f39f4a15e28f8c5c1044d47b60d391eca3df230424b51ed8822089a8f5c62702ee42fa8f4c1a70efe10541cc51e78b4606e28f2c0450149478e063850ca3c31dfc20a87fea3bf16843c551dd918e21628edc05f01493df60778f7ca3b302948ebc01b0301475620b91d38f5e1fe28e8c17711a9473e3d38618a33317440bb9198a39b14843ff51cb875a06d48e4c5a50f15471e316873f118a08242fb84eaa38b43c445bc8b70361470e2688692a38343c43ac90d8a37f17d43ef5129900244a28dec3ad0eb205dc8634fad8bb2) (ReplayFast.packedGroup 6 0x416c8c6938e88d712ac806846aa84b3e342e153f788fa40d2333c5af0b620e6a1fbc80507ee4fdc33351178952445aa11c279073d50862e490bea83f0e04198541d8d6a1bf439146b78d6e0992a0dc6850e4509ce13982cc863b19f418e541981de145aa0bd40925d91ed63a187b50cfa48b2a0ac05f01451ee63ca87b8a8272014a08c3fd22f5503e1ca839d03460d8a8c9c77f0ff91ee63dc91928b5716ac30c540d84e20cc2a05c74527e5502633f868b0e4531c62e485d318e1501e3aa93f8a80b14dc98254038d760992a00c2df066d436e3b990daa7ff192423c9034a7fb0b7c19953fb9eae10c4755525b876a40c28c5c6df0c4a113c8c5487990f23fea287c5af0a1d46a61f591a886730ce492d8336a7f3173c32988ef11d241e48e553f78b5e474a9fac063014d4fce35d8764a7e3186437f873b09b144661d69118a58b19f49624a838a822a0a9f7c7590af140561da9014a7db16bc2d8938ca7d740340ef4397872e1e2286dc19121b54fa620e868d115617e494acd6b10fd446694a85a5223135d62ef854f1ae9360e1f48d8327cb3f2c6d793e4a7cf0fa434685f91b21360e1d88d82a233189488c50b58f0211fc7db493b8ee60fa421090b5115217e449d53e587d2469c2fc9140a7c73f2c6d782190bf2469a8b0c80122c14f863aa875918b14f7e224856b0b854f765b493db8dbe2d0a9ecc64b0ad218e43d180b8a7af03740718026a2cf17740be9166a31717248c553d5862a0c443ff52cd81f609e496653d39e963d4c2738df882db06640b6521b8b5e486a9e8c19d00d94f3e23e920e9b6f36dc7ad829f1dc54f3612d825707354f2e2da856d06c60e6a9d5c19f2756079287ec5ad21f94b3623e806ca14f02749d492cc8107172485340819016199a000c0810002020a3c4c7890b321e42487c7730c561d54487518ba3161e429e4c19f01360ee40f2517188261dfc0cf83b922e14b3e20592cea78f1dcc1f4890ea78b1e8c3fc90a10b5e3f1a9e1c5df0a9e199294ac5d702ee4a529e0c1a7082208aa297c1030e7614ba99bc5510cca16b42d8852b0c2a089296fc34f25bd4c6e146933691ab1d7446a51a58c02469213ec25704f94c66020931a9b430a746d04fa78c3a3e9a8acc297267d228e0f588a2925b1ae449642b18562456298bc633262d4aae0cd9318a3d7175c9555123834e448a12fc5cb23d5093e127825e920b00dc48243f583360fd29c7c5d9271d42462f09090a0e308e483850eb8bb643aa9cfc7a107ce469a997c3b7033e4cba93ac5c9276d370e0bd927491431e541f48dc290cf0f0c450889f10ce24fc9cf5029a05208629dfc23f04210fd611883f4a06b15a481a53bd8a7611cc28a53bb8c32469605f91a4a1c71dcc87153b980ca128424153b791e217e442553b583fe19343d4863b0c314ece117819b03ca36fc85453b1898e4cc29d7c80704214eb6081855a9c7f111c22486890d02176c71f53ab8b5e0e6a9d4c6890d021ba29d3c7590eaa28523dcc93f1ad61ee28a5c4470896452a9d2c5d90c6241729d1c44b08921544081852aa743111c22486890d02177c2ac8e3f897212ec04f86e89b4b18cc3334d9b888e1a3c34085dd0eca41726c5ce391ca60d9471f48f39b1636944798eb3052e366a966c4470892178c25f4fa9a59a3ea29cfc1f7273b0fac3f0939b8b4a085a9ccc64b0ad61124882c77f22094e5e3d48618a72b178c25d4da59b16369476182851ded442630e910924c5215642a9080a727069c1ce4e2d9c5a0db4715539187624bc29c7c6310b154e361388405073924b62c3846c8f83172c49647bb8f7617b43e0538b8bc242329c4c1eb1b853f3632a8fcd04314e1e0439252a70b09c41cd44c38e0a1a4a128c251098545660a29158a707018c05153818496343a9bbc6470b7619342d5937703c1439e8738f7ea6ff0fa41f28ae8a6d34da4440537d83ee45029bdc4b50dd54de60e58246a6ef09240a181e284fb1a2413e8026a4b70b8492d43058d420c129bac6f505b14dce379870ca6e30104053407b822a015c03d536f84e20b229b6c62112414dae49880d097bf18744904b978c9619345ef864b0c9a2e5c5c683eb17d12e5e325864d07ca0f9c5cb488b8682222c9b4d0091fcd4d3e02c934ea6cf191c326814b04914d9605982d8a6c7016413653618c96191c408535f90d640447f3535d8dee0b629adc6c10dc14d66093834297bf2f545c583e917bd4d5e02e826ca5eb1bd497a886aa6ab21ac9a9d01104cd4d4637c873ca69f1b14136534d8e321a4a9a5c0b5022145b602e916ca69307ac3118208a68f173c32b52638b8e498a9a2c6470c9a092280dcfe520354d0e13686e111ce21ea9a0d05705b13f6e2f086669b430a6414f8da081a700dc2288fdb01a54cfe0178f78a5a31b04968533981624ce2968c69d25a24cf601a8f78a67712ac7f653398dee0d0c7f882d8a66f017499b48238686208c06a53378d860d0c802826c8ce719b4339870c905f22f4417533581620b62956c3ff25594cce2f0823d20fd4cc6239853b0a2d4cbe2f0823f03c14ab611a92ac9e67043c86a4e3d9c7a394476d836b1e654cb63438f82a60300fc09893009c974cb4634853b190938f671e8e4b06e23b3a71ec36506ce38f2996c5370a8231b2995c6f90e454ca671b8e7506e23a4a98ece611dd2)) (q (ReplayFast.packedGroup 6 0x40f48f99487019e0cf46ec82fb1d0947ce79a834b013a500c8efce851b120a5c73a503d88322034a4486df207a3a9288ec0ef098e48e41064a3388e24802466c475074e11f4204877f244e1c9474188cd03d628c4519873b074e10243bf9227223a22ac21188cb061e14cc204877f244e1c948ef819f1f6e10243bf92270a4e0cec39b848300d60b7c19851df9612485c57c511d861e1d5431584db0e7e35ac106820b0f76031c0b78707271e3fb439d855f069640e616f830894670e9c51881eb061e28cc45588cb08460c3c2a785590a6640e451f94b5161140e6187854f0ab214cc0cf91071f6e11c488e8bf9067a2a32519c5590c561cfc106820b019e05bc51f938f033e12747db48cd88121dfc9138725074e0c3c2998a330846233419d86310bb2136c39d87370abe40e45ba84c70c562acc5b48191001611cc5a1851528ba03b416f9352a073136c187855f0efe1d540cf91711f6e3cd4a5686ef0906500c032806b11e62d0a466c30f0a6615642a78b75119a18ac5288ab301de0644a2e92b2919b153c299877f0eaa0e9c0cf91711f6e2dd4238849d098e14549c788cb119a05bc44a88e906fa1e2414c8b4294671c943aa83a7115222b40dd88e90e762dd488e859723bd28c60f581910bae40e24fcc8ad0b3651c223ad4b30c3e173c32988ef118223b439f864f077e11f420c83a723e607ac6dc9267041a0fa40b7817902e205cc06780cb04d220345198a31163e2a7c74982df0bba067c1dc8e7b03be303416a806f013a22044fc881d0a821b7c23a849aa3e752cc30f85cf0ca60e9c47a88b323e6443c5c451f3a3e652caa5bc4e7092952ce23e94b3170a52dca5cc2110832202aa2cc85d11a127ee0f585d9074e1c6c34688ab115a169439f88e90f16516410549f9874e27ec4fc94b1190552de204877f244e1cec23e830f0efe102491394b70e4a07ac29986310bb20e9c26d855f0c5a31fc65285d308e6447446588cd0e7e1e4410586df02de05cc604920d163552de204877f244e1c9418785330c623ee42a78a9b0c5a07ac067820d10a606ec65294b581de4acaa59c3a71702287c5108e83197252c63a7859b23f911f623e94ab88320f828f9c64f1d071064134447d8ece11f474191f316f20e9c3aa8e91294a0ee40c294ab1c6952963778ea318e61b7c5ff51f39d0632ba3a7c62d03d60e9c3b983e9245247f438d8d910e9e1d5c0ca8197115222ac456879f1b5e1cfc47487e5041608343c786c102f247ca741ce830b9252949db8767294a11f43a983a71d2252be1dc94ad8dde52a69ee8ea2a3e7032c410488f8b921d64447447d88fa47cca5481850ece1d5471a8b79295705cc58854a996262dec0c8817303d618b4a53d033272147ce23e8e839d0617249db911915653a0e2e491190eb2223c55a4dd78ee60fa43ca8d9088fb52b48f987670eaa3aaca5384190ece1d54755880b0f5e342468385e3033e441c9cc84090efe170c23e8b791bae178c5078a9305be15647dc809d29561814a5481de9baf1d9c5ff80cf067a375c17d8e82a95b47cc65754ab813a0d2c9eb815ca3e752943b385c9276e1d4c6838d091d5618942f18419033e529c40593990f5e10243bf85c32266489c238847d0e4a2dd426394ab0a66129428a81df119605bc8f954ab8bc6199474f86050a7229444cf809d0696057416f81df27ae52a60b383d6a94f1064a5054a58eb217245c2888f83d6223aa51c3e50e3510861d7833d0841462629b9188a94309a4406549f985a50eca40549d87562f9249dc3e91275526e61f918b17c951be263946ea93306749fb54978e8a0f5a7dfc73b193d24ee3b9893b0b363efa8b1c78122c5525619e8c02a92740340f154918efe523e2049226a91b0a643c444678d6a119aa45c19f0772078a914c3e90ee64f9c20e859b245222b2906c3b92419521e54b94871531522663d8c7d290f0fa448754859e76395c1b58ee2a9071d543ac8caaa9030e9c0fb83e5247a51fe2cd868ca47b0f940fb83a70e361a34a3888ac927f172491e47878ee607dc1f587a12262469c49f8941113e23a43c38369078551f61d390b6a8f709c416650b3a1660862a3cc5df0a9e198a7dfcfbf0f1551de38184d8a8eb14e47ce5473919a5174a38c8e9239151be29c8516a8db03b4063806f0676054a82dc5d920b5412e224904aa8d7122c2d354698bb24b84a135467879e0cca8fec77327cd251626389448f2323a4460879123fa1252a32c77f08261ffaa31c07528c303bc23991ab04dd517e94a891ea8bb232c4688d6b10d221fc2fc8214a8b71dfc3fb40fd8aa203f2a2cc16f0e9a416aa2bc44d0e9a4e92922c04f2489296e0bb8a5aa8ab1dfc20987fca8a7202c10854518d561b9aa27c82d00f9513640987f8a8971d84833535384e20d3c198482b800201649a9882aa893027c260459d898e06ec470859d2239511ea238c1107d230daa23c3e507d63182a22c68328871a443b252338cf648ca6eecddd06d637b2a20c3b10ced50fe1d383ad15dd50f6340868f0ec950ee3aa8759195d506e33d941a8d131a0434486e6a1b3172486c5439833e0e72a1bc39d072a1dec1b154359a3a33b41b58d48a00f0144803543381563622898c7730f420fac8985431809a0992a17c4b50ddd50b60b38362a8571e043bd8f80a8533fb49d254278bb2) (ReplayFast.packedGroup 6 0x4442a52d473187d527e85d8b66a9131d342c7496391da1cfc0f586450f36258c705548781962d8aa3fc45d097951ce3778ea528e31b7c5f2546d983614ec6134ae987562ba2a31c2e7066d518623185069f2306447c88214a89b1d4c8a84a5b8c4e296aa10c55508ae141a965c05f004d19d633a939ea53b4a748d352c781ee054a90ad2150a0d487627d921ca50f155c187522987622c6a6cbc3e51b2d485e30b91b0a3bb07dc43349f993f210728d8c77f082651328c2c4cf0a9a142a4b1c8eb11da35ac4b14e998cee2d4a74bd3dd1d1d375e97080ea9b0f117c80692e125f6014a646c535242d320e80f9464962709c43bf8413073913ae26391dd09d511ae7c6839e82f3173c2bd412d8c4e5082065c12d08322c4c40680cb07d23a641d390b702f211ac6dc840516a911ae1f48e99074e42dc3b98c35170207ac38d92291b2222ac1e385ed0e7e43dc74540cb874e04b420c8b13101a3a4c0bc846b0196326465c8c830ece4b1c6594c83874e17745c4891124ce23bc0b783b911d20b4c8348c0d19061d34574c6df0f11261622b809d259505e63aa812d08322c4c40680cb074e52041f089850b9e15ec43e88ed11de1e646b588e90f761e2434b870d120e3f9416b8178930b0e9c6eb8cb688d70e9c0968b1308d626140c88d8319724a145c4498588320e9c0968b13101a11ac58f83e9216e51b474c446b8eaa04b420c8b13101a0e9c87e8dd71d2652041f183bd08d606442eb8a3107c22e0c2bd887d04e20b7c1a388eb0bf24614198446b8eaa0e9c58c898515d2173c2bd887d04e223b447787971cf235ac47487bb0f121a5c361846a962704b420c94610c664a1c20c812d28c2514c3b38d99191a2c4c74b8d831966320c54f875902ee01d471a8d87090e46c2a30d461191b04b420c94530ece3232943c80b1fb5323620c875510163aaa589c12d0832514c646946326662c4a74bc767074e04b458f928707d242dc74b946d880a2b9a589cb131b0632cc4478b8896272c4c4478ab4a8c73234a30c419025a514c1d380cb191632643b98083123e3e948788b70991b10640968c8d10164a92646c419025a514c06583a71bae2dcc93a8c8ca8bb115c25e545798d21b7c5f95423876212229f4c0e702b94bde0b79266a54f152c33252398ab20c3a91bc02325ed47be23093a4a3d709e49b851c9a3de23ba741c7670c26180c91684611d0504b609694aaa20f184c301906508ae48b4741c6b30a0938363c9887c8e1317d42f5887e8af71884329412d9d061c2409680cb0af6178464a93330c6619942a58c39153632940fb83e5294603bc91b88a89adf1d643c449a785861bba384c12d074e032c2bd85e1192a366499986330cca152c54d8ca501de1c242b487672876341a384cc7f0c9610243bf819f244e170c29386d1090638347fa83b91ade01dc604457b825a0e9c0658c951b321c24187876723d632bc58d8c7f02ee444442488291f4a24a4a1d8e9f0af612343c447098a66155c2a58a9b163631fc652819128c504b6065875529021c244d385e11846366499986330cca152c60d8a6f184e45c4077812d17b5269e38487552902032c6118d990eaa52041d38ae51836064446a949f061e14cc2ab854b14de518c613470981961c244d38767220e1d541d391c91d2148063bf9422a3932dbc6cc94aea20f0e9c4d3870915662de40c888d4934f1c2406589a7220e47241878b6f16d229442a5917116ea2d0c8f9c0ef025b0cf40965107934e0c3c38480cb220e47266cc8b6ea20f2acc0c8853316de2da4528854b00ea51845ba50fd8eaa0e9c20e88ad11d22bd49f485ef0d192bd62cd91c8934f0c3c2ab870901962dba384c3a7019649d451887090ece269c58849f993f21a324d3c755074e3a441dc94a51b323222384c62f03d60e9c38481eb061e269c57a85530c5e1d541d3864b0efe067c8839035094a43f40b7820b10ae1cfc44b88e911560df43c4842305322fca57ac3e3134e0c3c2ec856915ea418e325877f033e489c81ec51f0b852bd62b4862f03d61d541d38af495ff1ceca324af58c961dfc0cf92270b861b442418ff500d643f41cf816f06ae22624d3c3e3074e1d540f58a310c5e269c51f8af50efe489a57ac30f0a6618bc1d38a310e4a1cec81e859b0b2e174c8318aff1b322bd2831c0ef28ba146a81ec533074e28c481e8553160540f631783a714621d545848af901de11cca39851a934f0c3c2ab8b0308120c3c2a886311f72155c2ec85690c961dfc0cf92270b863cd43689427090605bc035820b073e215c1ab889706f5032e06594aa92c718ac47084df0f7d257e2d292a6919b162c83190668e1351fc4fd44e9918a35ac27494570f7515f60c8821489d318ac274447da182083223ac215041a09bca3684228197233423a862b0eaa4f1c1d383bf08fa106481e864f0b9e194c43e880d11d623b447785f90f321e5c7558fcb1ad623a43dd878b0e1216943ba82150196269c235c8fd02f30b7c73d417184e20ef2065c0ed074e173c32988f51166108c19d88ed0e7e136c933820d02f205c406380cf019613942738ea11d3615f42c086b908d636240a9805712be258c410503d919a11d43158755278e11f420c903d28a62e0a81ec475119a18ac3aa93c7074e11f420c8a312972203458c8e931d56067c1dc9233180e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c474878f0f1216943a6821713e6223c9338783185a05bc85747578c76039c390918489971d648c540718e62083c9c587a3075e024424289bf0dde10243bf87ff0e4a1b7c2e9848516fe26844ce873b02b61e0c5ba932309b611cc47588ef037623a446085150f1e1e2424a911509961dd43b887570eb201c447188bb08a926fe04886df090a1bbc4df8b5293e70f8c92647318e622b5404884850dde1b7c1d789f28e63024439889f515ee07ac4018c0a95ef2d0c4fac3b10122121437786df13e70ef47474803876206442e986450ee64f941f48803123a211c8a085f10f1e09bca358862938331ac20e47318122174c242820f0e62200464986ef04220f8c4e081eb1d4a1b7c5ff8ad502ea508a4e0c801090a1bbc9ed8ea48e6302442428731077a0e9c3778e8f0dbe2b5495f8c0288eb244447a88b311de41e4476873f11d63f2c31181eb032211d2398c3a7077a1cc404849bf87ca24ee2098e948f07156c7258e9c8e6312143778e9682b714ec5ba40918e62056c2f093c902b6083c04886351f722bda048c3a70e62083c0ad9333271618d47dc929d0f060244a1381cf221a32023c1c731041e056c999938b0c6a3ee494e8b6919021e0c4df89c129622faa3c1c40507d21bbc6c08e95054a515c4fa89f312761e0c3a7529d874e48f664090b71835480607b80b902a545864558422a257362473a82851cf143264478ca898d7173c6354e3f8bc605fc6c34c6b915222c46d7904725392d3e0cf877f081219ac913864b0f5215a431c85dd2732170c81086d10906148c30c4ae18ee643220adcae102b52bde5b4888f18e519ae12d8257073d05760a9815d01da14cc28b415b8e622bdc0ad866b07ca07dc2f1809d033e077c635816f16fe107445488ab1f961cfc10c903f040e03b431680c702aa1554647466b8bc602745a8819f0cd6077c6359447186e05bc38d87731b222626455873f21f119ae32581eb139a178c04e820f033e1dfc0ef8c6b02de223c615863922ce3cd481a904b27b22624455873f041618b43358c209313108c19d92c682b71cc457b815b1312173c0cf90ad0742365c5a5861d0c3e520485b874d16fa41945b94b4b87ca07dc42f94a29313178c04e819f03be05bc9338b5282b726241f281f70b9e1cc404e94a3115222c47e590470432195c076853302b60bec0aa4989841e1cc42e785e3013a067c0ef816f24ce26246628b4e931326242f193990efe067c3d1864b013a15a431c91671e6a40d49fb913308e2009c9ec8e3f0cd62d2a71fcb4d0c3e194c47581bb2256481263bc31b28c931ae1d0819f21592bde1d38c1b18f2173c6cb8b689553217c20e47318e62083c31a8fb918d60e9c63b8adb1c7e2bf43b983e9155207ac447868d1b222bdc2cd89fb8bda27ea63bcc6b0e62083c31a8fb9074e44a485b8afc98d71cc410786351f7244a46c183b10bae2dac0b9888f03d6444463b8849061e1cfc2ab820b0c5a31aa883c1eb0d1938fe2068c93a11a16bc8b04b0f8e9a416a4b4c1eb11b305cc244482b8c5a082a398c96911b2083c71f87a90e6225ec4bc943f1562223c58790eb080a20ac1f48b190efe519480f8a1b8ebe482a398c96911b2175c1d887311b0606445c1817303d624f4888833b108e21247e5873f042a082c10380ed0c5a031c649855502b11cc671f820f12d21ea446c877f28ca42ec39887370f521f2c5bf920b143a286c349888f21d632a273bc28b269d38fe4b48b15076219dc619496992d22b861ee820e90573a3408983bd04fe027c1388d81105639da557c1a9240125a688388d9041e25a45579453122251f455b4aaf874e083c3d183e503ee173c6cb871b247a22c442f8759208e187c5578e3f0cad25a64b58aa512d236e4447926707c64dfc570877f02de1e8c87586390bb64fa43ff545391ea22cca5152cd811206a4966544382ee2df2883c20f07ba441a71fc5331c7e43ac5b7899f217e4192883c3b10cee0ec40c89106a7d3407c3af9066a20f4a145a950bf8ebe320a830c55527d1258e19d906091b331e457c83a703224a145b4420f8196083c63144e982de0772107c20f09d24ccc40988d90ea615c48af48d9819613a462b820f11b24ccc40985dd01964f24a5248d98aaa0b4c0bf9065130a2364356944291b3177431b856905a6115c04e910702fa12ec2dc904b017219ae2699420841f032c1078c4689331abc374420f92c613a42f0862b0196067c9e4820f090a174ca298753089e2f94a4d85750dbe0e8446c81e51f7601bc24c420f92c613a410780cb28a642fc405866b187d42fe2e487530bc2067c3158c3f1f72156404e90ad0c0618140ef83a102de42fc7d288d7123e24d43c486db097a013c0c4816716c645dc60994878efe1024913839f06420f5aa29c20f0196315a49fc3ab229112662e9893f0b421262274d4ad290d083e0658c4712c60c3c2ac80cb041e174c61f420f819652b44b1945315e21d545b181eb061e156429985d9033e4f243bf8fb71e6a11c4a13816f187e18ac31885d917ca527436f8ae90f22247c492885709d23eeca5b820ea90f032c5784d0b8d6a1acc82e49639026342ca4380cb18ba311c2e7857b12c6304c869879521763192a5ad09b296705bc44854af901a3a4aa56c0cb295a318a468c8d110d20852a56d48714630eb4518502fa05e) (ReplayFast.packedGroup 6 0x104c3358c8291b3173c46c50878b620e7a83fc6211f1541ae1d08398a00b09e41984e9d89a6031274cc56b24c93a5e0e482ce99ef33dc61f4e95833e0ee49c24d038116522a67bc54714f93316310846e99270ee49c6416d86ba05b2629c61d27dd312e0c8939098870e9c84a4beb875a165257bc649219527ee231858a924b249429f91fe937f03bc4c4d1ff124b168c28d4529899e152429448e3881a428246cc3ad22211e4634987b3210d132e3bf929e8917131c0779206841f21947e588cf11d64c1a048c75921e242ac3c440838a7647249934069927601a404184cb26663172041c083127601a49e485dd11c62d8a041c069010651c424286ef0ba6083c265863b12764ccc0cf848b0a660244311865111b2340c68088ef0efe1e44471d27b18ad1e462e985dd20d61e42245c93b00d2020ca3884850dde132c999820f11b2122c74e454188264f541ce415584f24f42041c93b09964ccc0348c5d127626fc04e85e3033e077c0b790ad0742132c2aa854100d2173c5b181eb0c46194c47588ed11de3f2c39f88e92692031c0aa80ed042a16940414541899601a42a08555187d150649d85dd2792132c4df809d20ca115c81b44cb80d2311c49288e3127601a42a085e12792315c5f2949d099515062a08af6924b01a410789890c6a27ea471c069188e083c31c893b0bba067c79a8beb090a257c0b793c900d215046218c5d061e14cc2a880911896247448f892503761cfc7dd8c530ba62f94a4e8c4f0dbe44c423984c7191a145c609872501da0d2c4714c5383d618b42e98be918a61b7c23984c7222a01bc1a590ff02b9312e034893b0bba4f245f585d318961dcc5a78be49897310c0348c6488ff11fc2e14c43841e24ec0348541271631725f5c20f00d218e44c489fb9f7230fa2a0c54113f52d3e36f83ab0f1d1506034893b0c9e262410785dd27921504327806911b1150631c85dd033e15a4325877f0b8611c4a388c470b9e150430f865111de1e4646085dd0f22489424d498993122bde0348c5c931301a449d8989013a30fa4c4c069131230f4034893b0bc6173c880816f16b62b3e31192308107020c62b4989931227ee0348b631b86315a4c4c93b0bba44040b7861f0b9e01a49188b6292c710146cf493b9312258c04880691276155c18789c318ad27160638206938706441d6911a933b0054011818092c701a4578896300d206444ce89c3138a312c62187732379271603489c32232315a4e1c069188e270c4b1899d00d20c3c2a88c4f00d2083c2ec80910c6a18b423985d7032207ac3228c650ee60eb40b99111218e211c424874d11be1cfc97490f719ed270e4b1820f0c6a3ee44dfc069187d2676894820e931301a4578496380d22bc449dc09100d23174496c19124e12366242881128e520fe3a692589057419c2c885db1fd9200e30e81770eb24fe22f9c34f26dd122e3d19465187e1cec23ac53b189d0f561d683ab159d02460348b62810b39d41408e7880d301a40488085279248342f085dd02de499c864426f9b22262420e4159809a0622048c3a704de0564042809107aa174c23a8b1d111e1dcc6c889fb162111d60f585d311b10f562e983d488d71b1c19943d587d207ac58e888f02e632c488885d9109241fc39f882b192d09be1d38159010a09bc1ea8b1503d643921eac3e9196d09be48888f5116610741f4847516390566107912904de083c3d1808503d602442e98b1503220ec433b8c3307aa1c9449e81730676444442388491f7e3f2c0dd873f08e60854105820701da17ac06385150a660562137c08500d2024410783a70efe244447a88b311da1cfc47581bb0c461e8c32581eb0ba6365c6dc888f24ce0f8c211820d02e61ffc063897d15ca25fc58887250e764b7c2b48639161211cc29d93bd0a361314076861912c6024c810408580d202141378b7f0bc24f221eac77f242109be04280690122174c9e4920d0bba05bc6628b7882b7013c49640858e62056c0488ab3170e06442e986450ee60fa49f28803123a211c2f985f9010a1e3a0adc0690122083c398848b22f22acc5bf81910efe10249138725133e268c3d1864b069e09c439d815b16ea4c8c8cc8473107e23ac4778b7916de06ec83c85690c724ef428d826f098a03b4037861926a6054c90083d501ca11aa398c3b11565122e74c8ab2810b09bc8d3848b247501c6802826680d30e9c0428069127601c439880910ba6300c99989c51386302c3a78bf2810b01a4038873115ee083a034c9bf012224ec0388731041e01a44ce8c0a80d3192c48888f5116623b439f862303d612140cf877f17d615a42ee8f35169e108c2e1808500d2258a5f5c88f17fd27d629d8bf8937f01c4398820f137e0e9c4fa4af7a716300a4facc0327162f6c85b8c0a937f0e9c4df49f382de40fa4dfc93b012201c42e98d9717b5267648888f51166443a4afc58b231a419a49dc071168520fe239932311d606ec90240718122174c36f83af107e07ac3c1820f07ba0fa41f280711875238e20294008f071e0c20e483f91c6024403884850dde1b7c5c383e9107d238e03883af01221b7c2e98b8722622d4a3c1c68d12be22b210bc3e507d22d5a038c20f07ba1cc403880910dbe121410786ef27161e8c10b893b07ca30ca10bc3af0dbe1dfc0f585d3090a24446cb88eb11de)) (q (ReplayFast.packedGroup 6 0x94c059805710292396472872caa1b177482e5343850e1b0c02e9342aa170b040e783bc9603139c2b98b00aa1308f4034523b84f248eaa83c237297d5416805892aa14705d4851550383fe0f8c3279304a2770cf489d5501845e52faa7fc2371b45324e0cf8c92a9d70f940fb94ea8fc70fa43f1421b9196218410d44538d52114c39ac735049d27160b789c4a5fb014497e54fda246185c8f054bf81fe4f028d9c24d0492066c8d944258c5205d41f28424a11f0edc3bf839c927711cc29e851a8fc343e43f045c1848e24ea114d08f081e1ebc2e094bf0451501e3178173280d4e461d88af5272143ce0b983a521e6081c42b873f20f222ac0d88127084543ce0928123084643cc0d854ed923e249c494873f001222cc0b983a5040e53b40d854fb82e64c5698a81b0a9f3006407554f782de081a104c62902ea0822a7ac8bd08a953ce29e919ea8eb18b40679474a9e318e430c48a183d62282860d0c1109d53be0cd840b236544ee89d8910a05703b408b902b045944760f580cf0a724472245c48b10a553b60908422a9d70e940bb8488a9d31c0426c40e58c2a18142aa845b01ca141aa5ec19b2979539e35d9430a9cb170c25381e4a9c7096c12b8394a9c30b0c37554df8d561c8aa6ec417021e1ffc30986170a6216fc11654db90024f12a6cc1cb20b541ee83d8652a9af1d641d690d8a7f305cc31193f8a9ab02dc0754f4386ca3d0a9a0c6f5298a02c49a054d384b609641eb50ef8ada0d8a7decfbd21dd53460cd8224a99f032c52f4dcf8eaa1d645e24d7d9b9e04546be51058c9644127d9c19d1f6512963ac8a9280cb12940328482a99b095c12c8334a7e3192c3f593f0a9970fa40f587951b22169434654c98bc208f49e446c98d92127c37748c38ea645dc096c8c30259531e0b383f306c5444e3149112a6c707640e285c2903700bc9b1881b1ef15316351933ca9871d547ab52a78c664a9aa60c7551d21219e3d081f707d6219a935c17324d50f0e4758fcb03ee0f94661818d078552fe9dd87fea97b08cc2f094bd241946d687c91b4a8b3516486854bda692089aa5dc32d21a936d62e78db5273d52e61d890b6a1bb05cc1d290dc810717342398082a96f40344af54b18c624034a1354ad81c203a40135305834e409290fc537260a487c4755025844e40941165251888a494226bc4d70e0a185c06244c38ad615b4306860f09854d9637a9364a94b3f9437d549b8d9a40b2a39c36b06de39caa35c0b128af1bd416d543f895e50fa43dc039007a396a136c87b110a09b400382d8a8a7069c8c68617045950fe35786eca86715642ef8662a83b08f47ed50998baa4262a00c11300ea50ca9fbc16f265d4ece0cd81e5276604ec9f7c1fb044922de11f8fda84bf05dc45b825e891706ec7e581eb091513ae316905b274a05bc22684eb040d04062a88100a34302742f1863708ae0b4c2aa8e3f097605f482580df234148ae0f0922b03b94fae9f5837106d63cda9f5ce5506ca393a9f4c285052e3be29f2ce3706d63a2a9edc47b097d4f463568764a79f1354298539d82ca0812856c19f047642b29cdc75d26253f36316862f19211b562e786d49d1f07ac7e64e69846e3ee2437c86f20b520be7478e6880031a6c2488001105e11429c2d36905a94dfe7d08a8aa4c724dc8239262a69307940f0805f00824c9299bc043264f1ac4132519b8ade15a40c447d58faa466a991c31308854c1e347801706c6062490d8398a553066c11892a8a5d717740bf93eaa5bf066c8f851978c56033c8cb8e0aa58f1a5c36184930dc1497616081d50145446e878817b11ba2174103506ba77649726c3c5db1b0d227629f911a878723ac47a889d11660f0c20e835720d514660dd8daf0a314a7e2eb83b10f154a76317873f1ad62a2c5878ffaa4e3214c4978a8b22ee2c3e0b78b0ea4cb177431b92eb20d149364028210a48f0a6499e4edd815e0352738cec11dba0a347584e699cd239b41518e709c7738ec1b78ede9d1f491c14c82951d1d491e740829d1cf948ee135923ea463187c2a28654a43f190430f921ea44b399c7ab83711de148460b28180a37f15a42b6876aa31b1dfc3ff45198a3614642d091bea2030d741c0802704c20b32080c101231a08dc30086050a5616fc11250ad876e42b2492c53f137e23ac4929100a41b066c119822aa4171ebc3fb520780561a5c273849108a1480674984371cf947fe0898cf799ee31728e5c3e9074a10723c6c5cf0f19472611d93c8a37b188c32951a783ee0f9410c49bf83763f2c4df420f90ca083c46785970a35440632a86570bd644028d2c6210ca926260778fcb037642bc1f187fd0e4a26228ccc08f279d463611b9336a30f18548d2416d840205b28c2c77b241531c62e78c7089e713cca0e5003880a400a0dbc5d5036d45062eb91caa26318e492348a18c422282499c2531265446e2a38c6ca21f134438248798c4221e42bd510d83ee36bc7e587a1273944062cd88d0924b17bc32a48d181de234428c47e581de14fc3f2865507c623ac3ff8fcb03761c9449250ff8a8e4c8a3f2c53f0caa42bc47547e39f9636bc3f187e50bf24e6a87bc3c707394396359876aa1971e543df5089a11206e2864c2e7018911d623a8c3ea15f06ec7e580ef0437086c10c85a3230d42ae0c8821a98a7173c62950958efe) (ReplayFast.packedGroup 6 0x6ec4a4864f002e0084ab780eb0aba101c86a8f591bfe03b428c87db129a033c8698a02929b263c9d88990929318e4aad461b83fe193c225856b129a254448888eb0376102c2ba80ed2762254c9da956f260911de23b8e990f26556c869894888ef11dc32783dd0c7915de93c940488ef186c4fe81ff140a112c2b584db276a11dc2bb8949934a49ec50a45778f2a4e9c43e44778d1e1a043b1864f101a27bc4a48a19146a15dc4d48fa703363aac23b822f12c93e9e4f78a19146a26a4851898693fb27f47b0c64f04d127f63d78e99089615ac9da86391ec2264493d89fc9ec3435450285cf280a23ac0dd85370f5e03b4959872523c13a8e09f8137097539762b088c3049927de07389f69c77191c225856b0c6a4e5a500c09d1f5517362e68c8d0376558a2bad1b3259d11de2e3853f0caa23d445988ed1ad63e9447581bb0aea3e9c3de87bb007617e42fa87990f2e1a84884902b2662145c23b925093ef111c22585570c66141a328d09311d9083e31181eb0a7e03bc10789bf0ca125c61208210884b10944d148c38bc6111c22484b9097602849d44425884a0f7c5028425118607c4515879b12e228044fb8e3b145525c62e78447280a25c447649f792fe45444fb8637274d38eeab7944d142535561188403034e423c638d4fd065a08aa4fbc07913ee23b2461ca1d084a268c6389091145652fc4618a1298e3268c21283bf12fe3554515957718e2284c5178e0b8ee6535a6aac9a3088e42e4509938f274a33f60b7874d0d1131c631a864720e2544a461d3f7118527de317844708961cfc6b5820d23c61efa4b8cd6b0e7e188c0f8879b1c16487c3df84e71aaa10e467e495d8c72111c00b80250302162a4acc4032555113e223897312e2260c4bb85350ea6113c7b0494b8ea63a8a4a2c9770ea6260a2bbca190ea628d2212c57713ce10944a289a327422444476873f129644fc31181f1122223b439f820b02de25fc2f1809d2916429a4a5ca130c4607c448888ed0e7e082c0b78db5088e176c2c5858f0c0618e43a6915112b125162bb842527422872212c57713ce28144a5895d143a268c31481f10ace19042b584490bbe10944bf9105145e27dc3d08945273d109621294b9136a28bc3bf955492bb268c509894b12ba2874223938f274a05bc3a68689145527de50e8e3b140125762bb89e7002e176c22386390b1600940c0947d273228ba4a5c577088e252c4d189110c4623b439f903f02de257450985db2ad52576311891111da1cfc81f816f1ad6284c0f884470bb60b4c2c7874d22ee25749518a029297279c2bb89a30c3a15ac22481f1122236d4a2688ed0e7e44fc10689f7129655a44b249f7818e193c2b58449019e31c44fb8c972ad225ca4fbc447089627dc95e4c718ad6112451a9569130527de301863b12b346c451a46898c5e2a2c42e89391ff515de50285770d12256431c89f7143a14ec638897f10aa268a638c4470bba268c99b858a92b3284c4d1857703e231c486246898aee28144fb8a1d145614ec3cd862125e64a54476457793ce55d4344856b089227dcab289a303e2174c00b802512fe0ec4abb8a13030618a40ba95730aee44d4ab88a01091e12444ac85571cb955de2238017004a06049c7557593ce51f451755138f46544aab9c62d089e15daab8c3b100ea453aab7c6371b3555b62b584490bba4412ab5c6390b1555a62f19104aacf08dc9435453882a514aab2c5e12209450e3de8d6b228538ee223844b0c663e4c2a9880b0e42141271cc32d0459362e6c58e3906d20db471d556391d65012ab0c3ff2555557e3a68ffaaabb3fbc9ba5033a0664442aadc7a91d31296e2e58a5aaab3091c06555578bba162a74cc64d03fe3a62a5fc6311b354cde0b78edf83e2188c40c4d8b9c72362c1b3836b1dbd0afe15f9336846b08d4a5f55558c9a069c9ef55538c1e18242e1513d8b9a44f2aa8ca9d17a203bc653554f903a229242ac62310a947461d691d0aa9b0f9461d502fa05e081aaa5c63920b955263198662aa8f18d433155458efe2042079c6f301e5488603c817324413e263a28fd7281e00947c453358dea4cd2931c4fb01d54986310926324c1550e42992a29acf045c6b355418ba64522a9fc63b15ed4e163619384a9b71034a6d553d898212f422d904aa9af05cc31494d6aa7705cca9a4f2385063c8aa9cc38b0b8554de3d091dcaa6b1dcc1d3826eaa6705cc4485217882a069c90b9024a3c71c1c8f15525aa4a48c2a98c0cf24623e841035139867a44e2a97c3b72445445e02791168a831dfc2a051ab833608bc83b4cc38ca6166c661467587ce19d2866c73b29f9428e1d890a2891707ac24590cca10717548415193882a464a84cc0ef0a7a11cc0c891ab213154b631988b6aa5707ac3e05529802a2674a1355278b8e4c4aa92cfa12545548e0f383d6aa430fe4221551f86ae22541bd551d8d0e1e041b18398a3b301048ec551b816a3dda77dc09b04913bd677d82991de9194610a88eb0b361942a8cc5550a15545e293822caa2b01040c35513804200941028e9891e307ac478551182ee314a1c7c38d071e48eaa75c2391b4553860fb8f90a23b08d4891483d8c5a4472396c5cb29d512260f584888d8b12a4a704513871e170a079c6c50a2603cc39688a71079543e161842f077920561ba8e7284a7))) (q (q (ReplayFast.packedGroup 6 0xe1ca328c031816187469587dd0da90b7615b82dc9e6b0a5c0178f2310e220b47478cdf10e6239c43590110d3a4d6c69a832d04a2347a77accd1065a4b4469a4a6584ba3a8c233830885db04fc67a42af855e0bb46604a0589b613ec01e8d2c8933198469c42ed9a4a299417642ff943234a415b86ee85db34bc093802f052e0bb479142af998200bc50c8d29093209fc16182af1e4634c468f887110e6016441688e714ca34bc24992c7140a34cc17f8cd094cb3bd469c44678ad212142488d2d09f2119a24cc34b1a723bd4660802f09322994791cf790d4e1a7469b8a231a612996697886b20223bdc66f811d14c93bde18d83131a6a4d3c68f4ef58cc233d224cccc10b6616a414f82851a62347c37786cd093212ea751c5691d450ac62b5856f04ae018c01386110c1a0ac4051813901893b0e2b4856f039e5452759c9fb19e93ac64098d389d5b10ec67a4a238ada15a4511414782a233d2054c03f0b6616a405480a3028e12e2751c4850922124c696921d1a5d3a3e02b811b00f939761968d349c771e146984a1986e20dcc6718d371cba34c414e8e7119a215bc81d8e3b1a5a28646604e71808e466a50ccaaf1a663974698849114312abe3e88aae9cbb15b47fb8d389c7715a42b78041031111a630685690bfe11a26fec1150242337c18b8d2488d348542344d799af233d26d2c03f0ad615bc05a92ca9af315a42b781c9030516ae2d485aa81e704640794b4f86e63d0a557c6b3237d2a362a38c6889c313846fe8f6309ca3d92270c4e11ed6138c70144e189c2139c6ff4a35884a0922513cc3f0a8629f2511c6ad0ed12876804890a9437152c1244a1989ce00f250ac2671fe61bea505c6f7269e3fcc16c4a058056048c03e40f380ba02bc0794a038ef6413247fc5211d41238e34b86c1121223fc37040318f5e238a000c0310001093e2a29196807b00f4127407b805601ea229c03d08a527fe0cf908e93fb1764a5849fb829649724fbc6a3209d25ee2b7897a88ab1aa422a49f18e824f424f7c6231f9925de3d88976835306a48cc40cb8f6e032a4e5c413155d26a69d1801c934b18348c340c3818651da4cdd14b00390ce6a668338932f175ca1149918f5e521a4c7c40920c51676320859c9317177489849878ba62d3a4c1c5d723f525ee2db93ca92671bd449949778ef6286a4b1c78112c50f561d383d492e718dca1049438c6251a222ac03d08a91f7e3ef8943127525ae13d839c92cf066c79a80f492cb1ec48c2424f8d524b041274955800e000c9aa8f78867f1bdc19f82d692a71a8c7bc4951806a139408c80d488bf0f440b58fd688b7117c22d863c929f0dac1b78ef0929318dc4fd49458abe36942b1429192922514738828905223b0a4a4c9491dea0a5414e8ef692933ac475682a31d65251614082871e4522866d982851dc11f6e2d790868ec74ae472045378a6e2a32347d30d16291a06351933e88ef069ca1b444f8cfe4552224c6231d1d0d6e39d94dc869b1cec0cd8417021e537411685bd232103e62e3884a80430624013819d1b25007607c8a2b1346008400e844901f211dc4f3864f114209a45174021803a03e44d1847703d60d343ed802113d6260c0c883b106b642c450a4021803a268c23b834d004228c44b74021803a03e44d18477069a1f6c50284490426032c4a480211f4e532c45183b11289008634786810ec6090c85d8661004227dc22790a31425252600e80f908ee0d341ad87db842655644ef434d803a03e44d184770fb6277c511834d144e230e1f490fc8fb7007407c89a308ee279c51594bf0bc24e9c9cc88a3145d11de1ec84488897174c29e90e0884b18d433495470bc2090a1a6d56d111e282a07cc3dd089100869d088c30485007621289d3004203e41a6897b136a112c2b5801d276a25244ff9119141500761a68021133603e44bd89b5002e1a3c012868114460074505876303061d4c0ba90bd11ba3e94414891f2722277c6d183ad0862394a00ec9b520aa26d41a680211446266c07c897b002e009400e8955287a06043ed81730eaa27c405280751af10d364da81ff01f238eca75834d06b7176430d434d9456279c4d18a13214625fa07cc9b5089241cc4da844920ea00844da8449089615ac117899b12aa03e451193b5129227fc50580cf223503e601089b5133611241fa89df01f2289c22387b7101a50f41d3927522921d5450585c51eae072c2c740f9936a1124010840f06b62872010c9b5084a008407c83f513a503e65028477084a0f644e5896b1316188c07c89bd076a25ac4e5853b1316420447788c1002e007411a834d04e2253c05282cf00ea1b6c89e494d8872368a23bc47708921f6c1ed93a688ef112423b87db9292176c30dc447002e00940c0943d0b1d11de23b880327f2265a23bc449089615ac23b93b51306259c4bb85778b9e4eda23bc96712ee173c502857712e500864da8021089310944e9402193fa11dc4a4802113d6435c4f7402193fa11dc01089a9089226a448888f51166261c1d895030839112648888ef11d2252451a85cf0c9a066c2ee93df0ede310a010c4771292193c01085db089255bc6d1822f1cb9157619e812a8893111c224855d1b463a8c86a455d8c9e1572010c64f13fa11dc4a4880d140a415430d80210abb09346d140218b9e281429f865711d6) (ReplayFast.packedGroup 6 0x1f760bb8ab08927185c24993048e57176446646f7833e50b40e583988dab177446646c5890a114a35bc62f0f26180c39f8d6b04163e8c3de461da866090a2b5c173132d14c60e588cc89f71e8c3d783e089331ebc3d194aa892710540d382330efe0e640b8c171073d11b630b912288cf0d5c1cf443b834e03fc116442f8ade43ba188c41129790bfe205921285db088409f824885bb2cdc1f38b4685631a8437984e70e19061e30685690bfe401c7f484a90a15056637b935d0d822214453872a80ff1f34405407d85460d0203dd3351fde0352000c07b1a22000415f807b1a220004021807f1a4a18342b485ff1a62061c696815919a20abc69b807d1d860aec67186b70ae634cc28684e717de0a34158407d80f63444157807d1a6d0abe2b685692641061e03d8d11060215a403d8d111fd2000425590070c1a17fc181850a800301fc692807b1a2218342b685690bfe33040c381ab055e34c41528159060633446998121000234b48038fe90a1615549908a930eb234da000c4e700010abe03d8d11055e34a4660807f1a4a18342b485ff0d62288c15e8d3706023ff4a188cd1060634b42868ce31a66139c2b98bef05160ac61b78d1f0702349a0c3c07b1a220abc6948cc100fe349430685690bfe061c3588a23057a047469b83011ffa50c40148cd1060634b42868ce3024234cc2738b01202622f40b9883901b5061e03d8d11198201fc6928d31054a05646688121060634cc34b81871a5a124490384e71176243448186730dc1061e03d8d110c1a15a42b785ff200e3fa4028850b030e15546718a3f02ee2a4a157c07b1a220abc1808cd0855f0abc660807b1a220e840548ce3035e16a42db81e300fe34942b485b302420ac48038fe90982155451f42b180fe34946608121055e34c403d8d110152338c0d782a11a5a00042738d3306ea2abc69b42af998201ec68883a10152338c0d785a90b6e078c03f8d250542056415782ad19a201ec688860d0bfe3ff41818d2d0a1a34cc2738ad0855f0e8415783671a4d0abe2b6856f0b6a16dc87b836282b301ec1808d10828f04dca0a41398aaa055a08ec2bd264d02ae2b485b30b5212fc26084fb200d02a62b4856f02b101fe03d82f51a2101f671d8d2880f701ec03e8ce280f733d40548cdf007201fc698811d00f6347c14386c300ba4b24791407b80f6052c50c8d2903aa0b04055843b00fe16cc2d482b1008a12e430885b7062208b424c824a823b2864694807b03aa02a466f83771a6e00e403f8d3104ba34940a38299007e050c791886b202245b468f82b5270502a61bb8d37007201fc698869d00f62864694825d0b6616a402f8139023a33d40ea82af1a4a0a64791887311ce051c01f80a923b61214985935b140a34d424c92b6855f2864694807b03aa34b412e813900be01fc698860f0ada15ac2d985b5058227ec18b843b015602a400a848519a20c6c18986d90ffe347c143803d09ce34cc69c8f811015047650c8d2900f60ddc69b805f007215a40229219090a3acc03f8d310d3a349414c8f2310e604744738d1f26b6397209cc1390262051e5578308823b01fc69886c3050e01ec022887311ce21ac808825d0ad24d5c66f814708da121408e41478d061ad46d28308823b1a7414386c30dc101fe03e8ce314460ddc69b407d80f601046bc407b80f60b74692834900f901ee176807f1a5e33040a38cdf023a015c2d9860d0a560b746928a191a5201ec16182af005e3c8c5308a6310e214eca2742ed85ba0d2c692414799820b7469283131a3e0a1401782ec80ff0b746928cc1005e01fc1898d1f050a0bb203fc2dd1a4a28646948ead1982337c02b807b05ba349450c8d29055e00bc308860d0b6616dc0a3807d19ea3c8c438882d05fe34b403f84850aca158c2988319045a286a03fc02f0c2218342d985b700fe00f40d584db0496158411683190a610bfe30685b309521abc36285630d8e14c20a3c2dd028e349203eccc1050a347c16e8d25055e183c2da93d5102234e203dc2dd1a4a0abc660802f143234a4698829f1e4621c4416807d02260bfc24284931d4601d46978cd100f637f466f842f0c1e16d469c8811239a158a17fcd31198200bc14f8f2310e6239c34e82ff26b634d217fcd3100fa044c660802f053e3c8c438882d05ba34941578a191a5218442db82ff19be015c03f8cf5035610ec125831904590bfe16e8d251a623304017829f05db3c8c43590111ded01f6660802f053e3c8c438882d1fba0b7469282af05fe34bc03e8d3505da33042428ea319a2119c26d80d5015e337c0a0926e88cf12140a3856480fb28646948cc1005e0b74692829f1e4621c4416887305fe34bc413886b20220abc03e84671a6610bc48487b71d6101f603e80571dee337a17fc49305db01f402b805919be0c4c68f42dd998200bc14b8f2310da222416e93591a5d0b76660802f052e3c8c435901106760b742428a651a620bb466f805704ce0bfc68f42ed85ba187424282af0a420bb42b1461d99820cec16e8a650c390b76660802f052e3c8c438882d06762864694825d1d1e337c36a8cd10612048403e80591a3e3bd416e8d308dab330414b802f1e4621c44168e8f19be0abc09a8f35140a4adc30ecd310a66330401782971e4621ac80882af143234a430785691a6a39dc68f82b717fe)) (q (ReplayFast.packedGroup 6 0x32a23fecee106ce3b623f6c4010f26434c301846d03e21eac3d187ed0daa4abc65447f5a87645423f6c7ab0f5e50b40e586708fd709dc1ce47e9802246ba37bd3f3285118fe0cf8613a4760e7a2e3c26b073d132e3d18812893312643d784cb1825153e03a9314899706cc3d784cb0a9e30ca265c7af078206cc301907108da2e845188ae487831ebc1e08b5288971eac3d783fd033e0edc338942d03c10f060d983c123ea2dfa1e0c44b100a180c45b83c103661ebc55290711542132c1fe877f0eaa1eac3d1864b0b8e090451b86130ece48cc3b286b90d6617643958fad0a6618fc4978f8b0c562aac98b8a648c7f262439d8aac8c274fec21883ab281e09c455145c7889620140d987550f4649348af43c18afa112c1e0907116fd16761da925687830f042be8b7e87831e8c1e08767089606cc1d68755100a4fea1e0cb31075a175c30187a30f561cac0b787af2222211c7e583c126fa2d4a1e0c3e30c061e8c3d5872b02de0eb422585d72222211c0c881b30eaa20147d6853312e21ebc863876f0ffa0f0452489890e762d321e0c44b07c6180c3d187ab0e5605bc0d98755075a175c8888849112a0dec1e086030f461eac395816f249a20140c890c70ede1ff43d78431281e0c84788444b89322d8a21fc1a722460ff43bf844b073210fc265457d8366153e3aa8e0c8a230ed45894403875a05dc3ac8e52841f1cec4928b7683671e8c5c28617041e06cc4ac84fa8367083c3d18403093206cc2888c6303d61eac3d187af0c06132c3f487ed100a067c1db8399285a1b549578caa8a231e8c3018bb1179611b640288b6880712643d18403176210043d1840309322ec4236820e89271abc356905c88db1e8c2e787af174607c43d586030efe067c1db8399285a1b545684403841e1eac3d187af0c06100c200877f033e0edc1cc942d0daa1e8c2e791bd11da1cfc0f59113195d100e3d18499041e1eac3018dc318b24bdc36a420f88da100c10783ad0f461ebc311817300f218fc47681910e7e43445d1446d8f4613ec65a81b30a21100e10781b309321eac3d187af0c06100c2a78c1518be07c423684150bae431462c872b285a124a2a7c1b30c2e145626584392245100e0b987ab0f461ebc30b86030c464aec39f8fa521a2305420183ad18a630bc03c88ef20f2286c0d8818d0efe448c88e84cb087e29c41cc8075285a240c60e4511900a132a107c7a3163506ce3d181b3041e2c6a245c73b1615112e0d38e39073d083e3fa84fb08961fac10783b713fe0c54221420f8f4632d411d87f50c2e4aac39287a30f5e122c288851502f62f1410792b08a2b1e8c28a854f11222f122a7c7a30f5e14542e7854f262630e22a7c8911b9d145642b88d718a632ba288ca711526171c42a448b8fe61fd43d587a30f5e180c37b86d488971e8c3d783e10fd6180c45b87a3163606ce3d187af18721e8c2be84990896317c0d981f102e61fcc3f587250c26175c1d690c51956122c54b851117964444423884924be06ec39f8ca121a2081c2f589ef018e14544b9847318f514463d18a970c2e4ab2245c44b0f4615f4530844b0f4615f40f885d7218a32ac1d681b302e606ac3fa87250c2e1e4c2ce88d119222f2c24585b10bb608b463d80ed00ea24ec46481b089171fcc3fa87250f561e8c309860f0c06192c466848b1a16118428680c725c2081c0c0885302c63e140dd85c301da468a225c1ab0fe61fac24c87ab0f46180c325844b0bb23eb4395848b0cf6342c288854f262e1184532454f82e61fcc3d1854f0c5a434442b9079137e175c1d68c51222241c45e049bf8a3e554c0c68a1a8a9f1cec64345118c06112c2ec81ab0f461eac395848b1a1619ec3f5821103661fcc39284990f26192c288854f061616745328c4920e209044df4a658bb2184c30786031f26143497081810036058c91f49bf977a2344544459d83e218b42ce885321a123460c881f1137e234442985eb21a1153e33d860f0c064b9c82e801b02c6117491f448b8c061e8c91b861b0fe61eac3b2906f25ce1b440b1955288971e8c3d7844b091609041f0448b835606140b987a30ece50ec71a444b8c061ebc3d187eb036629941f09071089621542e58a92889707c40b987eb0f46112c5f78f930a9e2c0464e8bc50916322a5f7c1f118ea2c062e590c4889707c42ea844b15a343145e2444b83e205cc0c8844b2106212439f9113256129960d5818502e619a41f08431075a39420d9c57d0fd61e8c3d786030a6606cc5328ad11f5a198c2e285df07c2090442a853d18fd2b463d18cb494cb14cc2be87eb0f46180c3348cb4836715f43f587a30366298639d8ca094370eb497841b38a661e8c3d786030cd23eb433185ad0b8a0f8429981f102e61e8c309907104822154652852b01da2f3c0c8821510c2218c39f9079040e048c0d9485583e24314549457d893215f442a4a198c46393242ac7f50f461ebc42a8c39075a392242ac7a30c2e06340c8822d179d15f642a87a3153603b431187a30f5e185c61c8c6321a207c44298fcb223a15f45e7485581da1cec39287a310aa14fc65248558ba205cc3d187af2102215447588ef185206ec83c851b0b460eb40da4a058026029a4cbc77f24bd240e2ed88cc917708cc7ed48a78832485a416d0a903bd00263aa887f126e24d400488e92281) (q (ReplayFast.packedGroup 6 0x14660da87270a321ca632783b707f608c41a483df1012110a393c5fb036919e60d385108bf728645884519996244bc5e141b596f206d4616442b85c61c120dac1b507b210ac5e18f3323562a4c86a80ed0c9e0f7413485191935167606f84d3040603dc8644519941a28446588519195d166629f8c9a8b27025416445198a7e469447585190e521c9c4768d6b0f2a188c66287bf0ea219e2244c3a7084510ae1ec8c570c9e0f74134880d0ece173c48888ed11de35ac47483a71b720fa450b8cb318861d543ba87710f761e2434b88fd05be3c6a1fac3f5178506d65bc81b518590c361f1830d041506d6215864f0bce193c2158247162206142c984890fb210240da44898c9e20442444593925a2eaa0dac07911de41e4476873f0ba2188c0b983a51c62081c0da907b2222082c1f8802b031e064c4d789ad03de553a244c1731c6d10ae616842b162212246d181850b26166421c90ba8b33501c65945939b461f64218864f101205cc60e4489962210ac03c8623091205cc477907911b112265e28dcf244110ae1ed8c2c872f037c890430d83d240920fac7af03fe193420791d5137e3e520f9c2330bc254bc1868041265d00b60c883e90f2a472c3a8875b074a22a445588ad1b221a347e587e31ad641e42cc877703e607d485590cb211244443798057005a20821aad46f14663e720a7c241249a48e4244814f19021d545c3859d18160eac36f839707b230ea0a7c48904820c3c2a885d9029e0d548e48b0923722dd21aac489048248e42ec814f06aa11cc9e48af923722da21aac24124721764555830f275e12240a7842b098e1dcc3ca8d350a6647dc392835507f2405409d9172885731a42e98593075a4724581414f8912090491c93af155634cc4d4830f0aa208442ec814f085631a42e98593a2922dba215c24124721764108830f155615444d493af1a6612240a7842b18da174c8a48b7488571224315824124721764108830f155615444d493af1a66053c2638ad516d21d543ca8643229246e4237859315f224dc2fd842b03d62ed256acad5091218ac3b987550f2a174c36f914295ab090491c85d904220c3c555855113524ebc6998489029e2fb42e991491685053e3b987550f2a14cc1d083ad07562fcc5fc8ad517da131c215819f2a5e364c2398b931686053c09d91f707661c945ed83f928c516761209239275e2aac3188d35061e15442ec85690c8e4f24698859c9a6b18c42ec923509262562698cfed25f61bdc9c793a50d161d0c5e0448984824ebc24483d918711226120924d275e34c42448b849a6318c41df82411f7217649d7924d061e30e44d48d309a671a0ca2289588857259c21593b29a632c6c65d8c7f1452174c1db91c9276630245e786df0f0d12262eb83ad02e632ec11a8489179d342e2ec94171a162562697c5fb126e3e2a39ac63315ed001e003826688ab1cd422a4d2d804600540e581809a57174483d4d299e623bc414b8dc69417282c79b8ed906e63d1a693ceab06ee38da505ca0b1dc20db47ab49339d4e376473d89331d3534966928ee11d8e0a846ca4d259a4a36cc14a8da69a4b0a6c924448987d6122268fc56929e1344e348877b004e0d843a54085810a3a12688c01b001e062267ad00b1f61338e02380491b15337e138847699a3067c8188271286e0e740b3921a998318e42c84c9d86ea37e23fed3eb0ffa3902645c4d1239d1bb694c86ec990f09ac94c829098eb48bc1064c7186d2344a629c1c9185f01040c04c29885e30a2304d2250c120dcc1ba8e408c1339541bb8ee08bfb17f430487d69853117c30c4c1d875a39525f7c3ad02e6175c817406180c23eda5e0c7e924224a8239bc7370efa523a4ffc3fd13fd2ef63bf81a718e20e725bbc01f263d2d364aa938496030134a16867f04c919e634f867895a31c848ae4aad82de25c2555c241250d2aa631794a695131ebc1eb4a658c4e1e541d887732289140e35089030a061c42530c623226e3dfa505c36506d23bc24dfc5b520d526c69dd822c932f265c4d88f1f06ca3b124d8c37306d23afa4cbcf251d820db478e49898c72512a4bcc1f707ca2aa24bac759122525ce0d38411242525c6317918e92b34e9482c905a8bab1754460907923ce125a481c6a1006e114245bc69d053e3de243ec0b1050a282a3f9c63b0a151eb631b8af68f5718d49e144fb8c6e457224cc01d25aa1cf2225c11b26ca0f067f883428367112c07c84fb09320f040d987930eaa21f458a8a31116d1456973818489f71eac30b851509f51eae3d6832d0fe6185c89187af09f610043d58431281d1eb630b84fb0802069c11640f989f620144cb84fb100a03e4200844b078206cc24c81f10c5e007421f87ad02de06144b88fad0416217449c955f11a34e948f7845d0abd1eb63d684fb100a112c1e081b30f561e8c3aa86030e561d9c58881731ccd1eb61e0857d093110fe3d587ad203e4b6a07cc44b133a13ec20083c10366126412d87ab0f46185c3c986030efe19aca71843f0b6206341d088cd251a03e44d88a3112f103e672480f912e923267a484391d1911f60f8862f08fa45da45bd26b179112462488452912317649734855801e475a425c173075249da3f6c0e70a1515f60f892ae872f0e5c8bb444b83660f0424c84fb0afa1fb4301846d0f26112c2e285dd1096) (ReplayFast.packedGroup 6 0x5fc0cf84110f7e066c0bf817d0396541413c9436905b4604416447f8c921e0423f4e51942e007486a81ff0bba30b40b6894912e5393697092fb061134c62638d30905b066c1178dbf1059262e3d1945b0efe067c2ee8fc70ad244cc397875f1315392620b93c49c771e8c31c8989217e419a21fc43f214138e63a6837a9c6318b4819496392ca10144b18e0d8f66548c3494dfd8c62416c44892e902c60e6a6ddd3d702ad301e89c8c069b4b3a6c73a827f08a9365e39d8b089af335e45494d938e9a405a6bcd5250369107e51f841f15c91c16382910f0c0241f48334d39826e4b640bf81e29a6f3ff42c74d3383220e943464d318a6a467a67ec17f12910b96810802705ca2a2267ac41328ca538c42f4cc390be523a43ac73f1ad621d49514cb3837651ba658cc810a9f033c2a74caf86263e12654c33d1809326e0678c9098e748c4a98952518da23b40b785f9089a35aca4487bc98db033c7bd923080ab015437f4c699b7648c2616c17d02fe402a4c5c65b13152ffe455841c97f30b4c67e906497e706d46554a5b8f2a296a5e3c01d25b12f1677d948a978705bc34443c987920f3c1cc4b4b8136522a215c4d1085504be2bb8a9e80ef150c03b812e96230b7c1eb4ad5874a108a555c62915562e82561c4190bcd2aae0bd903e8edb152c3b64a3381c203a48ca9212942f043ca77483b88224c12078c83b01e115e69498578942707fc2059024942306cc0b04a0f8e3e4d3235ac23322a512f635a84bc813302641664a0d9b46435409e824c937f0b0c15989af8efe10549c949ad882e4334961801d19e926a63e688128e2f449c38b909e92d303fc19844ff881e07fc1eb44f189e213fc30c48d98036066491f485f8e76007480f480d882e1efa33ad46d1865196e39090ec8893155caa4410ba486042c01343f5874a25a21f9c4db26010026317817300110ebe5098a0f03e6315c1fa83af08922f0c8398c2d07e632c485b83a106210fce1fa83af08922f0c83982330bc242341f94449875e07cc62b83f5089232c4a848a930cb630b41ee8caf2876228a32dc3e90ee607ac33a910d0f4245bc48b91f9216e0cf442991dd031a03b464d83a117fe4a8c1ab8271073632242de8f988893315ca848a93089230b40f5912922e252445ff873b28760e9c19e8c9b091222a44568fcb11d22bd4925444987ca44a487e8cae875f07cc62b83f519521124311891109b623ac47688f50376231442283af1786196c6588db5185a46aca778a9301da043c2a280cf0252326c2b08f9d00de4ec4a37844d18e611c49ca465b87ea07cc6548449075e2f0c48888ed0e7e136c311911f1526033c93f8c2d07ba204c32d43af98ae32a42e78a11141a0ebc3a78cb0875f315c65485cf22e22ffc1d78d97185a1fd61ee8268849f18cc12786648997519426591928bf7210c49343f587662c441fa85fb196252e41ee8c2c8bf71fd41fa91250bf51fd61d98b1107ea17ec3fa8bc28c3b187494447f5876219dc6168191076245e48fe8cb08eb7043c9718f968bf70ecc6548b1103e617ec61687290bce2f0a394c3b1257d17ee2fd8ca88cbb043c7cc465b8c7a07d2297c40d0aa21cec29785bd244d0fd665783f523722c4232ac4551ec50fd61f983b307ea32c40f990bb10262a4c5888caf08da2f0c6d18661030a1d9ca1d817321e6397a28cc32d077a0e72236c2130486032a1fac3f3196207cc85d881329fe1d6a072c0e520410fce0f983e0876707cc62b424f882a069c3bf864b0aa6093c89194fd0456184430b852702c2196c2e1424f882a069c3bf85530cc219740b091930c2e545caa941f383e62de20f2c19d03c907ce1ec83b303e60e441fa90910e5232a20f9c3f50766093c5098a0f03e5093e6548c2d195e0fd41d9819b07e632242e7824f0ca90ece23683f5076642446168bc3225e32a21d9c46d178630b4657877328760eca236c51908da32bc61687f5195119c61db867087eb0fd45bc447d801e53e21fac80d08fa53ac1fa480d88fa0f6c3ad447d87be11f2393d10d2a8514661c88cb088fb32bc28c8c2d07ea0fcc64495071526033ca1d847c8a332c4428c885f185914661fa846d81f232c21fac3d907e90fde0d9941087eb30b465485fb16f10fce23683f307ea11b41ed83f30e4e2364236863307ee53ac28c43f388da0f6c39388d91b3211b440693330bc24cbc1db83f32a5e01040c4801b06ba40c4053480d96f2203465748d991b20f7423648d996f21c9c23690c3047208fc28c8caf047e20365188b1088db30b423687270c66203499985e1047e2a4c3328a0f142632c42a58c9b0ee647e40f98bc2901b1c9c5bc8b1108da32c44068807237232ba406c727101a2c446cc8c73254a2a4ca0083b5075a3a4a406c72704722034588885fa1b62f0a406ccb108db1c9c319846d20e20f7c5bc875b96222f0c5188cae8e4f136c2248ca881f303e4a094655a3e22a4a2ccc3b707f6538c0f94519965a2b0c5e391b9178911265bc81b5836a1c9c28c844918ae1d6c311911f152645c41a685990caa23d44598489067a2ffa3adcc570c461d6a3dfd2c3201608aa224c1b50a32315c5e186231695107e0f8862307ca217c20f87bf041a049408b84488f7f214c39f8fcb11da330a3bbc1b323611d6e6da8cb08ea344bc62d4519836a47d428c8391195d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c42ec92370c36106403b82111016044c6cc92a71b4611843bf84090b8e052491987e910aa476408884831f6e3e3497084a39b9235f408d8d6688c30cec20c80770422202c2ec92a71b46366417392290c6248dc30d830f0a66108c45488ad1f9606ec47490790812171c0a4874d02de118457a93910b422c2c7be8ac885cf52ac437811300ee084418786310bb2191c2b4841910161ebc39b840d0de2067c733877f131e44148b892eb0cd6157c24e84a3209601944ae905d1f520b9c05c816f29ce1d34a0b83a1061225c419d91608de3106403b821110161cdc83980cb061e17642b48d99254e524488291710a4e019437886ef1096383c6c282fb022a3752437c0770196368c77a484b8de21bbc7078d8502363a0222ec6311c7e1014a5f86470daa11743bd9499204120fe3a286d488bb52fc318938f20b61b5422e92e50e8a2c423fcc0b91bad184e29e80048bf7033c7614107834e0e7c035923b004e041c49545c78c621764323856925d222444b291ef0402068c2984461a53e1e2c2e98afa829318c4323938f20b605242309233063a080a298ce0d0f02171a101c20309a61e421e6c631112208040d18ebe829318c42ec86470ad2416c39589490ef61d147c6861280ef052411987f900ee32ec5e7833987d20e9ca9a871b220e05bc456859b20b623a441f407788321fe44058149046608f4a5f863106720f3454e80771f2651e464b883d194d01de3fc8419029252fc11e823310160ce41e687550c62176464085d300ee1dbc3bd8c43119a2ab448f40778ff210640a494bf047a08cc4058339079a320431788d1187643f41f18755153a17642988c93262e302c64b833d00ee17ec574433997a2297c3ca87730c5e18c41d3875528fa11bc8a48d91174224bc49c85970ba60f8c73381bb1b5e22cc5da91b7091238fc7c994790e4a0cec5dd8bbf067203b4a3747f990de06cc0a48233179e212c3fc8c39192a18b4468486f8292212c11e8233139606cc50d83a710de28a4a32883d0e76309a514c7f91845286e5d0929d115612248b8833d1725272e3178a6f11a2297a4b1c62f08de45dc5d247f98ad21764882877f082651948b887f90da21cec330896305a6115c83281c9206d258e0cf85d90c8e15a491d863f11b250dc7eb94d892bb18c471f94bf0c8e416c36a94450ef21d14a4c8a1a909742ec330819f08121dfc3359491297e18c42ec86470e7614c471f949920423b041af88cd19860724249947e8a63067c31885d90c8e15a431f923b06be14c41ce4733834e30e40f886310bb2212c3998c0882930524a5548d1a9465204455874d0e7e27cc82d4899a88230e2437d29d07ca2ffa37bc8e9251e2c3c3c441498832052408982431132202c7d686f719761dcc5148b1b145607fc08986310bb2191c2b494ed253e069c3a68f3325d223444b146f78dee00245818b1d074e452406787950b2e21bc86a88cb01da043ca378b088def106440581ff0bb24c5c00e86f7163628a465d8773034e3afc3a694ed253d1bde20c880b1f26002458e86f715f1052644c8149153622640a48009147d1bde1d39540829310644058fad0c62176422494330aa205440a486311a1618c42ec86470ad20b7c81c8e4d0dee257c34587b11781226620c8899048618c4323856912ba07fc3d790d5277652424aec243081e1ebc0ff94d30c6217643238e8c91333bdc4ae90bb0cc222644e58b1a9437408476049cb832242ec330889903d605cc50d88490e7e082c3168c94913307ac554852f0c62176491b861b08322c0c584889902de1cac1af8ec11396408480692fb1b0e34d457c8ea30a6a0ef471e48998eaa0e9c31786310bb248dc30d820b113225c442b885d06ae22ac44b89391d82272c211837d0f76408419d825d0e0e4b8481c4aa983d610640c88aa902de18c4395835f20b6505c3bf84092922176491b861b0f5e3b044e59021201a4bec6c38d351d460ef41ca93d506423932751c271069e0b324aecef712ba176431892370c363a8c0b78ead1636155c0c88c4b108e21247e5873f233a03b42eb83b121ea081c19d910a9d5b1fa431885d9201a314c9088f8d06ba26424aec1eb0c5e176430d8631246e3a8c0b7820b10ba24e43f4877f0aae2574756874d0b0e1eec38385050c2a22641ab8ec09d471ebc07e905b246616747514ef7846e2f3c11b8ef5958e00261d88755001205cc2fc89711552247c57a4ec5882e10fa761c53909d539264008e48845307fc1144ec1881a0b7c54449c59f26154c4e24ebf8c6217642b4864723de4ba44b14e8da1aa04240828f33003a07fc0d3877f0f5e524439b899118ee3a34193835d06be283c7268180938b0b4c4e291569d6715a416986d50e8a18fa758c34b02ad3ab620c83a107aa0d3c7474ea38efe18c42ec86470e563a343a289ca9d1f09c4801900d25f60b22746c56905a62524241942492bb1dfc8f7896519851cce13884130efe0e7c974874520be23320b8c631117617644ae8411034e043c3ad90b51f0a54a44488fd70ec21d7c3498733279e16f40b890ce9cef1dfc1ad48a389b21e421e6c62f03d60fa445187950e9a416c0b783cc9ccf05f40b643978e6a120481040fd8aae18c42b484cf0e6a03f4100839728c24082437c62f0e7e35aca7b886e9cbf423440084490485145e2f585169cbb) (ReplayFast.packedGroup 6 0x27440cd82330ba64a9c61384730f7e0f8c6c8871b04de17c4456816f0b4e23a4212410b803244a4086810b03d60e9c4a88c3b07ca27e4468874d0c5a419464b410d803244a40868c970c5a042c4a888d118750436061819f083218c4085950903d6084c1d38951003217642b486470c7e145c1fa8a2d187632041f281590a9627e43a6906723de04340be8a1b004e02dc56841598ba60f940f58213074e329caa8853d08e6469c10d90b3215e219439f889f117e233ca0c893b0bea17ac26683c5041a056409091148217042c00c80c30c621874331c551283a297a30ec10b0186006431895070ad72a7452f842b900222ea212d1bb15e9042e06180190c62042c21287ab085651e22a8c80117a1109600c80c3021610942a8912917a1154631888bb046620041878c97194e14cc275c0cf0f9613aa212cf9308563662085c019018617642128551021626d45e889b31002262a085c01902260e9c06185d90c6215a432388bb033608cc400924325d628bc5168c971bae509c0678dd102fa009c08584812a7248322a8d317254e10ae400823317a1109608980c30032106421585510abe2f4440084248aa308cc2af830e8857007400c80c30c7e10ac061819f003a00641199125145a153e20887be885717645e889b310021e8c7e3865b0ebe217c3fb877d213e1c5421545178bb2111c00e899b2a961f2498b43f581864ccc4d2435580ea150c8e381b08187006420c863101860d5430e88010a2e272c0b9855086ab18c40618e69074e145c4ae85d707ea153c1aa94b92a76308c53783e3019e53b487981a724b21d6c3a684eb184d0d560b983a7192e2a7461d862d03e243448a7885310ae216439f81bb118e22ac03780cf0c5a0e9c2ec90f30dee122436d811b1aea0d5465343f592ba05cc2eb8631018639a41d3801921d6145cabb85d90ad2191c0ff87a903ea0fd4a9d83e329a6069c8b189771c1a0d5c974874d251649621fac1ff02e60e9c8758569145a325c54e80cf040e215c44b907925e206348b1840712ee38341ab8e3925d107d640081f48187030c2b581730a2e00641fa85518e5e360ca5c83dd17410fd638280c30ad6175c28b80190bb218c440086630aa21fec3d1945b22d61c941f183f517762ed45df8ba10c5a516464647fb8032145ca94957729b51cbe2eb83b117a2325c0f58e308e0b030c2b585170032176420c89031272090c84689a50e5e360c5dd89151769153e89280188187541c2b581730762145ca9480190ff61cbca5c80c3247a29bc2a78c22818718c42b486470f5207fc30c90d5017e4eec2ec8f330abe030c26c8fad0cfa1bf43e587048ff70064abb8e488e5f05cc1d88c9719622a722b5c56b0e5e1f644e5472f803244a458e456baa0e145ca9480192aee17643188569128620043d1908d0cc63f1c2af89590ebe1cbc3fb87fb0b7a427c10f82211231145e2ec8517089226744ab80192aee15ac6c194b92a7626cc5148ba08ad710642ec80191cbe55dc5e88a2d03d651042b58c3b14530f8c3e585c68a2f10642ec801912ae397c28b89a594be0ce454e499d92ae10642ec80191cbe272a4abc3a70032449428b9567147e05cc2eb95670a2e0064abb85d90c6215a43238a9d12ae52e4a9d8a6f07c607fc4bb85c7034e1d343b092590a62547c48f4517803255dc2ec86310ad2191c20c81130a2e36647c9855321d60b4c83284570486455c3f4899d0ebe1f2428292e109a24654349847b253212e228bc5d90832044c28b82430032422c18786310ad2191c4d2905d20ce224427681650f8618624e5cac706722c7228bc5d90c62272c3318533262e25740b989510762069c00c912509b655dc2b485710c8e28a43a6906723de196c974899d0f4e1e0413585c3073e11c41f1953b0e3622a445588ad03761cfc83c82070362045403a8516945353b40b985d70762450494f8af5109221342d0893d0e7e22547dd833d040e0df491e812108aa125a4e5c95d12a20ec40d38019224a044c2ec863121e6269482e9067089a118c8ec89cb2479145e60f8c6f0a2e434250dc4cf08fe473a4e5c0750baa22b420e83e31246198400249a58f9600624b3c78104d637f24aec019224a250e4a1895187ba00624a1cb1d28fa2b9249cd1d913f9240e2ec863125c203ac3f4894280330064a5548b7845e259a40dc04b24c50a16142881a91331a5c9b9486f882a2ef221ec43d102505060a092b68ce30ff433844ff8f5e13fa425c02f116d1cce27389028877104421d46f18d3a491a33bc1f316bd18fe2ee8cfc8c37181c4d24461a5fe4402173c025260d093e2f194e4822302bc4a840778d3a4d0a00cc11100ee093c108830f0c621764323856908324a1c91c855110161ebc3bf94910812441431f86d109060064a7483d10c31093e03b8da308320444034886f179d044603b8da3299e52ac20c80770422202c088915305ce0c3c2ec8569049e263c30d424f8bb201dc9538d9908320844405811122a60b9c323856908c2067c3bf840924760e741dc8c7f194a47cc604411185ce48a420c80770422202c378824f02220b9c64a8c390c5a19dc3998460849f044420c80770422202c2ec86f1049e0b9c44c84608de30b9c58d4111883201dc108880b0c62191c2b481110452524439d82e70c371184652883d192911861738bce8223)) (q (ReplayFast.packedGroup 6 0x1b6c13885170be102561d38019142e0074a7791ab03fe1dcc0cd92590e9a12942ee89651cce1d54533895b130e0bfc6168a85119a116c2c7404d87ba285c00e840b033641dc0ff8095068e0ee4a7182710be240c40e481670592013417f40958ee644ec50b801d29de244447788e90b9e02544e383a723824964600874d0bba30b4728858f0ab22fd204ac91111da35ac3aa8cc480ab04bc1e183a72a0210443b9819b0c9a006485b834d139e27348e08c2b0ad2177472e812b17b20ee413888b9291640c41ce8c19012a1dec3c085d3229230d4a1586391312257c83392e50d260b8c02a910e825700648e08c2b14da0cf421188ab115a22bc39f88e91082261c60c82d318424a8c0f4822d01da043c095434d8822066c0ff8a17003a0d341dc82710be240c4a71835d05fe01341a38592869b0f74a7780ed142e540400c834d0a3a108c298914715260cf45fe451d8032520c45588ad0a3a35ac47484db109e49642e48bf2869b066c83b81ff08220d3434894e329a634b430186d4869b1774a77810501da285c00e81ff2a02104432680191ca230b44f7834d0c062c441ab851d084614c43ca855d14c621fc3aa8935112e23a4a4683788abb1e5400c833d17ee2fc443f9149125e165c659453199522a5a28ec01913de22ac457873f1ad6210428e853110fe2a5a298c01913de21fc6028ca10aba324228ec9ef0bf21e541068c9b152d0d3600e88cd0cfe1a1c34588a2825f0f0c28e891111da3e9409785310ad60d3487883ae8ad715aca808a9c8ad714c40978411122223b47d2819b0c9a16841dc82712062538ca1b897b073a00940fd81670b5e1dbc3c085df03e2549464b861d0ad626246458f888bbf244447788e911da3e942e783a721e21e2c618874d0ad5168689d8c0a8a6310641f0812f87ba53bc0768531142e540448888ef11d223ac0dd85cf0bbe2a7c4b08a91025e310c54985a11ca2462464b45df8a6253bc0768a17003a104448888ef11d223b46b58fa511d606ec89d85df0772538c2f8816f185a54c430ed0f1036917c620883b929c6324c2d78a17003a07fc0cd816d03c602544b945df8b9e30345fd8709188614fc90145cd942e0074a7785dd0c7230b4833456ba0d2163c64b8559889a31b228ec3c30a3a153c00c8419036646c41a683af0afa15421a6c41703361dfc335834d003a39742ee8e3a8aa30064619454f803232da28ed1ab003214c428e8a988a63006420c87f48a3b53bc0768a17003a00645128ca307ba32e431792750eaa32b47288c2d192e21d426388ab119653cc60388b918f9146e6218755114a1e643cb87750f121eec34b88f88a2f072c74b44eb89261ba2095ca6d184a04ac61044cd8c6e41a457b92650ef63aca24ac62f1f1511662ed92e6878712541e184590c4636d45724495892a0f0c26683e9158d13366dc8019092a0f0c56288c307ba2c5a24ac019158510ae94d86e6883f39dc00e84150efe069c33587a302c208ac4068c77064e146413087cd06110f0e00c84190856084c12383c308b201a420f43c388560f0c00c84190426091c3d484590c4601a458e877f292228fc3f28d968787006420c8213048e032c58b8b1f122209a48d884130efe2b9c3c983c2885710ac22c84eb158e244447a88b311de2304476873f11d606ec31185cf003210644be897f163a2b94265927f207e1c94063803302de20ec73b86050c2a2c240bd8489075e38ec2ed8af90b9a14ec23993bd1606146c26687210a1a045c22688230dbe1252275c3dd0855116600c8b1488572c745638019114d109645488ab115a06ec6b588e90e1214742cb85a118850fd6a5c8c38878b17243a9857884371b8c2a986e52a7907d635a83e0821b43ec3c54019803204340acc88f075d043608683a70032086a086c10d003205640fa8635078a0fd42a883af283a17243ac931314ad0fd60fa863502b2178408683a7003208cc9c58665075e15ac2ac87592666320464b918b2992302a1e2c1f50c6a056408690730cc50ce63cd8d2e83eb056420c81f520e60f820fac019075e18a487892af11ae17e449a887f179d056619c81f500320ebc87888dd10ba1d642e4931302b10ce61ee81f580320ebc87888d7126a237442e862902f61d640c2810d0ece43e471a887f153608dc5e7410d874e006410d810d00320ebc2e486290eb243c4957911b2626235c2fc80cf126a325c43f8c9503ea44945cd41f58c6a07d45dd410d874e0064086821b8ee647041d7410d8c66006408683af0b9218a43ac90f1255e4c4c46b85f9126a21fc10d83dd187610ac5d0421b979e41cc61c410d874e006420c83af0b9218a40bd875921e2226c957927d2626234c46e8fa511ae07a42fb85f906ae06ec414885d123e24d443f810d07ba056661d91251555043612e81850c66136c08986470ece362c71a8ce907c20ef4121827f12ca069c20390d501da043400e8ca529e600f463f8e590bbe11642989141130104363198af7036632ea085d2eb0185006608583390031030e0cd854e80330064085895128fa2e84a838a6e8033042c4a880c3003251f40868631174222ec119830f1b324f0c2998c2309d6309a086c0c3033e0434085947d12a218c45d089d313a208cc9758e5d284d0436085947d0ee61f6432183a712a2030c00c85d90c6218fc28b8ba1247a) (ReplayFast.packedGroup 6 0x31544978937114a394473381bb10b6210c6228973019e4a8c29c946f005204a40f681ef00b62072040c15d01020fe410382090bc2067c11f83b7265e54bc668816f0082466c13781f31b9e0624314816707321dbc0968b9507564362096c12d12c509be99785e1047e54bc02083f9076e3344a718349033e191c318814f297e0c3c0be943704f2009c9b882e11b3212ac9d287b5282e500c05c830884132aec56587731592125449b88db21e207cc0a78a390c6224d4474885b03e20fe454592a302de2b0482d872b17f21d1455f898724b62ae2103c23923da07a40268107a55e07ca026c2392782043c00e83f925863e7c02681a70692176491b88910f7e4a347eb8399286e1dec18f92ed1c99020604080c380122eba040c009034e104404089eb13d2319c57983110ee608cc1d08f9f018647049758c588103104408385e104663e7c04041078822541c0048ad9147a002424a893711b643c457685d90c6215a442d81f112da25bc0d3864715164a8c0b78aeb20b61cac5fc89490ef61d147db9181020d05761ec8009175e00248398af0812b1cf4290833080ab17746cd9348809b08fc1db819f07f61664a5f82e680971d5431790a480331e043f5400980aa002400c804d0356106402582470bae05cc04a81eb00d20644a208bef189624f44238fcb042a045c1ee8a6c812b012c1a64055922223d445988ed0e7e23ac0dd8623003201340d584190096091c00483b1250a1ca40b98a19012a12242d18d2b040e17dc19d806f018e04841ee8a5702ba054c0818b9c809701540254197a5ae483c6dd41958ec242fa025c2090032106402681ab032a012c12684cb0e4a20ec0fd81e90c0a00242eb83b11f7e05cc95783af032e323c316820b21ba214c42b85a5037623a43c58c8d0e9a116463c42098032106402681ab0bce30ca0cbc21d0efe0d6c00e81a7082219ac0fd86150c0a1c84073850d0fe6118c0a69505242209e403685ad1c75012e0d384110efe19ac00c8419099601340d5883b03f6185c0f485e700120ec49e0841f135a31dc1968519018e00fc0258049008e0e7c1668fd70db633041d7909710ae08220cac419003201340d585e7009a006465b94b91865063632689b0812b2444476873f0c4642140264009801202540c6804d0032106440983b10356091c749891111da1cfc4758daf295610141de834704e21ca49fe81950e4a05cc8da418d812a006402681ab0832485c2f3804d07ea32ea04ac009280e0132004c0190832204c00490bb2955002600c804d012a52e40048cb8812b106400c804d0356025461a8cb91b06179c5e540958012013202ac91111da1cfc311804d076206ac00c8419250a36e40b9818d0619013604a83c3033e015448888f5116623bc47488ed1f4a173c1d38db921e20f8c02694a324ce0fa40b78197075e17742c686390e9a162c3c584470ede19ac71d8c3a832f106404a83e0809b01546dc83e3122223b47d290f1074e02541e1819f11de23a46b5873f11d636bc31185cf009a006420c83af0bba065c9cf907f207e06540b786390b1a162c3a684470f161dbc3358e3b17a1065e0268ba0832b1ddc5e9409587ba0252095c3b90bba2f1484d4095812a0154933816f111e07ac1e183af0bba04ac1dc8b4b032904ae1e18095111e0ebc2ee80190832204c85d805524ce05bc48888f51166122419d8db907d20f8c1d381eb11da32ec3aa86b70255065602a804d0786006420c8249213635e2097d2ef0ff902561ee8019083209a402a83a7009a0efc2e7809522922f3a04ac0551b720e9c48888ef11d223b46b585cf009a2f4c4db89b907e2146c8694055874e0f0c02a8095025e0fa40f587730032364420e93e704de27e42f6879f0f3a22a4455859b032a065c0b7874d0fc64f8c39f87830d82083434c8033015e16344478a0714122082097c3e9118607ac00c8a1f1442223c883953513f232ac2cd816f0e9a17743a790691921015602a812f012a153c1bc83c3083201a40ac87a328ca1cec00e877f033e104c335864b0ad2177471d910502fa05fc0e581c91a7215041ce82792476009c87593d919ea055c3af82fe86f3006454a434d80322f2217fc49d2a95098e15e830884333c841b58ec6825f006420c87770a9d04ae317873f112a35ac10687bb018e1c1c81c825d1ffa0de42c583570c0a2c4202ac055009a006420c811304920f0c04a81eb025e06cc8b89465292a15441f2812b205104be06580190832511c65c8c37111e32b42ee8019111e32b431c83a703d61a3420e94810b36168c45488ab115a1d347e5873f1182552c8338219254611340b78c97040e419408c8115092e31f202ac04d00321064089824907ba0152095c0ef1f7d025600c804d1791015620c8269179a032c65c404d878604bc02a8095009a188c6da950114dd025689d891111ea22cc04a804d11de23a447581bb0c4636d42e7819b025610441dc827120620e7423b877b0f0200940b38f85117203b408783a729c609c46da85cf0ee61e3c21186db06764954131869305c60ccc3928c271276306a095c773137a26ec1d391c124b22f5c3a685dd1cba18e48334095a956013620581ff012a1ea4a69804d2356244447788e90b9e1dcc1d392590e9a47042e68a92812b013448888ef11d2173c04a8347074e066c83b87730f1e))) (q (q (ReplayFast.packedGroup 6 0x131e8ca822c897b426459840db8eda16b498b40498092014428640d781ae000c06d4487890e028a252c221049512563868fdf106d094641a900904a1122624489312679122601a883687871a5c44c83c3121a000c7ee80d688ef045c98d445d8dea116e941826c88b31b1c7e1444783aa093221ac02f26d6212a1e6c3cd083f151454643f58a6e2a1a1f8c6c30dc2239c13643ed806e0494271924f01b5034e09184e301a50f365418a8686f312341bc43c381b63f7c9b9437989c61a6c069435b8e46537c25e435594a22da403a8ab2805b00b423790df23950c46315846e842f085c5a483eb16cd0c361f38a5684df0c34137954d18c90c365d78bd107ce2e82137c3e907d6304a104c0090c5a18bc624410b80d22ec2080c19b2299030e1458eb480fb1e044b5405582ce4c42025d3490455008e061802300960154080807d07be0f6486d8c348187008c518804a80fb28c4085814f0bb218c41ef83d9251a0d241d690db14e201f406141018046012c02a8101040e0f7c65c410194620404085c9c303e504061ef814f0bb218c454f83ad00fa4a3410480c3a40210e4793407d83d6175c5f7811702423e4202ac023009607b4085805513860eba02aca3100aa0f7486d82e680ab05cc0c881ab03d600244f589e9075a436c3b992f1218e3054424874d0e7e0f34105862d1891012e02a8023009609ba026cff100f9012e02a804d00460c3418883b706220f7c65b87730bba012c11d90ad2392426c0b780c3221a224c48e8c7b130e3012061cc3517b2030c60c404b83d604041f5953706ae0fe48188809009504060808a6c8097012c7a483ab1809040661a862f0f2a1d543de8101126e18dc42d92a318410d361fc815c86232c6457183eb00960f7c58b430d87b201520b8c5dd107e419a02ac10b009b008c02683df03da01541ee817102b20c340f5800918261c9c623430d8012304c1f5916f221a54dc3b9859b10a60d5c8fc89170f0e271462780ed187e3e64a3885bd1d2905c60048106829315a43fc4107aa1229f2026c023029205c4083804c84df223c0f9404d8292013413781f3061a43c446983d91b5e46a4573430d82f618a41e2426f829e290402583eb07b228ea026cb1b03d64abc0f986310c5e01341ec930f0ee6012c42783e3126e24d442d88e92546082c56e816f0e56416c169874515b6174c4c39149159a0e8481841718046052458e8107804607ac083856907b209ba0a4c00903da202c02a8c6307c218bc0a483af02f60f120a4c1eb001218c4108941d029205c41888a74829308440f581490c6205c4188830c829308442f081eb262e3e4ca5f86310012012c080817107c6072c4ea8148862315a42f08647033e458c318810103961b54348845c861b002461e875521824a8a0b8c1010ba60e848a441018c5e012c3aa83e3109e057449b816f1b81030e2e9893e809b44349384023809a0f7c0114029a64611da011c029009a042c06180230201016e0048c3e80470f7401183af1c1600242be8c1680470f741d081ab077a0d541088237001207b453e86430c6a008c02d947905ce1e840048c4f069a311a02dc211046e3eb40b8855e80471dcc2eb8211046e06acabb85d9034e18d40b98f93061a06c483c882900b624a41f192590e9a2244974831123de09c401187a70f020e7a1a6c62d098e0d321aac3dd0f961f0ca8383118c8e06ac31a889103f6347c82d93a503da190c26281ab001229f460987a1069a18b46239065099e13b418691d9187e184c62742ff801229f2080c0c307ba0eb40f681011c160eba080c6350c8e06ac2b482ff020208dc734956704221f2c3e193a520b62564027867d17810bfe2ec81ed0c8606ac0b9863500120bfc72a87e90622375c6fc835514d229dc3d0862d069a137c26384dd1ea629e47a5947924890d5631a81ab1caa1fa42ec8dd71bf200240678c46862305cc72a81ab00123e4c8ec8db314fa0c360048075187d0bfe0d595770c86069c31a864700121f2c3e193a51122416c027801b003e008c0fd8d131a3e131417f830d062229dc534862d0f420d360f8817321a2214c42b88e120f2167c9784311835655dc18693a5062243ac34984d50012311c2fd8c4e862311340b98009188e0d5461f430da3de470a17fc5d90ad2191c4b342e78012304a104c33b086a4802026c029041201340f4c207196901360268207179d013611c8faf03d2041ca75804c85c3172c9db42098052082400491b918c508260048c67040f1d540b98971123e21248a0405b90ae25043f0402980520f7c014805b021507be7de8ae88103148c2e1405b8102016c0049091175d016e02d83af212207b43b9800913c6279c18883a1238107b60048c6480b708cc848800913c6279c02d408187be01560048af080530204014810b00aa2b145e58bcd173e07c4025849507c624dc1db885b11b643c40f981ed2136057411d863714ba4a8c5dc41ed973e2f2c3aa8bc282bb17740cf86d520ce1dec3a2839880ab0ffc0d38b15076e5584954823129c618140878cd100aa00740f993490b8a057465c8c050ee60eac8e0415da4da4e6c61b412d87fe0ed466f410b8012317202dc41103363e7c085402981020f640048c5f15de31840048bad1e66313486a80ed2a0229ec0ff89df13b2276c4ee83bf0eaa012c93a884f07da) (ReplayFast.packedGroup 6 0x3bc0f787df16861c94668827128ce40c2052cd9923b201840f98767043501866cc86330bb2252482d938f0e564a9c052923327721d04030401f875a2bc2005c00b003e080c5b1401f8406041400f8439100e053c0e283a10ece1a3210ac8010045080e10183ad003d080e0829507042a041400f800b047a0e84101822884bb01a45c6423d847a2bc2114c06915790856327880500450416082800b16c6007c1d681050c9e008c00f83a100162bc4a4e819f162507161d0820282e307ac5cc4105803e10a421c8805020a0eb41d081710c9e008c96183ab154653ac09641718bc24822082c805086e10e4214801f038a193c01183d902e20eb41d08a3715422a941d583eb15460414180936e838b07142ec84392a5d071640388050872007c1d0864f03e61d9c0118b85170e1a342748578833b2e1c5988b5321b62aca0b8c3ad156d042ea398e8906ee39aa082ce7f1ba604846c040fd8162557207dc5df14b1007e00580fb003e2d8a072d21123d9007e07d800b0c9e008c40083e1020a03f40b88af30bae05cc072810b0cc208dc5d8911117de007c423410b8c6215a432392870452042a072c3af29fe03920b8c00b01f6193c0118801020a066407ec3e10c9e008c35a80fc820b03ec32780231002002c0ce80fb0c9e008c400800b18c603ec0058a7d01f6193c011880107c21ad42f081050366002c323825d0cc219640e281cb0eaa49d41d78569297e416c9c781710e5651143bc9363175e08540a48c47282e033c41e8c4f27fe138c5138ddf1b960dac6f742158ad218fc169839704290976082800b01f6193c011880107c21ad42f0875524ea0ebc2b4830f175e0974623883d131e313a12ec5e11b324a9c10acc3f189e07bc1dc8be4820b03ec32780231002002c082819d98c606661038af0820b03ec32780231002002c631800b01f6193c011880107c2080c330865904ba29f417582fb05ea0f8432780230d6a17840d9864704c652fc4f18baf042a05bc82d938f02e2078c18e92330d7206740cc8105188e033c6ee421583d61d5431789710416218448f885715ea225c920821524960dec1f180ed189e0d5c1eb86152359098e9f087671b623d340918df684bb29f435a85e10366191c13194bf13c62ebc0f5825d02de416c9c781e3063a48cc35c819d033204140a48c47019e37a46b481271be909763aa862f12e2082c48f88570f12225c36d837d04ba36841688be4820b118c0824263a7c21d9c7928db1024e3d32101c5e124450416101802681f7193c21c8433100a201c0118105029e07cc3b380fb030a086e10d85130eaa2adca218e528437100c55a41058c9e20140118807086610e45c28b870f2a144c3b9875503e61764a978ab31306247c6b587bd0c562dbc6cc83551afd039657980e5176103f6a848bae803f3f2c063801e81f71784a9740e5832207ac858401fa33a03b4758400b84c6041431a87b70832202c004899f13462cc403495090cc2197c32c8ab307620644a208b530f5e1dfc204801f01ce23545bc834b01fa171c2ce873705be055c07d80e516d2120c91a800b1f6e2d0c7c682611d45039610d80e5292e3fda00fc00908325424559944116a61ebc4d1899f0f6e191ca4884090bde15a430b834b063a505c29782df1c9a2f04a1388cd259a168c3a2801f05c9098ea8381058c6a1edc20c880b020a1a2a10dc55328b9041631a87b70832202c34c810507c104362b481ff0c66191c3bf8da3292243540d3865f1f6e1bfc293899106ba0d7c10d41058832002435a8ab3081e06cc0ff94d30c663a643bf949121aa069c39280ed0a32043419d938d0e6e0b7c084810513220d741af84611466283c131410d8bae0e9c3aa8009021a108c2d2842511aa2dd45bc85690e691a6633786348d1b0614559840316f119be20c87b7101619bc345c1b30012106417f8b31074e11b48b894650e762d0c3928b75067a03bc21284228cdf10643db83e103fe202c35a81b30012191c6d1949121aa19649dd85690bdf2dbc559911916f10c361f4830c805b0fa401685ef1a65198e0048b868c6b18d41ee85ec8c6b17b4400862980122e1ca3e8b528c3b103454446178ad21ebc97492e704022a249dd82eb05e2055a309c3b1001242dc6c18b228bf70ec42fbc009170e42dc5a945f180122e1c6c18b308bdb00245c245cb8ee6008c55385cb16b5179e52d802316c9177e1f58a688ba71e543b9945f188517360048aa114ca2cb22e5c755130618ac94845c98c5632222bcc5c90ea6189c2bc45a38ad2191c82d88cd1b0e0b4c18e87b120424a822d0c3b100122e24599819123f9167e480862724e5166e2eb83b1032243a2289c6270ea61724871438d871a144a2ccc3f5152906fe0df89988a2f1cec00e82590a2d14d67258c79191e14d464f4597875e2de2234c7a70e963e020dfc00913b506860d093ee808b12bc02286eb08d206fc3644593891e114a2bec5b703c5121e02084868ad71c7438b455f9ff21cca038ca4d001229da02ec05d00e240622aec70f0cde1c4a22bc4571f910bfe17f8a508ab3010ca0140a3839e215405145518c06403a2a7c009156514de5b78c471b72323a298c009188d148e0cd822c8a3b2f940048b428a3731740048b7e8a2f0c9421f41c383ae070c2e144e39fda13ec7f444df8a921b9a26ec6b1103d)) (q (ReplayFast.packedGroup 6 0xc7ca2940a58bba029207dc30d01f5034e24780d28423002c4d441b78ec206da0a7c1f3029d00860108180810f021c8ba4203850e2d320fac56f11b107be27385028387043c00e900a8373175447741b788ca33020d8c34f25b9012e0cd804b22d106b659a8009176506765d68009165d06666338009171103e62a78af081b74dfc2bd40cba3562a02064c0c901960072016c00b04d1003610985c08017002c07c800c801700b4006800b01b5064e7048e1f06d638520a3cd711ada0dac6b941018eb219da065c73b28a9016e74d84e71d4d00b6894800d80b600b4005800d042208e49df83d903390036016800d047e07cc84887670eb2032a006c05b001a17ba065c00b1d5502960e494b6805b06640a380cb014a002c1088233001200b2052c009170e051c00480cb001a02945bc8625019600242f0818f0ea60f1428993c702de0e840808b30814b00242f08b71191202943a983c50a264f1c0b783a102022ca2065c1990a9e17ec065800d0c9e064c2e5802316cd064e065864f00460f745b240cb801200340c9854f0bae2e1c00480cb16dd064e1ee818e819718ac2e9400d819644a4065800b001a54b406dd0bb07c1032e02d800b001a54b40658b62819b07dc5a440cb819644a40a380cb8c66002c00688bb2a5a0f8485d802d96622e1c4618b84801b00b4005800d254a08dc12085571f5a032c00483af111e2af2065cab3005b00b4005800d254a08dc12085571f5a032c00483af019a1c8407385510cb61d34a9587c103e22e62066c00b0c9e42ec01140cb805a002c00684490b5e4a9411b85571f5a3e4c066872101ce14242a88fe90cb61ae40c980db0766159c06540db8c26036a0c9c0e70e42449c1a585170611036e5ab8b7d0e5a2cd2066c00b001a155c7d684490b5e4a9411b82411f2603341d98b2516b205dc3ac83ad0c8a06440db8773293d03362c485f081974a9411b8241164a06443228f9316b22d2422485c5042e2d9c9be87730f42218c43485a7128e11cc3f380db16b900b6005800d254a09041f084490b5e08dc2ab8fad0c9e032c2c480cd07660ebc0a78b7d1326265401640cd85c2189c3a980cd03224742066cb250b9a2cd2065c0cd2176032a06dc72501b5063e2f68c6282eb2ec40048b32819b0ebc5bd40cb8b42179c63340c9882610fa032c6c70855007e13d846a801b002c006801f262e16bc92f801f001a18cc005854b0cd23eb40f983df01b61c9432780c900462ad40328ab681930f7c3b3818503e610c420140658f2a167c8db401f801a03e400f805b8c9e008a00fcab3001a0f7c00681ad003e29445ba907100b5007e00681ad170a2944005801f16ea016e59883ad2131007e11c821103e62dd432084730ea6189c2b385d7170e1dcc2bc851300ca11ba006c6330016032c006854b262e19a451a85ad0cb900360dc800915e206e4004800b001a090c10883b31f26002417f801f187d00360dc800915e20bfc065912500163e4c06581b900b600246328c4f0c861dcc29e8473003e0eb400489e513c201d42eb84db07ba304c0f8817329f606c48a780c9019a211c42685e911be3eec0c781930936125c00686dd29e9007e03a800902ea007c8e241b996c62acc00581b91f2629441d88b69097a2dd20dccab3019606e489285fa83730f7406541ad801606b2065c0cb07c106b67c98b688197032c00590ba8197032c0ccc64f021b008c5b140cb8c66002c065854b262e19a42d6865d0485032e004866301961cc42fb40cb80122e1406580091566002c10882431f26175c3b9800905fe2dd45b48c430ba6435448e85eb01da06eca7940cb80122e142a7800914ca2de2052c6270b9101960d68824801701940048199001601861ee8b848017066406580650012043455983b11346267c052800b00de1edc40594ff04be19bc0308b7883330194004810d15660ec40cc8b85100217da0ccc0a50881032e0328009021a2acc2eb83b113420294005806f166251042cd819103722d4c19d884920f220a46b588ad125210741f183e9170e20045c2846d0196050c09b82df0eaa310c9a987bb0f121dd43b883bd0e0e1a5c47e90390ab23c3a086c065001204345c28801028f0f74314410d8f6e029440581f5014a1edc405806500122cc4a84868a820f0cf48b88b4280cb0294032864f18c608545b14065814a2d8c0528199014a1edc40581f500ca02945b140658f6e0294005864f00460f840d98baf14622bc42f0810724ea315c2b4863100ca311c41e8c4f0efe067c4c781ef03921992032c5690bc2279c086830f254e0192086c6310bc2403432381c280c317642b481ff081e06cc3238633201a018430c84d3098e04340a340619b32476403041c38392070c2b4926515ee1a443bc8fb32041070e0e486470ad249949c786870ef24ee40e140658e6e019488241ef8c8e4e3c4fe84a12069071628283070a0d053e5d58009165904165348009149103be5d38009164d029640388050866002c3278023170a2e1c052814f03e61d9c289868d0756026c5a140a5900a193c0118807170a1d545c38773086610dc21c8429001603bc55983ad1306029448f8b6f1ad60c42077ca51170a1d543ca89a3133e52f459880ef16de18ac3de892f1b5e46a41ec8b5281df267c4d194bd166217843aa87730f2a36649538b6916ea) (q (ReplayFast.packedGroup 6 0x8a403c8ad3040e3012114c00b00e60f64114407380e6093c041c3d9046d01ce00583d904c6093c0f68073034e00a2039c28b16fe2e1403986210752020c598428b949229145298a4f26da2952131c1e11565093e0f0800b049e0f6403c80da849f07b443781b304c6519211ccaa5156a47d455841e183c20f640f6800b045201e45ec8c050eaa1a2493a816f04710786005819f07b207b40f0886f005105e60bc8b5083c30fe41ec824f00f207840114239a13607ca0f0c3d9049e01e40cf81ed0c9619c44ff877f069206cc217918d065a08e454a882f06022c0425181e10086178c9fa424f849e0a2c5c281ed05b62cbc59a877307561e3216dd1f517060fac1d588c8851706cc8c682638e4a1cec076c0ed16fd093e1ec8b5300f230ca11cc24f0ddd05e61d58178846f01e401142358722008a114cb37168a47d45a04217804a008a0f6c3df03d9082e13f8e851cf2021414585591b1107b600581bb076e036a0ddc3d9037507a68fa8aa517d62d5a0ddc07916a606468fa8b8482f32d542ca8b56818706440bc93e9018506460bc8d95050236720bccda727d23b1a094d09f23a503b65ba8b31124a294206dcb1503d22dfa041c5d1032221449694079804a036c5e782370ad2036c0768623124204a42ee817903e201e448888eb0376020c1fe81b3220a46342388725192a4814a92873b151d020e0f88083193105e665d815d87fa06cc0ae918c8253036c4968b1a81db30e406dd1f5004a2e848fa82370252177403c856902f223ac0dd8c2301b606cc1fe9105231a11c4392920502ba1cec076415d93fe1dfc325819f215a085a06dc0790252308c11b85dd01b6435c1058a7281b7036c0bc412da0be3f5c00d81e281db082c5354083aa4a2a7a03cc12d045203b40f5807903da06cc09680ed010608dc31b86230efe0ff43f287ff046a0edc97b815c846b1cec56f41ed83da04b4114c0ed122223b439f83f9046e18dca998ae7076e52cc0ae41ed825a435c61d412d825a07b411b85dd0366192c31b8569076e067c3bf83fd0ce227fc8c6815d20be419410bc73b247507b609691f501da020c0d9862314321dfc1fe918d0fca122a096d1f5025a03b611b8637004a03b45d18911280e1d5486b88ed157625c41148ba481db00948fa82370c6e188c07685dd122223b4477873f11d240fc0b782d320d22edc3a68ae9172a0eec1a6412da25e32ea06dc8ed0e7e08ec0f682368107020c06d812d042e29ba114c16f076e0ff40ae4217846e08ec2e791bd11da1cfc0f6c3b72969020e04180db846e04b42ee85cf0c4607b489791bd01b623b439f821704760edc4f9909a842f18dc54f83fd076e27cc0ae41ed804a2f3c11b812d0bba173c06d412d83da04b409441ed810604b650c8238825307ac09440db90f2364c06d4129842e2b9203cc65100f1006e00d8a0481db009450c8ac881970dcc71540839742009601283dd003a00940968f60803b007409681ec80df08f4240912c803b00741ee8024803b1f64096800913c60072012c083025a0b9a00ec083025a009432680090196007460b8c6703fe05e4476873f00de15a42ee90d321f2082c3c9840702de133464b406f825a002400e8c6724ea316a00ec0cb025a00940cd864d001208a42ee823503fe53bc50b80ed003a30b486b8c51122214fc47588ed11ea06ec462884504c631041698c49019e4624a3a812908e211340379035097e27c42c742638ad234c49988c49098a18dc93287b10c3108d609680830012435c60a4229825a002486b927b18b1032e041812d004a00240658025025a002411491ab21ae29fa114c12d01060094a8081048417188c63940cb8196305a041c1f1025a00940cd864d0c4600244f189e7045229f4a928911046a47d462388ed11de0ebc631863f0c6e1cfc47485690bba082c0b7906905a626242c5874d187e11345748be51a06522c0378083189e44b450d42438a7e313a11fc64d27be070ca82822d0c2202b2114d5010049086e9348e8a83170c4c895412d804a08c41fd8f9f033604b49758236825b08c40cd83fb04564b0c1db94e3038500a61fd822b258620240144025825a193c012821b0012093450c8da3182504b60048af1004b00940d99411087210cc4374025847e0f6c10d8229047e286403c88ed14de062c1a883fb076a069c00c8fa50c9a09c4096903112f600940fd8f8502ce0d8408782432a2207ca0c5c07911de41e40b9818b14322f6a12fcf8506c5090e1ce85af29c618e44c48fb50d260b8c199423f87b208a410d8243047e0ffc03c88ef20f2193c0b98a1903162f74138812d076a20241ca81671839090ea03822884831bd47e882da847f2864538423d8ad21eb2114c229047a253485d423d84520f7411481ff04364354076823d14862c7c2bb891121a61d540f988eb11da17e42fa879312e215a40dd952502de2c1c31b82d315ee2bf4a798b0c847b435c58d422995ca08a41c88239a3ea2c6a114cae507be08dc11c822923ea2c7a114c1f12a4a069c1fd862323ea2c143b989110c6e23b4477873f1ad623a481f816f05a608a44c38ad7076a04b4138903106c20e742d788cc8473086c8fa8a40846f49ec0f9423582f62982114cf8b15f5086e10d82350012415450c8c128437002411a8af0842f01e4476873f1432246c61c42158642) (ReplayFast.packedGroup 6 0x55b40cf87a30066005a06dcc4500122db200bc00b002d01be1d58be2802f55b400a8009072231742ee8e3b122223b439f8623001205bc81f83dd182500563d18005002a18e42b485dd220a55b43bf864b033e005c9e6806f0c9e38ec0ca841328ca1cec2a0817d2a1a0e74392923b27720cb411f904b093a03b49ec8156802f0e44037801716c501be1c891290a35005e1ee87a32ada067c019801707720e841c880150ad21774882956d0826193c3d18b4316a6173c0378b3103ee25e44fc87830c3e1d349ee90650a6d01be32788b705fe31a42108537116201bc8238b750a7e4d1a00bc0152ada1dfc0cf83e30cd6005c2c681cb07ba2d4c1f289ad1661005e3bf83e30cd6005a057c9ed13b626344e48025225e26aa03ec025131900ce34886832129006e004899e803301ac1c6400587ba00cc0cf8005076e00640be83f92a3900661db819f213610b403e400580660bf42b485dd033e00148b1936100661afc3db85fd1aba191c326848505f60bac17a8cdd1a76347437a86a303de355c2c3812b286a00641c0837f1a4635441428b9719960a1c2578d588033067c2ee81e326ce426a002c00b01e6057431c801903ca08a401985dd0ad2067c23f86bf0d0e00543db83dd05f60bf4175942d06c616342c5895f003605ac8b3812d0f961f1426d824907020dfc11c864d045a4a6468f831b09da085c05782ff02c2036c00241618cea47fc44e83e7170502be7af8f5d1eb637ec7ac8db7015e0f0a079c19f0f02367c0b0815d045200cc2ee8569033e11fc00582fb05fa0e1c18b856306321044209824910223aa473c8e111bb23a9c0798ea082c31e040cf81b682bb006411480330f021a1c00a819f0bba0edc131842d02c254bc0ae922a84c70edc0cf807c82c310b4a63922a803300cc3c08687033e0ee413b80190736058421694c721350586005868707721e040cf82770736324ca168161003108ee6d1836284731e0488286d1224d08de26987f284530d2c01941519a3a356414f8cca810b1e04343839d07360f1ca1640338bba15a40cf863900660edc1dc81e502a24a6413580850b1a073c479851c810b067c2b485dd02a21f2c01983b7253209ac31c83b903ca147447981d50109054631c80330772079435f87b704521f2c3e88151046e1b1c6ae8d3f1a3a348c6b086a30de60a043858a1d1fcd08de6ae8d1d1a46356434b82851996075468741518da61b340a842298c7200cc1dc81e50b1a23ec0e786bf04f633bc6798cbf1a121a9c142403384f6002c2ee819f0f021a1c00a839d07360f1ca16858d03c6426c3e884270066193430393770492177431c809d029a08a2019c781033e0e74343839b078e50b484d84270b1a1f443e287cb0bba18e42c5800b0ad211fc00a87b722c6170c614895f0da213d427684db006605840f24033a5321afc64382cb06120c8c0198f2b180627d45f641b784f60e6a0b0c411025502be48488e30de6241c29e88e4806705847f38de51c86385c08b8033015e208a0b0c877202220cc47b888702c206dc80c81170012035a0dbce031c02242470241619c4e38944848e2882a316e43c0915a81b73c547748eff1eda21f46ff40178f46065200ac17f0b1a1f443e287cb001606dc31c8e3f0ad2067c2ee80db077208e43af900d25f60edc975863f002e004c00a8011001e0f747eb8161105a081468f82370d261c0426a870328b6120c726936302a20e2c29a826f1eb1058600585690dda09240b0823b042e2cdc5a3947d167108ee11d8eeb1cc60dac7a0423b8ad208ec122cd7b1b5a0dac6ca423b853e0a4c1528eb51d8e0e1c1c78313062a1594296423982fe163431c85dd25f6004c3e583dd1fae50d211bc68508fe1362065c0cb1c5d08c61b68e6c84531fcc4af420389ce115206dc5dd01b507ce0f683368377435c5a341a39de23dcc7828f1b0d3a080a0c8c3731d5505768f5839a81b705fca49402987be00a203cd2e725d2068c1cc4029837600a4005802316fd00a6014800b196a0644014c0290016036c1ec8079045100a601483d90ce210bc0ae85dd0ece07cc2e292df215a08ec8b882310dde1d9c005948329524e6c4788b9e84631bbc03c93dd1295083e31b950c83db040c5e341e98c464e220d5c1ab079a2a52014c3df005107962ee8ffd25f6500ca8641ab883e31e42a18c8e80e73bf46ce829b1d6900a6005802907b201cc0d58237170106ae014819187b20792039c19107b200a4039835103da06ac61a8679162e0eb42eb8b81152e09145e58e7d17de048408b94e083570ff40d9918d00e60f64014867900f2294c392820f166506461ec8029032206ac0f2c079170906ae0118b808053002c014408381160792014c029010600a41ec807300f245c406d41798116494a014c1ed07b205e40d581a7005208c40f48b7e835705e433c807282f308e4039835103da20240bc82452a4105e61ec8239101201cc1a881ed03560fe4818844306ae05e41148b8310ce2d4211cc3d900e607b42008191048a08e4288903103463f5c1d694c0832345c4039c00b00e606441ec8079180506460398b4282f305e4118823882f32cbc59991f5164501ce039800b07b210e41fb823716fe06440bc4207840e26ba127c2831b2908a68fa8b52840f52eca4841e19dd63d4414d8dc480e701cc1ec81e10016))))) (q (q (q (ReplayFast.packedGroup 6 0x434030c35f06fa0024a3e8b53045201821c5cb790012315a1bec66318c90d7e00583578052146a11ac51b046a2dfa119c23306ae002c1af836180522eba1afc025004600946aa851a86af08cc1aac02916c508ce0048233170e2cc4083841906a3002c4094107801220045bf8419074e00545bc950105fe3dfc47a88b30012041c211423384660024598800928fa41d45a942338fb2002420c8b31046620420dbc1b71d6e3aec1b48eb8869f298c0128a46816f02dca68416182c252b2025c16100950d360b0846886930584263419782c2065a19fc1611d890c8e0b08e8e86330584616431182c25412187c161141d0c360b0856a810f058404342e782c2484a172c161087d0b860b08a028043058401042db82c24b5a16ac161232900c60b080308597058464142a782c21e42152c16128550a6e0b093d6852705847c6428f82c2473a145c161264903d60b080f485070584371427782c242a2137c1610f65093e0b0892a847f05847c0423d82c21a4a013c161004d07860f0823d053a0a7c6d9423d854e3b820f9c181030a013caa5418f97520024594412f88ea317201ec18f007a00a41818211025d068e12393288197032c0d183711029068e74883771cd9063e01e80290606084430440cb819638d203cc759167d00f603c803d00520c0c179800b031e1dfc40783e1077e1d9c505839303464f843ac800916f1063e03c802906060f84005818f102607ca100c00b001209bc5f141f3a3a61d9c1e38a0a831f00a4181803d00f20bf4005880f0ece282c0b38189008204a61688d250a3901e601e802906060bf41088079282e04a47ab8755031d04a611f812924aa1472094c29505463baa079c1f31a9d01e60b08029042200f418182f305fa0c1c1f0801b0c6e03cc50792ed141608fc1e383d107a61e0409482770da601e410784f909e6093c10040798c6e01e42d584ef07aa0802094c0850a1e067c97440f382c200a438f821107c2006c0188029060e0c0c00582110e3e1c641f087b102521a1c31b803d05e60bf4383873d01e60a0c3a687450b0e08e4283861507ae0f8c100851b031e18841d387b918c908067a88ee11e2237e47aa8f4f0532049499c40f38d0e00a438c83070606084438f83e10f6204a439e863705e60bf427784f912ca0f843d885690e821d142bf820b0c3207fc0b0823907c20efc00d800b0c160f2c0798d2500823fd4810412982c218dc1f0801b0016133c11e83cb07a208040ff812904c640ec283854d050b09241458e92807b0c1c355803d0d8e1be499582850e7a133c147863708ae141c2a49450851f058401e86c70df20a1439e800b0052203c00d86ab0d264cac18182fd0ece282c0b381890082113ca2882c9065a3e6a142c02901a700b41f0403d80520f84005828513e200f4409920a807b034c1428745281200a41f087b10d0e1aac18182f305fa0c1c147840b00520bf418180d328120a14005880f05261d1426d868700360a6c7c1830b0ece121401e828b013e41848d0824685371a1c82042938d0e410a147c00b101e08e41f083bf07ae181430a820103fe40ec0e280f304fe4dec69242399d8e3c9c1b28f2081e7203c0798ee11e2237e47a580b105aa415c94b40f3901e0a2c08980f306ca3cec7a282391e190a2e124821a850b034c141c02912ca0f8201ecee1007a3d2a079c80f01e63b8c11c8eee84df00240da8dc3171909ae4098f9484c7203c505425984b2345c6a5836d1a81096612c8c711a3109661b283731a8d034e014830307c2002ca48880f01a60f1c9768a0a8417353c68e83651a91034e0b0802907c2524400d800b0416034c50786cd010a06f40d3824681a7058401483e12922082c005880f0d560c0c00d941b0e461ecc37e80d30c7a439450583d1049e35346a783ee849f07cc30c8d6306e6346a0f9cd1d06e63592069c1610d561c8c37e802907c2006ca0d87b300165244407830305e60bf4183941714160d746298d2501a60924123817f03e5034e1f0800b101e282c1ae8c5307a215a42b8864d042e435430c8583049e04fc06982591e963d3c2c98db281a7203c0798ef11bc63b947748d9501621a94069425986e63d9c7038dc71ede3c6c35480b101a5093e0b0801b001630b4126423f9d8e3c9c1b98f308473106c19f420b801600a4407830307c2082ca0b81919d26064473a420b82c20c0c17e801b09b6283c3668085072a143c2db85bb033e0f441e98501030a15c431b92e91d3639d41058454845708ac6fb836d1bd908ae1b283731be106de0db8f0f06ca3c2a0dbc37306da3c22039c07311420a3c12740af9a3a0dac676407d9d9e3b9c1b48eda806700cc2cc85390a7e323a019cc9f07ea1514642401b8052006c0db803312da0eb44c68025257e26aa019c029003606dc03e801b005226ac11589e9036e263493d891113ae23b439f822d0e9a00cc057422da9661632057c01b005206dc32789ed015e263448888ef11d2173c92c83a1080a538a115c029003606dc11590d713d908ae4c6927b0066275a114c6210b9e174a0fbc19f073d06fe73a8e8b06da3aaa0dbc00b036d06e64a78762836f00a40df4195833e150205ec16104b202f20b0c029134600244f3415da7ca39d2096c24d045501d603a90ff0a8e06e2079c80f1d7900ce00b877f033e19ac20483e0802f) (ReplayFast.packedGroup 6 0x1fc13d8ea51d0a39d474d829908a9026600e8721001600a41d9802d005202bc1de82fd0606025405780c911e600b400f81c10396074c014801d0e421c6401e80d300fe13e400d8099061e1cf42b6877b01ed026626d80290e7248cc9ed820f128a0264a80825d002a2c8207bc64920790326016801f03a600f400e87190e3e006c014832b0da60c3c0648211093103262b686490a3e0e32057c09506060bf4a3d4099842e080204ac01d0e4200a438f8719003e00b41088095007a0bcc17e80af019208fc04c40c984222abc4f89233246a40b42aa82b7066a0ccc07b81cb0382032207bc00b094a0e24064cd0f0855026600e871f0e3200f40148721003e00b41088095015e0bcc18182fd01320ef415b8333082209ec0df40af8d8e137c39e4099805a00a41818211015e007a04ac01b00620f8201ec01d0e420c341798303060e0bf4005802907c20efc04a82690079025604a801f003a1c7c39084db061a0c0c00d8029042200c40818ee90eca1d9c227830b0ae209fc32a4095803a1c7c390801b00520f841e3821105ca018201ec07f1dd237fc78a8f2b1ed21bc482b88b4805b0074390803c803f00a4108801d0e321c7c39082f306060bf400d8029051e03dc0dc8fff0c12007c343838101920dfc04a401f803a0a3c27e84f90e421c7c01482fd060e0c0c179830d0e3203dc0dc8fff0b22182400d800b061e0dfc42f86cf0da61b1c39c86d10662007c32680ff0ac60e0c01683bd044602642e1856f038500b62f183e1097e075483b401f8b22002c1c1802d02da007c1e5416d801605b40ea83ca82db12fc0ef813f0ac500b600d800b0446076c2f18053005a158c0b681ec8447002c1de85e5096651ea0dcc4fd09f2006c00587fd013e1d9434387410ece162c2d885dd077a0324138873d073e1534208824b072d00b6166802c81ef007414784ef09fa13e438f872105e60c0c17e8029054a1ff404f9435155e1d943a087430fee1864005876705a6162c99685dd077a09c407b947b0666088c0dc8396854b0bcc18182fd065e1d14152432f803a1c7c39082f306060bf43b282a5847e1822147c01d0e3e1c8418683031dd239841bb836b1ede3ffc79f427b80164de211fc38106fe0cca10cc2191c8d06e60ea814d0495040e03f8f8e805b23cc01640f787260cda057c1cb037d00b61d4802d002a2f9c5f0926117a900b65ca8b8f24c22e2a00fc13f0495007600f802900160f84016801c813b1dfc1cf402d803e4cac3598103060600a404e83e1005a01fc0df409f83723b641dd8f46813b007c081828f0606002c014824726561acc37c941b00160f3439d807f04c60f0c0e581b8803f040c147830d05e60c0c18382fd0036002c01487d10e3a1f345058f8f054a0d3413d801f0e72156c2b080f706620e2404e8153048e072c1e181d9015e253c6759162813b027c04e83bc81ef0c0c14787d107ba1f3400d830d1f1e0cbc09f83b50b6e03da00fc30302061f443e6801b0e3a0a941a6827b061a3e3c17982fd0016007c19a86d908f60f7a00fc303061a040c3e887cd1f1e282c00d871d05e60c1c17e8029003e08fc3bd834c803f002c366801f066a0e241ef82ed096a12c46879163000234846af8cd91a3621f466443dfa75a159207bc61b0f9a1f440058e751d42343c7558377256e1f5471b80f72739040e081802907c21f1c3e683d3a03a0182081c28f05e60bf4005802907ba0f1c1e9941b007a0f7c124838106620ccc8d8810326a10f7e1ee803d28360f4c1e3830d05e60bf4005802907020cc419986f9102646c447f873c879701fc19fcd271ce90a3e014833f051e368c1f0428f867e00a41e5828e87b707fc1f043cb87960cfc18682f30606002c01480ff021e088410e8561007a0f841268a89039601fc1eccee91cc20dac79f43cb88220bf417983cb07020ccc198810f0df20cfc014941b079b034c39e43cb867e00f21e2c02907c10cfe00d871d0f9a0cfc03043c394163d1c76c81cb07770ddc72743b5854a1c746cf834c86b70024528424386b6090c67b435b86ae151453e424386ae090c2948c468487090c53e430d86b6002c014830d076700741f043b196ba0054595401d803a1034135430d86b6006c3e6830d00c10e6600a8b6086b701841cc835a8753002c5c8801517c50e66014821086b71cec37c8533001600a41cc871f0e3a0d6c29a8033013e02741de803c8733006c064412f801604bc00a8357176a14ec5df435b8e3e1c741ad8534872f002c407815c86bf2cc413bcb63002b09dc00a944101f1005613b83bf08320f841af827707ca00241d38dbd00c200545bc4393870e0cd213bc06104ee42ec20c839180160f74409438f90260df685d806085c70f745c0427780122d4a0d8c2e3047905f60be802681bf30440048b508093018420b80ff04aa039c177830301be10ec30286150092143416a824f03623ff20d0c1a104ed0a3e86a83e0845b1a8482741fd8d0a134414740df81be07f474e410d8012009462f40f9805203e2030c029003b01845b1802300c2007463190d706f900760308b63021a2bc4011801d125a2eba086c06116c6008c1be80610ee604343a68b630c9e00742e78baf237a49ec47688ef18ae1cfc474878b293a52cc095410d80c22d8c0868623003a2ebc984927b11da315c39f822c821b)) (q (ReplayFast.packedGroup 6 0x401c2b685b30b523ff43b5811d057602a405584c10aa602241c5875d19aa331c09082fe81131edc4098d3c80fb007c03e8ffc80db007c0288569200e1af412a86110ade0be417b80f105d2061c255806d062a0c4c2618e9d04f901b6308808906363a7403640898b6616d4044407d85ea01f42b4801f200e0954180801d011e061c167408f8c1a15bc2ff84ab011e0584285407d8052007c15580510306466c03e41838ad2007c80385b30b520ab415584c10aa602a41268569003e01442b7818319f632f467081af01f1031600f80510ad2401c306856d0ade16dc2ff800b1ffa00a4180801d2a32142c25580c507ba0d8c0c481df05523eac12681c283bf15bc2b4801f00a203140c4856d200e0c0430685ff003a142c25595190052002c35e860f0b6e16a40f781df04921da410982330cb507be00f82ef00020c0400e81870c1a15a480385ff2a323ff413f80290016136c1268d0119e2341434b86c308b9031600f8569200e0c0430685ff003a142c255951905ea00a400580c481e315a4803860d0bfe0be417b850a818b204c69e8cc919b2048454d40a98b6616a42aa944880af4d9408d805701e2220a044c6d90985007e12a830103de010c2d985a9057e12e4177808900020074157800b005202a4308860d0ade16dc118808d004e031400f82ed0622092200fc00b003a007a044c6110c1a15bc044813b018a009a118c029049a007a0f7c5a90b6612fc0548301090a002c01482ef0002288c0f783dd071d07be00e80290ada15bc1f083630f6e08c411d824b0dea07ba125cccd19aa0dbc669423b99ce356c1b78d448463354c672836f1a85007e6678d0519fe139c2b48ccf19fe341c67080b1003d001e7648d15000d06ae2998033095a06aa036c5b70b6615bc036422b83665192049c4052819021e049808701e907f633e81fc844b04cca8d406784ae019a0dbc25b0e8a08f20dad3ed064505b614683f08043006c010413f84de0d6411e406d80da009a08cc0251671019e05a8067004d01f62d4857c80bb29ec0128a4a808b002c0b64007874201140da82f1036e0bec4cb8d8b006a3b5c00e8ed30d3e00a4005800707460a846c7805d068a044c08c405d8dea221c4448fe511ee4d9438683f31c25001e1d082f1036e0bec4cb8ed7003a3b4c34f8d8b000e3abc00e8ed300ba241c4138fe5111a4d941a08e1308360ca47654007803a3b4c37a805d120e40447f2800705b1017600e8ed300523e1c02e87b702260f841a183bf294a221a02ec01d1da61bd4014800b0e1a136ca8d8e13089608c2022c0351dae01143c28ed0808b0074063805d06120e840db80351da63b5c0058d8b027e01141158ed5044a01f2115c0b10dea1a7c014935d1db2221441387110f6e204a03ec0b1005201f4766803701aa044c18d8e13022a08c208cc16d1cd501f635784a920020d4c16285631b1e14840158e13022a0352022c3a1006a0074769813f00ba06dc05880c70612362c03e8119044a035401580371b1e3b3416286af008908961d08035003a3b4c09f805d036e02c437a8ed70d3e00a441888391fca209ca2b822b0e21046608981230232363c7358e13058a017c98c413f9b16136c273813e80bb00d400e8ed300523b5c00583a11b160bac4cb805d1daa1e1476883a7044a209c446834502260484118ce6b02da363a112c6f31dae1a7c6c5870d0562136c09fc4e51d9a445c03e405d87420bac4cb803500ba0a241908eae80bb0c9c709832506423b2c757841b00b900d61d08225036a00745a7836506e6362c01a8f1f05d604fc0db422b877e1102113c3a714f904fe00e8b4f07564d0201ac0350d4600a414a933d10e23f7409f822b102e089c00490271c3908ae00581211d1205b46d542278d460a5499e88711fba00d4014800b102e002420d80d71d123ce427282ed1e7904fe3518295267a21c47ee80350226205c00480d7204e3a242728e1d027e3cf2112c01d169e00a41b2837300160e846c582fb05e2338c4cb81b7052a089c11883e1077e0894089822b1c3a04cc744422b87824112112d51b1eee53541158e1d0fd2066c2258225039236aa118c37306ca00745a783a105f6265c17881b7052a089c11886f50d461edc38542318d46241c4858fe51faa4d9499f8e1d260236aa113c01d169e0e8417881b70dea0bec4cb82950d4600a426d823107c21edc11389f68463002c1b9836500520e84073822b05e20f7427f826280071c34120890b00063f544a9422b84923a220dac22b0369089e483890b1fca3f547bc800305b1088e3db800b00520e3c1f0409981320ea40048bd52a4e2f8210dd4e70ab2078a0a5c14b02860c22107c01d00360a6c0138309027a0312100c0f902e60d7a0f6c21b1d25074e0058009002a2cbc5508da9029d070e67d8cf906ce33820e0c059142906e60ea833e836b376c1b48de082db0724126410b8afe1d9a081c48d0d360fb207bcebd1c8a0ddc78d40d986fe4b0c11d40d38706117c1bf822681933b1c72383771e6102be0858e2d1c6902665908015167102567638f3106da3c8203fc42f04b100f674882311d0d00b63a3942c803f00dc01490130ae622f441c80d9001206d462a401d805a007c04c81cf0082025400e803d09f21c8426d82f306060bf4005802907c206140c092110ae2058c0b3861d1426) (ReplayFast.packedGroup 6 0x2c00280c52aae17740f18d8d287e07f4326812a80a7001c3fe401f81364ad2009cfdf01ad001e044801f0052002c40881b3000e0dfc8c64007802600a4108800b10261f3c40881b301120f742179361003e001c40f82c301821b1c37387ef00fe006c39d80ed0c2a05ac10291710706019405e849f038a014c12680331c6639bc1bb8e9e80a7014c07f85ad032d03b6005802910221cec009821110261f3c0d9808907ba10bc9b0801f000e207c16180c1058e1b1c373872527e204141848327027200a4005881307ba0844009801f000e207c16180890e4a204439d87cf036610bc9b080c127e20414184832722ca03b2082c00b1022039c08280ed801603b205ec185023a074c2b4954b02c6127a056c00b03bd01fe014800b0f9652841f0401f8112007c3a28ff6803f00a400588130f8600a4003800b03de00a400980ad0112002c03f8157102202f400f8b1282af001c97c8156818302e40604157802602b4044942d019600a4003800b04921b9c36384cb102102f608e85e301e102b60f481f300fd014e32685c3015a129c14d830902ae014c05e41d3823a145203fc01300fe0224014800700162044374881f0dde113c36584cb285a55a40e941f38f8600a4003800b03df259467a881083d30f743e187cf0f9a022400980290036002c03f8353270e07bc0f481d30c9a17cc0f9829b05b60306060830883e705ac41d40658c9a2044aa2806523c107be009809b0be507a60b38c2f0be5020e00d8165043e48440418160817f1ba437780bf023b178c2ed8184803f05a400f819f03e503c6005824d019502fe3439299285a096200fc1a7033e074a009c01f011200a499380130016204422784dd023a0d8a00fc00b0052007c40840bb874e0eb455340818e7a19240408618803f08ac3f887ef04c20af415680890602007415f80290016204c22c87cb0f9e007c1ce801b0b6216fc149819f09764ba411b9006803f001c00d822b0d8e192c014800b10261f3c22c801f0fe21fbc0d98261055a0bd4177842b052602fc30c80bb01e102fe05f8330823b002c1ee811c83bf2d9c33b8ae116c1070e01b86a109ce3f8a0c3c0290293002c408410b813a2c945b38bdf0ced02760f8809d17563dfc7d09112813b370c3a840898052002c4088089078a1f2c00d87c3000e41b4165408980520e4201ac22316c9001e014800703861abc35680350012027401ec159021500d635881490d5a001c6c581c30cfe085c4d784150366463419681de800f070c0a480890d5a1aac358867f001607a40c38247030600f400380351ce5061e0d3821723d21dfc0c341e98386002c4088813002e056411941c381b22d8c00a814901121abc35686ab0d6219fc0058811102655140e181852a9616c40c391e91661070e0d986ad0d6219fc6c581d3034e2c4c0e141dfa1aa097a0e9c00b048e032a0e1c207034e478420a83630a323e120d7cb2328fa2cd20c3d42d20a60f2418441498db60e842198149012203640a4843307421b6c1de82b70122002c219954510220e843ac8d6f123e249c44a904704563fac7bf8b610ae2002c7bf81d30fba069c233837a829310cc04486af0d5a1aac358867f0016204440981490f9e0ef415b84130716164482e87db030750b41e790530611052600588111026005c1c540d984ee08ca04ec00b198200a44094089829200a40058813102206cc0c19545033e061c16189a7011203649ea809c81b306cc8c687250cfe002c57f81af2206036407641af836631dc33f800b07ba0d8c1a58f850491065600a8b308113002c01488110366551433f93d501120f74a164187836606520c1c0290016104c4084149830610440a44183829200a40c183d50052002c4df88108307543c0a480290016060c0c28a0d00521ab4358867f0016362c1b19545195e503a0c1c14900521abc35686b10cfe002c0c183c521d633044d3942d0dde0d4c126803c830700a400583dd101e10f41034149801600a435686b1048e05244d380cb030a060c01486af0d5a19fc00588132a960f74a16866683070acc3774149801600a412386ad0d6219fc33e801b0506204c1de90eb030a032a076c35705fe03b40048c4f124a2eba003c37306d2001a08ec3c704d5042e0058bad164a49ec0a741058772002c126912281f7191c9c040c181823f02078c3351fd60cc2049c0930f8a1f2c1e940c58ec21d7c002823c81573f644824093805203141de82710016204c055831d003a1d9c2c292330216006c1e28855080a42ec16f834727fa0c240498e4d0e7a149435d828b0c920a9a055c0c50ece16142b8830b0216002c3f480ab1bae00a418084db10260ef41268da4815703148288163078a0c2c005802905f60c0416f8813077a284c049827b026202aa062c7670616002c0e781cb003a03141db881305f60c04055c7670ae23a6c0558e7523be1b1491a40c58ae200a41e283bf0016204c16f8e7b1d4e3a6c6ec86fb1ff22412055ce751d36477c6c484911d4902a65f180091681023e08c8be2811307dc1de407d80160922028c0511502002452a406d8c9606cc0a4405180a20d6c111802907ba29fa028c029020a00a4028800b28fa0172028c02901f60144a3e8a5880a31e84028801503d2292a028c00b0fb2008c527401f80da007c02886bd00fa00a406287b70ad2))) (q (q (ReplayFast.packedGroup 6 0x8c31183dd001200a4044881880cb05bc0bd858d00d501260328049018e0f74014835500ea0094311808918e90196024808b00ca061a04dc3e3200a093a04cc015001206ba032c3010052006c003800b00ca037407182930132006c1238133028610541278273077a09e44d7409980ca038c00a800906021f2c04c801b019602bc1bf80f51661019600a8009060200a43e580070016093404d80cb015e0ef41c082cd007e0194598409b801600a412680150012011c04cd21122462cc2045c00900ff00a406c40498092061a039c19b01fe08bc6df81a102a501560048c69083a22c4635904716e643fc8328b6a80930154004802901b203e43e587cf0f861f340148055061201d400a800900fe01cc59892fd00361fa4149800b082a012203fc8030b2d01d6005823480930124126892280ab0154014800b00ea01fc0c38235004a005c01e407f80520524014801700162d8433b8101122501d61aa83dd0052002c03a80df15b200944968b9880934bf42b481a723c201240c69211105501d602a80110016286411a40118052002c0088abd24ce2bba02ac7cd0612015403a835502e603e203ac07502ee03e203ac0f902de165c039c00b00520e943e587cf002a00242c8882b089a41945988b6906ae01d402482fe80d7002c33b8c0f18aa085c04e4067874e00247bf88f5116644e45a390b7166d004e009855c80ab1f2c0b7858d0052015406c40658036002c4d6881080ab05ec2cb405380122d04597833d045e293a027c1d505760ef2018c0ef002a2d62016c2872681007e2e790ff074e1b5a008caa7004a2bba007c007001600a4029803107ba00b482f820b001e01fc008801f037a073402a8569009d01560058007005200c402983dd005a417c007807f003e072414280110d5a1d343b4809900d6349200fc0070062014c1ee801f00590046007800700a600c41ee802d20be082c3e287d3003a00a4005805504920d4c032801123360302032c00b000e00a4018805307ba00b482f800f00fe01540e4824906a6006c032925301350196029800f00620f740058007005200b482f807f0d5a1da43a08e9480ab0f7400fd05f03d9003e003805300620f74016905f04161f143e980290036021400780471ce202e416a805504fe007c0c280bb0ae2161c2bf8065253212147c1401f80aa001c029803107ba00b482f800f05f639c410587d30f8a02e400d801f02f2026a00fc05500a6003c738800700620f74016905f04161f4c3e280b905f61ab43b493110d0e1d040b280670592007c0e880a12a7e07d2033c00f00aa0bec03340558036014c0078e71000e00c41ee802d20be082c3e987c50172011c16a86ad00aa1da43a08d7680ab011c16a857f009f4a64816400f80a600c41ee802d20be0074014800700aa0bac11c8073009e003c0c283d50ae2161c7708efd27a63d2c1408454801f014c018802d000e0f7482f820b00aa0bac00780730f8a1f4c00e801b0336022c2b480c10135022e029803107ba00b482f86ad0ed21d041cd400f8d5a006c00781a51a22466c3af857f253206c2027c05500e60bac003805300620f74016905f04161f143e9801d00360b24020919b01820b54027802701160602027d05f0f8a1f4c00d8165009e0e6a039c02d05d6526c033c2b926dd0156016801d06120154366806680ab001c014803107ba014c016905f010a1edc00e805500e602fe1d580ec80e73b847a98f111bf21a8c05886f503863d2c811815b095e136c0398488810b47a410b4055803a0c2413f800700a600c41ee802d20be082c3e9802900aa3b847a98f111bf21a8c24484db20464f4a02ac2c520be1ab400d80bb034e25ec042839b072a4eac7c1874105c20c5c10f81a90ed21bfc26b809a805b00c41ee8053003a00a4003800b141600b4a1687490fae181431c818500aa02fc066810481db002c1d3808e819b10448b2943906260c7c18440bf80a6001c5058167006200741ee942d0e921f5c31c8189008206140cf867f01e601ac9b780be811302240f88170811303345924067868e40b2027c6ad0b6a079c170403180a6007400383c5006202245058167079e019c02a818906120104027834b003a001c50583cf06120f1c1df80290016041410b8575062601cc076811d1d7a0dcc78d411d823a365477681c11d6904761b98f752682381a076cf571dc23c446fc93d30d4e1222035c6870cfe0d4c3744067878a001c0448a0b079e014c0b3801d12ca019c2de806b01da064400e80290036002c629824706960c2414d813302a901ae014801b001604146d190d506320932033c00714160f1c1e7805302ce0074014800b00d604146d190d5034e09341ce817f0626019c184410584920642035c965000e282c1e383d1079e014c0b380f3003a03b40c885690052006c0058247033e17740bf94392532170c035809b041e1804249813e81db46ac6d190d5027a060a05ec249295d026e0bf817c8113001c3568fff0416014c3b3858513e248cc91691bf078a007400d902d068e03040da40659dc2114c7a54031878a001c00d81b300ca282c356803080ff091c0f64065878e45ea029c0070c120016014805308be1ab47ff800707ba1d143b4842f06c605a4002800b0346014c3568fff07ba1d14014800b08be1da4217836302d220ec002c7d30036) (ReplayFast.packedGroup 6 0xa401880130002001c005804f00b60104a16816707ba42ec81d8189017a15c47528e9b1d4e39d414e820280b7001c994404f806600040038da3013900ce03a80c7003a00041848029000e00cc160950b03720ef2019c029002600040038609008a0642018c0130002031c03a800b003a0c2416280310d8e50bc377831b090a12dc25784a70a12013c019852b0c02016c02e84eb090d016e03a80c7003a000418482c50dde025c046805a809f007403a8007009d0176003801d018e13842848075001600cc347852b0c02162c64481771c8239147328e0901fa044202dc007003a01d4063800106120b1401880290d8e003ca85902d13f60cfa018c03100ea031c00e800106120b140148013000e50bc3778485095e1424270805b009f013c78a405b8016090c0198015021e2eea027c0b11ed63d8c2af9374806301d4063801d00020c241628013000e002ca1786ef090a12bc0188f6b1eda3d8c3998fd91e2a22048248e22802700740038013000201d40a58ea6806f00741844013800201d4063870706960c22000c0c7000e010c15f801d000209947fe86950026016c027811300be017401b84e080bf044c0588f711eca0de47b58037829a00da027c013010e1bd402f80b10086000413286951ffa031c17a8029009e032c0784087818e0bd4021802900be01140009403003a001c7ba8e6506ea013c078405f8026001c021801d00023ff4132869500b600da02ec6f501ae4a0c41c40379d4e3a6c37a803709ce125202dc0130162010c00082650d2a3ff4a0180c7003a00a402f805b00ba004c0038043003a00047fe82650d2a017c0438ea70dea00a402d80b10f6e3f3c388408780be000406382f50052001c0058045088e0224078405d803a00a403a800700160f841df8241010e3dd43aa810c80b70024003800b019e0174124805a80bf001c06382f5005200740008ffd001202840a68e8500be3a6a050c50909c2311a02fc1130012004c0008ffd018e0074003803700be139c270814d1d4d017e0588fd301a9004e02180011ffa500c17a801d00520afc03a80071e323c1c07c8f1b1e2600dc02f80a100260024055813b1c323f4c76e40ab80ea001c005805d049239ea050c075000e010c00094031e360bd478380c70052044c08b8e7b1c32505402281d51c8a0dd4078401381ae004c41a875d0155017e00380751e0e3c5c00e8f130052031c78a85090a62040a000c0c705ea00a415f8075000e0aec15580f101e63c5c0008f071de634ec23b8e1900be39ec09b80451c8a0dd41b38f1b1e1a1d1422f80a102023c540928226814300a4022800b049a075c05081051f8a037ca05410583ae3f1431b858a82034cec25584f709da47947f486190f8a499207cc075000e007478c84db09ca139c78a933b1e2503ce17a80c7057603c4155827f003a0afc00381011e5a3be479786c30dea03cc34b80f908b50406080801d05ea031c15d80f104fe0afc00381051ee21b0c1d3888a820b040417a80c7057603c4155827f057e001c07993351102221480488271fce19b407c86728203007405882f5018e0aec07882ab057e001c7808f030d2e1bd4079928101f31bd426d84e51fda4cec2428f691dfe05b479540f3800e09fc1828f29266a3f9444383a70681032e021800707aa500c06581c901e600dc2738fe10e1903ce0038f6706ea396a078c075000e3c9c788801d06123d4c15f8f5101e23ff41828f4a81e33d4c34b86f504fe0aac77e86c302da117424284db1fda4f4a077c007193a373206fc639296d01d603080750f46001c80e40d9800e284403040cda7c200546e740c5800e42ea05cc0070016091c0df40a585c6037a044c3a107aa0224065819f0bba086c3fe80a50b161f4c05c40a5833e17740f1909b0016006c35c85811ffe1f440628017042e0924500814d014a13443f640cb87aa02242ee80cd1a6e1822044c00901960eac04440cd801601be0b78009075601bc2e7808f159e2e32065c00b00120eac037897517c102e61e290bb042e088c1d58048815f06cc80e409da0be4ca2045c00702b902260bd8be0810f001c0058249126501fe003833e804b2d140128c04800f00a4003407585be0f12001c6a30dea000a032d17d121501265ca801517cd00f60058399033900c629985090355004609980dd01c60d22003c3510022002c0328355030e001c0838010800f002c11a87cb0052001c018833b0ae20614873800905ea0e841d283a301e20d4c5514031874e001c17d80290f9a1f2c2e780090676108c45890470ca6195c30f838b00622dbc8328b68806314cc29d8b7509f62dba008c00705f60cec01487cd0f9e1f2c005801100120054597803d15420e942e890e715aa053c45890470ca6195c30f8533031e41948ae80310a760ec201ec08b00230d5401e83dd0052004201ec00b00520d5403a8810800f00a401e8b63000e00f40ca40078052052402482ef00521f0c003800b00fe006c0d3841523c20c9c0968215135e0ef40438ea280ff01fc01ec00b007a01960128234807b00a4032800907ba00463e787cb007a004483385c501122af40b9806a8113002c11a8201159d0046014800b00ca00241ee816f00d608d4496801080cb00a40328075802e00f2035c00900162eb476f8b98807b002401e406580120f7401487cb00ca)) (q (ReplayFast.packedGroup 6 0x9240cd8001000e00940f1801f04420dfc10c805b02360912012c2fb00520014000800703b2003c094401f8042007c17d80050052002c124819b268a000403a81e3004a15bc8c081fb0e8a009c3b392c50ed21f1431d867b070a020411f40278e8a18dc932955707ba1f1427a8c28804b00a4028802101d2038400f82fb000a002c124819b268a006c0b080250ad218dcaab881b09ea009c1ee81ff1d061862013c001000e0f147eb87c504320f6468f811f024e08740a3402580ea006c003876707ba3f5ca4281090135008600f82fb0052002c12480050002001c5bb8021004a1d9c1ee8fd70ffa08641d081d90062014410b80ad067a009ca42948b05b900c6014802d800e002c5088248804b00a40058249000e284400080050052002c124819b004217740f1847d003e0bec03a8051042e00b405a821d0442375c30187d307c20c7491983d7036e1ab4a45838111e600940dd80a8805b177401385dd003a066c03a801b049e148c3028e4c804f085c00583e3004e2d845b68b83121e51f4052402787c6085c000819b03c60e84003948b070e030c08c8c69167900865bb847d003e0bec0028029001609240cd80010036001c02381cd03960894988800f1a4a093c2c282d1069e02a404783e300da03b463489c1192d007e17d80050052002c124819b0002006c003801f08fa2ddc0139311008e072c1128f77001e3494010824f27b20b441a780a9011e0f8c0768054804f007c17d80290016092400280070c12027c064802d03b2009c0188a11006e01442c7811b2606385201bc001000e522c5088381042e030c03c4031804e00b400382fb019201d407b809f0c1200741bb82970d4e39948ac86f510d63f9416c838112aa390a013c02d000e0bec03a80f7013e182400e80011de23dd469486f50d461a044358fe505b20e044aa8f04803f0bec0028029001609240cd800701d2007c1f083db0042072c013809e805b00040038d951af60ddc6e34027878e006c1ae82e680430004003800b001e3494168805d2986009200fc2fb0052002c1248213000a001c1ee865b0f4a06cc0288217003e072ca168a0a803f0004003800b0c12163406483a103b202b4a45833d00a6019c59f40058052002c1268005060200040038d891cea4ca40ae83bd070209fc73c805904ce21dc43680138002001c6c4801d0d023a9a002c00b049a000400387e9030a414c7bb857105f60c0426d91df1cea06fc22a85871d3500060038013005200040188005005a007c82981ec803f00a40008005005a00c40098007032200c4009802100520014003800b003e0a141be905e803f00a40008005005a007c05a80b6803f00a40008005005a006c0e88013009619343a68031001e008473882fb007e002c7bb803708be07ec0418027010a02340318ff505221dbc1a780a9011e007c59d403780520004002802d23d900860148001000a00b4018803f0026001c06e802102ce07b2002c0310002004c003800502864ca2002c005000200a40098007006d001600380310026182400e800105f601d401d8f111a9a3b847938f531caa1bd401c8043078a1f140208299000a3d42021c01d0026001c7a9800105f63c9c0188ee100ea3c441df800f0df63d44440829922fd00ee00e8031000e00ec77683711cc900ee003803100261ff400082fb005201d40218ebd1d8e00ec1f083bf078e3b8c20d800f0df60134775403b8062001c720800105f6346c03a8ebd002618243fe845f003a00fc3db83dd0fa61f1461480c101d6136c27884f5263a3b9401d86a1045a242c7ec8451091a00147754043800e00c4009860900020bec03a83711c8e391467582950dea010c1e287c50081010e003800105f60dc4723829500ea391401880130ffa0efc1e38e570836406c37d40418d46001c01880130ffa182400e800105f600fc3db83dd0fa630a406080eb09b613d4388887b00c900de326937701f500c618080018052004c0008075000e335c66d8de71bf200c417a8043057e37ac700801d1c0600dc6f282ab2806381c07783d50392376201bc6970dea0a8c361936904da11749ba82d7104e13240fc870b0c560ce2018c0010026001c6fc8de306e20d946e68df302ce314c6ec40138052004c01b8031000e0c04020814302b901060098037028a04c403a837f283d00de00983010062001c02780411c6e39d401c83bd04fe0ad41638e79006e3a92020c013009e01041808031000e0114069815c808b0ee40e381db0026013c180803f0062001c73a815d1a1a343c1c083851fea39e42e180a7090a129c23c8ea5269601dc708404180820114027c00b088d0116003803100260c0419f404180260c04018814300fd004e0098029077a000400381d51bb100de361935f230500ce03a80368063073c018801300520ef2018c1cf20a600a41de82bb005a00c404980b88063073c02080e4805b050c022401380ea0b0415d8036800301d4063800100520074184804f2a1600cc03a801d0002013c01480310026001c00582491cf63a947538e7502ba0e040168e78806701d4063801d00020c2402782c1002600cc02080a28067013c019800b0052004c22380d30002022a02dc0070325013e01480130002001c02787fd008a07b2027c013009e036402d405d805202fa02dc02900f9013e0198745003a) (q (ReplayFast.packedGroup 5 0x2e0028009800e284410b40058052001c0028009164a002c1ee80af0131002e014800500122c9401e800707c205d411490bb035900260148005007a001c00a803507ba2d2400480af0215002601480150016001401a83dd1692000c006803d0b9e005c5b387871242443436d861f11d62d6c9a38757130a04ba002c0290006002c004800500462eb400681eb255e315400980170789004e00280c50045001600280090052002c111891111da3e948788019175605d431c83dd173201ac50c816f00262af200cc91111da3e9487888ef11d2002411185cf000a00a4001800700160034567816f00320f7462c85dd018a066409587731ffa022484e4019922223b47d290f1000a0ebc1e285cf159e05bc014800b0006003431c801382560792002c00500261b6c048800f00060ebc00c834b0065006601480030016031c073802500d200340f5801904f616343a68789123e249c39f9047041a244431680da803300a41048009001607ac106873f11da244462e40138032000c0098029001600941dc800c8033004c00280290002001c1de801f00420f8400c8767019a371c778829f1ee50066003800102a2000c2b485dd1cce0d2c00e8003000201d400d80070612030c00c829a80430084012c00906c100860148013077a056400b8060803f00a41de80090006002c054825d122249ec11185cf04f623bc5f080490b1a23a400b874d24b22fa2009c005003a000403a80071ea636cc7888ee103c21bd4351868110e6088c413870a800b00a40018001000e002c1d0800f000a01bc044400586a60b42001c02900c200b4001800100ea001c6ec8e7b1b1200141df8029002604540908e111d0a007c73a801d1d4e51ac4408fd50316531200fc007000637640008d89000a00a4009812105ea3a12009c00721760142002c029078a000c0038dd9000236240028e11022a0bfa002c7b70002001c6c480031bb2001417a8e85024201440d9945b0002001c6c482f51d0a048400e8ea7005601d473d800b003e136c2728012803f02c403d4005800e007475380011b1201d473d80031bb200cc73a80051d52007c26d89f712163f54a62832d2255007e00080071b12000c6ec800b02823a8409184e500e1001643e83131cf1000e0008075000e0c040018005078a0bec00e87b71cf6362473a91df1d4e1a043518873104e3e1a009d2b71d4100161df83010006000403a800705f6007473d8e7523be3a9c97a8012800700a40058249000e284401084db003a0bec014800b049200140008075000e085c00f81cb001e3494168808f01da2d1c7888ee11ea651f4001401f8052014417d80050016) (ReplayFast.packedGroup 4 0x12000c002800100360bd41808072800300140038a110052002c00482f5000a084c00e8003000201d4003821701763c9c7a98db3001a3c42005c00905ea0014014800300ea008c1de4009801200540b780050052000c00d80070016005c05d800f077a0d4c009821901920dfc22f801101a5005e00480030696000400a816f0006001411781dd000e086406980c8801300140048003067600cc00a816f000a00a400d8017017600641de8021070209d48c0829a802b00140019501003e005419d8005034e00a4001801b077a009401980e300420e1c13a80f50266093a010c33b00ea0082012c029003e0ef400a833b000a000c03a8023855200862088968803f00540058029002e02ec00cc0050006001c10980751e2200747a980011b66003600680ff1c41005e00195010009005600280032a02002c00e80290006000403a801b000e02ec00783bd04fe0d4c7238f071b4e3cbc0c288550ae2004c18080e720a60a6c04a8ec702be408c01786811e5221ac222845304a6123c70d81351e55004e000800700060d4c6d380751e0e007408983091bd60aa415e80b100563be4796825101a1003e0018113000201d40038db31e223c9c17d82f51bf2003c77080b1086a3d42006c0b300ad)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32654 : (runProg 6 (evenMask 217) (s32654,get4 s32654 0) p32654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h56 h60 h64 h78 h86 h87 h90 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3293,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R (R Z4636 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u87 Z1607 87),Z5406,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),(R Z7030 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z166,Z3521,Z166,Z166⟩,⟨Z990,Z4867,Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R Z5813 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R Z7338 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z335,Z3795,Z335,Z335⟩,⟨(R u94 (R u86 Z1138 86) 94),Z5030,(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,⟨Z1986,(R Z6274 u16 16),Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z7560 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4114,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 Z1388 91),(R Z5185 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2198,(R Z6771 u16 16),Z2198,Z2198⟩,(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z4703,Z758,Z758⟩,⟨(R (R Z1650 u16 16) u64 64),Z5727,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z7136 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z187,Z3595,Z187,Z187⟩,⟨Z1006,(R Z4904 u78 78),Z1006,Z1006⟩,⟨Z1867,Z5845,Z1867,Z1867⟩,⟨(R u49 Z2528 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z365,Z3860,Z365,Z365⟩,⟨(R u87 Z1187 87),(R Z5057 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,(R Z6398 u64 64),Z2032,Z2032⟩,⟨(R u86 Z2780 86),(R Z7642 u64 64),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,(R (R Z5264 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z6819,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,Z4749,Z823,Z823⟩,⟨Z1671,Z5759,Z1671,Z1671⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7201 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3654,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1032,Z4929,Z1032,Z1032⟩,⟨Z1888,Z5978,Z1888,Z1888⟩,⟨(R u49 Z2576 49),Z7424,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z389,Z3883,Z389,Z389⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5083 u78 78),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2060,Z6494,Z2060,Z2060⟩,⟨(R u113 Z2921 113),(R Z7726 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,Z4279,Z594,Z594⟩,⟨Z1477,Z5296,Z1477,Z1477⟩,⟨(R u107 Z2240 107),Z6872,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z921 86),Z4792,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1774,Z5782,Z1774,Z1774⟩,⟨Z2481,(R Z7282 u64 64),Z2481,Z2481⟩⟩,⟨⟨(R u86 Z283 86),Z3718,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z5006,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1955,(R Z6170 u16 16),Z1955,Z1955⟩,⟨(R Z2651 u56 56),(R Z7452 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4046,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1296 91),(R Z5152 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2099 u120 120),(R Z6708 u64 64),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2989,Z7821,Z2989,Z2989⟩⟩,⟨⟨Z614,(R (R Z4573 u56 56) u120 120),Z614,Z614⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z5376,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u107 Z2275 107),Z6944,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3311 u120 120) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z693 u16 16),Z4675,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 Z1611 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2320 109),(R Z7052 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z174,Z3546,Z174,Z174⟩,⟨Z994,Z4881,Z994,Z994⟩,⟨Z1841,(R (R Z5824 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u113 Z2513 113),(R Z7351 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3811,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u86 Z1144 86),(R (R Z5038 u56 56) u120 120),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1992,(R Z6288 u16 16),Z1992,Z1992⟩,⟨Z2751,Z7578,Z2751,Z2751⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4146 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 Z1392 91),(R Z5192 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2202,(R (R Z6778 u16 16) u64 64),Z2202,Z2202⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z774,(R (R Z4714 u56 56) u120 120),Z774,Z774⟩,⟨(R u94 Z1655 94),Z5736,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u45 Z2336 45),(R Z7171 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z191,Z3614,Z191,Z191⟩,⟨Z1017,(R Z4912 u78 78),Z1017,Z1017⟩,⟨Z1875,(R (R Z5853 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2532 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3864,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1191 87),(R Z5065 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,Z6410,Z2043,Z2043⟩,⟨Z2804,(R Z7672 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4188 u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u26 Z1427 26),Z5269,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2226 107),Z6833,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z827 u78 78),(R Z4757 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5766,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7238,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z249,Z3680,Z249,Z249⟩,⟨Z1036,Z4935,Z1036,Z1036⟩,⟨(R u45 Z1899 45),(R Z6026 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),Z7434,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z394,Z3970,Z394,Z394⟩,⟨(R u87 (R u86 Z1229 86) 87),(R Z5138 u78 78),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z2076,(R Z6532 u64 64),Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7747 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z602,Z4514,Z602,Z602⟩,⟨(R u94 Z1494 94),(R (R Z5303 u56 56) u120 120),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6885 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4849,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1779,(R (R Z5792 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2485,(R Z7295 u16 16),Z2485,Z2485⟩⟩,⟨⟨(R u86 Z292 86),Z3756,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1122 86),Z5011,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1964,Z6226,Z1964,Z1964⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7478 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1311 26),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6721,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7836 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1582,Z5381,Z1582,Z1582⟩,⟨(R u45 Z2298 45),Z6972,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3315 u120 120) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4679 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5712,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2324 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3555,Z178,Z178⟩,⟨Z998,Z4888,Z998,Z998⟩,⟨Z1853,Z5830,Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z7360 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z348,Z3818,Z348,Z348⟩,⟨(R u87 Z1179 87),(R (R Z5043 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,Z6298,Z1996,Z1996⟩,⟨(R Z2759 u22 22),(R Z7596 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4160 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1397 91),Z5203,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2206,Z6787,Z2206,Z2206⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z4729,Z809,Z809⟩,⟨(R u94 Z1663 94),Z5742,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2356 109),(R Z7180 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1021,(R Z4916 u78 78),Z1021,Z1021⟩,⟨Z1880,(R (R Z5859 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z7401,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨(R u87 Z1195 87),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2048,Z6430,Z2048,Z2048⟩,⟨(R u87 Z2828 87),(R Z7687 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4234,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1432 60),Z5275,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2230 107),Z6846,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5772,Z1754,Z1754⟩,⟨(R Z2457 u16 16),Z7251,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z268 u22 22),Z3688,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1041,Z4944,Z1041,Z1041⟩,⟨(R u109 Z1924 109),Z6050,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z7439,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z399,Z4016,Z399,Z399⟩,⟨(R u86 Z1238 86),(R Z5143 u78 78),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2084,(R Z6628 u64 64),Z2084,Z2084⟩,⟨(R u26 Z2953 26),(R Z7762 u64 64),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z606,(R (R Z4538 u56 56) u120 120),Z606,Z606⟩,⟨(R u94 Z1498 94),(R (R Z5309 u56 56) u120 120),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2249 43),(R Z6922 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨Z157,Z3495,Z157,Z157⟩,⟨(R u91 (R u87 Z967 87) 91),Z4857,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1784,Z5802,Z1784,Z1784⟩,⟨(R u49 Z2493 49),(R Z7302 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3762,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u94 (R u86 Z1129 86) 94),(R (R Z5017 u56 56) u120 120),(R u94 (R u86 Z1129 86) 94),(R u94 (R u86 Z1129 86) 94)⟩,⟨Z1973,(R Z6238 u16 16),Z1973,Z1973⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7488 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u26 Z465 26),Z4088,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1321 26),(R Z5170 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2155,Z6733,Z2155,Z2155⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7845 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4604,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5392,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2307 45),Z6990,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4692,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,Z5720,Z1625,Z1625⟩,⟨(R u109 Z2328 109),(R Z7106 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z183,Z3569,Z183,Z183⟩,⟨Z1002,Z4897,Z1002,Z1002⟩,⟨Z1861,Z5837,Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z357,Z3830,Z357,Z357⟩,⟨(R u87 Z1183 87),Z5050,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,Z6342,Z2020,Z2020⟩,⟨(R u86 Z2770 86),(R Z7629 u64 64),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4170 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1409 91),Z5258,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2213 43),Z6800,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z813,Z4734,Z813,Z813⟩,⟨(R u94 Z1667 94),(R (R Z5748 u56 56) u120 120),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 Z2361 109),Z7191,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,Z4921,Z1025,Z1025⟩,⟨Z1884,Z5868,Z1884,Z1884⟩,⟨(R u113 Z2556 113),Z7413,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z385,Z3879,Z385,Z385⟩,⟨(R u87 Z1199 87),(R Z5078 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2053,(R Z6446 u64 64),Z2053,Z2053⟩,⟨(R u87 Z2832 87),Z7710,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4251,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1447 91),Z5287,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2235 107),Z6863,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,Z5777,Z1769,Z1769⟩,⟨Z2477,Z7276,Z2477,Z2477⟩⟩,⟨⟨(R Z272 u22 22),Z3712,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5002,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1939,(R Z6098 u64 64),Z1939,Z1939⟩,⟨Z2626,(R Z7443 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z403,(R (R Z4036 u56 56) u120 120),Z403,Z403⟩,⟨(R u26 Z1260 26),(R Z5148 u78 78),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2093,(R Z6688 u64 64),Z2093,Z2093⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z7807 u64 64),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z610,Z4569,Z610,Z610⟩,⟨(R u94 (R u86 Z1547 86) 94),Z5368,(R u94 (R u86 Z1547 86) 94),(R u94 (R u86 Z1547 86) 94)⟩,⟨(R u107 Z2269 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3211⟩⟩,⟨⟨⟨Z161,Z3501,Z161,Z161⟩,⟨(R u91 (R u87 Z979 87) 91),Z4861,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u107 Z1815 107),(R (R Z5807 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z331,Z3769,Z331,Z331⟩,⟨(R u86 Z1134 86),(R (R Z5025 u56 56) u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1981,(R Z6250 u16 16),Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R Z7511 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u26 Z476 26),Z4102,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2178,Z6762,Z2178,Z2178⟩,(R u107 Z3037 107)⟩,⟨⟨(R u45 Z638 45),Z4613,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5399 u56 56) u120 120),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2311 45),(R Z7000 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3294,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),Z4644,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1608,(R (R Z5408 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2316 109),(R Z7033 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z167,Z3524,Z167,Z167⟩,⟨Z991,(R (R Z4872 u56 56) u120 120),Z991,Z991⟩,⟨Z1833,Z5816,Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R Z7341 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3799,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u94 (R u86 Z1139 86) 94),(R (R Z5032 u56 56) u120 120),(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,⟨Z1988,(R Z6276 u16 16),Z1988,Z1988⟩,⟨(R u113 Z2726 113),(R Z7563 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4116,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1389 91),(R Z5186 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2199,(R Z6773 u16 16),Z2199,Z2199⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z764,Z4704,Z764,Z764⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5728 u56 56) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),(R Z7162 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z188,Z3608,Z188,Z188⟩,⟨Z1007,(R Z4905 u78 78),Z1007,Z1007⟩,⟨Z1869,Z5846,Z1869,Z1869⟩,⟨(R u49 Z2529 49),(R Z7390 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3861,Z366,Z366⟩,⟨(R u87 Z1188 87),(R Z5062 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2034,(R Z6400 u64 64),Z2034,Z2034⟩,⟨(R Z2781 u120 120),Z7647,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u26 Z1424 26),Z5266,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2223 43),Z6823,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3397,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z824 u78 78),Z4750,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1676,Z5762,Z1676,Z1676⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7214 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3656,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1033,Z4931,Z1033,Z1033⟩,⟨Z1889,Z6006,Z1889,Z1889⟩,⟨(R u49 Z2579 49),Z7429,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z390,Z3884,Z390,Z390⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2062,Z6506,Z2062,Z2062⟩,⟨(R u113 Z2924 113),Z7728,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z596,(R (R Z4297 u56 56) u120 120),Z596,Z596⟩,⟨(R Z1489 u30 30),(R (R Z5299 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6873 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u94 Z3188 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z922 86),Z4794,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1775,(R (R Z5784 u56 56) u120 120),Z1775,Z1775⟩,⟨Z2482,(R Z7286 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u86 Z285 86),Z3719,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z5007,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1956,Z6182,Z1956,Z1956⟩,⟨Z2664,(R Z7467 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2100 u120 120),(R Z6710 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2993 u124 124),(R Z7822 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z615,(R (R Z4574 u56 56) u120 120),Z615,Z615⟩,⟨Z1572,Z5377,Z1572,Z1572⟩,⟨(R u107 Z2277 107),(R Z6945 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3312 u120 120) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4676,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u87 Z1612 87),(R (R Z5414 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2321 109),(R Z7056 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z175,Z3547,Z175,Z175⟩,⟨Z995,Z4882,Z995,Z995⟩,⟨Z1847,Z5826,Z1847,Z1847⟩,⟨(R u113 Z2515 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z344,Z3813,Z344,Z344⟩,⟨(R u87 Z1175 87),Z5040,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1993,(R (R Z6289 u16 16) u64 64),Z1993,Z1993⟩,⟨(R (R Z2756 u22 22) u56 56),Z7586,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4148 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u91 Z1393 91),Z5197,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2203,Z6779,Z2203,Z2203⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,(R (R Z4716 u56 56) u120 120),Z775,Z775⟩,⟨Z1658,Z5738,Z1658,Z1658⟩,⟨(R u45 Z2337 45),(R Z7173 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z192,Z3615,Z192,Z192⟩,⟨Z1018,(R Z4913 u78 78),Z1018,Z1018⟩,⟨Z1876,Z5855,Z1876,Z1876⟩,⟨(R u113 Z2549 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3866,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1192 87),(R Z5066 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,Z6418,Z2044,Z2044⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7677 u64 64),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z565,Z4214,Z565,Z565⟩,⟨(R u60 (R u26 Z1428 26) 60),Z5271,(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2227 107),Z6837,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z828,(R Z4758 u78 78),Z828,Z828⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5767,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7242,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z256,Z3682,Z256,Z256⟩,⟨Z1037,Z4936,Z1037,Z1037⟩,⟨(R u45 Z1904 45),(R Z6028 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2604 113),Z7436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z396,Z3976,Z396,Z396⟩,⟨(R u87 (R u86 Z1230 86) 87),(R Z5140 u78 78),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨Z2077,Z6562,Z2077,Z2077⟩,⟨Z2942,(R Z7753 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z603,Z4520,Z603,Z603⟩,⟨(R u94 Z1495 94),Z5305,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2246 43),Z6911,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u94 Z3197 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u23 23),Z4852,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1780,Z5795,Z1780,Z1780⟩,⟨Z2486,(R Z7296 u16 16),Z2486,Z2486⟩⟩,⟨⟨(R Z295 u78 78),Z3758,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 (R u86 Z1123 86) 94),Z5013,(R u94 (R u86 Z1123 86) 94),(R u94 (R u86 Z1123 86) 94)⟩,⟨Z1965,(R Z6230 u64 64),Z1965,Z1965⟩,⟨(R Z2677 u120 120),(R Z7482 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1315 26),(R Z5164 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6725,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2997 u90 90),(R Z7839 u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u45 Z622 45),Z4584,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1588,Z5382,Z1588,Z1588⟩,⟨(R u45 Z2299 45),(R Z6981 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3316 u120 120) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R (R Z4680 u56 56) u120 120),Z724,Z724⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z5713 u56 56) u120 120),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2325 109),Z7071,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z179,Z3557,Z179,Z179⟩,⟨Z999,(R (R Z4890 u56 56) u120 120),Z999,Z999⟩,⟨Z1856,Z5831,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,⟨(R u87 Z1180 87),Z5045,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,Z6306,Z2006,Z2006⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7617 u64 64),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4165 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1401 91),(R (R Z5204 u56 56) u120 120),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2210 43),Z6788,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,Z4731,Z810,Z810⟩,⟨(R u94 Z1664 94),(R (R Z5743 u56 56) u120 120),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 Z2357 109),(R Z7182 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3619,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1022,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1022,Z1022⟩,⟨Z1881,Z5862,Z1881,Z1881⟩,⟨(R u113 Z2553 113),Z7406,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z381,Z3875,Z381,Z381⟩,⟨(R u87 Z1196 87),(R Z5071 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2049,Z6434,Z2049,Z2049⟩,⟨(R u87 Z2829 87),Z7691,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4238 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1433 60),Z5276,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2232 107),(R Z6847 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z87,Z3451,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z5773,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),Z7255,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z269,Z3707,Z269,Z269⟩,⟨Z1042,Z4947,Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z6058,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z7440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z400,Z4020,Z400,Z400⟩,⟨(R u86 Z1239 86),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2086,Z6646,Z2086,Z2086⟩,⟨(R u60 Z2958 60),(R Z7765 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z607,(R (R Z4540 u56 56) u120 120),Z607,Z607⟩,⟨(R u94 Z1499 94),Z5312,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6924 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u94 Z3203 94)⟩⟩,⟨⟨⟨Z158,Z3496,Z158,Z158⟩,⟨(R u87 Z968 87),Z4858,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u43 Z1789 43),(R (R Z5803 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),(R Z7305 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3763,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u94 (R u86 Z1130 86) 94),Z5019,(R u94 (R u86 Z1130 86) 94),(R u94 (R u86 Z1130 86) 94)⟩,⟨Z1975,(R Z6240 u16 16),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z7500 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u26 Z471 26),Z4092,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1322 26),(R Z5171 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2175,Z6737,Z2175,Z2175⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7848 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4605 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u91 Z1599 91),(R (R Z5393 u56 56) u120 120),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2308 45),(R Z6991 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R (R Z4694 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R (R Z5721 u56 56) u120 120),Z1630,Z1630⟩,⟨Z2329,(R Z7117 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z184,Z3570,Z184,Z184⟩,⟨Z1003,(R (R Z4899 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1862,(R (R Z5839 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z359,Z3854,Z359,Z359⟩,⟨(R u87 Z1184 87),(R (R Z5052 u56 56) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,(R Z6346 u64 64),Z2021,Z2021⟩,⟨Z2777,(R Z7632 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z545 107),(R Z4172 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1410 91),Z5260,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2214 43),Z6801,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3388,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,Z4740,Z820,Z820⟩,⟨Z1668,(R (R Z5749 u56 56) u120 120),Z1668,Z1668⟩,⟨(R u109 Z2363 109),Z7192,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3639,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1029,Z4926,Z1029,Z1029⟩,⟨Z1885,(R (R Z5871 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2557 113),Z7421,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨Z1201,(R Z5079 u78 78),Z1201,Z1201⟩,⟨Z2054,(R Z6448 u64 64),Z2054,Z2054⟩,⟨(R u87 Z2833 87),(R Z7711 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4270,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1456,(R (R Z5288 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u107 Z2237 107),Z6869,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4776,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5778,Z1770,Z1770⟩,⟨Z2478,(R Z7277 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R Z273 u22 22),Z3713,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1067 u22 22),Z5003,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1943,(R Z6099 u64 64),Z1943,Z1943⟩,⟨Z2628,Z7447,Z2628,Z2628⟩⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,⟨(R Z1280 u27 27),(R Z5149 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R Z2096 u120 120),Z6694,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u26 Z2964 26),(R Z7811 u64 64),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z611,Z4570,Z611,Z611⟩,⟨(R u94 Z1549 94),(R (R Z5369 u56 56) u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2270 107),Z6935,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3226⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨(R u91 (R u87 Z980 87) 91),Z4863,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u107 Z1818 107),Z5809,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3773,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 (R u86 Z1135 86) 94),Z5027,(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,⟨Z1982,(R Z6254 u16 16),Z1982,Z1982⟩,⟨(R u113 Z2712 113),Z7526,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4104,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5181 u78 78),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2179,(R Z6763 u64 64),Z2179,Z2179⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u109 Z657 109),Z4615,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1604 91),Z5402,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2312 45),(R Z7015 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3300,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z665 u78 78),(R (R Z4660 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5410,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2317 109),(R Z7035 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z172,Z3525,Z172,Z172⟩,⟨Z992,Z4874,Z992,Z992⟩,⟨Z1837,(R (R Z5819 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2511 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3800,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u86 Z1140 86),Z5034,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1990,(R Z6278 u16 16),Z1990,Z1990⟩,⟨Z2731,(R Z7566 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4119,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 Z1390 91),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2200,(R Z6774 u16 16),Z2200,Z2200⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,Z4706,Z772,Z772⟩,⟨(R u94 Z1652 94),Z5733,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 Z2334 45),(R Z7166 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3609,Z189,Z189⟩,⟨Z1008,(R Z4910 u78 78),Z1008,Z1008⟩,⟨Z1870,(R (R Z5848 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2530 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3862,Z369,Z369⟩,⟨(R u87 Z1189 87),(R Z5063 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2038,Z6402,Z2038,Z2038⟩,⟨Z2787,Z7650,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),(R Z4184 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1425 26),Z5267,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2224 43),Z6824,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),(R Z4751 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5763,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7226 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z244,Z3672,Z244,Z244⟩,⟨Z1034,Z4932,Z1034,Z1034⟩,⟨Z1890,Z6008,Z1890,Z1890⟩,⟨(R u49 Z2588 49),Z7432,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5086 u78 78),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2064,Z6518,Z2064,Z2064⟩,⟨(R u113 Z2928 113),(R Z7731 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z597,(R (R Z4299 u56 56) u120 120),Z597,Z597⟩,⟨(R Z1490 u30 30),Z5301,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2242,(R Z6877 u64 64),Z2242,Z2242⟩,(R u94 Z3191 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z933 u90 90),(R (R Z4795 u56 56) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1777,(R (R Z5785 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2483,(R Z7289 u64 64),Z2483,Z2483⟩⟩,⟨⟨Z286,Z3733,Z286,Z286⟩,⟨(R u86 Z1076 86),(R (R Z5008 u56 56) u120 120),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1959,Z6206,Z1959,Z1959⟩,⟨Z2670,(R Z7473 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1309 26),(R Z5155 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2101 u120 120),(R Z6712 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2994 u90 90) u124 124),(R Z7829 u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z616,(R (R Z4575 u56 56) u120 120),Z616,Z616⟩,⟨Z1575,(R (R Z5378 u56 56) u120 120),Z1575,Z1575⟩,⟨(R Z2294 u124 124),(R Z6958 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3313 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4677 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1613 87),Z5417,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),(R Z7058 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z176,Z3551,Z176,Z176⟩,⟨Z996,(R (R Z4885 u56 56) u120 120),Z996,Z996⟩,⟨Z1849,Z5827,Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z7354 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3816,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1176 87),Z5041,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1994,(R (R Z6290 u16 16) u64 64),Z1994,Z1994⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7587 u64 64),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z512,(R Z4150 u78 78),Z512,Z512⟩,⟨(R u91 Z1394 91),Z5198,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2204,Z6781,Z2204,Z2204⟩,(R u60 Z3076 60)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R (R Z4718 u56 56) u120 120),Z776,Z776⟩,⟨Z1659,(R (R Z5739 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u45 Z2338 45),(R Z7177 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z193,Z3616,Z193,Z193⟩,⟨Z1019,(R Z4914 u78 78),Z1019,Z1019⟩,⟨Z1877,Z5856,Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z7399,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3868,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1193 87),(R Z5067 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,Z6422,Z2046,Z2046⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7681 u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z568,Z4229,Z568,Z568⟩,⟨(R u60 (R u26 Z1429 26) 60),Z5272,(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u107 Z2228 107),(R Z6838 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z829 u78 78),(R Z4760 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1731,Z5769,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7246,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z258,Z3683,Z258,Z258⟩,⟨Z1038,Z4941,Z1038,Z1038⟩,⟨(R u45 Z1905 45),Z6034,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2605 113),Z7437,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z397,(R Z3980 u78 78),Z397,Z397⟩,⟨(R u87 Z1232 87),(R Z5141 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2079,(R Z6566 u64 64),Z2079,Z2079⟩,⟨Z2946,Z7757,Z2946,Z2946⟩⟩,⟨⟨Z604,Z4534,Z604,Z604⟩,⟨(R u94 Z1496 94),Z5306,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2247 43),(R Z6916 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u94 Z3199 94)⟩⟩,⟨⟨⟨Z139,Z3489,Z139,Z139⟩,⟨(R Z960 u27 27),Z4854,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1781,(R (R Z5798 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2490 49),(R Z7297 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨(R u86 Z1125 86),Z5015,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1970,(R Z6232 u64 64),Z1970,Z1970⟩,⟨(R Z2678 u124 124),(R Z7485 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,⟨(R u26 Z1316 26),(R Z5167 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6731,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7841 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u45 Z625 45),Z4586,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5386 u56 56) u120 120),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2300 45),Z6982,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4688,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 Z1617 91),Z5715,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2326 109),(R Z7081 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z181,Z3564,Z181,Z181⟩,⟨Z1000,(R (R Z4894 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1858,(R (R Z5833 u56 56) u120 120),Z1858,Z1858⟩,⟨Z2522,(R Z7372 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z354,Z3821,Z354,Z354⟩,⟨(R u87 Z1181 87),(R (R Z5047 u56 56) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,Z6308,Z2017,Z2017⟩,⟨Z2768,(R Z7622 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u43 Z525 43),(R Z4167 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1407 91),Z5206,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2211 43),(R Z6792 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z4732,Z811,Z811⟩,⟨(R u94 Z1665 94),Z5745,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2358 109),(R Z7186 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z4919 u78 78),Z1023,Z1023⟩,⟨Z1882,(R (R Z5864 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R Z7410 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z383,Z3876,Z383,Z383⟩,⟨(R u87 Z1197 87),(R Z5072 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2050,Z6438,Z2050,Z2050⟩,⟨Z2830,Z7695,Z2830,Z2830⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4240 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1444 91),(R (R Z5281 u56 56) u120 120),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2233 107),Z6857,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3153⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5774,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7256 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u22 22),Z3708,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4948 u56 56) u120 120),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),Z6094,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),Z7441,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z401,Z4032,Z401,Z401⟩,⟨Z1244,(R Z5146 u78 78),Z1244,Z1244⟩,⟨Z2088,(R Z6649 u64 64),Z2088,Z2088⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z7767 u64 64),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z608,Z4554,Z608,Z608⟩,⟨Z1509,Z5363,Z1509,Z1509⟩,⟨(R u43 Z2251 43),(R Z6927 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨Z159,Z3498,Z159,Z159⟩,⟨(R u91 Z970 91),Z4859,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u43 Z1793 43),Z5805,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2496 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z328,Z3764,Z328,Z328⟩,⟨(R u94 (R u86 Z1132 86) 94),Z5022,(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,⟨Z1976,(R Z6242 u16 16),Z1976,Z1976⟩,⟨(R u49 Z2688 49),Z7502,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z472,Z4098,Z472,Z472⟩,⟨(R u26 Z1323 26),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2176,Z6742,Z2176,Z2176⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7851 u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4607 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1601,Z5395,Z1601,Z1601⟩,⟨(R u45 Z2309 45),Z6995,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z752,(R (R Z4696 u56 56) u120 120),Z752,Z752⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5723,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),Z7126,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3589,Z185,Z185⟩,⟨Z1004,(R (R Z4900 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1864,Z5841,Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R Z7383 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z360,Z3858,Z360,Z360⟩,⟨(R u87 Z1185 87),(R (R Z5053 u56 56) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,(R Z6348 u64 64),Z2022,Z2022⟩,⟨(R u86 Z2778 86),Z7633,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4173 u56 56) u78 78) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1411 91),Z5261,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2216 43),(R Z6805 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3390,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,Z4741,Z821,Z821⟩,⟨Z1669,Z5753,Z1669,Z1669⟩,⟨(R Z2381 u78 78),Z7196,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1030,Z4927,Z1030,Z1030⟩,⟨Z1886,(R Z5966 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2558 113),(R Z7422 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1218,(R Z5080 u78 78),Z1218,Z1218⟩,⟨Z2056,(R Z6490 u64 64),Z2056,Z2056⟩,⟨(R Z2834 u120 120),Z7721,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z592,Z4272,Z592,Z592⟩,⟨(R (R Z1465 u90 90) u124 124),Z5290,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z6870,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,Z4779,Z883,Z883⟩,⟨Z1771,(R (R Z5779 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2479,Z7278,Z2479,Z2479⟩⟩,⟨⟨(R u86 Z276 86),Z3715,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1068 u23 23),Z5004,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1950,(R Z6100 u64 64),Z1950,Z1950⟩,⟨(R u60 Z2642 60),Z7448,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z405,Z4044,Z405,Z405⟩,⟨(R u91 Z1292 91),(R Z5150 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2097,(R Z6700 u64 64),Z2097,Z2097⟩,⟨(R u26 Z2965 26),(R Z7814 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z612,Z4571,Z612,Z612⟩,⟨(R u94 (R u86 Z1554 86) 94),Z5371,(R u94 (R u86 Z1554 86) 94),(R u94 (R u86 Z1554 86) 94)⟩,⟨(R u107 Z2272 107),Z6936,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3229⟩⟩,⟨⟨⟨Z164,Z3517,Z164,Z164⟩,⟨(R u87 Z981 87),(R (R Z4864 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1819 107),Z5810,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R Z7333 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z333,Z3774,Z333,Z333⟩,⟨(R u94 (R u86 Z1136 86) 94),Z5028,(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,⟨Z1983,(R Z6265 u16 16),Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z7530 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,(R (R Z4106 u56 56) u120 120),Z489,Z489⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5182 u78 78),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2195,(R Z6767 u16 16),Z2195,Z2195⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z659 109),Z4628,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1605 91),Z5403,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2313 109),(R Z7021 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3306,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z4673,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 Z1610 91),Z5411,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2319 109),(R Z7036 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z173,Z3545,Z173,Z173⟩,⟨Z993,(R (R Z4879 u56 56) u120 120),Z993,Z993⟩,⟨Z1840,Z5821,Z1840,Z1840⟩,⟨(R u113 Z2512 113),(R Z7343 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z341,Z3810,Z341,Z341⟩,⟨(R u94 (R u86 Z1141 86) 94),Z5035,(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,⟨Z1991,(R Z6286 u16 16),Z1991,Z1991⟩,⟨Z2734,(R Z7577 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z509 u90 90),Z4120,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u91 Z1391 91),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2201,(R Z6777 u16 16),Z2201,Z2201⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,Z4708,Z773,Z773⟩,⟨(R u94 Z1654 94),(R (R Z5734 u56 56) u120 120),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 Z2335 45),(R Z7169 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z190,Z3613,Z190,Z190⟩,⟨Z1009,(R Z4911 u78 78),Z1009,Z1009⟩,⟨Z1873,(R (R Z5849 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2531 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3863,Z372,Z372⟩,⟨(R u87 Z1190 87),(R Z5064 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2041,Z6406,Z2041,Z2041⟩,⟨Z2801,(R Z7651 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4187 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z5268,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u43 Z2225 43),(R Z6828 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z826 u78 78),(R Z4752 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5764 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7237 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z247,Z3675,Z247,Z247⟩,⟨Z1035,(R (R Z4933 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u45 Z1892 45),Z6022,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z7433 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z392,Z3886,Z392,Z392⟩,⟨(R u87 (R u86 Z1228 86) 87),(R Z5087 u78 78),(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨Z2067,Z6526,Z2067,Z2067⟩,⟨(R u113 Z2934 113),(R Z7732 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4306,Z599,Z599⟩,⟨(R u94 Z1493 94),Z5302,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2243 43),(R Z6883 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4797,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1778,Z5788,Z1778,Z1778⟩,⟨Z2484,(R Z7292 u64 64),Z2484,Z2484⟩⟩,⟨⟨(R u86 Z289 86),Z3739,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 Z1082 87),Z5010,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1962,Z6218,Z1962,Z1962⟩,⟨(R (R Z2675 u120 120) u124 124),Z7477,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1310 26),(R Z5156 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7832 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z617,(R (R Z4576 u56 56) u120 120),Z617,Z617⟩,⟨Z1576,Z5380,Z1576,Z1576⟩,⟨(R u45 Z2297 45),(R Z6970 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3314 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),(R (R Z4678 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨(R u109 Z2323 109),(R Z7063 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z177,Z3553,Z177,Z177⟩,⟨Z997,Z4887,Z997,Z997⟩,⟨Z1850,(R (R Z5828 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z7357 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3817,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1178 87),Z5042,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1995,(R (R Z6292 u16 16) u64 64),Z1995,Z1995⟩,⟨(R (R Z2758 u22 22) u56 56),Z7595,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4156 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u91 Z1395 91),Z5202,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2205,Z6782,Z2205,Z2205⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,(R (R Z4720 u56 56) u120 120),Z808,Z808⟩,⟨(R u94 Z1662 94),Z5741,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 Z2339 45),(R Z7178 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1020,(R Z4915 u78 78),Z1020,Z1020⟩,⟨Z1879,(R (R Z5858 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2551 113),Z7400,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3873,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1194 87),(R Z5068 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,Z6426,Z2047,Z2047⟩,⟨Z2827,(R Z7684 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z579,Z4231,Z579,Z579⟩,⟨(R u60 Z1431 60),(R (R Z5273 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2229 107),Z6842,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R (R Z5770 u56 56) u120 120),Z1742,Z1742⟩,⟨Z2435,(R Z7247 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z262,Z3684,Z262,Z262⟩,⟨Z1040,Z4942,Z1040,Z1040⟩,⟨(R u109 Z1918 109),(R Z6038 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z7438,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z398,Z4008,Z398,Z398⟩,⟨(R u87 Z1233 87),(R Z5142 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2080,(R Z6568 u64 64),Z2080,Z2080⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7758 u64 64),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z605,Z4536,Z605,Z605⟩,⟨(R u94 Z1497 94),(R (R Z5308 u56 56) u120 120),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6920 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u94 Z3200 94)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z4855 u56 56) u120 120),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1782,Z5801,Z1782,Z1782⟩,⟨(R u49 Z2491 49),(R Z7301 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z309,Z3760,Z309,Z309⟩,⟨(R u94 (R u86 Z1126 86) 94),Z5016,(R u94 (R u86 Z1126 86) 94),(R u94 (R u86 Z1126 86) 94)⟩,⟨Z1972,(R Z6236 u16 16),Z1972,Z1972⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7487 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u26 Z1317 26),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,(R Z7842 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z627 45),Z4588,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5391,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2301 45),Z6986,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4691,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1618 87),Z5716,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2327 109),(R Z7094 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z182,Z3566,Z182,Z182⟩,⟨Z1001,Z4896,Z1001,Z1001⟩,⟨Z1859,(R (R Z5834 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R Z7375 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z356,Z3825,Z356,Z356⟩,⟨(R u87 Z1182 87),Z5049,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,Z6310,Z2018,Z2018⟩,⟨(R u86 Z2769 86),(R Z7626 u64 64),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4168 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1408 91),Z5207,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2212 43),Z6794,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z812,(R Z4733 u78 78),Z812,Z812⟩,⟨(R u94 Z1666 94),Z5746,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u109 Z2360 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1024,(R Z4920 u78 78),Z1024,Z1024⟩,⟨Z1883,(R (R Z5865 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u113 Z2555 113),Z7412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z384,Z3878,Z384,Z384⟩,⟨(R u87 Z1198 87),(R Z5077 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2051,Z6442,Z2051,Z2051⟩,⟨(R u87 Z2831 87),(R Z7696 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z589,Z4249,Z589,Z589⟩,⟨(R u91 Z1445 91),Z5283,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2234 107),(R Z6862 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4773,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,(R (R Z5775 u56 56) u120 120),Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7271 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z271 u22 22),Z3710,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1064 u22 22) u23 23),Z4950,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1936 109),(R Z6097 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),Z7442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,(R (R Z4034 u56 56) u120 120),Z402,Z402⟩,⟨Z1254,(R Z5147 u78 78),Z1254,Z1254⟩,⟨Z2090,(R Z6652 u64 64),Z2090,Z2090⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7768 u64 64),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z609,Z4566,Z609,Z609⟩,⟨Z1518,Z5367,Z1518,Z1518⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6930 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3205⟩⟩,⟨⟨⟨Z160,Z3500,Z160,Z160⟩,⟨(R u91 Z971 91),Z4860,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u43 Z1801 43),Z5806,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2499 49),(R Z7312 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3765,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u86 Z1133 86),Z5023,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1980,(R Z6249 u16 16),Z1980,Z1980⟩,⟨(R u49 Z2694 49),Z7507,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z475 26),Z4100,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),(R Z5176 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2177,Z6758,Z2177,Z2177⟩,(R u43 Z3016 43)⟩,⟨⟨(R u45 Z634 45),(R (R Z4608 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1602,Z5398,Z1602,Z1602⟩,⟨(R u45 Z2310 45),Z6999,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z753,Z4701,Z753,Z753⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5724,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2331 45),(R Z7127 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z186,Z3591,Z186,Z186⟩,⟨Z1005,Z4903,Z1005,Z1005⟩,⟨Z1866,(R (R Z5843 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z7386 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z363,Z3859,Z363,Z363⟩,⟨(R u87 Z1186 87),Z5056,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2028,Z6350,Z2028,Z2028⟩,⟨(R u86 Z2779 86),Z7641,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1412 91),Z5263,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2218 43),Z6812,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3394,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,(R (R Z4747 u56 56) u120 120),Z822,Z822⟩,⟨Z1670,(R (R Z5757 u56 56) u120 120),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7200,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3652,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1031,Z4928,Z1031,Z1031⟩,⟨Z1887,(R Z5968 u16 16),Z1887,Z1887⟩,⟨Z2575,Z7423,Z2575,Z2575⟩⟩,⟨⟨Z388,Z3882,Z388,Z388⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5082 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2058,(R Z6492 u64 64),Z2058,Z2058⟩,⟨Z2893,(R Z7722 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z593,Z4277,Z593,Z593⟩,⟨Z1466,(R (R Z5294 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z6871,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z906 u22 22),(R (R Z4780 u56 56) u120 120),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1772,Z5781,Z1772,Z1772⟩,⟨Z2480,Z7281,Z2480,Z2480⟩⟩,⟨⟨Z277,Z3716,Z277,Z277⟩,⟨(R u87 (R u86 Z1070 86) 87),Z5005,(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1953,Z6118,Z1953,Z1953⟩,⟨(R u60 Z2648 60),Z7451,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,⟨(R u91 Z1293 91),(R Z5151 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2098 u120 120),(R Z6706 u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2978,(R Z7816 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z613,Z4572,Z613,Z613⟩,⟨(R u94 (R u86 Z1560 86) 94),Z5372,(R u94 (R u86 Z1560 86) 94),(R u94 (R u86 Z1560 86) 94)⟩,⟨(R u107 Z2273 107),Z6940,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z165,Z3519,Z165,Z165⟩,⟨Z989,Z4866,Z989,Z989⟩,⟨(R u107 Z1827 107),(R (R Z5812 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),(R Z7335 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3794,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u86 Z1137 86),Z5029,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1984,(R Z6266 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2718 113),(R Z7556 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z500,(R (R Z4108 u56 56) u120 120),Z500,Z500⟩,⟨(R u91 Z1387 91),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2197,(R Z6769 u16 16),Z2197,Z2197⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u109 Z660 109),Z4632,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1606 87),(R (R Z5404 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),(R Z7026 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32654 ok32654)
