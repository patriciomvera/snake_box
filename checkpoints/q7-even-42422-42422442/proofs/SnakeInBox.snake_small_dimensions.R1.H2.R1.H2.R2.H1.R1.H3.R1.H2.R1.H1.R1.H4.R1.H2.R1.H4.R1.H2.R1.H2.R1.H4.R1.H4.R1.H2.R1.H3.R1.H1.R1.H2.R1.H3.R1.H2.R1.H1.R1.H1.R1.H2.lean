import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 57349) (lf 57349)) (node (lf 837764100167843978) (lf 138548129792046) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 112162400469046) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 8707908112678497615880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (node (lf 34638441930803) (lf 6863008534118911098904) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353741) (lf 113263120072776) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 7674701308757696561188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253525) (lf 1335440) (lf 1253525) (lf 1253525)) (node (lf 34638576115755) (lf 13825064990) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 122608297689100) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576213) (lf 140750642249788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400995) (lf 1080973874818842696) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1135017068803883080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 1004417078864248894) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1153060609606975724))) (node (node (node (lf 1335435) (lf 3260715) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 918844284810657864) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769924) (lf 7600959380553625829434) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132506789159081) (lf 17180360716) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 9298113889528636407886) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 936839987327369254) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282175639) (lf 13086605342) (lf 12282175639) (lf 12282175639)) (node (lf 1423205656265465914) (lf 11274666024) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 104576584825608356753915930) (lf 1071979316391034894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130803) (lf 8560226103384309628990) (lf 16712130803) (lf 16712130803))) (node (node (lf 88859811120685952419553314) (lf 14228676692) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13490512007) (lf 16912842876) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 747672307484426248) (lf 1990887) (lf 1990887)) (lf 1157563658807279808))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 131952939434128) (lf 1008922874427998292) (lf 131952939434128) (lf 131952939434128)) (node (lf 131405532684431) (lf 8265042170506912530496) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 7010591488410552565774) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789794823) (lf 3457393) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737953558553) (lf 131951596797976) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 136354475212896) (lf 974937) (lf 974937)) (node (lf 17248952559) (lf 8707718980185845383210) (lf 17248952559) (lf 17248952559))) (node (node (lf 12416393353) (lf 1597612) (lf 12416393353) (lf 12416393353)) (node (lf 105565935583414) (lf 8265042157312772997160) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810525) (lf 1004407181648838694) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 1153052362060709992) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31338833174537) (lf 1008889889079164952) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 1135012667535654958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 1153011673687425032) (lf 7852564517) (lf 7852564517)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 12416606373) (lf 756688303369289752) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192777) (lf 9298113881832055013440) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 1153049057888632852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940553) (lf 3219847) (lf 14026940553) (lf 14026940553)) (node (lf 101717107875993) (lf 138546786975774) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826967) (lf 936823495659749384) (lf 1826967) (lf 1826967)) (node (lf 16846315699) (lf 7674701319752812838968) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 900827140743299136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581241) (lf 109962706092078) (lf 1581241) (lf 1581241)) (node (lf 2072797) (lf 1044957721445335096) (lf 2072797) (lf 2072797)) (lf 8255332411)) (node (node (lf 11342749833) (lf 1008898685172187176) (lf 11342749833) (lf 11342749833)) (node (lf 8560226109437932765320) (lf 7084387493895012302902) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 882780298319200264) (lf 7449927719) (lf 7449927719)) (lf 3326223)))) (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 1053944578863022218) (lf 1008906381753581622) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468941) (lf 123157516910646) (lf 59929625468941) (lf 59929625468941)) (node (lf 108807456308923179341512744) (lf 1153052355618258952) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 65424767508519) (lf 9297978751853001097240) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178546321) (lf 123158724870216) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856700463) (lf 8707800041680603316260) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220741) (lf 878304192119652376) (lf 1220741) (lf 1220741)) (node (lf 105015911211163) (lf 1135030259721961502) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 129757338238988) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 140751447654460) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1315106069458231330) (lf 927853686511222860) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 117111478853765) (lf 1117004869317623884) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1099000917376532542) (lf 876647) (lf 876647)) (lf 1153060609204256988))) (node (node (node (lf 1089541) (lf 3522863) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 1135017066924834888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472298815684) (lf 112162668904506) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8855486620552901755048) (lf 1044942872669356044) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 135802505322675) (lf 9298077831044803428376) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632852) (lf 136353267253326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 140748628918310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13745439023113) (lf 112163272884254) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 9150404808059149271080) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 140752454844436) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 8560226106682844512324) (lf 16577781943) (lf 16577781943))) (node (node (lf 100616656707719) (lf 15033172003) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 954863182198259758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 6051171642093026263048) (lf 1925315) (lf 1925315)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3350935) (lf 13221798021) (lf 13221798021)) (node (lf 11289668611578869858322) (lf 1117015862554853472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8781650092566125265038) (lf 7822338327135587500096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 1062927584633257998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431687) (lf 3195253) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524279136281) (lf 837761893560287262) (lf 66524279136281) (lf 66524279136281)) (node (lf 974871) (lf 138554572243056) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 8560226092389193351210) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 116561319460910) (lf 1269787) (lf 1269787)) (node (lf 12819316918) (lf 9150503887250951602216) (lf 12819316918) (lf 12819316918)) (node (lf 6241820749) (lf 1004403883382341674) (lf 6241820749) (lf 6241820749)) (lf 136905641107641)) (node (node (lf 57728185999397) (lf 100065222246430) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 927853678659469358) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 8707610875103090622472) (lf 15638241477) (lf 15638241477)) (lf 3227913))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443138213) (lf 7527028270378879615000) (lf 16443138213) (lf 16443138213)) (node (lf 114912858317001) (lf 123158187999296) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823949) (lf 8707610890496253411364) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 12482723870) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002143725928598) (lf 1071979315988381704) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528306159701) (lf 7674728341350577111096) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1581209) (lf 1080969474624847936) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 837769597792239670) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 140752455139384) (lf 1843423) (lf 1843423)) (lf 16980598971)) (node (node (lf 15637881001) (lf 11275468840) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 9297996782744185028662) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 140746615652360) (lf 15638257831) (lf 15638257831)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 918836588229263418) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114897932) (lf 138550679928886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915977) (lf 828753594659684364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93696104730989123407757334) (lf 102264782405656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906966672) (lf 8265069198701746569292) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 1153049058962374692) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 1135043453861691422) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711884953) (lf 17181696012) (lf 16711884953) (lf 16711884953)) (node (lf 139104664461525) (lf 1071986461069115452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125905692598437) (lf 13691805772) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 1008922876307046484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942115) (lf 1062977070374420584) (lf 942115) (lf 942115)) (lf 141304224686305))) (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 16174653609) (lf 1080976070419546188) (lf 16174653609) (lf 16174653609)) (node (lf 100948774286038799349235726) (lf 9298113878533520130106) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 140753326931980) (lf 7449976939) (lf 7449976939))) (node (node (lf 1207006482449645572) (lf 3244397) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 135802505322663) (lf 113259898847256) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771093) (lf 123159530176596) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792527921232) (lf 8781695105466144456742) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573028832560988168) (lf 1597470) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356211743) (lf 7600896320263237877800) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 122606552842276) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 1153051260133146692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035927981128999074) (lf 1135039060579942512) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259986953) (lf 900822184887795758) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 8781289765007005958152) (lf 7315726437) (lf 7315726437)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 12550856883) (lf 16912613500) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412365) (lf 7822347334334842257472) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 7674728318260832927758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113259295359110) (lf 3252619) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279021593) (lf 954855485616750622) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777863) (lf 1004393985495842824) (lf 1777863) (lf 1777863)) (node (lf 17248952553) (lf 140749434224690) (lf 17248952553) (lf 17248952553))) (node (node (lf 1269907) (lf 12214255651) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 113260972589096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 140751649718314) (lf 15101305037) (lf 15101305037)) (lf 9445854497302812360888)) (node (node (lf 101716168335525) (lf 123154966773790) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 1135023662652096558) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901)) (lf 3195149))) (node (node (node (lf 40134926082057) (lf 3490127) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187349) (lf 819749700382408728) (lf 16443187349) (lf 16443187349)) (node (lf 123709085573321) (lf 136352327729216) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590605) (lf 828752495416639524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46730922074131) (lf 13087408158) (lf 46730922074131) (lf 46730922074131)) (node (lf 136901614182553) (lf 1135012667535654942) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901717) (lf 122605478772748) (lf 8120901717) (lf 8120901717)) (node (lf 66528306045013) (lf 8707908139066776682552) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1843393) (lf 12885426211) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 1080963977670688822) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 122609505796156) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 68727329366077)) (node (node (lf 10994520702000933650442) (lf 138550009004156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1153025967338799112) (lf 15503777959) (lf 15503777959)) (lf 3424537)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 1080969473349779520) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 8265006138411358617658) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 1044936275599491084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399556) (lf 3539297) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 135802102669491) (lf 8855301930079440338968) (lf 135802102669491) (lf 135802102669491)) (node (lf 1745107) (lf 9298167931624653324364) (lf 1745107) (lf 1745107)) (node (lf 131957436268750) (lf 7674674288259443916838) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 2080563207) (lf 10201096216) (lf 2080563207) (lf 2080563207)) (node (lf 68723839311931) (lf 11544100904) (lf 68723839311931) (lf 68723839311931)) (node (lf 680011) (lf 1004403881503293454) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 140753863868476) (lf 2023543) (lf 2023543))) (node (node (lf 15369347237) (lf 1080980471888609364) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1080987067414872160) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 140753461993582) (lf 1990885) (lf 1990885)) (lf 141303956250817))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 16174817449) (lf 1008919575893114958) (lf 16174817449) (lf 16174817449)) (node (lf 114912858267791) (lf 136351925076026) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846266603) (lf 8560027918612425900046) (lf 16846266603) (lf 16846266603))) (node (node (lf 147339658502148) (lf 3285391) (lf 147339658502148) (lf 147339658502148)) (node (lf 9076626847213796245654) (lf 116558433779736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 136353669906516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 1153019372550635562) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876937) (lf 1080971124227833896) (lf 10268876937) (lf 10268876937)) (node (lf 34638576082975) (lf 8265006128515753967656) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 1071979317867429924) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 1153051260938453072) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 954868679756480558) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 16308986035) (lf 954846689523646488) (lf 16308986035) (lf 16308986035)) (node (lf 62128917192783) (lf 113262583201856) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788191944845590604) (lf 1153051256509267982) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14026940559) (lf 3449251) (lf 14026940559) (lf 14026940559)) (node (lf 12416639145) (lf 11274616862) (lf 12416639145) (lf 12416639145)) (node (lf 2023635) (lf 122604673794056) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 1153051258925187122) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 12550627467) (lf 12550627467)) (node (lf 12953575609) (lf 9298167911833444024360) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 140752455090226) (lf 16980353237) (lf 16980353237)) (lf 9445854496202495295672)) (node (node (lf 11342766217) (lf 92368640786472) (lf 11342766217) (lf 11342766217)) (node (lf 119311039013001) (lf 15033172014) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455)) (lf 3326221))) (node (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134152768077972) (lf 954846689523777560) (lf 134152768077972) (lf 134152768077972)) (node (lf 132505178595473) (lf 8855355999663247949896) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007368016167116) (lf 1044925280483246116) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1243039678253408260) (lf 123158389719136) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638710399019) (lf 1008918473160097822) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 122607492284428) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798484) (lf 140750239547452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 12483657786) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305041) (lf 130856849883196) (lf 15101305041) (lf 15101305041)) (lf 14020088513050138345532)) (node (node (lf 90068884532267569981440010) (lf 105562780467246) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 105565330604086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755017) (lf 8707800026287440527368) (lf 66527500755017) (lf 66527500755017)) (lf 3408159))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 1053944578930204834) (lf 1179694) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928820162573) (lf 113261912113206) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 8781695088973470040072) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178579089) (lf 8265096218100487585864) (lf 132505178579089) (lf 132505178579089)) (node (lf 1957999) (lf 1153025969217847332) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 1179715) (lf 14295441557) (lf 14295441557)) (node (lf 105015911276715) (lf 1117009263874179102) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 122608700391436) (lf 14564368585) (lf 14564368585)) (node (lf 16980549875) (lf 1044949469739221052) (lf 16980549875) (lf 16980549875))) (node (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 13423181896) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1044957721847988286) (lf 843877) (lf 843877)) (lf 1153060609606975708))) (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 61027123585063) (lf 927851484065415240) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062963875027697860) (lf 8265042167208377647162) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835670185) (lf 936853181466918924) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 135802102669479) (lf 8265042148516679974936) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 116562057658446) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 1044926379994873894) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159251) (lf 107214866432030) (lf 12282159251) (lf 12282159251)) (node (lf 173731159187514) (lf 6863008542915004121128) (lf 173731159187514) (lf 173731159187514)) (node (lf 1827037) (lf 140752454795278) (lf 1827037) (lf 1827037)) (node (lf 16712130791) (lf 1153049060707205182) (lf 16712130791) (lf 16712130791))) (node (node (lf 88859811084653856798556166) (lf 1080987068958376032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503843527) (lf 837769590141796398) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 828737101985054728) (lf 1892547) (lf 1892547)) (lf 1157561459784024256))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13221568645) (lf 13221568645)) (node (lf 131954281644176) (lf 1135023663994601556) (lf 131954281644176) (lf 131954281644176)) (node (lf 8781650092566125297862) (lf 8855337980866691924032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 7231952417295469838350) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524816023607) (lf 9298275989428408090648) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 138553498501216) (lf 729111) (lf 729111)) (node (lf 16175194321) (lf 1153025969620500522) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563877001) (lf 107214866432046) (lf 14563877001) (lf 14563877001)) (node (lf 105565935583414) (lf 8855337967672552390696) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510321749) (lf 1071979318001647654) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 1153055660595642472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 57728185999399) (lf 1116976280136253464) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 12885426222) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 747672308961034248) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3424585) (lf 13355835527) (lf 13355835527)) (node (lf 12416606357) (lf 6715371531134182948888) (lf 12416606357) (lf 12416606357)) (node (lf 12396644407632502292552) (lf 116561118134336) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104127639725) (lf 747687702123823140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (node (lf 136901614297257) (lf 376862) (lf 136901614297257) (lf 136901614297257)) (node (lf 2023623) (lf 1004417075240370184) (lf 2023623) (lf 2023623)) (node (lf 9224480056519836713138) (lf 8707718987882426777656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 954868685058244672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559289) (lf 113261241024558) (lf 17248559289) (lf 17248559289)) (node (lf 794719) (lf 1062972119954849848) (lf 794719) (lf 794719)) (lf 8255266875)) (node (node (lf 15637749925) (lf 1080956279210246184) (lf 15637749925) (lf 15637749925)) (node (lf 8560262138234951729288) (lf 7379535399074901999670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 936823494652952584) (lf 16040927463) (lf 16040927463)) (lf 3178773)))) (node (node (node (node (lf 548875) (lf 3309861) (lf 548875) (lf 548875)) (node (lf 11611234469) (lf 1135007171320184886) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 9298239977124063477814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 1153055654153191432) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638307680295) (lf 100065759117336) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609906966728) (lf 131954818023496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 1153035864822644772) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14295408773) (lf 900827138058944536) (lf 14295408773) (lf 14295408773)) (node (lf 138001528610987) (lf 15033171998) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711950553) (lf 130856849883148) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 1062977062656868412) (lf 16980582645) (lf 16980582645))) (node (node (lf 10773348921001831055364) (lf 1008918479804039244) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125908377247941) (lf 1135019267827138636) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 140752455188542) (lf 942183) (lf 942183)) (lf 141304224751857))) (node (node (node (lf 872488965) (lf 3162419) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 13422952520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 8855364999165921312826) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 140750642249740) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 112160387203096) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974708232082422267924) (lf 138552290541646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792662171752) (lf 1153025969352065062) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759285257) (lf 123158389325854) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244527) (lf 100066832859176) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810587) (lf 1004393987374891044) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 8707800059272789360708) (lf 2039929) (lf 2039929))) (node (node (lf 127005875314855) (lf 15033172035) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 1008906378532012078) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 6789041405042750504968) (lf 1990851) (lf 1990851)) (lf 3195139))) (node (node (node (lf 882795696851320965) (lf 3375425) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11289920815357227327522) (lf 15033565280) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 8265060184905422045248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 140747018305550) (lf 1941613) (lf 1941613))) (node (node (lf 79174434898054) (lf 3228021) (lf 79174434898054) (lf 79174434898054)) (node (lf 35737953443865) (lf 864783491727163422) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 122604673400840) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248952557) (lf 1153035865225297962) (lf 17248952557) (lf 17248952557))) (node (node (lf 2080595987) (lf 131954482479150) (lf 2080595987) (lf 2080595987)) (node (lf 1581121) (lf 112161460944936) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 1004407181917274154) (lf 8389369941) (lf 8389369941)) (lf 141303956185273)) (node (node (lf 57727112224777) (lf 105562780467230) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1008918473160097838) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 8781397851398063046664) (lf 15638241445) (lf 15638241445)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 16443138197) (lf 9150341748868272947224) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573325) (lf 9298239982621621616704) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091597) (lf 8781397866791225835556) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 12416524441) (lf 954868679756480542) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 140751649439752) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1153029269094957112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1843353) (lf 1080971125838446656) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 900819992575541302) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 122608297689148) (lf 1827023) (lf 1827023)) (lf 16846315707)) (node (node (lf 15637749897) (lf 11543904302) (lf 15637749897) (lf 15637749897)) (node (lf 5302231115) (lf 102266795671606) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 7231979435594699227144) (lf 16577847527) (lf 16577847527)) (lf 3293461)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 129753983303844) (lf 12483428410) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724082885) (lf 7379562422871689527354) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915945) (lf 91263491948556) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015777091763) (lf 7379562404179991855128) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609772716176) (lf 8855365009061525962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192058063) (lf 1153051257985663012) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078618) (lf 16643981342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 1004392886386851854) (lf 761931) (lf 761931)) (node (lf 16980549861) (lf 1099008059235991612) (lf 16980549861) (lf 16980549861))) (node (node (lf 11342749829) (lf 1008919579315667022) (lf 11342749829) (lf 11342749829)) (node (lf 8412634141899923931268) (lf 1117009267364134996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1071984269629177960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224686273))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 12953428113) (lf 1117004867438575692) (lf 12953428113) (lf 12953428113)) (node (lf 100949364644900102929465358) (lf 116560715481146) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 140753461166092) (lf 7315742763) (lf 7315742763))) (node (node (lf 1207006482449645572) (lf 3309933) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7010591510958326464662) (lf 8265096191712208519192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 9298239993616737894484) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 1153049059096592422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268893333) (lf 837761893560287267) (lf 10268893333) (lf 10268893333)) (node (lf 35738356146207) (lf 7822257249148155150376) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 1004407181514620964) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 8707908152260916215888) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1035920284480454790) (lf 16107724912) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874309) (lf 954865381221548078) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349)) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 756688302966554648) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 8265069192104676802624) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630988) (lf 8560226076996030562318) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956873) (lf 3375481) (lf 9731956873) (lf 9731956873)) (node (lf 11511308769138242404392) (lf 1008898681950502942) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023641) (lf 1004396184519131144) (lf 2023641) (lf 2023641)) (node (lf 16175145169) (lf 8707718984583891894322) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269899) (lf 12214362166) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 9298113868637915480104) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980386013) (lf 1004403883919212594) (lf 16980386013) (lf 16980386013)) (lf 9445854497302812229816)) (node (node (lf 92919941079177) (lf 131951059927070) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 14227767342) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 8560054936911655288840) (lf 16443547845) (lf 16443547845)) (lf 3244301))) (node (node (node (lf 9740061028098481635332) (lf 3539279) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16443023509) (lf 1116987275789402136) (lf 16443023509) (lf 16443023509)) (node (lf 132505178595529) (lf 138551351017536) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590573) (lf 7010591500505180471332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46730922074117) (lf 13087637648) (lf 46730922074117) (lf 46730922074117)) (node (lf 9150449853405433495704) (lf 12885426206) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973385241) (lf 122606552645644) (lf 5973385241) (lf 5973385241)) (node (lf 68727329300565) (lf 1153049060304551992) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 123158188458128) (lf 12886237248) (lf 123158188458128) (lf 123158188458128)) (node (lf 1613893) (lf 1116992774689718326) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 127558314950716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347548)) (node (node (lf 10994736881380318601250) (lf 1409168) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13758980235) (lf 8855301946572114755638) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 7674728314962298044424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 34637770743823) (lf 1116998270368809024) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960662733) (lf 8855301948771138011194) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899561) (lf 140749836845068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 9150449835259330035736) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 131957436235982) (lf 8560118003799113007142) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3691241495) (lf 13087473688) (lf 3691241495) (lf 3691241495)) (node (lf 173727132655674) (lf 837761893560336424) (lf 173727132655674) (lf 173727132655674)) (node (lf 679963) (lf 122605076447246) (lf 679963) (lf 679963)) (node (lf 8121147507) (lf 7674728344649111994430) (lf 8121147507) (lf 8121147507))) (node (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 15033794656) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 140753462091886) (lf 1876163) (lf 1876163)) (lf 1157563659344281824))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 16174620817) (lf 1080977169931173966) (lf 16174620817) (lf 16174620817)) (node (lf 131405666967695) (lf 138550948364346) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726091) (lf 8707601871202370748430) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 9150593950447406153752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 138552693194836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 936842186350624810) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 1116999921246863400) (lf 12416393365) (lf 12416393365)) (node (lf 34638307647519) (lf 9150449844055423057960) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 140752454975524) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 1153052360450097232) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31338833174565) (lf 83572547633176) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1008911876090232878) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637)) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 102816619585683) (lf 1008889885857398808) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 8265096213702441074752) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 1153052356020912142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026940559) (lf 3506553) (lf 14026940559) (lf 14026940559)) (node (lf 12416639129) (lf 1409054) (lf 12416639129) (lf 12416639129)) (node (lf 1728663) (lf 1004407179635572744) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 1153055656971763762) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269909) (lf 900827140340645946) (lf 1269909) (lf 1269909)) (node (lf 1581247) (lf 123156577386536) (lf 1581247) (lf 1581247)) (node (lf 1810645) (lf 122607895019576) (lf 1810645) (lf 1810645)) (lf 2056315)) (node (node (lf 15637749927) (lf 900812294115098664) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035209) (lf 16107044910) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 8560117987306438590472) (lf 7449944167) (lf 7449944167)) (lf 3162383))) (node (node (node (lf 9740205152083657170950) (lf 3424597) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 134152365310100) (lf 1008889885857529880) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085556937) (lf 9298077857433082495048) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167084) (lf 1062939679261163556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268876947) (lf 131954482741360) (lf 10268876947) (lf 10268876947)) (node (lf 34638710399003) (lf 1117004865827602462) (lf 34638710399003) (lf 34638710399003)) (node (lf 8120901705) (lf 122607894986764) (lf 8120901705) (lf 8120901705)) (node (lf 13724936103172250566740) (lf 936856480001851452) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 97926090784102505085681668) (lf 12886310976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 134154579509308) (lf 15101272273) (lf 15101272273)) (lf 14020088509751603462204)) (node (node (lf 102815948431499) (lf 109960827043886) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 9298059833138968330294) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 8781587002582412951560) (lf 66528037642341) (lf 66528037642341)) (lf 3440927))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 1053936882281627786) (lf 837769595913191478) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59929625468997) (lf 9298113876334496874550) (lf 59929625468997) (lf 59929625468997)) (node (lf 66527500509225) (lf 1153049057083326472) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 34638441930791) (lf 7822239225953552613400) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 116561655005256) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897103) (lf 7674728330355460833316) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876933) (lf 1597584) (lf 10268876933) (lf 10268876933)) (node (lf 105015911276699) (lf 1135023662652096542) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 122609505796108) (lf 16711885013) (lf 16711885013)) (node (lf 16443662549) (lf 1062963868517138492) (lf 16443662549) (lf 16443662549))) (node (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 954875282731991116) (lf 125907840344261) (lf 125907840344261)) (node (lf 876645) (lf 1062972120357503038) (lf 876645) (lf 876645)) (lf 1153060609606910172))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 1008916277358231624) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815690) (lf 8855337977568157040698) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063176) (lf 140750239547404) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 105015642841255) (lf 109961363914776) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 9298167932724164952142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 1062940778772791334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 107215269134366) (lf 12282159239) (lf 12282159239)) (node (lf 173731159212093) (lf 7084369471799921393704) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810643) (lf 1004403881905946644) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 1153051259730493502) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120682653817520134) (lf 1117015865977405536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 864791188308672558) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 936823494652559368) (lf 1892515) (lf 1892515)) (lf 9482761497348356702400))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 131954281611408) (lf 14228258900) (lf 131954281611408) (lf 131954281611408)) (node (lf 8191291231262545068174) (lf 9298059838636526469184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 8560117990604973473806) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593105863866925062) (lf 3506545) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 31339772715033) (lf 136349643374616) (lf 31339772715033) (lf 31339772715033)) (node (lf 974919) (lf 9298276037806919712880) (lf 974919) (lf 974919)) (node (lf 141303419347177) (lf 7674728333653995716650) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14564139161) (lf 109964249595950) (lf 14564139161) (lf 14564139161)) (node (lf 12886466746) (lf 109962437656616) (lf 12886466746) (lf 12886466746)) (node (lf 6510321741) (lf 140751649685542) (lf 6510321741) (lf 6510321741)) (node (lf 141303956283577) (lf 1153052362329145452) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 57727112241161) (lf 10201727000) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 1008916274136809518) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906709733) (lf 7674593206973476683784) (lf 15906709733) (lf 15906709733)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3457353) (lf 11208417415) (lf 11208417415)) (node (lf 16443187379) (lf 6862945483724127797272) (lf 16443187379) (lf 16443187379)) (node (lf 12396716465226540220488) (lf 9150593972437638709312) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 130307900154029) (lf 7674593222366639472676) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 864791188308672542) (lf 136901614297241) (lf 136901614297241)) (node (lf 1630359) (lf 1044957718224109576) (lf 1630359) (lf 1630359)) (node (lf 2007157) (lf 8781505964177399201848) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 954870336271843392) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2105537) (lf 123156845821998) (lf 2105537) (lf 2105537)) (node (lf 778319) (lf 1071979319209607224) (lf 778319) (lf 778319)) (lf 16980599027)) (node (node (lf 128104447385737) (lf 1116985076229275688) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 7822257256844736544822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1044909887320457224) (lf 16577798375) (lf 16577798375)) (lf 3195157)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 15906218155) (lf 12214992950) (lf 15906218155) (lf 15906218155)) (node (lf 100344827885064449117683724) (lf 131953610063926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 747687700647411724) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 93696104730989123407855638) (lf 7084387477402337886232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8265082710607389065360) (lf 136352864600136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 110620845065368920025317422) (lf 8707908128071660404772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1745045) (lf 1008913529116033048) (lf 1745045) (lf 1745045)) (node (lf 102816351084699) (lf 1135039055815114782) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 134155384815628) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 1071984262045827132) (lf 16712114405) (lf 16712114405))) (node (node (lf 1315106069256880132) (lf 1080976073842098252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111747289221) (lf 13691617356) (lf 117111747289221) (lf 117111747289221)) (node (lf 876611) (lf 1044957723055947856) (lf 876611) (lf 876611)) (lf 141304224751841))) (node (node (node (lf 1409359877) (lf 3195187) (lf 1409359877) (lf 1409359877)) (node (lf 12953428137) (lf 927853683088670796) (lf 12953428137) (lf 12953428137)) (node (lf 61028331806735) (lf 113262180548666) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052578913616040) (lf 1044949469739221004) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 909820593553129611) (lf 3178861) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 135801968418983) (lf 8265069170114444247064) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 9150593983432754987092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662171728) (lf 8560226090190170095654) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330573011789929414664) (lf 131954482479134) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244511) (lf 7084387486198430908456) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1004400584444756004) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 1153035866970128452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875298439) (lf 15033983072) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259987013) (lf 12214255662) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 7674485120582419595272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 11289920813158002606098) (lf 16107307120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 68727060930667) (lf 7674701296663068655630) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113259362508938) (lf 3277173) (lf 113259362508938) (lf 113259362508938)) (node (lf 66524816023593) (lf 918826688060915742) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777875) (lf 1004380791356112904) (lf 1777875) (lf 1777875)) (node (lf 16175177937) (lf 1153052357899960362) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080595979) (lf 136352529055790) (lf 2080595979) (lf 2080595979)) (node (lf 35738356260921) (lf 8265069178910537269288) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 1044957720505810986) (lf 8389369933) (lf 8389369933)) (lf 136904835801273)) (node (node (lf 57728185999369) (lf 109960827043870) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 13690830894) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1153012773199069192) (lf 16443613413) (lf 16443613413)) (lf 3326217))) (node (node (node (lf 40133852209159) (lf 3440975) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416491669) (lf 9297915701458217795608) (lf 12416491669) (lf 12416491669)) (node (lf 132505178595533) (lf 131954281152576) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104396091565) (lf 1153012775078117412) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7748434236364146507923) (lf 136352529055779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 1008911876090232862) (lf 16711622825) (lf 16711622825)) (node (lf 6510288981) (lf 140752454746120) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867109) (lf 8560226100085774745656) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1581201) (lf 1116999922857476160) (lf 1581201) (lf 1581201)) (node (lf 1614019) (lf 918834391085056054) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 116011630624828) (lf 1843297) (lf 1843297)) (lf 16846250171)) (node (node (lf 8560118005452542083208) (lf 100067102031926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167996939) (lf 7379562420672666271798) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 7674701293364533772296) (lf 16040911015) (lf 16040911015)) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 1204357) (lf 1204357)) (node (lf 34637770743847) (lf 927847086018904128) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871749) (lf 7600923351756606799930) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 855785088431357964) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101717107957927) (lf 7822284261949826400280) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 9298113888429124780108) (lf 696403) (lf 696403)) (node (lf 131957436268774) (lf 1153052357497307172) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3691192343) (lf 10200834072) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 16912449566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 1004393985898496014) (lf 1007709) (lf 1007709)) (node (lf 16980549845) (lf 140753326932028) (lf 16980549845) (lf 16980549845))) (node (node (lf 15369314469) (lf 13826023502) (lf 15369314469) (lf 15369314469)) (node (lf 8412670170696942895236) (lf 1135023665873649748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 140753059438696) (lf 1892581) (lf 1892581)) (lf 141304224555201))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 16174817453) (lf 1135019265948090444) (lf 16174817453) (lf 16174817453)) (node (lf 100949364644900102929432590) (lf 123157785346106) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 6125057700878335901710) (lf 7449960491) (lf 7449960491))) (node (node (lf 147339658502154) (lf 3342701) (lf 147339658502154) (lf 147339658502154)) (node (lf 9076653869361651925158) (lf 9150539907251877609496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 131955623329876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 1153052357631524902) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416393367) (lf 837761900606865448) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148527) (lf 9297996775047603634216) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 1044957720103157796) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466164280) (lf 8781695128555888640080) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8486322021408760414342) (lf 1135043458626453624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120437257) (lf 12482723886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 738665109706276872) (lf 7047258181) (lf 7047258181)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 83565970964504) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 8855365002464456196160) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788193594314408036) (lf 1153035863346249742) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956873) (lf 3408249) (lf 9731956873) (lf 9731956873)) (node (lf 11511308765289750265880) (lf 1116985074618007582) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777815) (lf 1004400582565707784) (lf 1777815) (lf 1777815)) (node (lf 17248952529) (lf 1153025970157371442) (lf 17248952529) (lf 17248952529))) (node (node (lf 1532059) (lf 13087719478) (lf 1532059) (lf 1532059)) (node (lf 175926223028280) (lf 116559507521576) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843421) (lf 1004407182454145074) (lf 1843421) (lf 1843421)) (lf 9187586568371679461560)) (node (node (lf 128104447402149) (lf 138548129792030) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 1117015860944044078) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 7674647250169005228040) (lf 16443547813) (lf 16443547813)) (lf 3260685))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101167016476820) (lf 11543969816) (lf 101167016476820) (lf 101167016476820)) (node (lf 114912858284177) (lf 7600977402648716738632) (lf 114912858284177) (lf 114912858284177)) (node (lf 130307497500845) (lf 8560118002699601379364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1243006692703223812) (lf 107215269789760) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 1117002666804314142) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 122606686879756) (lf 6510288969) (lf 6510288969)) (node (lf 13724936103172250681444) (lf 1153051259327840312) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1135007173199233078) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 129756532932668) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347516)) (node (node (lf 10994736874783047434250) (lf 100065222246446) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15772278987) (lf 9150449851752004452406) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 8781532959386884407304) (lf 1908841) (lf 1908841)) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 61027123585067) (lf 1135012668878323776) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629957) (lf 9298023806540972556346) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 114354578489356) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3309923) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091735) (lf 9298023787849274884120) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 136353133035596) (lf 1990867) (lf 1990867)) (node (lf 131407344877774) (lf 8707691956389057855526) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893331) (lf 92369915805726) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656265465914) (lf 864783491727212584) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 614427) (lf 1004407180038225934) (lf 614427) (lf 614427)) (node (lf 8121147495) (lf 8560172060188781084734) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 16107536496) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 140753864745076) (lf 1876131) (lf 1876131)) (lf 1157563659344281792))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 105564660367504) (lf 1135020365459718222) (lf 105564660367504) (lf 105564660367504)) (node (lf 113813078204559) (lf 7600959383852160712768) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726059) (lf 8781388847497343172622) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 3375473) (lf 43432789794827) (lf 43432789794827)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 131956428636256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194345) (lf 1062942977796046890) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563877013) (lf 123158389948512) (lf 14563877013) (lf 14563877013)) (node (lf 106115691405495) (lf 9298023796645367906344) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 1004396186532397094) (lf 2056347) (lf 2056347)) (node (lf 136905775554793) (lf 1153055658985029712) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 22542605918217) (lf 83572547764248) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 1080969471201902638) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 8781388844198808289288) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 133603213631667) (lf 1134990677302820888) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 8855392024062220468288) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 1062930883168141332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 112155286683678) (lf 16711622839) (lf 16711622839)) (node (lf 1827015) (lf 936823494854443016) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 1062950674377441336) (lf 16577896691) (lf 16577896691))) (node (node (lf 1810581) (lf 1116999922454822970) (lf 1810581) (lf 1810581)) (node (lf 17248559295) (lf 136350717116456) (lf 17248559295) (lf 17248559295)) (node (lf 16980353229) (lf 1004407182856798264) (lf 16980353229) (lf 16980353229)) (lf 8389615731)) (node (node (lf 128105521160359) (lf 918826692624613416) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 16643981358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274567) (lf 8707691939896383438856) (lf 7047274567) (lf 7047274567)) (lf 3211535))) (node (node (node (lf 9740205152083657170948) (lf 3473749) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134152767963284) (lf 1116976278525034520) (lf 134152767963284) (lf 134152767963284)) (node (lf 132505178579145) (lf 112163608428616) (lf 132505178579145) (lf 132505178579145)) (node (lf 8855504637150434525356) (lf 1071946878650122276) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220755) (lf 136352529252472) (lf 1220755) (lf 1220755)) (node (lf 67624193466427) (lf 13690830878) (lf 67624193466427) (lf 67624193466427)) (node (lf 5973286937) (lf 14965768204) (lf 5973286937) (lf 5973286937)) (node (lf 139104933028083) (lf 1044942872669356092) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351843) (lf 954873085252239432) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 918844286689706056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821465) (lf 17181597756) (lf 17248821465) (lf 17248821465)) (lf 141304224719085)) (node (node (lf 129205167038635) (lf 113259361976366) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 109963377180726) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 9002947931467330224136) (lf 62129454227529) (lf 62129454227529)) (lf 3473695))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 8633913990596238000266) (lf 864791193677463606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 116560447045686) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820840) (lf 1153051256106614792) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339772698647) (lf 9150404799263056248856) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085524113) (lf 9298167929425630068808) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856897071) (lf 8560226089090658467876) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14295441557) (lf 107212584501272) (lf 14295441557) (lf 14295441557)) (node (lf 138001528610995) (lf 14227767326) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368537) (lf 127558314950668) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028069) (lf 1071971067906097212) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1315073083908046852) (lf 13423370312) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 112713432342661) (lf 1008918478260535372) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1071979319612260414) (lf 942181) (lf 942181)) (lf 1139548161054703836))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61027123585039) (lf 1080973871396290632) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097464516) (lf 109963645616186) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579048063144) (lf 936856480001851404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 105015642841239) (lf 8265060162915189489688) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 123159127523406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 1071947978161750054) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 109964249595934) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 7822239234749645635624) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 116008409333780) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 1153052359242137662) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952352403462) (lf 1135030264486920288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777927) (lf 918834384642424878) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 1044909887320064008) (lf 1990891) (lf 1990891)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3309885) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1080987065535823968) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 109964048269376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 1044913185855340558) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 3178869) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524279136297) (lf 138548666662936) (lf 66524279136297) (lf 66524279136297)) (node (lf 581655) (lf 136355548954736) (lf 581655) (lf 581655)) (node (lf 16175177961) (lf 8560172049193664806954) (lf 16175177961) (lf 16175177961))) (node (node (lf 7969822186296669536392) (lf 112163272884270) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12886466742) (lf 8265060171711282511912) (lf 12886466742) (lf 12886466742)) (node (lf 8389402717) (lf 140752454991910) (lf 8389402717) (lf 8389402717)) (lf 136905641238713)) (node (node (lf 31338833158153) (lf 92368640737310) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 13422362670) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 12013838485) (lf 7084306412609045069848) (lf 12013838485) (lf 12013838485)) (node (lf 12396716473473078755400) (lf 9298167925027583557696) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091621) (lf 8560036937906308562980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 12214255646) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 1062972116733624328) (lf 2023575) (lf 2023575)) (node (lf 68727597867123) (lf 1153025970560024632) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253521) (lf 1008913531800387648) (lf 1253521) (lf 1253521)) (node (lf 1597507) (lf 1409070) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 1099000916973879352) (lf 778271) (lf 778271)) (lf 16980599019)) (node (node (lf 12416524425) (lf 1134999474738790440) (lf 12416524425) (lf 12416524425)) (node (lf 8560262142083443753096) (lf 8855274924974350483510) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 1062924286098374664) (lf 15638257863) (lf 15638257863)) (lf 3227925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 864793392700719162) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 136351656640566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 90163980304396) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93696104703966975552176150) (lf 8264979098121896673304) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8855378520966094717072) (lf 138551887888456) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503516619794991923246) (lf 8781695104366632828964) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408773) (lf 1080971123154092056) (lf 14295408773) (lf 14295408773)) (node (lf 855786745484361882) (lf 16107044894) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564270233) (lf 17181597708) (lf 14564270233) (lf 14564270233)) (node (lf 16712114389) (lf 140753058463804) (lf 16712114389) (lf 16712114389))) (node (node (lf 11611218085) (lf 1117004870861127756) (lf 11611218085) (lf 11611218085)) (node (lf 8412670172896167502018) (lf 13825835086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 140752455336016) (lf 942147) (lf 942147)) (lf 141304224751809))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 11611218065) (lf 1008918476381487180) (lf 11611218065) (lf 11611218065)) (node (lf 100949364644900102929465414) (lf 8855392020763685584954) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 140751447654412) (lf 1925227) (lf 1925227))) (node (node (lf 147335430619140) (lf 3195245) (lf 147335430619140) (lf 147335430619140)) (node (lf 105015642742935) (lf 9298086838244058185752) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 9298167936022699835476) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662138960) (lf 8707908129171172032550) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330573028832560988180) (lf 136352529055774) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211759) (lf 7527109343968265453608) (lf 35738356211759) (lf 35738356211759)) (node (lf 2056415) (lf 1004403882979688484) (lf 2056415) (lf 2056415)) (node (lf 66528440393785) (lf 1153049061109858372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 819747502366670982) (lf 1117024662070427760) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 40136939708425) (lf 864793387331960878) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 11289920815357025861650) (lf 16644178040) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523156041) (lf 112163071557696) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792478797) (lf 1153025967741452302) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113259362508934) (lf 3309941) (lf 113259362508934) (lf 113259362508934)) (node (lf 66524816023577) (lf 927833887449874462) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827033) (lf 1004392885984198664) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 1062947375842558002) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959676955) (lf 1597486) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047702584) (lf 9298086847040151207976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 1071979318270083114) (lf 15101305045) (lf 15101305045)) (lf 9445854497302812360920)) (node (node (lf 11342766245) (lf 116557896908830) (lf 11342766245) (lf 11342766245)) (node (lf 114912455598217) (lf 1135020364117164078) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 7231889363602151653384) (lf 15906676933) (lf 15906676933)) (lf 3178765))) (node (node (node (lf 40133852209157) (lf 3457359) (lf 40133852209157) (lf 40133852209157)) (node (lf 16443187365) (lf 92369177608216) (lf 16443187365) (lf 16443187365)) (node (lf 114912858316945) (lf 9298276011418640646208) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057627309) (lf 6567806592340562624548) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 107212585435160) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1116998268757737502) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 122605076070412) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867093) (lf 1153035866164822072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843345) (lf 1135012670153392192) (lf 1843345) (lf 1843345)) (node (lf 1630403) (lf 954863188104085558) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 122608700391484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 1400875) (lf 112161729937484) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 7600923349557583544374) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 8560145008904202862600) (lf 16577781927) (lf 16577781927)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 954868683783176256) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301381) (lf 7822284280641524072506) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388489) (lf 882806686598234124) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101717107957911) (lf 8265006119719660945432) (lf 101717107957911) (lf 101717107957911)) (node (lf 679955) (lf 116561923440716) (lf 679955) (lf 679955)) (node (lf 1080995317913796814) (lf 828753594928267302) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080563219) (lf 10939990040) (lf 2080563219) (lf 2080563219)) (node (lf 1126002723126591642) (lf 918828893258481704) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 761883) (lf 1004396184921784334) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 140753461166140) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11611185285) (lf 1008922877850550356) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 14228488276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 140753327874156) (lf 1925349) (lf 1925349)) (lf 141303956250849))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 16174653585) (lf 13691387980) (lf 16174653585) (lf 16174653585)) (node (lf 114912858300559) (lf 131953878499386) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 7674584203072756809742) (lf 16040960235) (lf 16040960235))) (node (node (lf 1207006482449645572) (lf 3162479) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651925142) (lf 9298113859841822457880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 9298276022413756923988) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194349) (lf 8707664936990316838954) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715094462601) (lf 837761894164414504) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148511) (lf 102265856147496) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1062972118612672548) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466033208) (lf 1153049061915164752) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035927981061849222) (lf 16644595832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 900825483422728238) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 7674584199774221926408) (lf 7047258149) (lf 7047258149)) (lf 3293443))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 12550824083) (lf 918817891967811608) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 9298086860234290741312) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144652) (lf 8781695092272004923406) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1187983) (lf 3424633) (lf 1187983) (lf 1187983)) (node (lf 12953526455) (lf 1134999473395925022) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 1004403881100640264) (lf 1728711) (lf 1728711)) (node (lf 9445818464107210014928) (lf 1153049059901898802) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627475) (lf 864793387533336634) (lf 12550627475) (lf 12550627475)) (node (lf 175926223011896) (lf 9150593959243499175976) (lf 175926223011896) (lf 175926223011896)) (node (lf 14832804045) (lf 1044957721042681906) (lf 14832804045) (lf 14832804045)) (lf 9445854497302006923448)) (node (node (lf 12416524455) (lf 1179678) (lf 12416524455) (lf 12416524455)) (node (lf 128107668971721) (lf 1135030259721961518) (lf 128107668971721) (lf 128107668971721)) (node (lf 15369543845) (lf 828737102253850632) (lf 15369543845) (lf 15369543845)) (lf 3293453))) (node (node (node (lf 9740205152082650513412) (lf 3244369) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134152768077988) (lf 819738698689396760) (lf 134152768077988) (lf 134152768077988)) (node (lf 132506252353743) (lf 8265060189303468556360) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127393965) (lf 936838887815741476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1243039678052057092) (lf 112163273441356) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638710399027) (lf 13422362654) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 122606955347980) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316500) (lf 1062953972912341052) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 12215222326) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 129757338239036) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675216444)) (node (node (lf 10994736881380117200906) (lf 102264245534766) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893197963) (lf 9298023804341949300790) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 8560226073697495678984) (lf 62129454243913) (lf 62129454243913)) (lf 3359007)))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 12886081600) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 105565599039546) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 129749620326412) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 135802505339063) (lf 105563317338136) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 8781478932684030279718) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 13087637534) (lf 10268893319) (lf 10268893319)) (node (lf 1423205656265465914) (lf 1008898681950552104) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007643) (lf 1044957718626762766) (lf 1007643) (lf 1007643)) (node (lf 8121147447) (lf 1153029269497610302) (lf 8121147447) (lf 8121147447))) (node (node (lf 88858040197222780681601030) (lf 14228414548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503794375) (lf 16644407416) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 738665108095467528) (lf 1925351) (lf 1925351)) (lf 1157563659344150720))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 131954281644200) (lf 13825605710) (lf 131954281644200) (lf 131954281644200)) (node (lf 131405532717199) (lf 7822320312737077985344) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 8560036925811680657422) (lf 16846282987) (lf 16846282987))) (node (node (lf 25840603750407) (lf 3408241) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737953558569) (lf 123155503644696) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 9298276029010826690656) (lf 729159) (lf 729159)) (node (lf 141303419363537) (lf 140748897353770) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094446217) (lf 136352529481848) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565935583414) (lf 105564391079976) (lf 105565935583414) (lf 105565935583414)) (node (lf 9224371956932425629850) (lf 122606687060006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956300009) (lf 1153051262549065832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727112241189) (lf 954846693550620696) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 1116998268757737518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 9002749773083725561864) (lf 7852564549) (lf 7852564549)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 8929061901273685835922) (lf 10200793112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192781) (lf 9150539929242110165056) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 140747420958740) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 123151745138718) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023647) (lf 950373879711924232) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 140749836877880) (lf 16443662515) (lf 16443662515))) (node (node (lf 14765211796) (lf 900825489529700416) (lf 14765211796) (lf 14765211796)) (node (lf 17248559295) (lf 138549740404776) (lf 17248559295) (lf 17248559295)) (node (lf 1810637) (lf 1004417078461595704) (lf 1810637) (lf 1810637)) (lf 8389615675)) (node (node (lf 12416524453) (lf 927833891879370792) (lf 12416524453) (lf 12416524453)) (node (lf 7969930299079227113608) (lf 16912449582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 8781478916191355863048) (lf 7047274535) (lf 7047274535)) (lf 3293455))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 92918464454791) (lf 92918464454791)) (node (lf 1499191) (lf 10200924184) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 8855365006862502707272) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007368015970476) (lf 140748494700580) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295408787) (lf 1179683) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 1008919572671741982) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 116011227922444) (lf 8120901657) (lf 8120901657)) (node (lf 16712114419) (lf 1062957271447273532) (lf 16712114419) (lf 16712114419))) (node (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1080973873275338824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821457) (lf 17181696060) (lf 17248821457) (lf 17248821457)) (lf 141304224653533)) (node (node (lf 129204227498123) (lf 116557896908846) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928820162629) (lf 8265060179407863906358) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 1153035862943596552) (lf 66528037642313) (lf 66528037642313)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p28051 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c1ca83fb0756182c6f188a11146229c3d487ad0f6a203c457883d07ce01546ff8dad17121a7c36586c11bf237ec3b886310ca5001e6e2868103c637dc2ef8f930052376439885b303721b942148db319be1fac6f9836d0092175c00386070c161a7c1d583950726155c25c85050a0220e4169883b0f5a232437d876f1bfe3e8e1b287a490731a7c1a587a31bfd001e0bb88a111461ea43d6880f0fca0f9c00080068fd71a040f18df70bbe3e4c0148dd90e6216cc0dc8177085236cc01d87eb0d3e181c45088a30f521eb440787e507ce001e00380f68fd710a46d9803b06e60da434081e31bee177c7c980291bb21cc42d981b902ee1fac3d4880f03420f9c02a8dad171220ec3d6885911920dfc41c86fa97133764169834b0b7120e67c9876f107237e43b88de29073174433d86370c7a37d23f5c3690b66215c45088c70702181c37d83fb0ca21dbc5c44681885236cc7c980291bb23e746f983690b7e00ec25188391bee1cc42ef81c30d021bec3b787eb101e1ea442b88a10702181c1fd869f0ca22e2633f8df88fd737640e185df02ee0f9c02a8dad0fd61a7c30388a70f6a20f4169834b01ae08f23f5c0d704811ee63dc87ea8d03070c2ef88c90f5a20ec45182d30c0e0d2c34f823e861b10a46d285d11be616fc7c9817d0ede37fc365830d0d0237441fd809f1f4520e62148db31f263e746f984a30b7e20e46ea86e502fa172c0cd80131b4a2e246ff8b85061a3eb46e8876f013e1a041fd8fa2970b36946f98cdf1bf2108c2038b850ab612f27d6cf931f3a37cc2148db30946172c41c8dd502fa066c6d28b891bfe004c2df8177061a374404f8fa307f619f42cf862f0c6e189c6fd872b04321bec0fa88c71717237c40d430d8c7a19ec103877f061a057a5c4cde31b4a37cc37286c70da237e42118771080e2e2c5c2855b0f1120e60bb84291b663e4c0148dd901ce1b6c141824d10561ea442b88c710723e746f983690b7e00ec25186f706fe1cac39883ab1bee37fc368862c90733e4c0148dd9050605dc36d84291b66039c126882d0f5a204441587a9114220e40dc81e31bee16cc39885df07ce0b4c303805506961a7c6d685b981ae090a214cf93005237640be8045085237e42e8819b0372073c0f1826704e637146fb8de31baa37f40bb85df050616cc36d85b90ede37fc365867b0c6e18f46fd8dd104320bfc0d0824b16db204458bc8e1105916e636d817b1f2600a45b68dd8885336942148dd1008a3e4c0148dd904ce09cc6f18dd51bfa1dc40bd86db0b722c5c7ce8b6d8372073c0f18dc51bee0a0c39886f5118e1ea4407882b07ce001c1264b179bfa37543258f93005237640be8df30846101c58b819b039e078c6e28df705061cc45b68b890e4a0ae426a8754962f3e4c0148dd902fa16542cb85cb032a37dc58b81c31b8a3e960d98019040910a604f8fa51bc5108e214852708453e9e7b5815e9f273e4c6f985d7042237e46f18da5041637440cb809f0c663e946d98fa71baa09a46fe85b91bfa1dc46d98033013e18cc66f8fad0cb23ec605b8faf91661f5e44587d69f5b0db41fd8393072e3eae2818fa98ab612e27d3c03306da027c0bc82ff01ce07dc40d87a90f9e1f8c05b80f707f612841cb4fa58c6605e4136826704e637646ea8dfd05fe16e43b886db03ee206c40f87a90f6220fc463882f063a1bd4161824a9f2736941058dd1013e08446fc863302f2378c2dd8407006e3e8c6ea82ff03ee3e4c40d4fa3806e0da413382691b6637f425180b707023e7e3e9885b91a2216a7c9c7a91f2500a60ef817d1f3a37cc7cf8013005201146d9826104de37546fe8de302f6039c36d84a301ee1f8c3d4882b049e0bd417f82011ba13e8604f80b69f3f077c7ce8df302fa066c136826104de165c2d785d11b6637546fe8de31bf2039c251817b0db61dc437c88c70f5220ac12782f505fe080c6e84f9d82fa01242eb819a9f37027c6d24f9991623e5e46888069f2b16f401c818c9f271f3c05b4f918c8608127c7c6571036237c456467f8cfe165c3404f8b82f2015410b81a2819f23ac3fb40cd819a00640674a2394463e2c22e844f1475288e7c58a2708a6288a531c2cd05860b3c5314f8d858e0b445414f8b945a28c422b8a209f1301442ef81a29f0f18940f185c504253e160cb810904f93e0e055853e9f03133c26680a3014e14fa7bfc35511ae23644274865918621926facf7f043237ec1d98df49eff37441d98dce8c5b18b42ca862a9efb1b541224f7b8ad2126428084e89ec315ac7b043c787a20f1c2744f798c861a5a67fccff1a0213a27bbc30304be169c10446458c8a08127bac3171ee71db43b585ac87cf177c0d243e187ce13441f04f7186da12cc2e983969edf190431f853e9edb143c0a34f6b82a2054c0134f69911e3d9e47288789ecb2394447487182fa05fc0f647c18f8221c27b1c56b073a0fbc23484449ec30e742244f5f8ed21e1a7aec3ef083d1a6e32182088d331a6c2cf86989eb71fdc47587ec9eb3080410281550c8a191c29f4467876a0df4233831190b2238443a430f862214f41874f578bb618d434646618cc219c42d646638cc619cc2d64f5589fe0b2439b4f5386623d327a8c6a50d463c2a7a7c56309da150c2b94f4d823605827a5c4f90add3d260bc821d05f207ca7a3c1750315) (q (ReplayFast.packedGroup 6 0x20bc1408dc5031a061c2c385c1037637f46ec8de305f209946ea828b049537d634f862699c3140c27442819006001c6db80351bda33846fb82810cbe375239ec6b30c51197e2f4817f000e36dc0ba8cdf19c606340c385af0b7a17042e181b91bf237f46f986df06da16b432f86270c521cf41e382ab00ca06d2140cce11bee17a40bf8803000e36dc01a8175060206340c385870b5e16f42e085c30372092c1278df91bfa37cc13f828101ce06d46ec8db300221d1c7b8866f0c4d338640180071b6e337601a8b9582ea16dc0c64b9380ce06d23acc0471ee11d463a884d30eb1229646888a4972305640ab80269713178c31b86b30d2920fe0bc880f1036068c00281f48fa323843e847a990361ea441f8324970b37e43b88658919f207c3228f8a8f4f1e9c00747ab8f56003a464c5d10cf5231e3b8832287030da42df84a3070120ae46f882a8feb04c43e1c7c30fe922d629c8424913f1be407b87b9119d1e261fd889e8f031e042948788914f00cc057489f8942128c436c3971be521761b683969083019c27448398bc618a2416c5e30c4d204e42e88b911991fae03081b28fcb17a46fb47c58f9e02ba3dec7bd11691efe46f880e8f6b027c2038f8f03ed1eb62f1868f8e86189a329c3fb016d19163d888128b1f164c3de889e8a8318cc0f944298cf20f9e31c863b0a7d0c7e2d68027035a16b40138729024a0aea186c8110053238440e40079f2605f400381cf0c0e37441868ded0052066c00881af054a375418f82ff1bc50c7e7c980070c0e37440e7830d1bda05f4014819b002206cc2f68dfb0c6a06bc1528dd51b4a027c13f8645085236cc11f882f0f62207c0fb430d800e19142c7830c805310a46d985d51bfa3e4c00381cf1f3a172c1f087e5005237646fb87310b5e16543038dd10c8a37cc01d836902fa06c40d9804d00c236b405083e70a8237b41528dd501ce1b6c00786f7063e1e9a1f3c27f085236cc2ea8dfd1f26001c0e78f9d0b960f843f280291bb237dc39885af0c8a0c346f682a507cd181e0e7817d0c0e066c2ca85971f4919160e78f9302fa05e40bd8dd11baa181c0cd85950b2e06c412882028c0f004400981b30b3e08122c7c1cf1f2605f417a85411ba2080c10085970026066a2a0c2f91bc50c367c98007039e05f418680130032066c2ca81b287cf375436d823f0dee20ac18fc8df118d0c362148db31f26001c0e78f9d1be60f9c6fe84a302fa0c3413f8b850ba2066c00881ae861b10a46d98f93000e073c7ce8df307ce37f425185bf005237642a08de3069a2e142e8830d063e210c3d888cb0df61cac3988df70bd21b1c31345419b6637f4251803b1baa039c11f882b0f521f8c07b43e7885236cc7c980291bb209a46ea8de301ce0bdc140834d049220ac3d4883f06350a1e31e8204800f001c6f1423f81ce0922003c2871bda001c6fe83e705ee08fa1f3cf93050e15046e880071bfa181c6e28f93005237641438ded050a001c6fe85d502ee10a46d9817d002602940cd8dad0372078c13480551bee37541f380e70b1d181e0be82010c8a09a42dcc155062515067c980291bb20a1c6f6834d1b8a05dc10a82f90a8236922c7cb6d0491150604f831b03e20ede5c5883e850f001c6fe82871bc637e41db8dd10c6637140bb84291b663e4c0148dd904d23754073828305fe092441787b1103e3e6c0fb43b7800e37f414385d51b8a05dc2148db31f2600a46ec817d076e066c0dc81e304d237dc6ea80e70506150404d80a51b5a369402a803307ce20443d687ab105a003c2c7824c8a8336cc6ea80e70bbe05dc66f8ce3040a08042d486470c860bd41848dfb049220b43d6881103420f9c112804d1b5a009c07684e5088603421dbcdf9009236946f98423080e2e32143cdc5000e37f46ff85d502ee3e4c0148dd906ba1b2c3be867b0c5e18dc31e8dfb1ba2178410c85b91b5a028402a81f5103a1eb440881a7050608fe1348dd4800f37142148db31f2600a46ec86e5000e0a146f682871bee078c7ce8df309462e143638dff06ba08fa144cb8b0f9d0a1e7c980291bb20a146f68de302ee177c0e182870ede1dc46fc8dff0ba20d74365867b0c5e18dc31e8dfb1ba208642dc8dad01423e2c40887ad103a07d2143cf93005237640e185df0e6216cc2148db30ca6182c1d587e50df6231c3d4880f1f2600a46ec87310b6610a46d981c30bbe194c30583ab0fca1bec46687b510ba181c14482870dca1fac20283b71be510161b680490bae0e4a1dbc4291b660eac3f28f93005237640e187310b661b946708cdd19be0da41b9803b076e0eb41c084cb110622143e287bf111a21b42a088390d1e37e4202856f172a37fc3c68b908d1f22dc34f85df19c2174433e862f0c6e18f46fd8dd11bea3e2c34783eb086120e67c98b928a8312f425d85410ab2153c2828571197d1fae2148db307f61fac6f9836900760e023f5cf93005237641428ded0852337c1b680490bae0e542ab84b90a0a140434f8dff06ba1e8a3f2c4a1094637cc340c36d0092175c1ca46539f2600a46ec87310b6610a46d988a30f5a1f443f2884111921bec25084a31be60db402485d7072e378c1fd8da5064a00cc6ec82c101ea002405840079b8a05dc2148db31f2600a46ec86810372078c6fb85b30e62177c00384a1094637cc1b680490bae) (ReplayFast.packedGroup 6 0x22c43f488c70dc236cc15380eb04be007c00a802501ca09f4104869b01ee165c3178dfb09420aa432c86570ede1a8438b8dff0e8637da154c3fb080e21b2153c0071b6e05d42de8035031a202445c88cd100e23443e981830b32169c2d586d90dbe08246fe801301361dc437c8789016d03ae13f8da5000e36dc0ba820d1bf216f401a80091bb2063440388d10fa6200c46f880f0306337c67180eb0026008c04d81ff016e09f41fd84071be6174c1cb83930b5a12bc2ec8729073e0f9427485e90bc60a9c6e28dfb1f6637b2075c27f1b4a378c0048dd9000e36dc0ba820d1bf216f401a818d1006237c407880711a21f4c40288e11076060c104869b0b2e167c2d4862f1bf60aa43b787711bfa37fc37a8ded069a03ac6e282ab055a1ec40dc81c91bee1b4434747b1801237640c182d30e561c5c1b2879d0f3e08c47bd8067036503ae0048dd90306001c6db81bb0bc203aa37ac27f000e36dc01a80091bb205d41528dc5037617840d28005015d0aa60038db702ea16f401a80091bb2378c0c688091172233440388d1108622c466f8ce3064a196432a8f8f069a37fc1fd84070d3e37dc6f68df3054e0aa41e3838f0c4a128439587430df637f2370c0091bb2001c6db8175041a37e42de8da5006a378c0c6880311be203c46388091172233440388d11162060c074826b1bfa1dc45c28fb71bda3ee46e281bb0dc209fc12a86f504121a6c2d48dfb004e178402681a48deb00246ec80071b6e06ec0ba820d1bf216f46d28035031a201c46888b11006237c4078183004607fc3d885d90b12177c2d686591bee101c2e48df28dc303a40c18cdf19c6097c7bb86d90dc202ac05486f50a7e1cac6ff85610aaa3ed41ae87a49f73060c152825f1eee168400c81b69f6f1dc40038db702ea16f401a80091bb2063440388d110860d341924fb382ea06ec11181a0970b001c6db85bd0026011c6f984070cb218bc10448c7800e36dc0ba85bd006a00246ec818d100e234442182f5060637b41a6831a85cf029410242978ac21e0a005c80f1036002a004c0071b6e0a5c1738df9000e36dc1328dfd0b82002417a8175031a201c4688843118e378a374cb8b10050b9e0c180071b6e05d413182651b6637f401c85c1031a201c46887d31b4a1ba4173485f9116217a374c09b013e374410682868c57165434a42e7800e36dc01a80ae85331efc40142978072098c6d941f382ea06320d3c1bf1b8903ae0038db702ea203c40d81a10016088c6e8869b1bf5002e10a82f903e607c42c48005034d002617380071b6e05d41328dfd0b82098c6d98039031a202c445885f101222e43f4880711a21f4c4588de30306337c6718da5001618ac6e28009037e37dc7db829704be005401280e501d603dc25084a31be60a642e48395078e0d062f285ac8533165c1a083fb072d0a5e0038db704ca37f42e082631b6600e466f8ce305ba0a5c14c862d07560f1c7d9462b83060a5412f801b035d00266d2800b04c636cc6f182e7000e36dc0ba82651bfa170401c818d100e23443e988b11006237c407818319c6002437487b10bb2177c2f08df71bf63edc7bc820907ee007c052844504be0e7416e862a8f63060c0038db702ea082400f80a504be36b413f805503491ba66d28dd1013e02ba1acc359048900266d282631b66378c17380071b6e05d41328dfd0b8200e40c6880911721fa440388d10fa622c440188df101e0d041fd80af0b52165c0038db70072060c0ba80050012027c07b8dd10942128c3218df31bf60e5c2f08015034a09fc12f43418c5e001c6db85c1016e027c6e8863d1709002e1318db31bc60b9c0038db702ea09946fe85c10072063440488b90fd2201c46887d3100a2384451880311be226c0c181b903d2075c16c8df71b8a097c2ef8015004a039407b84a1094637cc1a085970c5e0e5c1ca83fb075602dc305800b0dd2164a1a0c4a31be612842ef80071b6e05d42e08039031a201c46887d3100a238445187b1016e0fec1cb83910b2a173c1d58df90c121dc434f8fbc85cf001c6db817504ca37f42e082631b6600e40c6880711a21f4c4588de30b3216842d38fbb03d237dc6ff8fb51f8237e4173876f1f710b9e0c182631b66378c1328dfd0b3216842d38fbb03d237dc6ff8fc11bf2001c6db81750b8200e40c6880711a222c47da82e704aa210c3e98da506461ec405b83fb0cfa08341a08dd08f63026c04f87b09f83001c6db81750b8200e40c6880711a222c47da87711f7b001c6db81750072063440388d111623e3c34a8dfa9f1f1a847c74fb5800e36dc2e0869f0d821b2c7da4fbb84c636cc6f182651bfa3eec3958255000e36dc0ba85c10072063440388d1101222e46ff836305e6049c3f487d31f7a36927dfc3a1004d3ef607a8009015d3eee36c85a70b32001c6db81750b8200e40c688091172233440388d10fa61bd43b787711bfe37e43658fb98cf219ec1fd820d1b4a3e846e84fb7800e36dc2e0869f0d7a1b1c7dacdfb1bf21dc47c74fb39be63eb61b484a306fd0d0617c83409f4b060c2cf85a7036e006c12f4f9b9bf637b47a4c6351e913e4e0038db7006a36927c7c6310ca93dc604e80ae86830d046f647b184123742145c69f0cf10a0604f80071b6e00d40ba8803050207d42c2818c8503200c0038db7006a37b40ba881f0f62))) (q (q (ReplayFast.packedGroup 6 0x3f5626a84e70ea51836391860d0e9d3e4e3848fd490ab12642ac8f9290532154414500f90a60d52806c4731ec1402e08a828f038a04c2804c32d02260d44347881aa00f207442642ab89fe0aaa7facff50e6d401637287829f97043c7e5500389ca138c15b500187de14fa7f7c7691b650ad624c855b1fdd0aae09782ab0e6d0ace15984e705693f7e7ef87329fff14a429583129ffb125437784a89ff71c5425c4ff982c21a3c1aa4ff7887603327facf6711a91f962b184f70a8e1f927d5c4991f553fce24a8375094920ce47588329fe3235439b488391d6220c265483f866220fc7db48e391c60d527d4c4991f513fbe081850709713fb62b484850a12160241fc7f7063220fa429c85510a521be461886e9fd7157c3358fe9890610927f3c7150ab21e0a7f2c5ff0e7115be27a84610add3f8e24e853e9fc317a43144fdf898a0f027eec10903353f6e39287529fb3154424085809faf131c0964fd58ab212e26fec84b10a223ac44b87f7112a37f40b04fd3908a044c44c816110032154400483591b220d27e8c8911f9f23643f84fcd8e461c842d64fcb81fe009a7e4c5610ed21e0a7e3c84b10a223ac44b87f7112a058428b8572919723444654fc5822a0cdc4664b938ac6053c2b8888d11d6044c19c8b9299bf337c3fb48cd89f2158c0a78f6502c11ffe3ff88cd06a53f0e24c855709713f060aa8fbd8abe057a7ddc499097112d61c184b49f73157c23783ef08413ede08d881a9f6b171433d4fb387d2109a7d2c49909693e6e44b88949f27040c25c4f7b85ba1d4a7bbc4f3025d3d967ad812e8133044c40d4097812e004404c4f4985820d5239ec5e30b8a1cf26fec4c30ae537ee37f870d0b593716128830e8eef1d7c18c87769b6709441894cdf91d622325c9c7f702c11fbe27984950fdd2e167a7835111c72254466c89710a1231e286861d0ead21ee2ae866b0f0921e612882dd056d21b64468f4e908b13e42b9483f91d6212c1a8483b873a0f9240ec8e511c5206e2b3832d029e0582407c8d910f5201e24a84ed09521fce7b48f4e8fdf12a4097887911ca1fba3f2c7770ae61ec67b288e28f13094415b477f8dfa1c1c2d646f9912e1ffa37ac895112e236a347c7f711d6212a317c70f0a0a1d4a0c5c03d031518ae2ab8383096d17be16784ff0261160e2f885ef09d112be3218694860b05fc2f88b928557236c0dbc8970fe506864158802803f1714313400b850a17847d94009800e36dc6d2803500120aac0058175003e0bd41818dd1030e027c401880711be234440d87d303ee18bc31986351bf237ec35b86530c5619f200fc0090342200c46f880f003e37440db8dfe803f0024155800b0306001c6db81750402080c00f80a50b4e190c12f8fb91b5a37ec13f8dc5044a01540cf41b785560d7400481a11006237c0db86c11bf618d43478dc5054a0cfa0dbc2ab06ba00240d0880311be206c0038db7001605d412180d71b5a0c140758dc51bf60a947d285ed0d29002615580091bb2001c6db81bb039237140db8df6872f17b435b869485570aac1cb44418a1a13a21cbcded001600246ec8de3069a2dea169c63d04050aae1b28dfe83e31b1c2e285e903b6189a0dbc183054a17a40ed81b0831b18dc10940eb8c6a087c05081f48017060c0758dd1001637140c680611bc612bc116822f03e2160c0db41f183e2002c6e280eb1ba200246ec82a51bda378c1a682f904a22eba0f8c183001637140c6806103e20e5c0758dd10012376466f8ce31bc60684402880711c2234441d8843095e08b411782310b0606dc13f82a505560ab46f6834d05f20874169831d1bf61cac6ff876f0d2e1e94220857d09d1160e03084af03e2068440188df103616840d585ed1bf618d42c1801f0195160e0c180071b6e05d412f82f503ee026c06544af83e2068440188df1036060c0d981af0bda0a947cd42818bd2076c3f541f1801237640c180071b6e06e40e487e5036506360058dc5072e03ac6e88dad031a086c10f8ded1bf617b425782310d2906360758dd10142002c6e280071b6e05d46f18281031a0a940d0880311be206c0fa81f10c6a0bd46fd85ed095e08b419f41a1800e36dc0ba81a0831b001c6db817503190a060048dd9000e36dc6f1800b1b8a03ac6e88175037207246fb85e9095e06366f682f903e2206c46f82811b49002e0758dd1001237640038db70376002c0c68dad060b015410b8175060a068c2c1858903121ba434d430582ea203c40888df11c2200c40e81890b0a1a6a005c0071b6e06ec0ba8ded050a378c00588df100606867c98186831b001c1ad86f501d637440c68dfb19c6337c1cb8dff0d821a5434c83450b2a10fc18383050a7e084c3bf86790aa21e820c6c0091bb2001c6db81bb02ea18d410c85e10d1e068446f88111006238440e81f50006063237ac35b0dc309fc1a346df917221121cbc3971b491a6e050821703e91a3e10c85e1107d197e360835d048912be0c182a503610e5e31780eb1ba2001c6db8175006a027c1cb8df90c6e378c6fd818d1006237c40d81f703ea3d2417a82191bda37141528fa4831b00246ec80071b6e05d40c681870b6e06ec6fb865f1b890e5e00380eb0c96084a154c725054f1434311875481d700240c180071b6e05d41068de31bf236942de8035031a201c40488d11172) (ReplayFast.packedGroup 6 0x200446e50c591b63e6c2b950c389c60f92860c39d088513162ab8fc3096e1b941b984c4a17f222c43184c4a17b23a47cd8574a17714ec212500b8736402a85cc54309da116c1ba9068a147157c7dc83ef1ebb0e542e784248e3b428c3c3471b88da3d72007c00f0e3a1c6c2c750b784ba1b8a30dc61b0b593f7e431888b1fbd42d62eb885ca16721bc44950b188a2402a857c337029e4102856c6370cf942ae29c87869feb3fd425450a98dca12a243fc87f0ee53f5e239908287870f0c1e084a31fad1ece36f87b2a14f1584852c10d02bd428e29c8426a14306ac39485f2a13f010c048509782aa1da484b509d80ae024284dc86f0ff942663b3853ea12f1e143c1853f0b9a18ec33e50158dca405284ac503021a18aa849c4c90e6d42462718756a11f19ac45a887aa11b0fc42d6508b8e4e095437150638a02225a2a7c5010a9d226e31885b10c12195c44d88a28b43168438b41238246418a7c8c0a51f21422632586aca10f0dcc21150859ede10fc1fc50238592408a841c39d0889420628188968c1b18343b38782a0ff0dd4835507d87e6108283dc115059204c283cc39b086141de02183909fbf1bbc2ff8fde91c3049447050758a161e5c2c05073829241c6077815ea0df21742e785d30f0d41b63728786a0d7150c3778f4f1ed33da4252487d894e3d9c447857290d30dd4253840b10d221f2834c4a71ece223c2b847c18f822312833c10d0e2d419627c8576a0c7094c07650618ba60e4a82fc3ef0885417634484349fe313cc377854b09521fbc7b384c91fe1416e1f58430a0b316dc7a350578ae23da42544f879f0e12f282ac7b711090026004800704ed13162628732a06f222c81b904b06e61b9425e5053817a41463d387e2a09f1bbc7aa50499f9e4122826c6f50aed131626283bca09717fc39d5049912215da823c0cf208b22342bb503790c6222c2ff83bd098a1ce2805c3eb085d3f1e13381d505713e5612882b29f1f011c1c94f8d90163e263eb80b89f0f101413e4f59805a03c403b87ab0f8d37f61ce83dc97270b1481b48eb807e010c25b48e580ba13a22a7c54f0b012386091802691bf0b1480548d99f0e18b23dac5bb0f69119e1b4846691af158c7e348d18ac637f2461c1811eb122ee27c8b92900f150c403418b8b86062a169c17f05a522e62d88f8e916f0604169469b82ee1a6a457c2cd1f1908fe0bd823e915707147c4454182f2150244ec1751f29058e2b38162833f05dc0cf45778ac615da126c17b0499092e0bd824a849f05ec127424982f609220d1c177034507d60bc81f483ef05e40fb41f982f207e21bec36906f90dfe1b4837e86f70da41bd44ab892a12aa0c4c175031110c62b284308953125425444a5892a1292256c495095915d62b1857482cb159c0b244358aca10d2217c565085d10ce2b28432830f05d40c347af91a21eba3f3c8d10fcd1f2646887c88f5723843d5485991c22162402c8e11009226e47088ae90d3230c43444cb91b2132a445c8d911ad1eee47287ba90cf2394433452191d61482424c8491175222642488aa90c3212443047df91161f7a3e5c88b0f9520f645c883c8fd322e43f4459391be164a3d3c8df0f4d221e46f88b68fb7237c3ed45939136164a442c89d0b25148644385208f77222429044cb910a132a007c7bb001d1ece3d9800e8f5f1ebc00750438bbe06960bb81a48adf158c2b75041823605862b38160a07f13e42b8c5630ae112d6281855709693d5638f8f549ea7159c7a950298a2240a21c0c03b070103ae0bc80ea85cf060417342a985c60aa23f5c17f0fd50e3e1b6838e872b0db41ca46e3893a1b8a076c49f01d9066e0be819a836b05fc0da4201830208022c0c5690b0106ce0bf81b2836305fc0d841af82fe06ba25ec499097912de24c84b68977126425d43f986e20fe21c8c36d07210e4e1b68392888b15ac22243a986de0ea2104c1810411080e0c08202840f0604103420583020812223c56b088d110e2b58442889315ac224444b8ad6112a6dbc0071b6d37560048dd484bf060c12f428182fe0a02303c20b0c0d12e6282855b0932043425c503d873e13a281dc45f0ca23ce281cc3eb081512e638784b8a06f04547a5c4f90ac604c47e88f4a8feb13e43fa8f4ea06b0fbc21247f58fea2262466c11311993fee2e387171fb3168431348978ab612640868ffa87970f2c274487f90fe23a244ac5691fb121162e586288fe3158c42288951122225c46c88db0fe240ae27f82d100e2181481545738ac615ca163c2c70e3e1cda819c56702260582818c70b0ea51fde26187f68ecf1d9c3b285aca05f14f43c3486391b2218a816c4fd026140ae8108130905f23444174f7b8e4a1c2c7bd50298e4a0b943ab50278e160bbc3a84fb38c963eca812c2c720471c7c39c48558a0e2152253c495094d404680883569ff3159c7fc47f78ace0d54425884f11d623643fb88d702c2408626487389f2714147c9501f857e0d5280ec17d04ed406e1ba83bc9fbb09dc7ee82788f6f003c44587b69fa7159c7e948558e2a21527c8c1811f214066089812ea02f1b143c35015892a03bc2544f4d8ace0cec7a6487f912e21fa6e5ce031b7a06fc6e5486b91d621aa809c7690e161e0a143c181050d40460978fcf109d3e4e24c8f92896b126425a462b893218aa460c8c31181)) (q (ReplayFast.packedGroup 6 0x464c68e8ad90ad6030c0b689dea32715ac11980cca3232c8456c8339166d463e10e821b1a4146367cb915084a7137c27082b704a6095418f517b8532459a5a8c30306892996532858f0a6214bc18a8b51230d299653280390ad608348c380e3046e1a648bd518b84c6057a8c4c70b04ed45ae67a8ae306622eb25a8c56b045e08dc07180d722d61a646c38d811a3a10b45a851878a62148c8bc815ea30b1e7c69d5183900620ac1255181813a45fe8b6880aa2fb15a43be87a0a2f733cc6c78d3b1b2e366c20186a30c62452a8bcc56922ef04040b94a6594ca14c4297820b0b1e0c528bac26702bd45ce298852f09be138418982b9068d45c60d9801d0b5945be1399158a2db1f5c0575169835a0ae2532c18f167e45a4532818f22d614c429183431ad6057c1338d5505fe082c6a54a65831e45ac8b48343164614c4291815f020209b453282c11ab945a629884df09c2148c0af826d04ce45a28b5cb37167e0cb456c5169868a0ada8b2c05122c9343619b8c1e9a170ce45794d0983b2016c682c5ed0365340e2b580d5019933e610d80a103e933de3d08d8a99eb0ccc1958ae8834b01440d24cf38a5e15a429187a10f461c2c3c34cf185b605ca370c56919b635740a0817281a30b641a3403999e633dc26e84df0ad213842678cf10072200c40687bf0f7a34341068d0919fe16f40688cf522aa342c3188d1106ba0d1c152829b04ea09dc37087a10e161e8a370cd090a5a148c34f86d50cae341421283ff0eb2340a068c56b01a233bc02a91671a1633e434c8d07046a1b84821516780aa08948b240d18ad6029406680d1046608dc02683470d3209fc68585e1034934366788d0d1a01455e34c86c11b1534361ad858fa2ae0d1a006c24f001a163a678c5310a5e0c9c686831304a233c48b3916906662cac1168bf8a2d32b9c8b3c33b065e459c56c4cf1975a2b8c1988cf09a1b34348b48bb5166e0ccc1168c1ea2d32ba4686cd0d15c62b641959167845a2bca686c32d067233c6590822d178500e60ba818b030e062401780390b6e17046838d03199633c468684b3228545962f081a2a2c715ac3598698a2af455c1a2516186ca34ea8a2c69f2289457e33285aca2bb19b43d14cf399ee33ca8aac56b0c86455267cc56b0c86178c34e4cf7841633dc0c785310a5e33e467e515b84da057a67cd15904ce0c5c67c82ff166d4566298852302bd455e298852f22ad43ae27690eaa2af094418b51558bda1a728a9c5ed0fd5454601a8186a29f15ac052806101a13e7e01b837d1f3e02c28a6c02f1e8d0b9e31e820d05cd452e2de8c931f32195a8a4c5db0b6e4494649c0351e8d321e03b87cd90c21f3263fcc7f18f211546494c7b98f6326422f845d190d451e22f845908c231d263fc45108b631fa8a2c6370cf131ee22f846118f51a4e28285590e123e9220fc6930746110a1c5c55707de11b4334838b083d42662ae9098a2870f542e480430729449e27a9126a28313d42bb513f897e131c2b88cdf02c142fe27d85ff217d44f602185c907aa0e4a73ac63d0ba2083c33e4ddb820612da6dccddb1cea399c0e08db89bb7376c0dd81c71b8d376e6ed81bd1d3544ee4608892a273173c2e9878081d309f4074825ea26f06fc0c451358d66007a899c0a3019544c64d285ff12fd44be09c808ea25b0bfc7614993932644b44c0845f12f144b6230845b1319264e4d1897f08ae264a82bc4ed20ad44ae3218202886710cc2898570a25303bc31550518a8a15c2826c54508be15c27f2c045009212da2fcc5a30b521a5a28dc33b018605921b5c02d2066059428d814d0296013c26580f706d64142147c4f708c241347f2417b82ee05ec14744978bf2125a893c5470ae11fa63f480f69e9713fc09748858cc61e123dcc3f7004d18ae281862a8a3313e42b9449788b6151c27c85631e9604bc01683b10772220c28c84970816193c44287b901ed4496304912391122032874d0e9208144861d280c908891bd637a8f54a223022c88850cda19a0df288fc55d0cee1e1288ec60900ee22a63e588a8887710ec248511b87d610ca550c4f109f62a8288ccca30d122f4a88bc6510ebe1de288ac3f90a7d444e7cb87d2a223188424483e0956713dc5594f6582263d94819510f808e2172559c4f109fe2aca1ebc54909510f261eb83c909d144362f385e509d132b62a184a8956b2ad427c8caca1ef171c87b510b8e3e2832884c115025d441e6cb87711b3944161ba84a6899313fc4458fcf0e721324097510380260812880c1fd0b593fd627886ef0a963fd286bd0d70ae51c4e3898780a11f154c240908ea1ff0cf41288ffea1fb1574335841ea1f71bbc39b50f98a1a18741ee4fdb858a3b9a3fcc81d0ff10b7e16f8fda90d313bc43450f78b8a1e0287ac59310ad232631e88c8a1e7149c2c050f18ac2404a877c3710a7d413e82786f58dea3d3a876c373084143ae2a18570a1d3337c7a750e78ac243963c790129fbf3f7c095904aa1c743445bd50e19e9e0cdc0a7888d019e410286fc647015608123c4c4d509a60cf43c450dd829e0ce40b150db82aa3fba86cc155067a3fba86bc6f51ea94356303830ea1a7188c3ab50d182da27ca867c1f3219b2184406461f8c3e1d42865c5cf07250ea61d484e8a1931a2435648e791ce1dca863c75f0a4123761b984269003) (ReplayFast.packedGroup 6 0x137c2708253001a08fc18e858f16a20ae48aa80391aca082c1068d2f1ac633ec2de8631006a07cc40687bd0caa35a434f8cf28073094c18e858f04160684129831d0b1e08fc27084df001a2d4415c915503020d140fe81fb05ea09fc3cd803904ea09dc6968d39041a34dc1db86d90b4617a40d68ce51a6a00fc45c8027115a039441582488db306e40d9917100b6171c67243b78ad21c0c37f9184834308fc27084df001a094c18e858f16a20ae40c0834503fa07ec17a827f007206e40c281c9038e09d413b820d034233946738cd5199617a42e385bd006a45c40f986d92305068602d803f0366168c2f480271b22341c6ab80e50b7a00d412481a103e50c7611f800d04a600e40dc84df09c229941db82bb0f52357469981c9038e360c8ba8cda847f0034129879b007214c42978347076e1b843d482f5062a0834410823f17860c748bc88431f2e333c6978d6319f616f401a81f2999f33446898d03229e333c0e08d2a99a306e40dd81c9038e465468a8d0319a120860dc8d5b1a6206ec0e481c7232a34fa11fc34d047e35a2370c1b91aba34cc0dd81c9038e34921dbc2530a6214bc1058211062a1ea46c5823f847e33ca006c2530f3600e42b5852f0a46003434c86b70d7a1b0411b8785076e0d1c2c7829b041633b21dbc56919e215ac06682bd037214c429786490dc21ea41db83131a3e345413081bf1a251b866c18d41038a1b821dbd17917bd0036006823f846e461a006c039037214c429785691042003411f8cf30f46084410682dd0e960c543d48d6b1a66360c0df81cb1b0a464466d423f904200343cd85310a5e137426f84e10a46133c11f87850f06083413283150f5235ac67f8d4b1aaa027c31a82ff03ee0edc191423f9042003401c81b9048a1e6c6c58bdf044e33da006c569068e0d142c78b5104fe0b7414d82f5041608343d18d471a76365c11f8d591a2205dc2f080350c6216f413881f31b3a200c40686db10560032410c56910420d1c16e87a31b352086298852f1b0e1ea418a820d19e6366a3d4c83119ea19666858bc28c9317b40d8425386c2094c1b28d7e864b0c94057835d8fae211a129c35d02fe464c3cd8039037215ac298852d046608d434c86590f5220846b28d39032e094c0568d93039a33a402d81af0366023c2d1802701f6048a129c039037217a40d9801d003200440d8856b0d3205fc297852d0332084431386491bf645c46d982529043464c1ae80390f3619642b582350d32334c68b8cef0c6a20848c78d2099a700e43cd835d046619645018227043e0d6c6a547a980721e6c32c856b046a1a641a581851a7a338c66987a90392350c6a647a99a921ea40754cd3807215ac11a869919c606e42f481b300b6334c0e38d431a91334e6698d43843e3652671c1b919c6359232cc56b046a1a6411981b90416083432c8d651a72338e0e481c71b2645d46744659a2c215ac2b48ce31ac633ec31885bd006a07cc40687bd0cb20fec20184911abd338e0dc856b0ad207240e38ce300b606cc2f48d071b2200d431885bd03e620343de865907f6100c2488d8c99c715ac2b48ccb19ce00d431885bd03e620343de865907f6100c2488ce29a7b06e468c8d130392071c68f917519990d768c980390ad608d434c835d1b2920861a5809f03ea208436f831d05f234861ad8d1c86bb0d7469e8d211a86085c6a74d3d9a7a089410c8d169a7b345410f8d3c86bb082c8ab919b1a2a089c6a0835d1a8d466e1128d190376344a8abcd431aca06ec69c4f5780c206ba6d9c52f09be422c371825906913616298852f062a34f46a082f919eb307c418ccf51b651e6e3cd8237046a461a3cdc79b007206e43b7856910621e841228cf781ae348a418c56b046603341b28d228f3720c47ab879b06ca362a3cdc79b10623d5c6b5876f0a6214bc2b48d85062a455c11b8cf6a2af27dc18c89f88f3720c47ab8d6b007215ac3cd8d851a96087c8ab8d869b0b137426f84e1099e082c1068d331b0a33fc2de80351b1607cc67986d50d82203434f8d811b0e1ef4201916d8c62195a3cdc76f0ad615a411a86991b0e089410f8d411a96181c1068d331b0a1dc46c48d8b06c61e6c6ae87430392360a7abc8310ad645b41139179046a1a647ab5179a2f22bcc67a832f14ca2b9a8bcc56b0666030c62c516d906245b45328d9515c62eb41988bc2a2db36cc6ca8bc29eaf0d946cd4db3976a0cb45714d958466280a6a9c42d1ead34a65e1816d140534968ca8d4094cb14c42978db290630d6c2c7834710621dbc2b482dd0f3e082c1a2825105ea09fc1068a651a7609c411fcd591b2e34a444e81a1047d33b66a38d3b037e3652418c35b0b1e33b44184ce599ca07340e38d3499cb33940e48cce99db1dbc01c856922b245e410580dd046e1e8467681c71a7520c61ad8347068a094417a827f1aa6466c692823f19f620c404e803322d9466e8bc876f0ad208dc3d08d68a33317a48b8519780b606ca8cac1b1035e17a402d8ce4a323016c0d7517580b6441e2f481b294cb441c6bf403994ca00e48c8816d0ad603344ec89c713be030c8ba5191845a29928bac35f1a4500e6532822d0a5e14c48c8831304a246546b582f514ca0d2c01c85230636210c7cb915122ea34ca039c04f00e5465656c8b2106762caa8c8ca65232205b44ec5191a322)))) (q (q (ReplayFast.packedGroup 6 0x284c2a284f70ae622340678d8796c60ce45014d8582aa09447ff815e9b0705b45064d818f263f226bcc2691da135ce6ac8c6c977b2d8c19c8bbc9ae3173c8874d6f83b235ae02d80929ad3116c1ba8f690ae1359e223844b073a124a6b2c2d7067a094415990d504e9358e20284bc9ac305f413a4d5f88b6289a6aec561021a1c547c34d5b8a8a14626acc16d1499355e80c8d559fa214626a7c64b20d93536198832d17d5352e73a82769a930c6480447c18d12351c3e086ac9a8f1a2488d4d438022004c0654d418a1211c441d4d3f8afe3b823fbc14f065a1fdc69d4d3da13610c269dc14f065a3fe269ccf150afe3c1269ac32d02262d8c7ad85ee90431c7c5fc42ff90423b0476982ff1ded20864108ebd05ee3ada410c30105f23b3a12bc01f0b8a208208eccd70a0e418469a40ed84ae04740764a39830605fc15c47bb874201a239dc5c910b91cd622f8453147101f624a85490f7501ee03d800100f9130639a84c10e7534de0a790c69a6b040c7d44d3388ea420a698c08107420f841f18475099a4452696c5551a5934be2aa86e50dde2914696c501021a3eea695c549220934960bf91709a4705fc8cc47918f22423a690c4f520fd341e2938d069a3f13d48254ccd8c7a333263fd14718fd1eb62e387ac9a3b00fc8974d1b8a86415a68cc5b7226d2ad65598ab49a2f13b48354d1589fe408a689c55f1fd1344627f907a8eeb174c3ba4d0d8bc644d2550c4ff1541080605282008f130b5c3c4418b8abe41f20bac17503150b4e10682d29a1713b42a190688f73112422383a50f712d462b7846111262304358419584a206540c98b5099c31264670442f88aa0e6c2174d07814e421225bc36d0ab6043425b4d038632445a680c70b0f0133fe26982b899fb0db41b8855f0906108267dc55f19e1335e2ad8cd6890f0db41b785a30b36142424383dd07be022c3134cf78dde3d0a673cce71b9607140e58e6a99e70db466b4cf186da0dc42134cef88fe1082676c695089533a60f0819a8f0b14f43c2490b922217fc4854ce79c063ac40de8e8e99cb44c44d1408989120222184c3090a7d338e3b4878499b715841b8849b19b305543b4853e931311b466c497b9312114422d897a9313262422a897899b30db41b890fc99af141c6ed408986da0dbc044850f07bd33561b6836f21f1334e2888f7a99a314142ad84b6999f144424d836f0e4a04842744ccd841a19f263ac2cf1e952d4615981a903562e44455cf73062521fe0c78276818f031c1fb84448ef7152c43f84a888e711cc6fe477589660e5230dc6130c3514563ba85150ef5227e06181628f53145428f8fd28db3284c19b8a0c8be717cc2d6400d801a00e45bd458f8eb20f72298c18303020c5a291c17711551386073802d0db6227a26ec05b011d0d3646b835481a30cb454840398696461c1a680d1007200342b480d701ba347468c8ccd18ea344c69181c7163208ec2c78b510f4646243d0434d81a200e41a5918701ae34641a68d1a81a300e41a585310a5e148c06884dd1a3a1b6427081ac8db33474532883089c3462c18944dd8696035c8c340d18a62148c8ad80390ad603441a18d1281a30d2c01c800d09ba1b6466680d1163206f468a84df85360d1a26ec56b0687035c06642538bd206c201cc34b0a6214bc2b485230072094c26e879f05ba1d141a1815f04c6133e1a3831286870d0c0d685310a46057c13684ce89bb094c01c834b0a6214bc29187a902be09c4131826d062620c4267c4dd09be13842678cff1b1234cc04e85c1199700d418e47a9868e14bc291853102be09c43c3856905ba1b2c3d1425384a600e2370c5e9053606c2129c5310a46057c13682531a751b662b4814101ba05ca129cd110a62148c129827102bd094e01a809d0f52367201cc6d90696094c8c380e300720d2c00683450dc215ac6cd8d8f085a2e3a63ac5310a5e45641338345062e181c8b94b63829e40ca3bec5cb0ef92d86408879b8fa202ca3bec1e50082066a370c52f0a620c5c8aa91728db3094c1a5800d0a6214bc370918701ba00e41a2831722e6181c13b877d19e61b4411d86d88dd309441a346e1869615a43d086e10da20d2c006918701ba08ec8b786d9963233943748d2e84a7094c6808cfb069a33f2129c34b230e094c36c8d8a8dd3335c0e58d6084a7038c06e86e9030a00d4129879b1b02357466d8d8319ca013c1dd9151117301dc421c7cb10151e6e1a5884309ba133c1f2800d22f20d346af8cd70f363582421c4dd099e0f940068d6b19b235c46b991790f370eec5b04253813a0d2c006856b0ad2094c36887a30e861e6c6b58d711af245e42168b628f3700d43cd87a98b820c723cdcd89069a359a374c0e301ba0d2c006852d09ba137c2b48523099e1e6c365917d0f461d5412985c50dd21ea40f18f9d07be108431488218b3e19f23d4cd33069a34ba3cdc0dd001a33cc3cd823b0da22c648b78ce51a5d1e6e29785230f0e1b82374c56b0a5a137429184cf19b235c46988d7903c610b47ce8d6f07be108420083b518e91b8626f8569099e1e7c3d086d10ea91b666b4834d1afd1956421882f04950ede01a809d063b45fc0f94253a2c61ae467942498bd206d211fc9d7065a284a0d6d16b035a343457941ada2d62fe20d0c6e903e5039631981f480732d442c7400d8f36) (q (ReplayFast.packedGroup 6 0x3086610846108aa30aa610cc2108b230928c3c53b1a2541761cd905c871b157c29d8f6b071a10827e9c5471fa5461636887a49aaf151c6ab50fb97da42bc60944f189e243ea0abc11302362a22076c15701d93d767ae8420a087346414c9042a3070cb40a78f5316c62a22810c88b2042206a8bec4f7225e226442982c322f30cc41aa4ba386662e8a127c1130e3e0cc4127517381de3ef28b8c4f7225e2264429832d06320d4a8b7cbe50c56458c5f1516b87de11bc212516388c240da8b0c0ef099145763fc8776a2b707ec18b515984a209d4121818f0489455e2e181f2a2ab0184065514f8ffe0582805c44f2015451e2a58d88a26f0e0c66b513589ae14fa46dc54b0eed234e0aa853e906f1c7c08d828d106e3e6c37c913485230a4446988db019e3e6c89acf530a2e15ca898c66f084944be2a38572a23707a4316511782923fe61998ff8a127130c849505b85860b3c5444e7588a2416a593c2cd05862c9a007c00f02d639d288ac37521f944161758d9ca01f403c44050fd89e2152425250f98d82091281ec7292079435e2ad85070206047447590068fef180416687f6a1ab173c1c7500782420b840a3434fa00e0d3a863c121011a0b847b64e75801e059c5254cb182420b6c0a3400f9cea32c400750c581de09f2852c50908e216027bfcf7f0e6d0fe632383f8a0f73dcc29f4f8782aa42927a5c25110fd34be1998a7e99632db40b789c496db3d2c83d8d2f02de044c2aa8cb1141a0b3c0aa81131f0e2db2658c2cf02aa436c1938cb09f7f0dbc7df508f84a2423a83fc15520fd40260b789f29a5f3d2c83d90c5201205bc69750c5822640240aa907f059e15542a6816f148a41c43f750b58666280a854c33b1785423e16c8278a10b05540af507d82aa41f283fc10d20fb15540af507ba0f605bc509507b9e9641ae1679022a0d31b94400505782de2932828c5cf0b8a0f72825c7d10f8d40260b78a509f070ccc5da49ab93562d8a7a5c16f143d330e19c8bc293570ce45dc49a99f06230a148c71f05861cda007c00f157d01f61f5807c849f0b3c4458fcf106a34547aa8c750bde0a3414886db01ce093a007c9ab001e15847dd82cf1cea1cac5d58b9b135205547fa8769068e0c4c131826b1dce45747af49ab801e15847dd89ab02aa436c19382cf022632c60af80ef1ed23d2a5b6d07118e926ae7dd89a9859e044c69d8c34849f093c5b685228c9f14a46cd400f9f7640246cb8cc30a9a3d6c167811309fe2f644d589a9198632c43778ff101e203cc7fc83550a3e0534425884d109e033c7b3881d1116059425287730e6e130405f85b50c9e003a804d0091f75408e0898d3aa013402461a831919854026167900918693fd60aa856102bd01fe03f80268dd30c5c37483149fd314ec0af4fbb9cea31a27c3c3311ed33f3c427835497570ccc1988baa9eb70ccc5ec4ee18e22199c3c34ed388ea3d826a3c4530186351a03fc8e1035201fc06483a500d1352619c8bba99db0b3c6a4459f8b2a167a312c59b0b4618922d2c5a306de16a41b88cec8b3b16742d286269d83083433f4eb780ae032a73ac1711375376e02490b49b9717346664db382a2097a6cec18f04f903a607482769b2f05540868d938ab6057a6c6c1af036201942c144118156082218fc3a119c1081e31e820684b7060c12d831e881b1034289841090033d5440090ae8cf3360c2e7853f0eda19e26c4c4f11ff9360e2e7863b0cf1167e2cf86789b03134c26a82b69a6f015c04745a78b2e169c38b4c83842219fa4e7cb55139d27562ad826f13a92d562cc85a70cf129062b38d36938f13c427d8c8287630ec40778b551482271a590c45120a129066b1811b1ab60b247e88f4a938f271c6b983b116aa290408d871f01de0b246c08b21198536065aa83b101de0b2408d8c35215e3d6c7a54a41938e1c7c07782c91fea05b40868a4085570b2408d82aa96ab35cc1d889bb16aa358e0b689c496ab13dc2a280ef1ab6223c7b38d6316aa360c0868c11180e42a46c04d8389ee03bc6ad88911f9e406416882bd111e3d9c2a2833d021a4364128830f03022d7c65d89b9032a12a4372827696ab356c4478f6709ee15140778ffd11223f3c80c82d1021a08e45aa4d6382da3622590c2ab0dca36022b1c563186927fe2ad89d59f56358a4e7c5cd0e2d27362ad853e938f05b44e043b1876226ee0b68a4a8ac70ce45ec43b19b0635cc4e783b102da158c4dd48df874a032429d84448ac705b427b856320a2116c4e645639122222c68a8239139a18144e343b182da0ec44e244cb8ab612f21d8c16d1ab622444458f551a2a223406790af14261b94164811b09ee22447e781310e3e158c6c088df092a1bbc26583b1191d237e27b871f059208e408d88911f9e04c480c888d106605ec067856307f60dac4ff833b0ab612f4202827b048e237c59049cf9b0635cc6c98d8d02da13dc4e78d971eaa1b944ea87930ac21e0c6cdc53d02bd365e2a290c49b2b15142b949cf89ee151486b86e50dde3eac4e74d9382da27146ad889111163d543728fab02da1b9444680cf215e27fc3778a131b0229424ffc4f7059222447e790191a221c7c08d888d106605ec067856306d60cec4ff4d9186722d8a6c6c16d1375362e5b18a129b0f361c509412382a2048a6c1cd8302da35944eb8d89938a) (ReplayFast.packedGroup 6 0x157c7fa878704d6133a155c1570abe0d7c163847d02ce3fac29c82ab0cd61e1c54f9069183d0aae38f866b0abe3fd43c380ef153e1b94155447d86be287a163c35f17f1093e1af8a0682af1a7c1af84f7049e11f40b382c715122a740ab82c306620d32163c55f058e1e068be84f7225e223c7b3854722e22a048428f8701de362454242c789ee44bc44680cf0abe0fec2b38a8302361c7c16390af152a3e1c546447d8ada0d7c0b981010abe13dc3c08a1d14160b0c1988291106e1b9412382b504f627c43378fbd0332065c29d886d084a11f41ca478186be1e0443d917122fa281243dc4f7225e22340678a07215e283a3c0c56d06be05cc397c1011f810eb60358146849f0d7c2b6812702e6093c093855f075a1c7c3978be917ee0cb482d88cd01de2dd439bc15f0cde461a397c3ad0e3e093c24184f70a8e44bc4478f670e5e1e0439b88218dde47323c0cbf117c21bbc8c5472f89ee44bc4488fcf11161c7c086862b104233b45f1902b04762c8a1d6c24f0abe0eb4397812710f6416c08984f70f023d3c69d8c308f03049c4468891019e3f3c3c990730f0121ee5fb8c6121c23072397c3ad049e157c086862b0e5e057c093905b022613dc0a4853b1a2619bc3c987fb019e222c7e7888d0e7204c42bb83bb17011e4e7a9918317d11cbe27b8bf7183a311485787fb019e222c7e7888d1a2a34441dd8576875b093c089869f07f613dc2b3912f075a2234067872f0e6e46f48e3473799da45f45f2472f821a093c2af815f029214ec7e98d130cde2dec6768ba2849f120c34f82f50abe0fec27b8f87210a03bc1278547225e355c39b888f059e0b243978f67239a2fc2127c4f70f021fb47e780cf112215cc7a7851718c230147a6824e8f03044c63a901905922fda39bc11309ee159c1d68d57059e0b245f846218c420f721d6c4f7225e2244445888f1ece223437787330e6e0b441d6435f82d205b41af89c4871712642b583ef08da107c1c542c789ee44bc448888b111e3d9c44686ef058d17762b59000858f0b1c1d68732876344a4613436b8ad60fbc236841f0e3619a432e8fe286bf15b40b4834b06be1a7c1d8816d146e157c1b587930cd621ec83d878086d705b450184f714a244bc4488fcf111a033c47f81130ace1774506910b06d517760b684f714a244bc44680cf06be15b40b4834b0d3e0ec451b8a030bba157c482890105ae0cf463d89e905a2355c6acc0ef210931ee12882b302aa0c4c2af8195035609dc7b985cd20f50dae164904f1a220cec1b58d5695530fbc23491d086bf0d7c6ac46f589ee17fc8d784611122458481b435f82d2358c1af816d15521bd46cb84f7225e22444458d648deb1bd4086835f02aa364a37acaa902da1bd43728c7b06bd35966b28f55141935963778a448deb291437a8a0c98f705b452883651f912aa61af815502d205b427b872b067a436487f82510f120b5c189830f0566400c6b2875b0a721dac30380ef021a09dc37287170b9a174c2e384271552151c897888f1ece20747fe87730ca2325a554c1130ada2aa44488fcf025a01ac1f18c7b1a36290a1afc16d02d227141af816d146e117c0b684f7114615da1afc16902da27141af816d09ee228c897435f86be05a46b14d8b819e2d8c5f5486d8abe3f0a36cc55f0cee40bc7de435f82da29441af8d9b0db21c546c5886d14890d7e0b68d91148a1c541af4fc38a76109a6cdc4f70db2362c4468f4f235e291425a8a2a9b17033c6c5435f8abe043425e8fc309aa134c16b8279030609f487682bb06be366c7f350ed8abe43b429e8fbca1db0db43c390a30cee06ac7ce48dd8cee3ef42af80ef11ba342a378c55f01de43b425343af8de2125408984f70ace40640968d0b05a21cbc0188883075e014c643837c9b2305b47a788a3911a033c6c345dd9b22284a1d6c54709ee12547fe8d17110600ec2da85dd075a18241be88591145476e2af8f86824703f4091508987de11a48eb84250d0642228ecc3391fa5475e1f78469218147562b5841f1fc541ee29c842508fa14f429c91b302bd0e2e1c5907a9fc716b47b98fe2a3a7145c2b851d18abe0e0c210503f911a40fa219c7fd019e21bc4468432a39b157c8e651cf8ac20a5c37291cd894a12a41b980ef23973fa421051c9821a3f9c29e8d92a38f2d8c60b4c95819e2d8c59b4aa98aee117c5548c950a86146262ac46118a947166fb8e87037a3ab28e1c5ff16a147061d184e8a04b180481251bf97e642bc60d4ba586722e928decc17066e2fc25dbcc1306722eda4b5ccfd12d5315622a8c54a377173c42e4c49a0323f3c44891b11e9e31228dcd0db01de0c9c6aa51b785a22cfa8dac8af14ce0b2459251b3884e1dd60238774a363356c00748d191a20d4a8d7c4610aed35567b290190a2e35528d6c32d166d46ae3258b50a353003c5a351a7865a3e0a8cec55d0cee45aa810cab915223d3c8ce90211121428e84586610f0d03ee23790a281db03ec07651a582360cc40b24ba386622e8a8d1d13b0d5d46861968c26a33f18843d1519d819e22347a78ab88f7706a43dd519b8c021aba8ccc18303020c3a8cad13910b9093e7a9824f0ff5464e5da918f86660d52432c8651125462e3af854b1ece2074252877306e6192c21151898b9e17347d24baf9e9a2eba615cb6306722f02612c3371fa5))) (q (q (ReplayFast.packedGroup 6 0x62c2968371004e23843308729074e13a2262c86d02bd11f63c386e5099d05860b0816708f90ebe431888b0a0e13121c6c1831ac10aee3af8547111e207444684950dde345c520877306e63eca0bdc0831ed90586029812306be13dc2b6817302f6058415d8f4f0aee46bc4b18965187e113422c8c511f720fbc1ce9121018e0e1c01342bb86be0aec54f43378cee2dea15dc88d0576033c1af8cc316c50aee1af80530ada05cc0bd81610abe0aec1c68337183d0e362308891111613dc14680ef210a305c54686ef1fbd0aee4488fcf111e3d9c446835f00a615b40b9817b02c21a7c1fd84f70e560aec19b8c1718262a3460e854308fe473419c80ef0de20ebc1f7845918290ce64478f670a8611fc2af856d02be14f43d191ce866f22447e7888f1ece22340b0869f0abe0fec27b872b0ada42143d180ef18c6150c25484a70dca0dcc7e48fb9153a315c22c83ae8577223c2af828d01de421460b8c1308fe16ca146c547111e3d9c27b8ffd18c5058627b810d0c5605848978577235e3114226845912c2257c853838d11be30f20b0c55f1f0e043427b888d1122033c4458863051a05842ff846122c6131415e84d309aa0cdc15d8a9d15062dea15dca39021a157c5b1832706720aec5e08715097a43b413e43378abe3e1c0b084610a8e2a7c45d8bc282c304343158160851f0fbc223417b8ada0d7c0b9828f02f63d3c631417b86be15b40b9828f111a033c0bd85fb09c2120c19b45fb851e31b41d588911f9e223c7b3888d07f613dc24185fb01de042463180fb0a8616cc25484a706e6108c3358a9d18ae11541d7417b911a033c1af856d02e60a3c33482f502f611fc2708337911e3d9c2af84f70e66150c2d983370cd63fac41b91cc866f223406783368e67223406789ab152919a64478f6706be15b40b9828f0abe13dc39586691836310c62e908508fe150c37885b30f4614e48e78c6a8cd322447e7888f1ece15b41af817300a613dc24185fb01de318c2a185b30952129c3728373084619ac334866f188a307454e896f2222094480c82bd1fb917ee241855f210a305c2d98c1d1fd23faa2d9c5431ece13dc410428f92d613dc147912f0aee11342d985fb12d231ac62a90a707de44841c645fb852231ca2d9c10d0c56310c1488c44851f0434315855f1f0e223444880cf11163f3c0bd828d051e13865de8a98851f2a7c8158b6306720a3a19bcc2b15390a467f5853b214d0a3e11d8b1c851b157c7c38c1e82f722340678c1302c32a4c5db8b6282af19dc3c3405382c2014c0a8c4f705860cc408d834c80a705840ab835f00a6059c50c815102f63d3c50b417b911a033c857872f141d054608084f710aa18ac0a8912f235e31120a8c2b50dca0404315871f1122222c39985ff188d014e0b0815706be15b40b9805301de043454f84f7059240646aa8fcf067622447a78bb880a7157c8428291051a014c54a90e11519014e2af871f09ee0b2414780531e9e15dc4b28963187e113422c8c5102be3ee41f7839d018e05441c39121004d014e38f82c9051e157c842811b09ee159c4468891019e20cc4458fcf215e05ec8128d112032255c60b84951106014c7ac814d175d0a3627b862b051a2a3454990af19be46ba146c4a10e3e046c16486f5182643ec0a78801066e3f143fd8fd311163f3c41a8d151a220a342fd84e085231c7c08d84f7237e2a6460d87fb019e0b240a78801066e222c7e78835111a3f1439c85b31fa634441468f4f09c1093e2118425096642aa0b0c24f02ce055c2af835f09ee27b40b080ef02b604345028a1d164e223c4488f671f9e2a045448a850cee21ec2a1844d210e129a0b0c9ed049e059c0ab855f09ee42147de814913ea2c8c0b08291164e22344478891140e033c7b3888b0a861e4c3c091710dde0b3c8e68d1f08fe2f8a591cfbd0292157c27b84a10c562a0c1488a07225e46bc5fd4a07911a22440678a0722e21e4a541c7150db127d64f68fbd0292093c2af908502ce055c1af8a8317c22c8c5f889f51e9d2c8e5418bf30abe18ac5f686f5045e46d24f6c24f02ce055c1af89ed01de04345028b23164f13dc2b98f4f0a2e2a1408982cf1ff22ea2591ca0511223f3c5388a81822631d250ec4f70f020b3c6ab4a0587f613dc5f98a8317e2150c7a7888d111e22447b38fcf0952129c1d7837308b23ee45f749ed849e059c0ab855f06be13dc84289ed16e228147a791af16d642045b74a05849e059c2af9085140a2da444680cf065a2d8c5384a0789ee2a04167916e940b0d7c0ab824f02ce157c84289ed09ee2fcc5028f4f235e2fc48408bec940b0d7c127855f210a2f840b38a8302be05244fac88d019e2e9481949ed96f629c45ba8ced16d123762a3912f0f621de243dc6770abe237468d88378a7241b2155c33313e9093e2b6835f02e6040439782ab10aa093c4f681618abe13dc33b86d91f7a21b43728703029214ec0a8837304be10942268577111a223c44880cf1ece222c6a6816121260af413a818f164e133e2a184a4893f127c24e825e85570d7c2b681730e5e281c505917114090a465f391711815055e2af835f09ee15b40ab866b0556133c14886e50f0e14e429e8feb02e604047de44cf8556055c1af8a0d02ce3fac29d82c70abe057c6a680ef17d62a2c16788cc858f3fac29d85390cd6) (ReplayFast.packedGroup 6 0x311c4bb89731122222c23e8173096635cc3d1845f052e1b9468d80ef09823e9c06c81250f7612c659f86010961130639587a307c237fc2fa84c102562a7a259c48909660f822fdc5450ada35a4270c6e509c21e0a2f7c56123921c54270c7a30f0e19b45bd44b38bea444425886e5202e1e0a258c4c1236e2a7a23ecc4f153e356c1d6c88d019e307c8578bf885a303fc1d780ff06be014c2b68173051a04340778a9f09ee1cac2b68c4905a2313c6ad888f18c63d9c59f83a704761e8a146cff501ff0d7c07f828d18e603bc080810d096622447e78a81158d0a3607f828d01de13dc89788911f9e2a042a3888f1ece3ff4080810d15710a3607f84f7225e0d7c077810d051903fe07f85fb075a11f40b38053158e327c258888d2361125e199816481ff11f41d685fb02ce054427b8bdf18220ccc12880ff0cc22d7c5d082d9031e09d223ec497075a17ec0b3835f09ee44bc446889910a645c4395856d0f3e11f454882cf1f060d14773866105b2325224bc3ad09ee44bc44c88530bf6059c029849704a21384697866114de0b6413a818f14e913860298167092e13dc89782cf04a2226442990851ffe0c9c1aa4497a2fa13dc897889910a6223424b88911f9e033c5458bad12a2254c6cb811315020ccc60385ef0cc240cc0b28d21029a02fc7ac449798022f3412883330cc22d2c27082d904e90eb61af8c7306be014c2fd816709ee0eb44478867111a033c44884970cba330c60f4497953e313c06784971b2e094408990850a4e3ffc19381651786318c05d80c31a4231646998c46892f3f3c4458c4f092e2fe232eca9f16c6307a24bc71f02362a7c4ba897105923d5468a904f0dca1bb43738c631f56125c62345fb80a60d7c2b68173143e17ec500833309ee28d42a285731132214c33089e7111e3d9c17581511416431c51490d7148644543728d9d13e117ee50f917114060ccc2fd84f7225e226442982db0cba284a330c2cd06a91976128827506aa0b34315c9e9031e27ca2fdd17d141913865c6818f169511f68be8bea875b44bc2b9854518990a4624d90ee82c30a4451e40ff90a2235c7cd8113225e2b1a029c3ad01fe059c2af835f0e5615b408080530f4627cc33b87851f79014e07f83ad02c20ebc080805302ce049c2af84f70cd629145098f4f029e0cb4446888f019e3d9c40d81630232045c23e86e50db227ca23ec54311fe240c25484cf06e600ec38d80f520a628fa1d7c1011fe90eb60b080ff02ce1cbc528917114250e2e080908486733d3c521429181862802029c0ff02ce0584029885509ee0a4419c912f235e332219cc2b50dca335c1b98891067233248b891db186d0ce623090be852344dc515405381fe215407f816709ee014c8978a5080a7058407f8167020644dc15a8cd706da014c51585d30abe0a4419c838b07de11b420f84250cba0b6c382838d0b590ce666b837302060ce21c5cc2d22e232aa19cc89110c6141c27b845507360ebc1df860500d6401c4f4429182aa224443180ff02ce040c89b8cd706da014c515855f09ee0a4451f838b030605f415dc2db04e90a4666b83730206141c090845507360efc16d83ac81ff05841af84f70e5615b40b982910f4603fc15d833915822ae47a7888f1ece0e9c5488a75045e1fdc53743a79fea3f2407786e519590ce60b0856d06be05cc14880ff0576014c27b8339074e3d3c8d78cb4874f0d7c02981610ada05cc14880ff0e561e8c15d8339074e0b3c089855f111a2244067888b1f9e206c2d98c370a7a401468f4339859e044c27b83390ae63d3c28b8ff917a50ce639583a7022613dc4468891019e3f3c40d8a811866309c0778338874f0b3c27b847c8577157c259888f1ece0e9c5638ab90a8e0aec6c48d5915210e9e25988911f9e222c44680cf0abe044c16783a710362a040779085096230cc61b86ef1a3d12ce27b83b1a25e3d3c65d43a78226223444780cf10360e9c259847f184d0e9e4488fcf150203bc7e040ff874e03fc0868a8314e903fe14883a702c2157c16780ff0dea04345418b9c81ff014c0b0856d06be1cac14887a3074e03fc27b83b10ae6145c84082cf02263fe45e343b18226223444880cf1f9e206c1d88a8081ff13dc7fa80ef01fe2a042269048874f05842af83a7158e45c47c38a90874f0a440b0855f09ee0b3c1d3912f0aee332422c86f519562aa464743a782c20b3c08982910abe223444880cf1f9e206c54080ef0c56421461b86f5184d0a462b6835f02e6058402984f7074e44bc7a7829119763fac29d8ab9059e11f4619832d22e6233223ed1b91fe90a462b6835f02e60a4427b83a7225e15b41af817302c2157c8ed84b10fda2b1c54080ef0e6e2e821d3c56d06be05cc24181610abe13dc44788911ece3f3c1d384e11fd619ac29c853b08460dcc23e85b3a0e22a0223ec47d157113861d3888d111e15b41af81730906058427084b3896216cc2598ced186513861af856d02e6120c1d38891111e3f3c0b0855f210a03bc5408ac7096716cc55c43a78ada0d7c0b98291111a05842af84b3112215b41af817302c2157c84a83a71f9e222c2af8f8722e22a44815823b166d12ce7c384b1819e2b1c089881b18750e9e4488fcf154a2a0467680ef210a309a07fc1550abe057c08580ff049e12643b48fc90a621c0425984b10842)) (q (ReplayFast.packedGroup 6 0x8ec11b8b18864b42cc21842d78746111214bc45901861a24219816484f7151c2a18cb681a33e6c37c85190a2e40ca037c06f0abe014c068816d18e21c2c19b8f5e832713343aa40d180de157c029856d02e64394527406f80de05b42af8053210a03bc0c9827b153e09442af908501de3e1c0b680530ada13e4068888f1ece0a5c3d08c6318e232b437282d18e4a09dc3a887530b96135428682b91f8e3f8214bc16d0abe3e1c27c80d1111e3d9c84280ef001a05542418c7318c6151c146c4a70de20dcc299853908461ba433789a884f70af416e8a9b18de13e46ab41938abe42140778f8702da2a7c08984f901a2223444780cf1ece31cc5e18c6317f2151c19d84a702ca0dcc0618fb918b103467a7912f18c101be0378053149e24142b68173067a29943c482d704a2400c0aa83130a6a1c942748125061e46640918fc10212009c0fd90e280df27140298a4f0972034417a811309f209ec4468891019e064c7e78a3f14a2283452288ff1206280c526854706763d340b2814d029602ec05f8f6314561184037828d13d201c45c9406f80de03cc096428d83720fec3db87a71016211c3e780b121c60c6c0c3818f1c1d09ee897833881a303442b68173067a055402982d70f12094418982b30eda1dac52782d70f321c9416f82390eae1c3469140d18ada05cc0aa855f00a6293c3cc82e9097203444468f4f148602f44df40d1832628fc1f7846d0232045c48080d08327033c506811b0a36280a08cc76d0d22022a08bc01d00460dbc065844481a3107c8ea8dfb0c2a1d42063c11302c902f627c912e811715ac1f7846d226a417a040c10902bd01fe16782cd14d1014e045808101fe1584029828d00fe059c080812105b60e3405e8f6d0106021c4828fa6817b0b6c42a84f7146e15142b9888d1122033c4318a451426206c2638a2b1ad21b9413e845b06ea0ef4302862a80ff0a34045808101fe014c1af84f70e5615b42b3817304f60a5c2a28573111a22440678fcf01a2469c168849500fe1d6c192814f16c6058c29080bb074d01fe040808b0ada1cac1af805301fe0a340b9827b09ee0a5c2a28573111a033c06891a705a222447e7888f1ece219c0068561064a053c5b1816301760e9c03f84a7032603bc22f845102be2b04558853b1fad01fe27b82970a8a15cc44680cf11223f3c8d382d10ac20c942b38495029e2d8c0b180bb074e14843b087631236245c40d81170232131c4478f6702461cac1b9837906ee02f4558839d08ea34cc76980c70a7619040af80ef021232b4013807f0dca34c46868786817b245448c84f70a8a15cc446886b017a42c482a85db0d0a408456082cd222229ba1d3c3e907d634cc55843258ac22a4481981490b65064e87e8d4f0815034627b80530102022c2b6872b06be03fc146827b052e15142b9888d019e064c06882d1064a42e4077864e81a30d7c02980ff0102022c146856d0e5609ec0c9853d09ee0a5c2a2857311223f3c2b085b301a1064e27b82970a8a15cc4478867111a033c2b0872b0ada064c168832508b60dd46b486e50f061e1c3d1864b0cda102c28e903314e90c965528b63184d0b4655c8b631865064e27b82970a8a15cc4478f670e5615b419680d1234230cc22d83751ad21fc437291ad0f061e1c16c87a321aa1b243628192852f325c7a7888d019e0a5c6148b6315550a5e1968c2884f715848e4810d2102225c38a8d5d0f46134426989ff097a09ec1b6818304aa0a5432787871dc2196c35a86c50be50a36045808100a60a340b3815114190a366a684f702a230042a28573111a362c545408b81fe0ebc2b6835f02e603fc3b48155010200342b0805309ee1cac04586e9051a3fd4077810920de0a5c2a28573111e22447b38fcf15020b4419284f70a8a15cc4478f6702aa1da42988cdb0ac2122455c83a707ae1b947af908b0cda196c33386c50b5a26a41cf84cd07b90b4614682d0864b1e8c1d38ab885a32ae485c8aa4852f0a3464b8f4f11223f3c5408aaa851b0554853408b810215b41af815101fe158402984f70e5630042a28573111e22447b38fcf051a03bc0868a81180e0e9c1eb87a30dca3d7c3368a7081030b441af80ff00a60204080864f0115064e87e8ee90e623ca2045c855189e15140c982db024225dc4b981010ac2022c7b68083010e3e9a0c9c4f7075a15ca045cc6309ee11f2040c2d101fe014c1af84f70ada159c0b98c4f0a8a15cc44688911f9e02043ad85390a7a193c85380ef18c642e424a8c470326034c0458d3318b20fac290814f151a46dc80c41938ada313c27b85450ae6223429e90a718c6223c7b3864f01de129c1bc83732172311c24a875b12ee25cc3b7872b0ace064c6b987a308be0a5c23a8c5907d614840a78c1e852f159c7848e2f07fa14840a68324832712241f086170c1e1d9a040c56d06be05cc07f856100a61cac2f78081098202142b0856d0e5617bc260810909ee313c2a2857318c62244445888f1ece12cc6b987a3052e1b9426783730096064c25844b389660dcc87e86e50f061b2c3c344c189ee313c631847d8e5617ec623408186be13dc2b68053189e15142b9872b01fe17bc631897712e6223c7b381730ac217ec623847d01023e9c07784e107ad11f61af82d10e5613dc07f85610ada014c62785450ae617bc631906f0bf6) (ReplayFast.packedGroup 6 0xe1c7df44bb8e061d92083c10709750ea642083a88a2f00c428b496b8e26370a1c6c101071925a6038902c92cb053c7b24963853619224b0c0470721183634987090ab244e4306495f80d634d2450cfd10d091ace2e286b30cf5028e31b86b70cf901e605185fb019900b6095802d00f11f862ed860911421efc10c85228d1b1a8c2f0842d018a1a3442487e092af05e4050804f0f4d254e01d8fac8347039c0d1413780b204dc047495183b63f8248cc04119d1245e02190ca8e9f138c3a749158056100428b48df8802288207fc76f01fd233e4678c9b00a62bf2467c16f146d047608e839090e7142423890f3218120a641488728ecb1d9484548cd8aba19dc67148ab859e424c63a48518c46214244bc6631a0121ee28882ef028d21e6886862890db04347d44855829e3f4a38ec55d0cee1c72428c50d07c9145e2da8516800b178431a8219000916263df8b8b1f16162434d484783d218a20c2c1851cca07148e24185830a072c8e248439ca636b41dc8e50906f3b141dc8dd0906b0ee4742483380a6003a410cf171d7e0864754481386321cca404c70b05da187a400c6330df51fee14481f48fe30ee47cf47ed823e239218ec5bd06391fa62e0914c8f9b048419f47b78f6e2d923ddc155061626a23dbc16f13d5110631486270e4a11023dac7b51ea23c0c3508f048f6b3c1c78686a71e211eb676f8e7f03763aa2389c1c70382398a333c6670e250bc62ae86771ebd051628882f121a504d60a2813509d11e6609f8798834b00bc0d2829985323d1a3ccc03f03ce1e4e06a8d368f1316f464947858f0a3a242dd8e848f0b170c2de8f2a8f0307ec01342df867a0ba47ca872504a21e2416f87570e1a05542f488aa8ec7117c2ba4761829e4762336c66d0f1634021a8c31906560d422a9c78d0aa6404a39cc72510f11cde03381b28e670cac1a942a785e20a9a397c78b20251c6e285878d1ef51c1627a84610d6223147cd91ae8df7233c34d46e78b7e1b9a37cc5c907291bc63198cf88ddb0ffc1da837c8dcf128c7d688130df506d626a82a103691b26090850f20790c1631981f6836b0c140da806509d11b167cc81f28d6b45ec7a346918d4645b22c5c7e910110a0e018858b00ed093605080eb018a1f7c41141a385060932002c1a3000a07d2342c2c1221119c608d81648cd7030c1998163227e34f2334c6c70c59198607380f48cbb37a41dc8f008cb7101c8a5401f8b3e007a2c5c84302e909363df882b034a162c12646478f9a0df2236c55f07de11b4898462b809e185e01580768c2b16c42ef83bb0d4e1822309c1e70282023a1e0c4c3098e0f02307c50b0aaa16022fdc443088e0e9406545f38a221d4a2f7c6571f1222ca1d4c583075116ce2b08ce28acf11a46fe4521865e0d5227ec29b09f9146e01585b1080e145e1dc837c89fb07440d744fb829e0cb40b144e182421c9427041578abe055a270c2e51471133e0b281630986474a219c7fd086621bc25f84348983151c2ba44b3a08e2d8a258c53b1a0d125e27684ce88fb1c9c85b446789ee271a218c4151b05109e2778d2a88231ae43d643fd8c8e10421e1c4fd07850f5e27d9036832b05f40ca43bd8ac2425a1d8c1790f690eb60188466874f153468143778a0a1e3c38482de86d71344848435f8cee109208cc3ef0ed214c408c43398bda12ba08cc66b08da04641b587870ba6475219bc0a522a9040e0818f92858f076c12242978cde109a037c72f00dd096e19883331759064e8548bf8825f180c5a8412d9fa204b207dc25d04b501be2b6806f069605cc2af8f87210a0034097815500a603ec0c98ac1158e2b1453f8ab90ed21c2c7af867709da150c7a786e90c9626a444788930a663d9c46086f1089a11bc35686891561064e2af908501de3e1c1a5800d02aa15b408984f9058e064c2a18f4f111e22447b38fcf094e32b480c83730dca0af47dc86990672094413b817d06be0a5c3b48cdb1f923d7c33b90a30dd21e8c3388fdd1352184c19b429799922f7c14b8caa86bf0c9c19990db17bd064e00681550abe32ec4d08cb9133e301c3b4870b1ebe19dc85182dd0e4a094437486711fba26a43098192866f135c85042c789f20b041988d5481f7157c2b6806f069605cc84280ef1f0e04bc3b785470f420b1c07d8d2f158229fc55c84ed1e9e223c44c88931ece214c46084a7195a463c1a983730dca0af43b88fb90ea22ac42fa86890d550b4616e82d081f715b41a5876f0f42151c2af9085021203bc7c3811309f214646ab888d111e0af416080cf1ece03ec2538cad06e61b947dc833706732eb46068c0306660a5a07dccb517a60ccc14b8165194602ec07d433784a20b4207dc3ef1a6603ea163c55f0ada01bc1a58173210a03bc7c3812f00a62b142a3811309f214644478f67198e32e45ee84a706660a5c1b98fb919510a360618496825f01bc2b6834b02e605542af800d025e1da47f582c70a66094418b8237135104be2af856d069605cc84280ef1f0e00342418155025e0cdc55b84ed0a863d3c4478f6705190cde2b6834b02e604bc2af8f87066e13b455c43378a8e157c2b68173210a03bc7c3800d09060554897888f1ece0a3455c412f8abe42140778f87022613e419b835f025e0b2c19c435f9f9e22441d8433984762d7a19bc4f90abe42140778d570596))))) (q (q (q (ReplayFast.packedGroup 6 0x15d62df895283bb0774370411786e2045a258c5a500710fe629984b0815702ac1fc4559867a45621ebc46107ad093e2ac824e8233262408c45078a5241ea27dc4530f81065616c8194899313e46aa44bd8a9221a21d8c6330761045e08b8038896f0434541449589ea46ba243c10d13a912160a785470632234223ec76b08f911ee892818688cf157c2ad885c877f170c866817486cf0d9c889878886cf00d420180b286a3114451d427b8b7a45320b1c5991fb1023e061833302c5022679b8f390d423cea01cc039135626b201cc93100a626ac4d68089132200e44d9899508a215144988575111a21ac6a3894e807324c44ca808f011224140b6803912ee02240478905091225ec4ca8991130e25542a284f5023609ec2b84039807213e4089897713222c8413dc88d019e0a344a7403992ee00e448d412989ea402c43589a0820f0cbc7a44089920a05b4083808912b2041c0448167121233f44df895b1842450444681290226248a094c0cf01122654491828d1285041e0378930811f24bc04788fd011225740b7806f1349023e47e8167131e265447e816f134a244427c816d164225b4497888d0226033c146894c8113023c044890d02da23f2047c08f00a6041c044816d11f1041e0b88088811f02240b688f08113023c0448129020e23d4486827b1256121c478427b86da0dbc007827b0a12121c47b847b02d60f7c4af88ee84f723e44df898a811f023c0b38904811f09ec477812909ee23d44ca808906a215dc44680cf059e0264047435188b223ea047c089125a04a427b88f5132a1164047857684f704a427b88f50112041c0298907059e26fc4968929209a023e44c885312420cac1aa408991ea04a40478995020e241467e808900a6241c49484f7164225d444c8853059e0d52047c129020e09ec047835119fa0baa1a8c27b020e023c47c427b820e05ac04488f8811f05bc1b6801706de00742848621090a023a094c90d11ea04a44d28995020e09ec48884b713363d3c44680cf013224ba13dc4b7133609ec4d7808911f909ee13d89a4852f0ca44b84129921a05bc47e4107820e0a5c09442eb9256003c4c54297821a15641b68715097904a64d5829706ce264c24588f506a2119c4868625132a15941b684c91302268c4cc898d07361254875854321720dd46b4888d11223ca4396873110c618144418ee9077e24e409482eb121d13264d5829706ce264c24588f506a22434312899509921a244a2836d0bfe3ca44a383751291132648689930916189426485ff0bf23cd2264c99312fe25f44bc90eb111a21ac4ca89451a8e249a1b3c8f5052e26ac083835106ce014c67d8677123d0d9e08389ab19f619dc49e4351921a26544d289af133609ee22c90eb111a033c49784fb01862532083c9ab121a0a5c31288f5132a0d9c3d2810706a213244d288ed130609ec4da899b08b2449c3af8319111e20743bb87790de61bac326893f0cd6180c2fb86a11276164c0c78803031217e474a44c98b56166c4d5890d11ea0a5c3d281070e2e18942648ce5134e33dc4cb44c98b56166c4d58995121a23d414b87a5020e0d4438b862506da11642838985133a17fc8758f2f1e8622442518e610202244c16784c88a0f265448688f5052e26ac3d2810706a2116423383190a8e15c44478899103a214c3bb86ef0e650d464c089af134626c44cc845521d61bbc283888e820f24344ca836d0b1626044d789a3136211542a39127111e226440e88530eee1b94083890f059e0d444a5458b921a26542c589a5130626d422c91270ebe0c642a3888f103a0e9c3bc898f0c96155c678458b8ab6162c486862519e6242c489866b86323c3a2c5c4a1121a18941b682cf0ab619ac3af8319021a12f437286f50b163bca37ac7e519c919ae16789a70dea26122c5c66b06da3cbc2d5859b20ce09941378e611dae3a4401d80e70b1607ca335c36d1e5e16fc2e18f4304de3a4214bc29702de15541b683710cd61204210466b921a23f447b856d001e23c214bc90d052e260c4bf8053124d0a5e4928297132a15141f5845511ea243444f892f029e19ac4a6489f906624c214bc995124a23d444f88f7132a23d4492889f052e23ca44fc45509ea33f44a390450656033c494814f113d132e08684ca924b24944dc898a924b24344d2800f1255023e04783de91eb23d4492816f12cd24964868924896f140c25b492592da014c49242978abe0db41b882968c430db41b78509090a18824f3c4ed1ad12436482816d121a25da4dfc36d06e2157c67749a1911a2c824cfc54d0a92267a486c90d134226fc0b788ee937f05ac48649b999fa23e2486c9b9134224340b388f8937324c44f389eb029e0cb42b6836d13721a4c01c89be93d724c44f5811b007225524f5c3190fff0cb43ff881a93cf268448d49c78a161e5c44a4489891233524d0c9310132033c44684b9135626b47a789a0937f26b44d090e912a926ae0b78904933f0db44d38693132d25d6195892092e3053c87447338e6625221abc2cb06ad141e40e88da807300e466741078a0e041a297c5350a5e13a24b7cc590d122f0a424c32d186d209642488248d1b18c4346484184162462306c60d06da1a4a306c5050c191d9680e8fdc8e073aa43248f168bbb15742ee42c385820b0c53941319ed204c21c3c3e507c2) (q (ReplayFast.packedGroup 6 0x18c02f835b01ae193403c846b0afa271c1a28347048a3f0417184210eea1d5203cc35b0266035c0b9851100f20cfc3e682e509b101e61ad80d702e61444326806300be032c172875500f21da43d086cb0a0d01e60aa80d706860fbc6a1856b022e01e47fb855880f30d6c06b815506860fbc09980630116090c3d0867723663f02010c35b068e018c06b801d068604f40aa813b0afe15f40b5813520fe050c36586c100fe14e4185841f0bf600847b98079201101fe031815502861b04128813301ae00746a183430ad60d6c19380bb087a14c43748443014a437c105853311c2421411884e901de1c6414f82770dca01fc50d89c3036e031c57a8afb16062b54165838a836f033c42583550596279203fcaa1143e3dfc03f82cd059e20cc529414380c60d6c06b82450f3a0b643b486e0826b035c6a1816b213a018c2be805f06b61e5c3268243048a0b8c438875502860abc09a414386b6035c122824302aa050c37041918b2a165c34a414381ae00741a1830b060e14bc15c83a3039e06dc7b9413b80c6035c1ad817302761e7c28882e50202048409980d7093504ee06b813d1fea0d6c8bb4135831e07b2099c06306b615542b087a106b6035c29585290a4e018c1a186d50d8217ec052829081970d6c1a3406386b6018c1a340798332084a031c0cb068615ac031843700f215e41ad834508ee04d40b58132826b126446941178932273203cc07906b6035c0b98063068610e42b5829f027604d4292822a80f30d6c06b8063019605cc090834502aa0d0c21b856b00f214fc26684d881970d0c03180d706b614a4065824508ee045a09ec35b0689032e1ad813d03be073c06584d309aa0ae4183834481970d6c1a2813d03be05f402f80d700c63fdc1a18439214214a400e835b1ee60644121847702e604840a1401d803a008c065414389b205ca09ec34300c610e402f8143027a183c0f682af056214ba09ec14300be035c03185291a860d6c2bd817305c204f414981ec8287018c06b8d4306b60d0c02b86e70286035c1a1835b1a86018c02b86e7027204842d5852909351b9e0b9847101211b861ad80d7048a090c374818f05ce0cda277c4ef1fe5130647184c080f3094403c460f853a0a7c297422b86b642141a2413380c60d6c06b81730af60d0c2358345048609141a3805f04a2063c16c887f02660cdc11589ce866f0d6c06b824304260cdc307406386b6035c0318a1e8d1b430441d83f71d6d186e287808d1075183e1ad80d7048a090c02f82130c0a07b22acc55f1eb90d06510845f144908ae3268756836f1734109406381ae350c1ad8343064e02ec1a2834700c60d040b9856d0aaa183c2c084d109a6135412882b9033a45540538f810dc2110c3b680ef0d06454c2f6869504621edc1158827036e29d45cf8a8115b50ffe1ff8e2b1e5a100c798454f876a237a1a0c35b068e0d141288340887b15ac26b843d0a7d1506299844286830d6c1a2834700c60d0403c812101ae1366080849a87ff0ffc79c84011c610ffe1ff84071c5d12764678c9c8937350c0a386e11d6d0d0603c812101ae350c269813d05720a4e370915480f3055409080d70a52057418b80a50c0a455467f814680c70d6c1a38345068615ac06b8293053e01e40b98155027642142928529026a0c5c03180a5019501e62aa85810a1201e2099c1550ed216cc173831680f30d6c06b834700f20b64122407986b6035c0b5860f057a0d1c1a1832705b208f42368a4f119e28ac1aa8833109e297c56c888b1f9e40aa02fc0d706860d6c02f86c70da61b4435e813305020c9c03c854f10e615543078345068e16040aa84d309aa094415c82bd02be03bc5228341143e28ac1c5d00f084d0d064678a3280f3035c1ad80790a4e045e1a2838b02e501e61ad80d702e6017c36981170d7a350c1a184430bf6018c010807902023e9a03cc34300be1af436980d70bf602941ad80790a520a46374834482670fbc2af842480bf0d6c1a2855902b605741ad80d7048a07a41218281068615ac1a3813303020294185830303fa032c148805f057215041a0413386b60d1c373855902b6057406b824503c607a40f5824305020d0c2b582130b8a1bb437981730266126c29f86b3060e1a3427182b88937136426b849b093a28e422186f50e2a188c30d866509251c563d18d51013e343a37ac1b90e2a124c31187a30de91c560dc86770f421bd66758d991aa218946a246f382b605741ad86f30a6a1ba2379c35b048a078c12182130b8a15ac29f86b308d61a3408b85fb074600847b946ed86b6056c29c86e88a8307a42a046e786b6035c12281e30486178c0c6c695095e06322acc0d706b609140f483450ab20d1a370c0190042008c7d346b38a7e10a43b483448d1b475c1ad82430ad6110c2358173027a04cc274910d0c9a2362335c5e1034915062e3887e861b067c18685408c4b18d410c86248c9b1c941a34625a2ca0c340fa430986160c22310c055044a027434646138f461e843a1878686831c9c1a0460d88ee155483a437f87720dfa21dc6c30875139e01d86e6836b139c0da424d843e093218ec035063904662ae8118877f00f41df4073805601ca302c0a51d6d17e63c5860c8bef16ec37645ab81ba184a2d2c54513cd166e10788c88b33071c3f445938a8a267a2c5c6370d65) (ReplayFast.packedGroup 6 0x83c1434145828a08fc33f823305be008411f81450cfe08cc16f822f1c4205546be8d7f1c9602741a08827096210ac07180dd1bd2013c01580af0f9e1f6c062835b1e2e112411284d109ca138c3658ea886b709fc0c8835b1d5205fc15285ed095e3dd21adc2171d7e083410584af1e2a39fc2ec85bd03490d0633f8233044f0d1c16f4145847e089c0a282df9df21d3c6344145844e09140b989d10eca291c326814509260d04784422782d219fc11683611dbe089c6a187931bd22d6c0e081cd1d520a04787422786b646641b0857b0cfe08b472584b116b61c0c16f821b044e3afc78b820b0f150b7e56f8bcb001e0b7c5ea470397b2089c11087028cff35f46bf83bd0cfd212632e8f0e868328bc22e834090771174517432986523022413ccbd0d323c5c404cca70d122f6219acc3518120cd45ec47f9837a3aa23fac9fb00e227623f2c9cb13f2030c50a47e1a3522d5a37acc4b0dea31023d8c7b119811bd637a8c5a8fbf003c51b47cd9a123aa23d8c83319351d965248833145d19fe33f87651e2913de1d387f901310a662db8298891f288c2478f08847f13dc0b7823e8f373c5486a8f00847f1e6c3d8823f143d1f060ed8ea88f732c3c4248c6c8f630d1477c479b82e213de4dd84f68f173b7c73f87ad038e34246f447658eca2e823bbcaa714b6003c55d4765973219445c344f7868a13dc77c472d9ee61cb23a7cf5b16151b8e12886e280e701cc405444f889e1ff2396d101062912161968484834b06f40d2447186de1ee21b1c5b108e10afe1a582be82670d8c099437f8b6a0dfa1b3c09d06cd10ee06d843a8c2b1a9439641b589b606d2302c1c50c2910fe017843e88d7101c23542598ed60962069c0d30c0917de01885f689fb018427e43f98a5a0fe239bc0db1fed1cce0e287e0834707040d1472d843e354a0c2c06b030911a62ed84688e533efc1f2415982b20fcc7f1444f90de113a393c56b0e524702227c3eb089d1c6627a8572889f113c83c432f95ce0cbc57147178f16202238ac72505ba1d52317c499231210a22fdc72505ba18ba2a8c5510bf51bd61ba8f008de70b647a546e18dc209da0fec1fd03f616b4013872922d109d6082819704e919b622d901a8ccf1e2c385866d04a2199c3b244738c3a143423946ed832e09f2373c6ab084610941c2908c8dc7063c43f86e1a02a09d2365c4e90d8b160c39b40ed9722048412880ed0572009c8cb81fb0be214be29783168d6704944708b9122b51aae33a915e8d1b0cbc80f456788ae159a32fc5491631189e07084228c1f180c35745078776141a217c689085d17ee24091308be7446465a45c18a7214ec18945a18bc61d5a2bdc36506b63be22bcc2e50e4a17ca2b8c5290a7210822b3c0c320b915962e585d50ea902ae05583088ac70abc15883a88ab332ac3448bde8aaf116c8a045499bd239fc0e58f0e8a7f14ac18b450780a2177c88e437186e2141a056c5270a5602b21b7c36f06e2110c01c452589a21d3a290d103033513be2a484ee8a0f0dbc23c803889ef158c585407d8aca01f223cc4790889103622e83750819136627b857089ab16542d044cd82aa0c52039c7cb00e512b62c191968587278c22f89dc82f7047c0bd425984b21b8a102c547074e117c85e4203840a437c10181590a7d0afe1648a63057d0a9e15382c316e50afe16582bf150d126e2b08f5e88f73f3c4278521140511de28882ef206111c6350916c88d716ec01b837c88d31a8444d42c98592299c5318a6a859311a459282c9167511a61608a63165111965e3833315ed118e3cd87c6887f16dc0e58f46887b02cc3e98f97172910e602881bd00ed10de31a821903e9107e2ae84248717155c81a435f8b96078c31443438b96078c3134337956a2acc27684f315750c0677c8ed106023afa18ec17d0bae1a0481e85ac862301c43fa4307829e3092171c7b10ee50b862e485c71f49005600a8092859b16f43628656854f0b3c1618a708527027418e41d183a2258a148c5890f9d08ae2e081f283db16340fa41b790c21f6405c4143844a276209dc5b7037e177c30441358282025a099c74b2309046629b852502bd045e0ec91748223171c833408d86fa0c44232407f885a01e68b388170fbe0312031c5db005e072c1dd847a80bf0eec8a4402180c6017c1a1842b06b6035c19380bb026600841d5839d00f20fec1f78aa908d2475c08b86830d82197c0b9824300fe06e44288345068e15b42be90850e56193415482e30f1a181475b81d903c20bd40aa827f0ace109407786e50136063412883730c961ba42ec82b90eb604445228119026a1aac844846310ee21d4452860b0b0a161c2db808c826b2b0466484f30ef5046645e88bf019e3d9c0b284ad0a962c52046cb170052092c0fb8e6e80f30d0c010839d0266018c02f80d71a8615ac1ad807902e611c46a0857d07ba1a3402b85ab1a6e078421f86c122660d14842833720a235c424c86b280f30d0c010839d0266018c02f80d71a8615ac1ad816b0a1e045c36a8f7d00f202341f1811919c214bc42e91bb0ba60a9c3c387a4823319343d141178a1e186c32f868c81171b54249407982420d1a010c02100c60d0c1ad807901160d143d1879f02aa0462045c34307de04cc031835b01ae11ac03f86cb084901fe121835f0f3901e61a183ef0266))) (q (q (ReplayFast.packedGroup 6 0xdc72581a101d5064e21d8d091c963aa40df8589100605d20adc20d03523b020a9ce7f0b8600dc1d590cf08d504766f48e21006e017402f856d1afa35fc08e81a50422174405181930d9a320c33e85610c7218ec07183e70f0612440a9815b04de09a46b38e5f22aa3b7c7688ea90256068c3f18660832708440ee837307563c241f081930d8e078c2df8c8304ae1c2c78c41a59c4200dc02e83ab1e2a101c0db846a823b37a4710803700ba0eac73f85c3023a3c540ee8193034a3c220d4c3bd116d06960ee805f0ada0694787843f1006202c5c587d71ee2392c21d82e71e2e3afc01086351df208740fa41a583ba35f46bf80af0fa63e5c8a681b9037a071c7548edf03e217a40da87410791064e2008f9e823b39fc6f48037080e11ac1df88610a9206f43ec8ea91ee20a0472540db8bc607944224069834a117c6af405d9c42036c0d4805d0d8e1b340ee8f0f1e12245c11f8f0080bb06a434f80db1c42017c2b68f1503263c2407086d30d8612347878f170c62017473f823b1e02010c08e9061012e427484f82310472079c0348b7b1dbe187c153405d83c2010404b809300ba015c22585270a7604e40af423b9c42196c0e481b9026a3b7a0c9cf15089a064c11e80d51c96027411d8f0f0dae3424754823f1e02101473f81bf06cd08fe1d9823e847b064c78a823d1e1e28841d98f010086047404b823113dd08f60c9823b8d7a44f478b8f01006e16ec0ebc0b91f5e1a420d4c0db1c42017c2b681d71e12064c0d441d781c2124a0d4c0dd0349036e7108de90352036c78a86c70d9a07747878f090776075c11b823b047a08fe20082278b6a3e7a0ebcde90d9a3c243638f0f07761adc78b869f1442100478084051cfe15248a440db8d3e37a402f856d03ae3c2436986c31e1e3c5c113842b091a08dc11d80db1c960274119823d9e02101432f42338b62101c3f842278c623c3c2ed8de904663c042028e7f0a9209ec1138802846718c42ed851b10ae089e443868a83af100c0eb8a21046e2df20ebc4030d3e00ac1dd83b51e1e3c0435e84051e2e39fc31885bd0bdd06a602f856d03523c240718492835338840d481dd03ae3c3c6f4805f089a31fc1dd822708be10042bd8a271e02156c20285cf1f1e057c055853b1686035c223822f2159089e01580b10fa63e5c42d89151e02101421f8e7e83bb027c04e82331d7d075e6f4802b00be15b42e28ccd12a23afc754809f00a2075c78484930916036c2158e4b042e03143ee87d11ee1075e02f81d708be116c2008a271e0210140558b43045e2dfa0ebcde90b8a25447548051199a3afc04f81790056017c05887d30f9e216c3e481a503ae3c0420280ab0b12035c72541d79bd20da41da837b0f4e0df403b807501e216fc0558e5f04e63c620d4cde91c42017c78a81a903ae038c78441d79e2a100c0eb8f0f0d4e0eec63c41d79e2a100c01580b90fa63e5c42d85f71e0210142e48e7f12a216f43fc8c92835315b42498f090806069651884611441064e20184011e2a245c78041458806101c78480f9879e3c02055cde91cfe15240de85c512a23aa2048c12b01f1017e0a2816f028a024402f81710479017e0a28091047e02ac0b585551fda025c6f4869f03261b3435b86c704223c2478b8f0f1c4239fc2a4805e832705ac2aa8fed012e1a7c0aa82f51e2a064c0d48ebf034a37a473f8549037a071c7548edf04a607746e241a99e2a37a434f820b1cfe15242de86d3044e3c241ff83ad1e01064e78a816b0aaa3fb404b8de90d3e0bd40c98ebf042606962028e2107623c020c9cf150aaa3fb40aa820b1cfe38840af85bd04f6202c406885f0f7a064c787851b1e0241fc4b041939e2a1b4c35e82271e120ffc3488f16815705c41224091828a08fc048823104722dec11880ab1df21edc1998ada815708c42aa82f51afa35fc01087bb1c963afc0558f150d9a1adc78485811e2e1344216821f089227f2055c0a103721edc1828217103e3aa47cb81db039e07647878e7f1bd216c48a64091828a15540b880ab04b608fc0a281710326024412181a503ad02ae11f814502e2090c0c9855502aa06a41d58509214a160434c80cd1e2e392c0eb827f03720bd46be8d7f01563afc16f80eb1cfe207c7cb864502ea459c7808ea9078a0a9415882af0a5d06a60b880911df211940d2c24304fe06943798f951b0a1d640d4409182e2090c0b5855501210b7e0dc81e1039e08446f48ea91e2a013c10b830c844f17247c7815e83530b1c0ec88488123123c01080691c9606e40aa86f3031e02048308e7f01223c046f48e21006246040ba406984fe06e4026812503520e94754806903d6078478790431cfd064e113819284b7429406687e51c95064e1a38ef903262bca113c34b068e3be40f9c25b065d075e13f815505ea09446e28ed1062608341058f151cfe388432785bd006a07cc401880b1056217c125846b0db63c043ac8f18834b079c0ef81e903ae37a473f8f0f1d5216dc2ef81a4828b08fc0a289bb14960b7c11383410c9a08ec1ad8d7d1afe08dc16e8edf118e059c27185d90cfe156c28287bb0eae1af441082af0d9519fe0718f090af638822eccb4705962a9a2bdc40308021e6a271cb1f059629ea1adcb3905ba231c6208167152e01c46f484b920ee1bd21a0c7b1161508ce1738e4a841f) (ReplayFast.packedGroup 6 0x79208ec0131e1e04fc04881a1042201741fd81cf1f3a005e7108f010cba07741134013827e02440d08de90ba2084478b805d07f6078c710819b1f3a077401580451e02397c1b480131d7e05e431a80171d5220842f08051023a20448b281c11dbe09bc1308f191da216fc107411d82f20da442c87ab0702039c6bc8f18802f024409f82110ba2078c0cd80451cbe00440d08de91c4200ac0ee86c700ba0fec14081f112a2092472582dd0756013c76f80b1025604743e94013812204fc10885d103c6066c00b80131c421b1c0d08de900ba0fec17381590b36081c7258ea90aba1da480987830cd209bc1d58edf038206d20bfcf0f00ba0fec6f48549036a0eec32e84191e1105660f885e903b605fc2e286c70c7a0b4c7da8d2504a61dfc23e40919cfe01741fd81591e1e16dc11d8ebf01223aa40df8e2102ef06dc8898c92812304fc11c8de91e2e18d40bb805d07f6076458c81c91dbe38840ee81b70f9e2e2c07581f51c9608740488f56847301741fd843f0472202a11dce7f02b205dc09f8e7f1e1e01741fd82871c42026c01a843c82b339fc09f8f1700ba0fec0ac8ebf0c6a08ec4108e2103ba1fec0db423b9e2e01741fd82811c9603ac41182398fae08020acc13f1cfe3c5c02e83fb05ce392c0ac81171d5201541128e2103ba00d405b87d30f9e1f6c0d48f0108323c2421680c483533e5c8ab415980ba04fc73f81770d8e18f47da855d05ce392c0c085c51e2e35fc6f4802f1c423dc43e98645035206f40558ea923ae0b4c2f4803902b20a1a0d4cb1922ce1f020bbc13f1e2e01741fd820d0cde388475f81dd0c6a06dc3e987cf1f2e2e2c0fa80eb104208747258ef905023c3c2db843f192637a40dc81c901aa0d6476f413f9e2e3c5402e83fb027e3c3c1b188ad11622e2c42d8177035237a411c8ea904763afc21b809f1c4108ee0f08841041617542eb8b191e323c040e183811dbe09b472f4239808207846be8d7f0c0e016c75f80eb1c9603543f58d3701264644090850f0b0506a60bb8f1700ba0fec1b188b30fae22c442d88a5115a1efc6be8d7f0a2e3c0411c8ea9038a181429191671e1220841118e4b0826105c10581a91df108e602e83fb0c0e3afc710809f005602da0bbc1771e2d080671081b7806a3e820bbc05d07f60d8c4588f971cfe3374710413f9e2a3c5c02e83fb027e172c0f18e2102ee37a44208ebf013e45d475481b7086d05de7108f1700ba0fec015820103c6172c318860704163aa40cd8b191f3a05dc2f0804503823c0472f8edf06d216ec13782611e323b44107c3810db643d209fcf151e2e01741fd8e7f1c4200d409f82019d7e027c05b87cf171603ac0728e4b0502208209fce7f00ba3c5c78a82011bd2388401a81eb07f6045c75480d31c96027431080b71e121f4c07083db1f2e025c3c487ad027e227472f42019cfe16f478b8e21041e0804754420f837a453440187bf22ca459c1118e4b00423be2100ce7f05020a4c72541b7836e208a0f2cb6122cd075e2d8836303ae22cc00181b78fae02d206dc3db01b506d6015809d08c618aa0d7cf630d2d06a61848200834b02e48c687d283471dbc0f1835f0686066c7ce83ab0e561c2c0228f011e32139c72f4193805e45fc21f415b812e024c02d8ea90386056a06dc6bb01b5056e0a08ede828b201482c411d8f9201d2048c29b1df1018615184e880bf0d44518405d823a3c0402f85cf00ba064c73f811d1e02017489e8f0f00be010c2db8e21006a077405787d31f2e3d1c0e481bf1dbe3aa402d85aa80bb37a4710811d1e0201746ed802b00be0244057809b013e083c75f405d823a3c0402f805d1bd2173c1d58060814718ac454860880c338840ee8e7f005602bc3e987cf1f2e1f245c5843f1e1e0184725828108723aa2030c6c7199a3afc0758f170bc60634051405f823a3c0402e83ab1c423c5402f83d3079e010c89e81451e123c3c35385b100c2376c2eb88411d7e04340a9c09f0c66397c32b80331f6101867878f151e121a9c7108e7f02a63aa46be8d7f00c2392c06a81d90fd63d5c69b81210b05054e0df813b22461e22030c0350b620d9c0eb81bf0f9a3c5a02fcf15023a3c04710805d02a6175c02484671bb605f46f4836d0756017c2b68d7d1afe056c78483cd1e1e16c40d18e4b08763c5c35081a51d7e1ccc7548061021a3e9a0d2c20b014a230a0d1c11d1e02376c710802b01223dc20adc11d1e02388402e81531bb637a40158403017202463e987e70942121c0868edf0122397a0a9ce7f1bd200ac1d5805f0ada054c78483cd1e1e152421f880b0fae3dc4725843b1e2e1a848a441539cfe16f46f4802b1afa35fc20181d701723c5c3e98f971e8e06e42a481bd0f16172435e882d0bc63aa40da8741078d04760a9811d02b63c540d0c5d10327084448c415b82a6047402e83ab1c4205140ad8f0907b63c3c235885f116616ec02f856d1f3e0d8c04e8f170876392a0adc46b10be22cc2dd8f9f0d22027c04e8f171d7e392c1058f9082a7388402e811d02a63c540ee8e7f0b860eac02f856d1afa35fc7cf84011e121b341ed83d91e1e056c75f81931e2e06846be8d7f00ae068c0dc81c9037e3b7c75487eb035e0a842c141a38c6a35f46bf817510061efc5c5800503ea3aa410e81d90fd63d5c77c82af0b05068678b85c31c42)) (q (ReplayFast.packedGroup 6 0x14c52742e982da0ba4173ca4f02e20b7e4eb805314950b4e7f88a44858b44b476a42b1888a111c1d184ae855f13cc2544289961232640078cbe84bf1f84569412d8fbe275a00ec01d096103a627c8113025a146200dc4b101b20a2200ac01b00290096669870b08ee1c8407487231faa09ec13c887b04be1df40128896854f468c2b942a5808200fc13e42a1830605f437042898b4616a434a836e850f1a043ba827684f7060c80e425b8e7e0f2a12bc56f08c2180c8d14253857a09f2124c6e52189083e165820e848700ac7b8423f85ba08fa04dc1d3013507f60c081fc84830db418e423f8e2e199a11ec1bd0cd508ce0618232810f143c0434229845220a421a414789722912082c6ff211503de3f380f6810f0b6c0908105010e051a11dc1bf1b9908e6392812105ca0ae2119c56721364372113ce410c423b8a110ca990f2e2a6a107c127115e0b145fa4207a31e1a3c146420382261ffa100c3f30aa107d645782c883e3139436241e5805e072c1dd81dd917210fa0e8c9db201a277a053c0cd22aa029c22140e581ca0742030c2a100c1017e02f8a46806300c41bf41d5813a064a0e8cf031bc60ee477d41b78abe472a0d7c56119b106a60ea85cb02b3094c2f4910700ce05620d1c04100b6026c36480928343209430a419b80423bda0bfc05911c905d6282850d0d01058629488b482b714ac85d415980ca11020a9c1bb1db904fe31f8694823f178c34c8695032219048418838823b04744b58e96823b04740de87131ce104766da81bb1bad03e63fa89bc81cb039477e83bb1bc103961d983b51bc9036e16e87508173058457040b78b4e135434e40b5880a0e2c34040ab8972376a054c5eb0d39028642d85748137010426e4091813a056202ec11f0fda21ea001c0b5000602e201ec093012e14443f640239af635b42518d26800b2e2c00240178bb61784751401387560e4a008c01301221adc31b8023034208442e88de90cf600f47878017037207140cd8ea90022341200bc01301221adc01182110ba218dc33d803d1e1e06846f4805d07f638840ee802b016e3aa4028801708323c241dd80b1209601da00bc05d07f6004c04880230422068435b85d10c6e19ec01e80171e1d00f62f181a28047004c048805d07f639fc01181b9014237a46848ea9037e3c3c39e83ab07b60f547848f01013600f42e1837d1d7e21843ec8200814339fc31b86b700d606f42a480ab1d52178c14081ae804739fc048801300ba0fec0118de901523c2404d8ebf1c4200d40db87d31f2e3d1c0ba85b71e023c3c0f583d50e79026e048801300ba35f46bf820d050e0284710809b0aba10742c58f01047e3c3a054c091002601741fd8d7d1afe106420d8f011c42028475f81b7222605d2050c6370d6e083445b82030ed2064433d40239cfe004c04886b700ba0fec03580a11d5201440118ebf1c4206dc11c87d30f9e3c3c32287c90b1217142f186171c960eac08e88471dbd008e048801300ba35f46bf8181041a0b9c14390df1c96388401180a902fe17142f190990b15028600980910c6e0e5a048c01300ba0fec78a80911e1e16c471080db014207446f48d091d52070c76f80e51e12108c35385d7108209b40a98ebe81cb004c0e88de91a123aa406d8041014206e402e8f1501223c3c71083fb01c21b0c09f81a91c963afc04e821701ca208c3eb8fa1006e03e40ad41d1814206e406d805d00263c540488f0f1c420fec01581c5039a3aa476f91530c0e07447258ebf1df23e8414486f08143036c02e80131e2a024478785b107f602846f48d0903c2010475485df03ca3c2421186a70bae210475f86330df6195c72588b101aa015c4528093075618220f2cd091d52078407086c3027e392c0d488011d7d06a61058240827f03847fb40a19e2a02447878e210b6200ac0508ea9027e3c243538506827f024478780a11d52177c02e80131e2a388401580db07f635f46bf813f1c96027411980b11e021f4c20984170c8a148c7c582211d7e3be41058309225504fe39b8012814301740098f1501223c3c710802b01b616c41fd81cf22a619243038e4b1d7e02847b88633046606d43ec8f0107560eec3de86811e12195c2fd85ff01c6279206dc0911e1e004c73f81e50a9206fc3e640b780d617b40e781b31f3a0134780865d0a2e00c464340919e2a004c02e86bd0bc602447548e2103e202dc1af80db002606e42e581f51d7e027c2f186bd068601741fd802b03823e8476f87cf17160c1407282f5042a3be417482dd067d02de0f881b900ba004c0488ea91c421af478a83fb1cfe06f46f480b71d7e084c31981b70f9e2e2c34d8e4b01aa090205bc0911d5207c473f81bd1bd201740098e21006a1e2c0dc85e30d7a0fec7bc813f1c963d8c04e8629016e17243e981a91e0104fe06a813e83e3017400980911d5238842f186bd03ca39fc2e581e306be07d475f81f101b737a406d83d5084507c602e83fb00a200ac0f887d31f4107d610586430a4107c61d587c90c2d079602e8e211e2a0fec01a8f8d0f1106a601e81a8833f07a409fc3610489047602880211df20854142819e8123004c2f186bd1afa35fc0ed86490366019c03281910881004e02e83fb1e2e04fc04881a11bd2004c787811d1d52071471081dd0056056472582e710422d848b241598056) (ReplayFast.packedGroup 6 0x2e605c822519ce27a205cc0f9017236ec3b88dbe84c738347348e6b03ae399211ece351c7636a40e28468827738fc6d78e57047a38e207dc43d07e208040b68213041200e4240816f019a225436086d1067e108c023853302e2271c3c883fb0d3e15a404b8d1d00b605fc1d58385027603ec13182f3053e170207dc0fb04ed04ee36e906681f7084c104830301f607d415f813b1c323bc41498e448277083c09d91231a310afe18e8e72841f384474c8e9d03ae3a7a0fac2c9057e07d410742219bd2382c3b88e06841f083c11040159ec2005423843c5893a275c5b68a4e8213042407e80268717048c179435183d6035412242bb84a20aea189c72506a10c363e882428617033c44687fd10de2c8425f8e74812b0eac04a408d876600dc2da840101190bbe8bf8f46856f13e425941fd8d6244ec2bb41fb8fe6125a0ccc72505ba0664128830b020a0e2c0fe419984a20adc6e281fb06fd060e2b0870b1ebd05a66628053161901768e484b90f4500960b49057004a1e8c02e8183062501761d780250f4614442b0800d0626040438582ef032a09f42208199061a127c1e2805d06e10f16390872306cf0df41b38786861b1c2c08085110ac204846588715061a14dc0af402582d6009465e8cc700a60f22012d0f10202409c1778024832b0f140ca42f185e20652174c2e903290ec61d88194867f0cfc0ca4201840206521d6c3ad032909d613a819488c71b8c0ca444ba20a06520fec1fd032903b60768194872f0e5c0ca44438de606521c5c38b032911063768194887b15440ca443ba23e065221cd19d032906360c68194886b1c740ca442b919a065220ec4b70329106e36c819488333e140ca436786ce0652209c665032908461088194832f065c0ca420b84160652106c20d032907fe0ff8194831f063c0ca4237846e0652118c2310329100e33a819487cf19cc0ca419983320652117c22f032907ee0fd819482af055c0ca43d98cee065200dc01b03290f3682b8cbc8797213c7e78a80820f1a147e781068793059c4e943c787021d521e2c1010e1644121dec25104ed034676e87311e1500163df80048037006c06842e980360ba21d8c01b0dcd0eb600d872c83fb006c0fe40ed803603b21cbc01b0d550e2e00d86b28703006c7e640fb803603ea1bfc01b11c10df600d876686f7006c6fd437780363f2a1b8c01b1f4d0dbe00d8f6a86db006c7ba43678036198a1b1c01b0b59009e00d802686b30eac31442b98b060ae21a8c5110ea90cf62328c4683e307c41f242eb83b6056202fc05f0e6a0bac22c8a2e85d71cd4516422d82360cc4276835082db19bc0ca403988da065200dc905045a05bc01c89310036014c4db403980360bac4d2401b920a006c01c860d067a24140b68976867b24142448987120a0cf40b3891a867b24144a78371017626b4498822d0666031c4c880cf0b26116c81f4339876637ba178c70b05e10c4e17781010e1609e200ec01d0329084e1098195832a27cc0b38a7486231c342b2827c832b27cc1b3835902aa0db41b18adb173e044c0378b8d1ab6223444780cf1ece12e45cb819504a2371418b8327067a14e40b2831116f506565cb836f06da0d6456d836300de2e346ad888f1ece223406785450e4a044c4a0815509f2094416e86e106720c4c6c081950eda1594290433984a22b6c0aa8327067a0c2c0b2800d21be26a45b380bb0186136c26b8b8f0572112c23c833886df0db41ac8adb06c601bc5c68d5b111e3d9c44680cf0226149c2ad8b9721fe09445bd8fff064e0594188cb670176030c5c78d3317060c4427790b916321b94077908e86b3438c5bc836315b6044c40d8053019e2e7c25c8358820f213c083436da1a22dec1b184f916ee0b041b38b9f06da157c1b78f4f225e2e5c5d08f9315b603bc19884c886df0d8c27c888d1122033c7e7868501de057c0a48f5315b50db6160836309f22e342a285731132214c8bc8ada86cf0d8c0298ada86230b2c18842e389da150c1714363a0122e6a1adc31904050d2617a834886b322347a78b9686a3235c80f434380de08fe2b081550ed208fc12882dd0e161ba46a58f5e866b30646a48aec860f019c03042e983024402173ce05037a3aca0d3c6a50d463a3475781bd1c01022e071857f011506160c291c5034e36da11ac3f1084900760b6801c845b0db47dc803880d301a4512883b148d051e39185a0803b05c411a801d05ce051c1bb8a45066a292a0a3c169003a08d4173878f05d20d241168307066a051a183c9c1060e282219ac9d71e9e22340678d8706850c1e19a8fdb13c108d600e90e705cd03463b38884803b05c44eb8a4b14a20b7c2a384b9148a13b417483430a32223c7b382a111460344091833d02aa08d439c90ff1b8a007409280810f0104b6377854b0abe3d9c40e9147094a1dcc07783730c961312068c17101a103ce0968a4e81e303cc07887ae81a3283452580d113ad0926277824921710346528834305be0c7450180d1060e284a068c4b9148a0bd40378a37120623fc2a1834b0a3203443d48fd3111a223c474851d029605340678867018e02fc1a8823514990d462a1845f0ca21de4205831b06f21eca1a1c16913890b7e16f8a4e867f3ef4337815a85c71944171904c863b28344eb833b14050c3612d8878861315142a18c96860b)))) (q (q (q (ReplayFast.packedGroup 6 0x3924782842d1c3e027434180311e1601842e4804507560bbc4a88ea5037a0192030ce1f1e0a006477f84230a9e10047b08a2c808b3c146ba8d770b9201140dc81bd1d4a0bbc0ac40459c9210b434180191aea35dc0328ea503b607440ac40318b6e176c35281cb0776028a00cc0dd1bce035c7248e1f008a006478580e31e0a0eec02780311cf600d40ee404580323c2c0188e7b03960c2a00cc031042639ec11b8d751aee01142ca85970b8e01fc6f380b51d4a076c0d881b30032019c10480b3038e3b7414d8061052a1d347ff862d1ebe14240998f148167011406b803100fe379c2e48eff0b5e387c73d80350166392205ac0d71c92387c0188e7b006a01142d785c91dfe01fc6f381bd01670a8c1da84010c8e18aa03fc0311cf6035c7248e1f013a038408b8f051d4a02cc788806500fe054a059c045046e064203fc0450b923bfc70f80e11e0a100408b8ea50c4e035c7248683044a10b45e48ed300f3090478a4045845e0c2c06b8e491aee35d411b82eb1d4a00c473d8e1f013a06f40228f1100ca0a8a022c0311cf635dc6ba823705d63a940de8e1f01ae392441c83ab1e2a18ac20887c71e2620143f4403380aa089403c4031846e35d46bb8031035201fa018c0b30626387c06e8de70056035c724804f0066397402280311e1603dc0d08eff02f201dc1d58231016a105c8b54179813a05e20d0c02b013a0ee431581798f8e1f4405740f781ae392406e8de70062387c2eb8eff077218ac3e38859122a0a8a059c0b300ff01fc75240b39e2203746f38e1f01ae39243038ebd01d60aec411407f81ba379c0188e1f01ae392410582cd1d79019602a822500fd00ce06e80f7039e181c10d8f0b1d7a387c019803101ae392404e8d771bce038c78281a107763c443158d050f8e019403387d110b202cc48a83fb05663bfa07bcea51c3e00cc01880d71c9202741058ebd0b121f12018c30b0062039e1058ebc806300c47858e1f0056035c724804f0372027410d8ea50382085c76e826d1cba03dc250826f1e26128c77f8ddb04c20fec76780e702f207b207bc0311e1606e410d8ea503823b741368e5d01ae392470f802b04c23b3c073821f0b1a1a6c07b881e843f039c0bc802b009e02743d382c88437172c11b8d751aee0562018c06b037217d40e281cd1d4a035c72486071d7a0984767821b02f2387c015804f013a09b41378e5d1e26039c0188eff043e12846ed83fb03db02cc3e987cf0f5e2e2c0f6421f81ae392410f82a381c63c1210fcebd043635dc1dd81a11e22258c6828649061e0bfc03282a317620c7c5d94031894600c210dc21f042e086c7888ea512c63bda18ec2731e250c4e11b8698856710146ed82b319c10c2e06e8de6860f1b5478a42ef8da23c52118c3ab07720e4c77f4097812e08c46f342db9be6101c6fc42cd8b120b263e782428343068407542c3813a0afe01a82ee85771f5c12142b389a6430a12cc25906c50ab61568ded1e360ee479042ad855a37ac1dd8f1c855b0ed419c42a98e021c441b1429f82aa0db2143c1ff06c509de5968a67167a2c743b08aca84d70b9418942638c46467a120c6d10e96446a11ec34704d616e211cc5610f0d089e0268226846327a403889c4844f0f144e242219d2239b40e28dc0822b271408981151391083e0868fbc81db00740b9405b8a221c94090887b09c2094415d823903a6010402d80ec80eb01d416586168077073c122403186d200ec018895710ad08061dd83b51c5107d616189e083873b740e18ea4839b3c2c6f381cd1db907c6038822083af114481c41ab89f2228405e41a3859625a20cec39d0552188c2c7416d87d6114419980c30616059426784c70649050e2a28762827713d4336405da0c6017207ec27b078d03b616d80ec81f70b6423140f98356068a066d199075902e6061844f018d02a6294853e809b05ac118804c80b305b4211404d809a142428084810afa00e421e816d067e0fc421180470df20e5436b85950d3901360b889c709021a7c2b4816f112a00e421e816d04020cfc29985390a760fc4211804d02fa099c136810d01fa04243408059033a0334368838702fe02a41058317068a0acc0fa81ad1c2a3b941138d3e80b312040b68423009a0cfc086868102fa080408480fd04da09cc21e83f10a7214cc01c889502e2271c1fd869f0ad21b441c3805b00b205fc05481f103ea422c120404d89020cfc0b68423008e10f41f88201007222540b78171138e1e441fd869f04261b443608181019a082407d813b01f20e2c17980b9004e09fc026820f02863a8c7098ea51d42075c753420f9c1e39e473b8e7d03ae39ea0a1c277053e391a07cc213030205bc07c814303e20afc6d58ddd1bbe368c3108dd883e3083c74d4143808e07d408680fd04a21ca414340f981f2098c733413b8a6615a46c681f10ac60dfc2e082ad075103e60ce80f9027636a471e8e37077608f209dc13b1b76367c6db86211b7904ee0e289e881f306746dc8e3902863a3a05cc16f019a084c0c080470a6615a41c582f304e2009c394827f021a013418383950b5e28ac07c813b053e02e4733429f853e0afc6d38df71c06188470042bf837a27a214fceaf1b8e3ac4318802f059903e607c827713d2061467381cb1b92075c6d04277837e410a07cc0cd04c602e46d483bb1c6d) (ReplayFast.packedGroup 6 0x2bda02fc319069e0e9a02bc539047101460298167001e2a8c63b82cf0abe0144611815502be2f1407783cb231d01463fb822f1681013600e87a50021011600e83428083046c27c82c1069900ee36f8322806b05546d94033803a16e40d640319ab21322017c33317b20cb41998bb502aa0ccc198832717ba2eb407f8fef17bd00b61be87828053202465e401987de0b5a00bcce7034e061200ac6550635002e0b8816b001605ac4e28555009a15b47f68a1f145628dc4eb80f30c1a28fc50183330171001684d828c80030014014834b02d6000400c8f1500171e5c1134001800a0064000800b143e1e5478a400b8016001478a81710f3900060058019149e0064002834b002a002c2b680011e2235d434c8f150f3a0d140aa876913ae17743ef4015800a3bdc00c801700320052005c005003205c450f800b1dee005685a89d6801700140b8834500023c446ba8d77000a15540aa8f6f064e00640b88a1f0a16002c0c886990d2a0d1c2f187271e160a740a380fd0f1a1b9469c857f06a6091400a884d103a421428a819d008a28a2005c01903720074005824480530064010c01d143d002e0dc8005003205ac2aa800b1fda025c515401782e2287a002c01d1e2a000478886c1003200140dc8244800b001478a80011e22006400b8f050d7e00844f089dd13c6050c44988c10d59008600c80011e223c5400b8f050d7e05cc3d081950f45005e00c8173000a3c54226801700d207d402f82630c35005e78a800b80021b04788400580320fec00280210abe387c00187d31f2e1f2400b800b1cf605cc0be83ab024e01ec6f381390082020c1b840179e2a00047888019002d008601080011e223c5478580050032157c13186b913c6278420884b5148a3d3c44988c10d52113422c903513bd00860008f111e2a3c2c35c85e3000a06e4208855f00421d2c30c827b0f420df4309402188221ae43d2882d0b9210d2002cf1500023c4400c8005002f06e487c40059e2a000478886c1000a00561fd80191c3e000c3e987cf1f2e19140058e7b0076082c7528ebd0b12392401082451dee078410a85231bcd002e01a9058800b00047888f150d820fec78585e306be39ec70f80350349000600a8005003235d46bb800b1bce01040008ea503a6026c6b587eb0a1e03e46c64001800a002c6f380010032082c0f08ebd04322762005c00b1d4a0014105802f1d79002e00a800b000a1a0c00c81cf0fd617c405340159c3e002c7828001000a1a0c00c8e49013a10b40198ea5002a379c027824d01cd00560be804103a60052005c005041600040028ebd0016077c0f081e3039e3b746f38f0b1d4a005c028821922ca205c40c87cb111200a40188eff0b6a0ee4305802d01a20c7472e40318002001402485d710ba08c4016810d1cb900a60028ebd001607846f381cf1d4a08640009165102200a40f181df0c6a0fec70f809f03f200c401080911c9100c675e82190002459440a883d1dba001477b82ff050a09a41338f131cba034409582d4805f0004312809f1c3d00060178e49000a387c1058ebd006203ac41187d7013a10b40578001049900c60188f04805f00bc6f381b90032015c1408ea503823b741b0806280af00bc6f3800500323c2c0e681c51d4a181c27e82611d7a3bdc18782ff043a27da017c1b9000a00646ba8d7700ca387c002802f037200641058ebd013e3c140208d3700ae024c752843710461f5c0a081c31e160f5477f803700c100be70f81b9000a00646ba8d7704163af404f802f00cb1fac07c8f56805f00140dc801904163af402b804101260f3c77f83db1e160eac75281c3086e09bc3cc881f1e26028472e4005805e0014018c1b90017019c03b40059c3e00bc0188e7b0032001478586d30502067c752800b102220148a8400b9dba00c40058e7a800b00146f38e7b087e200c3df8213000a379c01880651d4a148c111819a80cb029400c9154800b00bc1838031005e019c03280051e1501963698350800b39ec2db803100ce00640c48803048a0764752800501a63af2031c2ef048900be109802f1bce034c018404587560ecc3ba8efe805f00c473d806b005e018c14080451d4a3b7408e81871cf600c440187bf0017002c0cd40639e0a1a0c78587b50b6e018a022c01905de067a018ce491cf6387c1098031008a01946f380670da6006412282c703723a948b3830d1021019602286d3003207ac0338244808b006402281b900e501160228eff1e1639ec0328de7009e0ee41414065803201940ec807380ce01ca03bc01900e73df478a40659cf63c2c70f80351d4a0a648b340459e16006402280651bce0f3c0f3813480cf0d9478a40659c3e075473d40459cf63c2c2db8e1f006a3b740e480451bce013c0338e5d00e601dc1d580650eea3c4a039ce7b1dba072470f8035028a1f1a033c1c9006a04ac039905880cb3b7401a809d0b32202c3eb8f150ca6022a02ac3ab0ee9011673d801900860f3c6b786b51d4900c60c08e491c3e027434180191e0a10b40188de7008a3c2c3da808d1dfe010c02a8edd0392019475281d9002b00544ef4055808600646ba8d7703ce04dc00a89df037e3a9425683d31ad501160188de71c92387c782842d006a027408b8ea500aa019411281bb018a3b743ee87d1008a3bfc030c401016101161ea80788063)) (q (ReplayFast.packedGroup 6 0xc5a090c2ad0105045641881a1033d040e0be81088203150c43e40f595ae0c6456440f381a60344384849a81db0f6406940e595ae294c0d5813481b30f8c02840d781b2002a060c4052102376a043c0d7001502060ca8f2680f305bc005402387c20394028402187720142005c00b0ada01e2005c021149e002c01185531495008600580230ed2055403c816b138a008427f808108560f647de81570afe108c077824f0dca0dcc52284ab11023d9c3e188d51155020603c872b0ada03ca03cc0ed00160ebc011403da102014201ac0ef0dca021a011c9d70046292c1828023142606b44e2803d141a0084525800b020629147a7888d1122033c431881b098e002c0818a4505ca14445258561020212ec3858715006a106c2fa8051027628da01ec021149624040058fb702a2033c527888d1e9e29142fc805c804700840b589c513ae044c5098023141a0b0469d402382d62714010800b0e3641ac527400b80462834010803d058229444eb883f142605540118127022a002c3728079148a152c02087ef149603bc83e40798972083c52788330939002e01e8127001634b4076403d8046008452889c5007a01e450689d7023605441988a4f020212e40378a45146e13b47a790e911ae223428f814b029a033c8d280810dca112c4f4868d1405020625c8a4511fe240c17181fb100e1694526837306f2014407a84730fc628fc06087a680f327140b58a4a807b27140b58a4b138a008c0108a0d13ae284c0a88297149e0704522400b804628340108a5100160c640208a4b0aaa284c160811308f606c2005ca45024e008c010803d00f20b04606800b01d901e603c8021170a0f340058a4a807b01e4279811314a2152c010914f06a6052428f884d103a1de4328803d202203bc7de8a36807b008c01e802080f3008c0108331055500f61608a0c80470084528802300f200f41ad89d6807b008c01e800b1426110c0bd405b85ba09ec20c871500b60dcc37c84a70c2203bc1d8825504f1016e2b8842303161084082839706fe14cc886403d94a204b425c8a450a961b94010802300f2155448089d7007a016c509825102aa152c38681230dca3f0404080ef04e6066415783170426203c3ad864b11cd016e8ae8098807b04b401189d7120201e425c8a4509e61c3416e81230dca008400590570a1615542b4872514a228dc27b865114260554128808103320c5c14f85350eb60ae43bd812501de0dc2011c12d01da008452884b900b604045228a4b007a008c18c8a12807b0084528812d097229147a7888f103a016c37288db1425008e090887b001a0b94288872504d615e415291430896008c12d803c825b04b44e2816b05bd04b60108a51149e049c16780ed0ada070c0968fc101e504b6010812d14a107263ae86eb05c507160698010838703bc08682d283831c3c15a41bf91c641920ddc11309f20b2c1a641b9873a0142096c9d7149e05ac4e2856d19da003c5088113059e13fc4fb8ff9231e06e428f884d025a29120dcc2cf001e044c6768a1113ee445c10741b1a10a365c0778f77148900d6080803502bd06b609380ec83533a1c15f8e2c834f3bb40dd8eac803b007413b41a5803a08f202ec01d00b9068600e8658833f007467a419d803a0cd20cdc01d047d065600e896e831f007426f4189803a1ee20c3c01d0c25003600e800c8303007459c417b803a09120bcc01d189d05de00e8c4a82e7007462c4171803a314a0b2c01d18c5054e00e8a94829f007462d4147803a317a0a2c01d18ad04e600e8c66826f00746304135803a2b2a099c01d1679047600e8b3e822f007454d40fd803a2a7207cc01d152d03de00e8a9e81d7007453340e7803a2cb2070c01d0f3d034e00e87a081a300743d140c5803a25ca05cc01d178102d600e8bb8816700745dd40b1803a2bba053c01d15d9029600e8ae48147007457540a1803a2bc204dc01d15e5025e00e82f2812700746384091803a3192047c01d183d023600e86e88117007418b831504ba0d1a043c18f05b209f2041c3e100a100d6080838d02f60dbc043803504e901ee19980c308b21a242198165011e133c263851d064901ce1f78069a1820142002c0050acd019600e8bbe80c7180c2fe817680c31a2422a860f04ae22f4289886b085d0146028808d191101460328051184e2bdc0a7807323423f4c04c8c8f019e22347a78d5b190a107463e4051811a0144645807300c2018c64640519456020c5158af700a2059c552405180e601445fe804186620102032c0651549014600e807300a2323c0458c7d011a322457b81431126230407f8c8d08be194434f87a100f6309c35885f52052365c034408b811a322403d8c2700de2bda028ca2b02de01ec6138a2b15ee01cc6448051008a323203dcaf7145601cc0468c89065a022c6478167154a0adc22f845900f631f2046c16f1455022e57b8073065a28ac0b38aa510aa020e0b78c8880031944000407f865a0ada03dc439190101e60b7816b138901de279854b01f501ce00e8c4680cf0f6420f406380c6322425c806700b601a66478c8500d22a9202dc10100b501a60398b45059601a2039c54709da15cc4478f6701f501a600e854709da15cc44c8853067a0d52033cc8900ca2ff457b833100822a92032c1671455018e03085610e5e3232030cc8900a6) (ReplayFast.packedGroup 6 0xb2c811406f800e01bc07281710302053c07c819d014e02cc0b780c309e625946d881c71c79039608080a3016a1d840a9406f8272040409b401980de0394043801881cb07842af806f07de1084005818c80df078434c40059656039408d806f163e06040028b4c81930e94064844482ff002c1fe821282eb32bc582813703762ada0b4c04701ad04ae2af84130469049e6cb80068247034c7c980d0811f0c3c04740ab8b9e02aa000c3190001047606981151d050416154823881cb039456940ab8932443c08c4049819e2b6408e809914dd009e7418e251c9e3c8c0ea8df08017002c055800b1bb6175c0248013032e0304233886d021a09a48428079000e07841058fa30209002e03c82110016001c0f0820b01c605840ad8fbd04e6099c0ab813d01a6009a082c13d004d03c61c080e08017002c0aa820b0119002e078800b04220582078c53d0092175c10781dc81cf06bc00340df81be020a02dc08301be008c09084cd00b5037e0cf8194811f001c013c301011e009a06bc10d03b9023e04782c481ab06f41df40ad8be60404014408f85f20bdc75c408582d20142036c5e306b1019e03385390875016e17c800680b306240bf8050807307840124027861e001e047800715d100260dc81c303a1001e03c8009186a001c7a7889910a6464a004c21b1865001e10c80070596023a003c1e30346085403c8c351e9e223c7b3805b165e009c00384970b4a0dcc01c8085001100e607180828013016c59781a300f230d410a80070b4a3d3c44988c10bea06c401280090e162cd432886b08013068c03c8c35042a039c5648007100e03bc02d8b2f0b4a06c4012803900b1001e02d8b2f000e08640d18215126a07e45958079186a13cc37287150bea021400480ef02ba42e40cc81b1035600940fe8651166a12ec1b34009834607e4595872500f230d402d8b2f000e1b9438a808509720b7420c873b0bea1d4c10c821501ce3d3c4488fcf10c62b2449b893300b2035c3678025001200e60e18038801342e41ba8009078501660d181f916560b7413c824700f230d402d8b2f000e1c5404284b9004e106439d8215043201b485c837500b1021622d845f0362009202cc0591ba901b60d181f91656009c16e800708321c5402d8079186a12e456480e703da06c40dc806c807300e4598402780b62cbc00382190346085449a81f916561c9403c8c351e9e223c7b3854305ba048c0068ac9024e01ac06f80d501d203bc188864f023204140bf80850dca1c5420c809506e2009c0d582870159021624b85a506e602141b88027015a07fc1b181ab03a5016e0038219034608540fc8b2b00f230d47a7888f1ece150c27980f10abe12e4006805a81e301e40738c351592079c0f5806d9662009401cc07b1635001e0718006801301b40958e171c86090c04e80f10fa5001e01c80dd034602a410c821503f22cac03c8c351e9e223c7b382dd00122cbc85c8375049202ac003805982563ba2004c03901ba068c0548219042a07e45958079186a3d3c4478f670a8613cc16e91cd02ea1b94077800902020ee41b98059084646ac0124039834602a403c8c3508b6118422a8b2f004a00e45984175a39a06dc372817504f9086e25c81a283f301e40fc808e8403149c7f441a3834608020e7c0dd00a1068e61c805315d1043e038849508c2180c44888631f9e0f040d1404b821e23ac7f281cf009508660b38a90842f06e40e1844880b7016c37291cc842b12e459941f982ce30d40fc8a9083a705a40e9420983721122100c079186907e60208ae883eb02a40dc805083db014439d81d0839706e4222400b8396002a0e1c1c300150216042800a83d7120c00541e788de002a071c0e30015037e06f800a83c708bc00540c98192002a06ac0d50015078611b800a80670c9c019405f8656017a03ac02b00e903d607a8134822f210c04140f9822e03e2045c76b01150406276810083af15140eb41df87560e3a0eec3ab0729076e1d5839083b30eac316405187ca01420e9c3dd00a107461ef8050839f0e2402841cd870601420e5c47f00a1070e23a805083830f440284085810a01420d8c61d00a106b61c280508357184402841998c3201420cbc50300a106261d0805082d30e7c02840a98a1a0142012d057004a32f40548b0f01fe331a012c0a9004a05a465e40a9961e35cc65e8167158202a40208c0c8153059c56084b9197a00940548189032e32cc42a8c2e832f32f40b38ac11ae63d3c054888d019e026461b40a985ba32f40b38ac109f212e401280d300de09441848519111e3d9c0d586e105420b7412881ad04f21c3409190850152065c0cc41ad84e60b420d5c4b9196900966b98b0f0ac2009456081ab0362303416081ad17b500c61608331006106c60d58025158215845878bdb035a0b3c0cd8cc6835b0ccc01883cc83572c3c1e68025158230dc04c80cf111a01747a78cb483370bc40cd417d82fa37fa0d3c22105ce072c11d402f805e0cba0b3c16700150496092837081bb037400541a1834e3a1a0cfc83707660eec6e741959d923b1c1da8dd2831700841008da682fb3cdc1dc8f2c8043389c6d28e2d07c200820bdc25f159a014c5a4416f997a05c434480b2822f2af418c8a8e816302c445d811682d70dec1c0825882a3179c2f1844882930b741de412d82aa))) (q (q (ReplayFast.packedGroup 6 0x62404440338e1a1c3c37f826504de0b7417687450e8e09c400687490232037401980cb011d00ce08f864f0066021c03c80e3004e36341a481a7021202140ef806907fe02e208cc271023102e60ba816e80d305f4041402d86ea1bda00dc01b033206ac01640398b9e02e40e880688033006401c406d80da00e2055c1230071022604480388007000c0554001800200e2018c0310071004e0018012802f005c01c410f821e00e20edc00303b5077e00181de827b04f401c40c180060302079c0f3007107260e4803882f7000c0bd4215a19200e209bc1370071017e02f8038809b013401c420f800646520a1c1430071017602e8038823f00e4001811e84170b8c01c420580060a22101c003068107fe12b80388203040401c41fd854e00e20fdc00304bd07e6001877681fb03f401c40f98072000c07c41f7881a00e20f8c559007103c6078803883db081401c41eb80061272075c0eb0071039601c800301c9037e06f803883cf000c6b8401f8072000c00f41e5800646ea0f0d1c3007107768cd803881ab00e400180d481a7034c01c41d99a8e00e205cc0b9007102b600180ad0071028601c8003014102060018081007101ce00180730071075627d803880df01bc01c41d3a07600e20e8c039000645120e6c003221d071e00183f8838b0f5c01c406380c600e20dec0030eb106de3438038836b180401c41b1800630020d7c651007106b6001828b007106960018afc82f3000c0bc41a380062a9a0cfc003193506760018c968337000c57c419580062ffa0c8c4530071063622e803883171a9401c418988be00e20c3c0031921060e3568038830337d401c417f8c0600e20bbc5fd007105d6230803882e3000c64f416f80062d1a0b5c003169505a60018a5682c71a2401c41618d5e00e2012c0250071008e011803882bf1ac401c415b80062e9a0acc0031795055e0018adc803743dc37e81ab003505560018bcc827f016404640a7827e029a0a7c33b0ce104fe001813f02ed052603c8fba828b29740298ac2827f003c048413380062aaa002c0050265006634f801880db1a7c03641238d3e048a018c69f06b1001e0188006827b1a7c0ec41398292001a096c12d000d03ce34f80f3000d03d617a80f4808b011400341378d3e04fa03bc077000d022e0458006809b1a7c026412f834a001a095c5b9000d017634f805c823f1a7c6e5411d8306001a08ac2f50229046e0cd800682130ba400341018d3e0ac207ec69f023d0336066800681f703ec00340f98d3e18ba078c69f032103b624d800681d71a7c0b140e58d3e10a206fc69f030d035e2d98006803f1a7c00f408d811a001a06ac69f0b3d034e34f859c81a33fd400340b98d3e10c2056c0070d3e19e2050c69f1905020634f8b5480e71a7c4e7406f8d3e3fea031c69f095d01863b4800680b70c54003405982aa001a02ac303000d00a61288006804b1a7c06940238d3e034200ec2f50279006688683588007038c0014005826a060442a80ea80070784012855f00320164001842502c240d4211820100aa059c03c80dd02ae00140f1801d0112115c2308aad194a07c45a6401d8abe000c212842303c201e40b08059040201540ab80d2800b157c00184250402108c02380590b92035a001c0590032078401283fb0c96100c00285f5042201e404380dd051e078c10683590bd21c1400e80291c66396c7048e951d9a3ad400181bd052100760f0807901d900161ec864b00b2078401280dd00c214e420a83ef0046059c03c81e3041a016c1938005003a115c23080e502e10016030841501ba078410680df0a7208440f1820101de01e40b383ef07b2016400c802507f60bd40968251000a180c0c58003013e1f3c5c581f70b0a18d46658e8e80c3100c02c801903c200942af842102ce01e4043828f03c6002c106816907b2192c1fd8fc1000e0454030845708c22ab40b88aff01ca080a030c01d1e063aec73b80631c3900760038061063200740b880a7046602ca00ec547025e0072030c00700c2039424a84f503fa223430180cf01ea2d8c5364061817204e40a280610265016602c81ad08461714033c0dd0105016603c81e10abe01bc21280a100b2019c17880d080b301bc0ad816100f2157c2128423039a080407780a10a62021c1b983f107e614b4299801900e6078408480590102082c0568e331cb63a541498f4480b33e8c07880a902d606ac02c40a182fe108a037c07903c2157c1fd83d900de1084299852d01ba078c108808302b202840698115027a3c7c08e8eab01aa37c2050c55f00f201bc210853b041a15c4046406f8abe078400c807307b207340378155010e03740af837307f604ac0f1800b041a034c07780810ed602b47198f3b1cb6382474a804f036a07940de8f411a463ad2040c155011901be06e808702ce001c0e683d9003201cc0f0802500de03bc08a808101f203f40508139028a116415b40f986e607840f1800b038a039407c8f4f03f62264372885304a60d5207cc17516a502060b38007039a0f64325875f01f2020446e84c309da13e452c87ff02a5020600c8115000e01cc0f08319004a034c09e808081f3001c1ec807b06323eea03dc1e1038901be0e6837307b207840f1800b038a001c012806f063203940808bd1194201ec58240e5800e0c645ac80f91612) (ReplayFast.packedGroup 6 0x9c00e85c9010e072c100810d0399009e00e85c9010e078c009401d800e0074013818d01ba021c6ff80691caa38bc79b809d0016064c74540278002001c06e808306e606e4028819703ea01e400e8833010e072c10080ef004e083c1028cb70312342a00ec01d00f203740fa8022803b001c001818d00f2008c01281e302ce0374043802f002a0074020807f02362caa00ec0031eb600b400e811b01950056003818d02fe0052017c0070002000c0c68d2f005a0074537817f1e0638b46fb8e53048600ec3ea402d800e06347908e23024239340bb817f01820b0c740401580e237da009c1510061004626b8540800301e4000876f00f500063b78025000600443b78001035a18e418c80d50102042409f4011800e000c008827f063206bc71880e3010e03740e983ff1cb2381c3a7800b04863c9474982130fa60edc02a882f0b0e092c76c4001800e004400081af01e2004c7a28003000e00040098319002a172c2e38138802b001c0d78f3f031600b2009c5c50b9a036a008c00700060c640d7876f019607cc79280d5010201640668e250b5e1744741820d1996027c761400380f23eec0b38007031215140018d2901ee22ec04d400f8286001a006c00701860752001c0030291002607180668007001c008864b0ada06240178009001e000c668816521d6224c4608013001a17d40af400d804a00bc05480dd0019004e00480d08007001c00780090022192c2b6818900b20dcc071800302ca43ac068888f0072219c0eb81728007038c2e78003005e156c7c980ab1b1e0392007c007001206242b680590026038c6c9800e8027001c2a2856d0e32223c43380090022192c0c4802f19a2059485c81f701a20dd40128f0108160fb418d835d114d0026003801100b200bc077815d0066050c2b5888f1ece002421381650a0a462407c810b00261a4a004c007013603bc2b6854502ce03dc074806b00660314008802f0152070c0048015007100ce00381730136050c446886b03b234a2008c0330ada0094008401b800e06242a280a90372085c028868300350046003818901ba0044071808703a637fc7178e5506420d741214033823a00be00380931066026a014c3e70e0e08e200dc5f503f9005605480d100b215840fa80090356066400d8743039a0d9c079820d0115003e00581df006616542e485cf0ba6193c109823900c60094044400d81b21494002836a800f05e403c819f001a05c40d28029000e01fc04c8175019e00f44468f4f0339001e2b08007036201140f5400d834a0054014817900f2003c093819d09e6044c01782cb006e05645d5800d231e081c09880ef1096061c0388201019e070c06380bb039500de0148179005e0b2c00a800f024e0674279811300820d34199815a805f00540bc80790052078c595804102dd00560bc8029001e049c0ce801502aa02f4199888f03763d9c03b816a8053059c099401580f2067a007c01502f2059c0148079033602f444c8853001d00a60b4801582ce05e41ad8179090a01e40d1400f9026055a006c17902b2041c0ca40018ede06bc0708001002a003476f8ef50632386c093807308320794775840101c63bba006c00f002a00340b381f90596078c5ab400f802a0034167800f02ce296a00ac0a7001b00340f6800d03121534014816701620192006c00d10660054049402d81c63ce200ac01500522f7200ac029001a050c4478f670a9a00540168c0f02ce049c562833719720b2c07d8b5c805b06bc0c48143112623040c181b702be0ccc44c8853111e2074433888d019e1534820814f0d1a147428f814d029602fc205840f0ee60da401b85bf015e1f4c45288cb0f5e182c2c8802c805303fc006cae3162600043b780e1001a06240d7854d09b2224c460802903c604d2014c1b502bd00362a6818909b2224c46081af042a07840af81b5001a0b3c00fc16714bd003677781e303862b3a000c54d035e0af400680010406062407f84d91132224c42988c102be06d41aa8ad905b200ba000c203001a1dbc00082bd16260056199803e801b06bc3b780e1003e029c0c4800d000a0af404981650a9a062426c88911116072437784f11e321c7c00a8edb00a600a4052400d8ede016400680050932132c2ad80e3015a3ce200fc76f000a153400f8047014e0624026804b028e0ad4058404b8ede007c023804d014e0624002854d0096028c45d816702a50136053875f009a1bbc105404d8a9a02440c481670161011e3b7801f000a011c02686ef00c901363b78005003e019405a804b8a9a0af4436855b021a065c0c680a709b2071444840478ebe15340d7877311d23e6c05981891b2a43ac26c84eb10da051a00fc2bd00be00060128047063200040f6801f06520d2477c401f804a0b7416c801f1e1e2d6c0da8cc0808f2f640c48167024e012c02382bd03e606fa025c2dd15c603fc5ee404794aa29dc53c917d045a29f41768a60807f06242604033808e076a013c047007e020a002c0050b8e00cc0f4813d00de034c0c080eb032e12642ad85e50bce0444006804b09d2059c0928096800b078c03c803302ce025c06e804d01c209bc0438085022a009c14d81a703f605ec00280f503120adc2428144810b00cc070826f01ba09c43278201010e038c132812b025a049c0c78101023e069c05b81fb02f6)) (q (ReplayFast.packedGroup 5 0x160b38079157d000603c80e300160054004800b000a005c000803e801700343258011003201e4002802f02ce0084071800b042607bc00d839b02c6030c114401b8012006c013805100390086006864b00f2038c0128040803700240f18028801b004400680210027038c004401180f2001400981670036000c0f18010800b01e4029803101c6021c06e80251c5e39546ff802b009e090c3e98f970f92012477780051e7a08ac74580a100160102018c02d0062009a029c1c30011000e087800280a306ec001404d837e000a025c07f0005012603a8002800f001c0b68002808f07cc001404586ae000a021c07d000d000600081f080830ffc003403f8252001a01ec5a5000d00ee69d8002807342e400340378596000a019c2c1000500c60c88006805f0634003402d8312001a014c001169d009e0008ca480430004655401d80022aba00dc00114b900661998002802f00045e7401580022f5a009c001161100460008ad68013021c0038001002201e400e80091612062410b868302ce03740a18a5d1126078c27c88c115ae006c0ee8b108013002400881b90026073c0cb8087039608040de81e700ad004e04380128013021c00880090027078c00880fd042d00460038001031a00740088683002617d40f1806d0b8a01e40b088c51f36155c584802d21ed004e0f18011003a004c0648d05002e084400a8007031a03740c24017800e004400e8013019234140c6801502fe3ccc71684071e52002c0c281a10086050404a40158002001c00e8ad70022004c2b5807902ce021c56984450aae135c446804901cd004e00080070d0606340e38013002a2b5c02b820101ba06f4139811700421e1416d809d03520b0c41a4015800e06340bf8f331c5a01e40b380dd081200540ff8a5a8027001c0c6864b00f2059c06e8183118a3e6c2ab8ad3002a296a008c007031a00742b58011010e112422383a507460fa41fb80130c9608440f182010366006406e80ef030a12f448e837715a1004e043844707ea0fdc22483a3074a007400981e30002001c29c81b3040201e406e80ef0206005c56b891d15a6041485c8ad08027021c22385390a4e11241cc84d103c6000400385f5003a004c09e82e100f200a45848b050aae219409d401989ca13442e28018803b007401385c503c600bc0438012805f00740138b89005d009e03c801d004e00c4012802d8bc604dc0164031804e007403c8087088e149c29c80de805f021c104402d8472078c2084027800e0074013818d010e085c0e5820117120ffc2e481c1037a21b40e64027800e38bc0138f2d07fe08441068e8b1d96170c04f8cca804f) (ReplayFast.packedGroup 3 0xf200040028b0b000e0032000c0010006018402c80d1025e032c076820d00b50016002802d0012000c023804c801300140018033006e078c59540038012002c0038003001b078c5ad4007800a044c003400b9616000e002800b005a0024025800d00a6000c01c803d006a2b62006c0050016003c44c8853111e00b4004804b1602078c56c8045001a0bf417d8042801b001401680370099002e002802d0012012c583805d0001002600080090236008a004c00101ae0164030820d0119001e01b803a800b007c0b38a7f002600140b380071561))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28051 : (runProg 6 (evenMask 217) (s28051,get4 s28051 0) p28051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h79 h80 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1089 u87 87),(R (R Z4824 u8 8) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1956,(R (R Z5686 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2646,Z6874,Z2646,Z2646⟩⟩,⟨⟨Z174,Z3715,Z174,Z174⟩,⟨Z1361,Z4991,Z1361,Z1361⟩,⟨Z2089,(R (R Z5801 u63 63) u127 127),Z2089,Z2089⟩,⟨Z2786,Z7462,Z2786,Z2786⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1477,(R (R (R Z5297 u63 63) u79 79) u127 127),Z1477,Z1477⟩,⟨(R u107 Z2269 107),(R Z6072 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2978,(R (R Z7781 u64 64) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4608,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5479 u22 22),Z1756,Z1756⟩,⟨Z2482,Z6608,Z2482,Z2482⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R Z4868 u8 8),Z1165,Z1165⟩,⟨(R Z1991 u70 70),Z5718,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2673,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1394,Z5023,Z1394,Z1394⟩,⟨Z2155,Z5841,Z2155,Z2155⟩,⟨Z2841,(R Z7533 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4200 u79 79) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1543 u14 14) u22 22),(R (R (R Z5339 u63 63) u87 87) u127 127),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u45 Z2312 45),Z6160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3028 107),Z7803,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z958,(R (R Z4692 u63 63) u127 127),Z958,Z958⟩,⟨(R u107 Z1819 107),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),(R Z6717 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R Z1250 u87 87) 88),(R Z4889 u8 8),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2041,Z5756,Z2041,Z2041⟩,⟨(R u113 Z2719 113),Z7129,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z318,Z3829,Z318,Z318⟩,⟨Z1419,(R (R Z5053 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R (R Z5867 u63 63) u127 127),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2875 88),Z7608,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u80 Z608 80),(R (R (R Z4368 u22 22) u63 63) u127 127),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5385,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2329,Z6372,Z2329,Z2329⟩,⟨Z3087,(R Z7847 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z997,(R Z4746 u8 8),Z997,Z997⟩,⟨Z1862,(R Z5549 u87 87),Z1862,Z1862⟩,⟨(R u49 Z2531 49),(R Z6792 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1335 90),(R Z4938 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2066,Z5777,Z2066,Z2066⟩,⟨Z2768,(R Z7286 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u88 Z398 88),Z3868,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1447,(R (R Z5233 u79 79) u87 87),Z1447,Z1447⟩,⟨(R u107 Z2237 107),Z6007,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2937 113),Z7742,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4556,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 (R u80 Z1668 80) 88),(R (R Z5422 u22 22) u87 87),(R u88 (R u80 Z1668 80) 88),(R u88 (R u80 Z1668 80) 88)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6552,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u45 Z3124 45)⟩,⟨⟨(R u88 Z1027 88),(R Z4794 u8 8),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1886,Z5653,Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z6849 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1094 u87 87),(R Z4844 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1963,(R (R Z5701 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2651,(R Z6882 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1369,Z5000,Z1369,Z1369⟩,⟨Z2094,(R (R Z5810 u63 63) u127 127),Z2094,Z2094⟩,⟨Z2797,Z7475,Z2797,Z2797⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4080,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1506,(R Z5305 u79 79),Z1506,Z1506⟩,⟨(R u107 Z2273 107),(R Z6088 u70 70),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,(R (R Z7786 u64 64) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4624,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1772,(R Z5485 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2495 49),Z6624,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨Z35,Z3543,Z35,Z35⟩,⟨(R Z1172 u24 24),(R Z4874 u8 8),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1995 u70 70),(R (R Z5731 u63 63) u127 127),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2677,(R Z7017 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1399,Z5034,Z1399,Z1399⟩,⟨Z2178,(R (R Z5851 u63 63) u127 127),Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R (R Z7538 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z567,(R Z4224 u79 79),Z567,Z567⟩,⟨Z1573,Z5360,Z1573,Z1573⟩,⟨(R u109 Z2316 109),(R Z6232 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3045 107),Z7818,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z970,(R (R Z4705 u63 63) u127 127),Z970,Z970⟩,⟨Z1833,(R Z5526 u87 87),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z6733,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1275 u26 26),(R Z4895 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2047,Z5762,Z2047,Z2047⟩,⟨Z2731,(R Z7141 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z333,Z3843,Z333,Z333⟩,⟨Z1423,(R Z5197 u79 79),Z1423,Z1423⟩,⟨(R u43 Z2224 43),(R (R Z5871 u63 63) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,Z7618,Z2880,Z2880⟩⟩,⟨⟨Z618,(R Z4400 u87 87),Z618,Z618⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5394,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3094⟩,⟨⟨Z1004,(R (R Z4772 u8 8) u79 79),Z1004,Z1004⟩,⟨Z1869,(R Z5559 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2551 113),Z6802,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3353⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R u90 Z1342 90),Z4944,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2076,(R (R Z5782 u63 63) u127 127),Z2076,Z2076⟩,⟨Z2772,Z7407,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1452 90),(R (R (R Z5267 u63 63) u79 79) u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2241 107),Z6020,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2949,Z7748,Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4574,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5443 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u88 Z1033 88),(R (R (R Z4798 u8 8) u63 63) u127 127),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1890,Z5661,Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1134 88),(R Z4851 u8 8),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1969,(R (R Z5707 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2662,(R Z6949 u70 70),Z2662,Z2662⟩⟩,⟨⟨Z189,Z3760,Z189,Z189⟩,⟨Z1385,(R (R Z5011 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2099,Z5818,Z2099,Z2099⟩,⟨Z2816,(R Z7482 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,⟨(R Z1514 u94 94),(R Z5310 u79 79),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2278 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2989,(R Z7791 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z922,(R (R Z4648 u63 63) u127 127),Z922,Z922⟩,⟨Z1779,(R Z5494 u22 22),Z1779,Z1779⟩,⟨(R u49 Z2503 49),Z6676,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1240 88),(R Z4879 u8 8),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2018,Z5741,Z2018,Z2018⟩,⟨(R u49 Z2682 49),(R (R Z7033 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3813,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1404,(R (R Z5041 u63 63) u127 127),Z1404,Z1404⟩,⟨Z2197,(R (R Z5856 u63 63) u127 127),Z2197,Z2197⟩,⟨(R (R Z2866 u24 24) u64 64),Z7558,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4252 u63 63) u79 79) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1578,Z5366,Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R Z6316 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,(R Z7829 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z984 u87 87),Z4716,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1847,(R Z5533 u87 87),Z1847,Z1847⟩,⟨(R u49 Z2523 49),Z6745,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1281 90),(R (R (R Z4903 u8 8) u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2051,Z5768,Z2051,Z2051⟩,⟨Z2748,Z7152,Z2748,Z2748⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3854,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1433,(R Z5202 u79 79),Z1433,Z1433⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2884 88),(R (R Z7704 u64 64) u94 94),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4509 u63 63) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5402 u63 63) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6446 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3100⟩,⟨⟨Z1017,(R (R Z4779 u8 8) u79 79),Z1017,Z1017⟩,⟨Z1877,(R Z5575 u87 87),Z1877,Z1877⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3373⟩⟩,⟨⟨⟨Z161,Z3686,Z161,Z161⟩,⟨(R u90 Z1349 90),(R Z4954 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2080,(R (R Z5787 u63 63) u127 127),Z2080,Z2080⟩,⟨Z2777,(R Z7444 u94 94),Z2777,Z2777⟩⟩,⟨⟨Z463,(R (R Z3984 u8 8) u79 79),Z463,Z463⟩,⟨Z1459,(R Z5275 u79 79),Z1459,Z1459⟩,⟨(R u43 Z2245 43),(R Z6036 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2960,Z7759,Z2960,Z2960⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4585 u63 63) u127 127),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5450 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6580 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3176⟩,⟨⟨(R Z1063 u22 22),(R (R Z4811 u8 8) u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 Z1924 109),Z5666,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z6862 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R Z4864 u8 8),Z1161,Z1161⟩,⟨Z1981,Z5712,Z1981,Z1981⟩,⟨Z2668,(R Z6996 u70 70),Z2668,Z2668⟩⟩,⟨⟨Z193,Z3764,Z193,Z193⟩,⟨Z1390,Z5017,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5830,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2837 u87 87) u127 127),Z7525,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4119 u63 63) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1523,(R (R (R Z5326 u22 22) u63 63) u127 127),Z1523,Z1523⟩,⟨(R u45 Z2306 45),Z6132,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R (R Z7796 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z927 90),Z4680,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1784,(R Z5499 u22 22),Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R Z6706 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1245 88),(R Z4884 u8 8),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2029,(R (R Z5751 u63 63) u127 127),Z2029,Z2029⟩,⟨(R u113 Z2712 113),Z7077,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3823,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1410,(R (R Z5046 u63 63) u127 127),Z1410,Z1410⟩,⟨Z2204,(R (R Z5861 u63 63) u127 127),Z2204,Z2204⟩,⟨Z2871,(R Z7587 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z602 80),Z4300,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1586,Z5377,Z1586,Z1586⟩,⟨(R u109 Z2325 109),Z6340,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),(R Z7839 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z989,(R (R Z4732 u63 63) u127 127),Z989,Z989⟩,⟨Z1853,(R Z5545 u87 87),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1287 90),(R Z4931 u79 79),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2057,(R (R Z5773 u63 63) u127 127),Z2057,Z2057⟩,⟨(R Z2759 u22 22),(R Z7169 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 Z388 80),Z3861,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u90 Z1441 90),(R (R (R Z5207 u63 63) u79 79) u127 127),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2233 107),(R Z5996 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R Z7729 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),Z4516,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u88 Z1656 88),Z5410,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 Z2361 109),(R Z6532 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3104⟩,⟨⟨(R u88 Z1021 88),(R (R Z4785 u8 8) u87 87),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1881,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1881,Z1881⟩,⟨Z2575,Z6842,Z2575,Z2575⟩,Z3380⟩⟩,⟨⟨⟨Z165,Z3708,Z165,Z165⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4973 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2085,Z5792,Z2085,Z2085⟩,⟨Z2781,(R Z7456 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4032 u8 8),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1468,(R Z5287 u79 79),Z1468,Z1468⟩,⟨(R u43 Z2249 43),(R Z6060 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2971 u26 26),(R (R Z7775 u64 64) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1749,Z1749⟩,⟨(R u80 Z2476 80),(R Z6592 u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1068,(R (R Z4816 u8 8) u87 87),Z1068,Z1068⟩,⟨Z1939,(R (R Z5671 u63 63) u127 127),Z1939,Z1939⟩,⟨Z2636,Z6870,Z2636,Z2636⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1090 u87 87),(R (R (R (R Z4825 u8 8) u63 63) u87 87) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1959,(R (R Z5692 u63 63) u127 127),Z1959,Z1959⟩,⟨Z2647,Z6875,Z2647,Z2647⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨Z2091,Z5802,Z2091,Z2091⟩,⟨Z2787,(R Z7467 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z498 78),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1503,(R Z5300 u79 79),Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6076 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2979 90),(R Z7782 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4612,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R (R (R Z5480 u22 22) u63 63) u127 127),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z6612,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1166,(R Z4869 u8 8),Z1166,Z1166⟩,⟨(R Z1992 u70 70),Z5720,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2674,(R Z7010 u70 70),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1395,Z5024,Z1395,Z1395⟩,⟨Z2175,(R (R Z5842 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2843,(R Z7534 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z554 107),(R Z4212 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5352,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2313 109),(R Z6168 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3033 107),(R Z7811 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z959,Z4696,Z959,Z959⟩,⟨(R u107 Z1827 107),(R Z5521 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),(R Z6721 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z4892 u8 8),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2043,Z5757,Z2043,Z2043⟩,⟨(R u113 Z2720 113),Z7130,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨Z1420,Z5054,Z1420,Z1420⟩,⟨(R u43 Z2214 43),(R (R Z5868 u63 63) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2876 88),(R Z7611 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4380 u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1621 u79 79) u127 127),Z5386,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u45 Z2330 45),Z6392,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3089,(R Z7848 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z998,(R Z4748 u8 8),Z998,Z998⟩,⟨Z1863,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1863,Z1863⟩,⟨(R u49 Z2532 49),(R Z6797 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1336 90),Z4940,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2071 u8 8),(R (R Z5778 u63 63) u127 127),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2769,(R Z7402 u94 94),Z2769,Z2769⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3874,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1448,(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127),Z1448,Z1448⟩,⟨(R u107 Z2238 107),Z6008,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2942,Z7744,Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),Z4566,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 Z1669 88),(R (R Z5424 u22 22) u87 87),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6556,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u88 Z1028 88),(R Z4795 u8 8),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1887,Z5654,Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R Z6850 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 Z1122 88),(R Z4847 u8 8),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1964,Z5703,Z1964,Z1964⟩,⟨Z2652,(R Z6883 u64 64),Z2652,Z2652⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1371,(R (R Z5001 u63 63) u127 127),Z1371,Z1371⟩,⟨Z2096,(R (R Z5813 u63 63) u127 127),Z2096,Z2096⟩,⟨(R Z2808 u63 63),(R Z7478 u64 64),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R u78 Z503 78),Z4088,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1507,(R (R (R Z5306 u63 63) u79 79) u127 127),Z1507,Z1507⟩,⟨(R u107 Z2274 107),(R Z6092 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2985 90),(R Z7787 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z906 u22 22),Z4632,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1774,(R Z5486 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z6628 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1996,Z5734,Z1996,Z1996⟩,⟨Z2679,(R (R Z7021 u64 64) u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,(R (R Z5035 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2179,(R (R Z5852 u63 63) u127 127),Z2179,Z2179⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7545 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z579,(R Z4236 u79 79),Z579,Z579⟩,⟨Z1574,(R (R Z5362 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u109 Z2317 109),Z6296,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,Z7819,Z3052,Z3052⟩⟩,⟨⟨Z971,(R (R Z4707 u63 63) u127 127),Z971,Z971⟩,⟨Z1837,(R Z5527 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z6738,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3319⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3614,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1276 u26 26),(R (R (R Z4897 u8 8) u63 63) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2048,Z5763,Z2048,Z2048⟩,⟨Z2734,(R (R Z7144 u64 64) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3845,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1430,(R Z5198 u79 79),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R Z5956 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u88 Z2881 88),(R Z7622 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4408 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1625,(R (R Z5396 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u45 Z2335 45),Z6420,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3096⟩,⟨⟨Z1005,(R (R Z4774 u8 8) u79 79),Z1005,Z1005⟩,⟨Z1873,(R Z5561 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2552 113),Z6803,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u90 Z1343 90),Z4949,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2077,Z5784,Z2077,Z2077⟩,⟨Z2774,Z7408,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),Z3881,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1453 90),(R Z5271 u79 79),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2242,(R Z6026 u64 64),Z2242,Z2242⟩,⟨Z2952,(R Z7753 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4576,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5445 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6572 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u88 Z1034 88),(R (R (R Z4799 u8 8) u22 22) u87 87),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u45 Z1892 45),(R (R Z5662 u63 63) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),Z6856,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R (R Z4858 u8 8) u63 63) u127 127),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1970,Z5708,Z1970,Z1970⟩,⟨Z2663,(R (R Z6950 u70 70) u94 94),Z2663,Z2663⟩⟩,⟨⟨Z190,Z3761,Z190,Z190⟩,⟨Z1387,Z5012,Z1387,Z1387⟩,⟨Z2101,Z5819,Z2101,Z2101⟩,⟨Z2819,(R Z7485 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z519 43),Z4116,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1515 u94 94),(R (R (R Z5311 u63 63) u79 79) u127 127),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z6112,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2990 90),(R Z7792 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u90 Z923 90),Z4656,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1780,(R Z5496 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2505 49),Z6680,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1241 88),(R Z4880 u8 8),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2020,(R (R Z5742 u63 63) u127 127),Z2020,Z2020⟩,⟨(R u49 Z2688 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3816,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1407,Z5042,Z1407,Z1407⟩,⟨Z2201,Z5858,Z2201,Z2201⟩,⟨Z2867,(R Z7560 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z592 80),Z4269,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1580,Z5367,Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z6320,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),Z7833,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4720 u63 63) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1849,(R Z5536 u87 87),Z1849,Z1849⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1283 90),(R Z4921 u79 79),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2052,Z5769,Z2052,Z2052⟩,⟨Z2755,Z7158,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z384 80),Z3858,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1435 u26 26),(R Z5203 u79 79),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2229 107),Z5980,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u88 Z2885 88),Z7708,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4511 u63 63) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5406,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2358 109),Z6496,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3101⟩,⟨⟨Z1018,(R (R Z4780 u8 8) u79 79),Z1018,Z1018⟩,⟨Z1878,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1878,Z1878⟩,⟨(R u113 Z2556 113),Z6813,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3375⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3688,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1353 90),(R Z4963 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2081,(R (R Z5788 u63 63) u127 127),Z2081,Z2081⟩,⟨Z2778,Z7445,Z2778,Z2778⟩⟩,⟨⟨Z474,(R (R Z3992 u8 8) u22 22),Z474,Z474⟩,⟨Z1464,(R (R (R Z5276 u63 63) u79 79) u127 127),Z1464,Z1464⟩,⟨(R u43 Z2246 43),(R Z6044 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2963,(R Z7762 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),(R (R Z4586 u63 63) u127 127),(R u80 (R Z828 u79 79) 80),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1731,(R Z5451 u22 22),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6584 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z1064 u22 22),(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 Z1925 109),Z5668,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z6863,Z2626,Z2626⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1162,(R Z4865 u8 8),Z1162,Z1162⟩,⟨Z1983,Z5713,Z1983,Z1983⟩,⟨Z2669,(R (R Z7000 u64 64) u70 70),Z2669,Z2669⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨Z1391,Z5018,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5831 u63 63) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2838 u87 87) u127 127),Z7526,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4120 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5329 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2308 45),(R Z6136 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3002 43),Z7797,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z932,Z4684,Z932,Z932⟩,⟨(R u43 Z1789 43),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z6708 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1246 88),(R Z4885 u8 8),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2032,(R (R Z5752 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u113 Z2713 113),Z7078,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨Z1411,Z5048,Z1411,Z1411⟩,⟨Z2205,(R (R Z5862 u63 63) u127 127),Z2205,Z2205⟩,⟨Z2872,(R Z7599 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z603 80),Z4304,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1589,Z5379,Z1589,Z1589⟩,⟨(R u109 Z2326 109),(R Z6348 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3078 u64 64),(R Z7841 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z991,(R (R Z4734 u8 8) u79 79),Z991,Z991⟩,⟨Z1856,(R Z5546 u87 87),Z1856,Z1856⟩,⟨(R u49 Z2528 49),Z6789,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1292,(R Z4932 u79 79),Z1292,Z1292⟩,⟨Z2060,Z5774,Z2060,Z2060⟩,⟨Z2762,(R Z7171 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u88 Z389 88),Z3863,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u90 Z1442 90),(R (R (R (R Z5221 u22 22) u63 63) u79 79) u127 127),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2234 107),Z6000,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),(R Z7732 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4520,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u88 (R u80 Z1659 80) 88),(R (R Z5411 u63 63) u127 127),(R u88 (R u80 Z1659 80) 88),(R u88 (R u80 Z1659 80) 88)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6536 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3105⟩,⟨⟨(R u88 Z1022 88),(R Z4790 u8 8),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1882,(R (R (R Z5583 u63 63) u87 87) u127 127),Z1882,Z1882⟩,⟨(R u49 Z2576 49),Z6843,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3382⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3710,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4974 u87 87),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2086,Z5794,Z2086,Z2086⟩,⟨Z2782,(R Z7457 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R u90 Z488 90),(R Z4036 u8 8),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1469,(R Z5289 u79 79),Z1469,Z1469⟩,⟨(R u43 Z2250 43),(R Z6064 u70 70),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2972 u26 26),(R Z7776 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1753,(R (R (R Z5472 u22 22) u63 63) u127 127),Z1753,Z1753⟩,⟨(R u80 Z2479 80),(R Z6594 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1076,(R (R Z4817 u8 8) u87 87),Z1076,Z1076⟩,⟨Z1943,Z5678,Z1943,Z1943⟩,⟨Z2639,Z6871,Z2639,Z2639⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1091 u87 87),(R Z4838 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨Z2648,(R Z6877 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z1365,Z4996,Z1365,Z1365⟩,⟨Z2092,(R (R Z5806 u63 63) u127 127),Z2092,Z2092⟩,⟨Z2793,Z7468,Z2793,Z2793⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1504,(R Z5301 u79 79),Z1504,Z1504⟩,⟨(R u107 Z2271 107),(R Z6080 u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2982 90),(R Z7783 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z883,Z4616,Z883,Z883⟩,⟨Z1769,(R Z5482 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2491 49),Z6616,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R Z4871 u8 8),Z1167,Z1167⟩,⟨(R Z1993 u70 70),Z5721,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2675,(R (R Z7015 u64 64) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1397,(R (R Z5028 u63 63) u127 127),Z1397,Z1397⟩,⟨Z2176,Z5845,Z2176,Z2176⟩,⟨Z2846,(R Z7535 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),(R Z4216 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5353,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3035 107),(R Z7814 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z960,Z4700,Z960,Z960⟩,⟨(R u107 Z1828 107),(R Z5522 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z6725 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨(R u113 Z2725 113),Z7132,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3831,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1421,(R (R Z5055 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u43 Z2222 43),Z5869,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2877,Z7612,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z610 80),(R Z4388 u87 87),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R Z5389 u63 63) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2331 45),(R Z6398 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3091,(R Z7850 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z999,(R (R (R Z4750 u8 8) u63 63) u127 127),Z999,Z999⟩,⟨Z1864,(R Z5554 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2549 113),Z6800,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1337 90),Z4941,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2072 u8 8),Z5780,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2770,Z7405,Z2770,Z2770⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1449,(R Z5248 u79 79),Z1449,Z1449⟩,⟨(R u107 Z2239 107),Z6012,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2946,Z7745,Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),Z4568,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u88 (R u80 Z1671 80) 88),(R (R Z5426 u22 22) u87 87),(R u88 (R u80 Z1671 80) 88),(R u88 (R u80 Z1671 80) 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6560,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1031,(R Z4796 u8 8),Z1031,Z1031⟩,⟨Z1888,Z5657,Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z6851 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1966,(R (R Z5704 u63 63) u127 127),Z1966,Z1966⟩,⟨Z2659,(R Z6932 u70 70),Z2659,Z2659⟩⟩,⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z1383,Z5002,Z1383,Z1383⟩,⟨Z2097,(R (R Z5815 u63 63) u127 127),Z2097,Z2097⟩,⟨Z2810,Z7479,Z2810,Z2810⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4104,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1509,(R Z5308 u79 79),Z1509,Z1509⟩,⟨(R u107 Z2276 107),(R Z6096 u70 70),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2987 90),(R Z7788 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4636,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1775,(R (R (R Z5487 u22 22) u63 63) u127 127),Z1775,Z1775⟩,⟨(R u49 Z2500 49),Z6656,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1238 88),(R Z4876 u8 8),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2006,(R (R Z5737 u63 63) u127 127),Z2006,Z2006⟩,⟨Z2680,(R Z7022 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R Z244 u70 70),Z3810,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1401,Z5037,Z1401,Z1401⟩,⟨Z2180,Z5854,Z2180,Z2180⟩,⟨(R (R Z2864 u24 24) u64 64),Z7552,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4240 u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1575,Z5363,Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z6308,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,(R Z7822 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z982,(R (R Z4708 u63 63) u127 127),Z982,Z982⟩,⟨Z1840,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6742,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R Z1278 u26 26),(R (R (R Z4900 u8 8) u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨Z2736,Z7146,Z2736,Z2736⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3847,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1431,(R Z5200 u79 79),Z1431,Z1431⟩,⟨(R u107 Z2226 107),Z5960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2882 88),(R Z7631 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4412 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1626,Z5398,Z1626,Z1626⟩,⟨(R u45 Z2337 45),Z6432,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3098⟩,⟨⟨Z1009,(R (R Z4775 u8 8) u79 79),Z1009,Z1009⟩,⟨Z1875,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1875,Z1875⟩,⟨(R u113 Z2553 113),(R Z6805 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩⟩,⟨⟨⟨Z150,Z3683,Z150,Z150⟩,⟨(R u90 Z1347 90),Z4950,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2078,(R (R Z5785 u63 63) u127 127),Z2078,Z2078⟩,⟨Z2775,(R Z7410 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z455,Z3962,Z455,Z455⟩,⟨(R u90 Z1454 90),(R Z5272 u79 79),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2243 43),(R Z6028 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2957,Z7754,Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4580,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5446 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R Z6574 u94 94),Z2435,Z2435⟩,(R u109 Z3151 109)⟩,⟨⟨Z1039,(R (R Z4801 u8 8) u22 22),Z1039,Z1039⟩,⟨(R u45 Z1899 45),Z5663,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2614 113),Z6857,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1159,(R Z4861 u8 8),Z1159,Z1159⟩,⟨Z1975,Z5710,Z1975,Z1975⟩,⟨Z2665,(R Z6993 u70 70),Z2665,Z2665⟩⟩,⟨⟨Z191,Z3762,Z191,Z191⟩,⟨Z1388,Z5015,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5826,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7487 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4117 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1516 u94 94),(R (R (R Z5312 u63 63) u79 79) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z6116,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2991 90),(R (R Z7793 u64 64) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4672 u63 63) u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1781,(R Z5497 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z6688 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1242 88),(R Z4881 u8 8),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2021,(R (R Z5746 u63 63) u127 127),Z2021,Z2021⟩,⟨(R u49 Z2694 49),Z7068,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3817,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1408,Z5044,Z1408,Z1408⟩,⟨Z2202,(R (R Z5859 u63 63) u127 127),Z2202,Z2202⟩,⟨Z2868,(R Z7565 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z597 80),Z4270,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1583,Z5371,Z1583,Z1583⟩,⟨(R u109 Z2323 109),Z6332,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3074 u64 64),Z7834,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z986,Z4724,Z986,Z986⟩,⟨Z1850,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2525 49),(R Z6784 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1284 90),(R (R Z4923 u79 79) u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2054,Z5770,Z2054,Z2054⟩,⟨(R Z2756 u22 22),(R Z7162 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u88 Z385 88),Z3859,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1437 u26 26),(R Z5205 u79 79),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2230 107),Z5988,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u88 Z2886 88),(R Z7711 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4512 u63 63) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5407 u63 63) u127 127),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6504,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3102⟩,⟨⟨Z1019,(R (R Z4782 u8 8) u79 79),Z1019,Z1019⟩,⟨Z1879,(R Z5578 u87 87),Z1879,Z1879⟩,⟨(R u113 Z2557 113),Z6833,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3376⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3690,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z4965 u22 22) u63 63) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2082,Z5789,Z2082,Z2082⟩,⟨Z2779,Z7448,Z2779,Z2779⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4012 u8 8),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1466,(R Z5282 u79 79),Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R Z6048 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2968 u26 26),(R Z7765 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4587 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,(R Z5452 u22 22),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6586 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z1065 u22 22),(R (R Z4814 u8 8) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1930 109),Z5669,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6866,Z2628,Z2628⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1163,(R Z4866 u8 8),Z1163,Z1163⟩,⟨Z1986,Z5715,Z1986,Z1986⟩,⟨Z2671,(R (R Z7003 u70 70) u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z195 1),Z3773,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1392,Z5019,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5836 u63 63) u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7527,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4190 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5330 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2310 45),Z6140,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3007 43),Z7798,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨(R u107 Z1815 107),(R (R (R Z5505 u22 22) u63 63) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R Z6712 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z4887 u8 8),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2035,Z5754,Z2035,Z2035⟩,⟨(R u113 Z2714 113),Z7079,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,⟨Z1413,Z5049,Z1413,Z1413⟩,⟨Z2206,(R (R Z5865 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u88 Z2873 88),(R Z7601 u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4352 u22 22),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1599,Z5380,Z1599,Z1599⟩,⟨(R u109 Z2327 109),Z6352,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3080,(R Z7842 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z992,(R (R Z4737 u8 8) u87 87),Z992,Z992⟩,⟨Z1858,(R Z5547 u87 87),Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z6790,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1293,(R Z4935 u79 79),Z1293,Z1293⟩,⟨Z2061,Z5775,Z2061,Z2061⟩,⟨Z2763,(R Z7261 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3864,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u90 Z1443 90),(R (R Z5227 u79 79) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2235 107),Z6005,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2921 113),(R Z7737 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4544,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u88 Z1660 88),(R (R Z5416 u63 63) u127 127),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u109 Z2363 109),Z6540,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z1024,(R Z4791 u8 8),Z1024,Z1024⟩,⟨Z1884,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1884,Z1884⟩,⟨(R u49 Z2578 49),Z6844,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3384⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3712,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4976 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2087,(R (R Z5795 u63 63) u127 127),Z2087,Z2087⟩,⟨Z2783,(R Z7458 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4040 u8 8),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1470,(R (R (R Z5291 u63 63) u79 79) u127 127),Z1470,Z1470⟩,⟨(R u43 Z2251 43),(R (R Z6068 u70 70) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2973,(R Z7777 u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R Z5473 u22 22),Z1754,Z1754⟩,⟨(R u80 Z2480 80),(R (R Z6598 u64 64) u94 94),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3195⟩,⟨⟨Z1077,(R (R Z4819 u8 8) u87 87),Z1077,Z1077⟩,⟨Z1950,(R (R Z5679 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2640,Z6872,Z2640,Z2640⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1093,(R Z4839 u8 8),Z1093,Z1093⟩,⟨Z1962,(R (R Z5697 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2650,(R Z6880 u64 64),Z2650,Z2650⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨Z1368,Z4999,Z1368,Z1368⟩,⟨Z2093,Z5809,Z2093,Z2093⟩,⟨Z2794,Z7474,Z2794,Z2794⟩⟩,⟨⟨(R u90 Z501 90),(R Z4056 u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1505,(R (R (R Z5302 u63 63) u79 79) u127 127),Z1505,Z1505⟩,⟨(R u107 Z2272 107),(R Z6084 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2983,(R Z7784 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4620 u63 63) u127 127),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1770,(R Z5483 u22 22),Z1770,Z1770⟩,⟨(R u49 Z2492 49),Z6620,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R Z4872 u8 8),Z1168,Z1168⟩,⟨(R Z1994 u70 70),(R (R Z5724 u63 63) u127 127),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2676,(R Z7016 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1398,Z5031,Z1398,Z1398⟩,⟨Z2177,(R (R Z5846 u63 63) u127 127),Z2177,Z2177⟩,⟨Z2852,(R Z7536 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z565,(R Z4220 u79 79),Z565,Z565⟩,⟨Z1572,Z5357,Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R Z6198 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R Z7816 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z962,Z4704,Z962,Z962⟩,⟨(R u107 Z1830 107),(R Z5524 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),(R Z6726 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3603,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,(R Z4894 u8 8),Z1254,Z1254⟩,⟨Z2046,(R (R Z5760 u63 63) u127 127),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z7140 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z3842,Z330,Z330⟩,⟨Z1422,(R (R Z5056 u63 63) u127 127),Z1422,Z1422⟩,⟨(R u43 Z2223 43),(R (R Z5870 u63 63) u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u88 Z2879 88),Z7613,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z615,(R Z4392 u87 87),Z615,Z615⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),Z5392,(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u45 Z2332 45),(R Z6400 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3093⟩,⟨⟨Z1003,(R (R Z4768 u8 8) u79 79),Z1003,Z1003⟩,⟨Z1866,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6801,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1341 90),Z4942,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2075 u8 8),Z5781,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2771,Z7406,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1450 90),(R (R (R Z5257 u63 63) u79 79) u127 127),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2240 107),Z6016,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2947,(R Z7747 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4572,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1678,(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6564,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u88 Z1032 88),(R Z4797 u8 8),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1889,Z5659,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z6852 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z4849 u8 8),Z1128,Z1128⟩,⟨Z1967,(R (R Z5706 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2660,(R (R Z6937 u70 70) u94 94),Z2660,Z2660⟩⟩,⟨⟨Z188,Z3759,Z188,Z188⟩,⟨Z1384,Z5007,Z1384,Z1384⟩,⟨Z2098,(R (R Z5816 u63 63) u127 127),Z2098,Z2098⟩,⟨(R Z2813 u63 63),Z7480,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4108,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1513 u94 94),(R (R (R Z5309 u63 63) u79 79) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6098 u64 64) u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2988 90),(R (R Z7790 u64 64) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u90 Z920 90),Z4640,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1778,(R (R (R Z5493 u22 22) u63 63) u127 127),Z1778,Z1778⟩,⟨(R u49 Z2502 49),(R Z6672 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1239 88),(R Z4878 u8 8),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2017,Z5739,Z2017,Z2017⟩,⟨Z2681,(R (R Z7026 u64 64) u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3811,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1403,Z5040,Z1403,Z1403⟩,⟨Z2195,Z5855,Z2195,Z2195⟩,⟨(R (R Z2865 u24 24) u64 64),Z7557,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4244 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1577,Z5365,Z1577,Z1577⟩,⟨(R u109 Z2320 109),Z6312,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3056,(R Z7826 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z983 u87 87),Z4712,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1841,(R Z5532 u87 87),Z1841,Z1841⟩,⟨Z2522,Z6743,Z2522,Z2522⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1279 u26 26),(R (R (R Z4902 u8 8) u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2050,(R (R Z5767 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2742,(R Z7151 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3848,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1432,(R Z5201 u79 79),Z1432,Z1432⟩,⟨(R u107 Z2227 107),Z5972,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,(R Z7701 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4420 u63 63) u87 87) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5401,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u109 Z2356 109),Z6440,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3099⟩,⟨⟨(R u88 Z1016 88),(R (R Z4778 u8 8) u79 79),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1876,(R Z5570 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2554 113),Z6811,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3372⟩⟩,⟨⟨⟨Z156,Z3684,Z156,Z156⟩,⟨(R u90 Z1348 90),(R (R Z4951 u63 63) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2079,Z5786,Z2079,Z2079⟩,⟨Z2776,Z7412,Z2776,Z2776⟩⟩,⟨⟨Z459,(R Z3976 u8 8),Z459,Z459⟩,⟨(R u90 Z1455 90),(R Z5274 u79 79),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2244 43),(R Z6032 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2958,(R Z7758 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4582,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6576 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3158⟩,⟨⟨Z1042,(R (R Z4805 u8 8) u22 22),Z1042,Z1042⟩,⟨(R u109 Z1918 109),Z5665,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1160,(R Z4862 u8 8),Z1160,Z1160⟩,⟨Z1980,Z5711,Z1980,Z1980⟩,⟨Z2666,(R Z6994 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z192,Z3763,Z192,Z192⟩,⟨Z1389,Z5016,Z1389,Z1389⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5827 u63 63) u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2836 u87 87),(R Z7522 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4118 u63 63) u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1517 u94 94),(R Z5319 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2301 45),Z6120,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,(R (R Z7795 u64 64) u94 94),Z2993,Z2993⟩⟩,⟨⟨(R u90 Z926 90),Z4676,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1782,(R (R (R Z5498 u22 22) u63 63) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6700 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3307⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1243 88),(R (R (R Z4882 u8 8) u63 63) u127 127),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2026,(R (R Z5749 u63 63) u127 127),Z2026,Z2026⟩,⟨(R u113 Z2708 113),Z7076,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3818,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1409,Z5045,Z1409,Z1409⟩,⟨Z2203,Z5860,Z2203,Z2203⟩,⟨(R u88 Z2870 88),Z7584,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z599,Z4271,Z599,Z599⟩,⟨Z1584,(R (R Z5372 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z6336,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3075 u64 64),(R Z7836 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4728 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1851,(R Z5542 u87 87),Z1851,Z1851⟩,⟨(R u49 Z2526 49),Z6787,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1286 90),(R Z4929 u79 79),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2055,Z5772,Z2055,Z2055⟩,⟨(R Z2757 u22 22),Z7164,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3860,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u90 Z1440 90),(R Z5206 u79 79),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2232 107),Z5992,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2887,(R Z7726 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u109 Z663 109),Z4515,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5409,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),Z6516,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3103⟩,⟨⟨(R u88 Z1020 88),(R (R (R (R Z4783 u8 8) u63 63) u79 79) u127 127),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1880,(R Z5579 u87 87),Z1880,Z1880⟩,⟨(R u113 Z2558 113),(R Z6839 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3378⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3691,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4967 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2083,Z5791,Z2083,Z2083⟩,⟨Z2780,(R Z7455 u94 94),Z2780,Z2780⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4020 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1467,(R (R (R Z5284 u63 63) u79 79) u127 127),Z1467,Z1467⟩,⟨(R u43 Z2248 43),(R Z6052 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2970 u26 26),(R Z7772 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4588 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1748,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1748,Z1748⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6588 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z1067 u22 22),(R (R Z4815 u8 8) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1931 109),Z5670,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2634,Z6869,Z2634,Z2634⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,(R (R (R Z4867 u8 8) u63 63) u127 127),Z1164,Z1164⟩,⟨Z1990,(R (R Z5716 u63 63) u127 127),Z1990,Z1990⟩,⟨Z2672,(R (R Z7005 u70 70) u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1393,(R (R Z5020 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5837 u63 63) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,Z7528,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4196 u22 22) u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5335 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2311 45),Z6152,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3009 43),(R Z7802 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z957,(R (R Z4690 u63 63) u127 127),Z957,Z957⟩,⟨(R u107 Z1818 107),(R (R (R Z5507 u22 22) u63 63) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),(R Z6716 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨Z2038,Z5755,Z2038,Z2038⟩,⟨(R u113 Z2718 113),Z7090,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z317,Z3827,Z317,Z317⟩,⟨Z1418,(R (R Z5050 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u43 Z2212 43),Z5866,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2874,(R (R Z7604 u64 64) u94 94),Z2874,Z2874⟩⟩,⟨⟨Z605,(R Z4360 u22 22),Z605,Z605⟩,⟨(R (R Z1619 u79 79) u87 87),(R (R Z5381 u63 63) u127 127),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u109 Z2328 109),(R Z6368 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3083,(R Z7845 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z993,(R Z4745 u8 8),Z993,Z993⟩,⟨Z1859,(R Z5548 u87 87),Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6791,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1306,(R (R (R Z4936 u63 63) u79 79) u127 127),Z1306,Z1306⟩,⟨Z2063,Z5776,Z2063,Z2063⟩,⟨Z2764,(R (R Z7264 u64 64) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z397 80),Z3866,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1446,(R (R Z5230 u79 79) u87 87),Z1446,Z1446⟩,⟨(R u107 Z2236 107),Z6006,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4554,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u80 Z1661 80),(R (R Z5417 u63 63) u127 127),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6548,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u88 Z1026 88),(R Z4792 u8 8),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1885,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1885,Z1885⟩,⟨(R u49 Z2579 49),Z6845,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3388⟩⟩,⟨⟨⟨Z173,Z3713,Z173,Z173⟩,⟨Z1360,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1360,Z1360⟩,⟨Z2088,Z5798,Z2088,Z2088⟩,⟨Z2784,(R (R Z7460 u64 64) u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4045 u8 8) u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1471,(R Z5293 u79 79),Z1471,Z1471⟩,⟨(R u43 Z2252 43),(R Z6070 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2976 90),(R Z7778 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z5477 u22 22),Z1755,Z1755⟩,⟨(R u80 Z2481 80),(R (R Z6600 u64 64) u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3198⟩,⟨⟨Z1078,(R (R Z4820 u8 8) u87 87),Z1078,Z1078⟩,⟨Z1955,Z5682,Z1955,Z1955⟩,⟨Z2645,(R Z6873 u64 64),Z2645,Z2645⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28051 ok28051)
