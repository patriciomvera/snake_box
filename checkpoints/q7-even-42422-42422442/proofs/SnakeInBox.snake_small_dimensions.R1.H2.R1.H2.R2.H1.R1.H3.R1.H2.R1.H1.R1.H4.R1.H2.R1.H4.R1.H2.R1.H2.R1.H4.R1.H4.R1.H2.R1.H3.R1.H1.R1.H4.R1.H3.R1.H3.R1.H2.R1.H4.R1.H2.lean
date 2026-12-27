import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s14765 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1071971074416656582) (lf 3440927) (lf 77978150488493595035746308)) (node (lf 14295408773) (lf 15101272265) (lf 3424633) (lf 14295408773)) (node (lf 15637815433) (lf 15638257865) (lf 113263388508236) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 66528306077753) (lf 1153051256509267982) (lf 97926681079912863791333380))) (node (node (lf 1006706695) (lf 1080987069898670280) (lf 3244349) (lf 1006706695)) (node (lf 7969822190145161576596) (lf 8389402717) (lf 13087801408) (lf 7969822190145161576596)) (node (lf 1581233) (lf 132507057823949) (lf 136354475212896) (lf 1581233)) (node (lf 13893181639) (lf 2072701) (lf 792724797909237798) (lf 13893181639))) (node (node (lf 1006739467) (lf 974937) (lf 3359055) (lf 1006739467)) (node (lf 10738720918) (lf 140752589619408) (lf 112160387203096) (lf 10738720918)) (node (lf 8120639513) (lf 62129856913457) (lf 14161674400) (lf 8120639513)) (node (lf 8560262138234951729288) (lf 17249050873) (lf 1062957271447273534) (lf 8560262138234951729288))) (node (node (lf 3288457229) (lf 1108004269683425430) (lf 3514795) (lf 3288457229)) (node (lf 1315106069256880132) (lf 16443613413) (lf 136350046027806) (lf 1315106069256880132)) (node (lf 35738222010417) (lf 139104933028053) (lf 114358336602120) (lf 35738222010417)) (node (lf 112713566560397) (lf 9482761497348356702400) (lf 112713566560397) (lf 112713566560397)))) (node (node (node (lf 2483134469) (lf 1071970524325265550) (lf 3178789) (lf 2483134469)) (node (lf 253975) (lf 16711884953) (lf 3187075) (lf 253975)) (node (lf 1044936280432230536) (lf 136904835899593) (lf 136353133035596) (lf 1044936280432230536)) (node (lf 117111478853765) (lf 13872496543862660726840) (lf 96767761154096) (lf 117111478853765))) (node (node (lf 10134560903) (lf 1728707) (lf 3506497) (lf 10134560903)) (node (lf 2080595979) (lf 794719) (lf 15033172035) (lf 2080595979)) (node (lf 2007225) (lf 131957302001868) (lf 138555109113976) (lf 2007225)) (node (lf 1646665) (lf 14020088513050675216444) (lf 96761184485424) (lf 1646665))) (node (node (lf 13758472325) (lf 974871) (lf 3391829) (lf 13758472325)) (node (lf 12953329823) (lf 1153045214162190496) (lf 131951596797976) (lf 12953329823)) (node (lf 2039993) (lf 1657386792527921200) (lf 936825697433911304) (lf 2039993)) (node (lf 5302231115) (lf 17249018097) (lf 140753059315816) (lf 5302231115))) (node (node (lf 149536802717708) (lf 8120901717) (lf 3309923) (lf 149536802717708)) (node (lf 15369281669) (lf 9003074085041038983332) (lf 113262583201856) (lf 15369281669)) (node (lf 141300197630113) (lf 139104664461525) (lf 1062963870396416008) (lf 141300197630113)) (node (lf 130306155323533) (lf 3293443) (lf 130306155323533) (lf 130306155323533)))) (node (node (node (lf 9463472261) (lf 123709085573321) (lf 3227943) (lf 9463472261)) (node (lf 1253401) (lf 680011) (lf 3383707) (lf 1253401)) (node (lf 1958065) (lf 16712081641) (lf 131955220676686) (lf 1958065)) (node (lf 7822338331541218279556) (lf 9445854497302812360920) (lf 101165807681592) (lf 7822338331541218279556))) (node (node (lf 1677795333) (lf 102762089264516544363790356) (lf 3293509) (lf 1677795333)) (node (lf 1310860) (lf 1585320401457348696) (lf 16643981379) (lf 1310860)) (node (lf 134152767963284) (lf 16175194343) (lf 9298086864632337252424) (lf 134152767963284)) (node (lf 12101532535098123534344) (lf 17181942004) (lf 114361557811256) (lf 12101532535098123534344))) (node (node (lf 2080497671) (lf 2023641) (lf 3490135) (lf 2080497671)) (node (lf 15100813465) (lf 7047258181) (lf 8855392002071987912728) (lf 15100813465)) (node (lf 173731159212093) (lf 141303419347121) (lf 1062937482117349384) (lf 173731159212093)) (node (lf 12249124504285601153092) (lf 17248952513) (lf 12249124504285601153092) (lf 12249124504285601153092))) (node (node (lf 46730922074131) (lf 6510288921) (lf 3408241) (lf 46730922074131)) (node (lf 11879637157) (lf 7449927719) (lf 136352327729216) (lf 11879637157)) (node (lf 581699) (lf 1135043461982748884) (lf 1153051256106614792) (lf 581699)) (node (lf 1062963875027697804) (lf 3522833) (lf 1062963875027697804) (lf 1062963875027697804)))) (node (node (node (lf 11074117765) (lf 132505178579145) (lf 3408183) (lf 11074117765)) (node (lf 10330573028832560988180) (lf 1007643) (lf 900827138058944536) (lf 10330573028832560988180)) (node (lf 130853696225422) (lf 1941613) (lf 131955623329876) (lf 130853696225422)) (node (lf 1630279) (lf 9445854497302006923448) (lf 1062977066146562152) (lf 1630279))) (node (node (lf 10268778629) (lf 972894631594852500) (lf 3424585) (lf 10268778629)) (node (lf 10551960982613777399830) (lf 193520556818520) (lf 16913031292) (lf 10551960982613777399830)) (node (lf 1396180759831953430) (lf 1958119) (lf 9298276019115222040654) (lf 1396180759831953430)) (node (lf 128107132035209) (lf 17181884654) (lf 1062963873617641528) (lf 128107132035209))) (node (node (lf 13892706439) (lf 1728663) (lf 3408225) (lf 13892706439)) (node (lf 319523) (lf 6778560549) (lf 113260301500446) (lf 319523)) (node (lf 1581121) (lf 68727329415253) (lf 936845488643506184) (lf 1581121)) (node (lf 114912724082885) (lf 141304224751809) (lf 114912724082885) (lf 114912724082885))) (node (node (lf 10268876933) (lf 15101272277) (lf 3506545) (lf 10268876933)) (node (lf 12416589989) (lf 13282196226605860044900) (lf 123158724870216) (lf 12416589989)) (node (lf 46734412161093) (lf 16712130791) (lf 1044949472289554446) (lf 46734412161093)) (node (lf 12322848423038629232654) (lf 3473689) (lf 12322848423038629232654) (lf 12322848423038629232654))))) (node (node (node (node (lf 13020217476) (lf 936862535504150670) (lf 3473695) (lf 13020217476)) (node (lf 1237015) (lf 16711950553) (lf 3449251) (lf 1237015)) (node (lf 828759099600830600) (lf 136905372803301) (lf 116561923440716) (lf 828759099600830600)) (node (lf 117111747322053) (lf 13872496543863466164312) (lf 1062939682751217700) (lf 117111747322053))) (node (node (lf 2617319431) (lf 1080987069898653896) (lf 3277117) (lf 2617319431)) (node (lf 7969822186296669536392) (lf 6241820749) (lf 13825064995) (lf 7969822186296669536392)) (node (lf 1974449) (lf 139104396091597) (lf 138553498501216) (lf 1974449)) (node (lf 15503794375) (lf 68727329366077) (lf 8707745999584586399782) (lf 15503794375))) (node (node (lf 1155085) (lf 729111) (lf 3440975) (lf 1155085)) (node (lf 10738720910) (lf 123709555343520) (lf 113259898847256) (lf 10738720910)) (node (lf 66524816023577) (lf 1657386792662171752) (lf 17181179987) (lf 66524816023577)) (node (lf 8560262142083443769480) (lf 17249050865) (lf 1062963874422947908) (lf 8560262142083443769480))) (node (node (lf 3288457225) (lf 1777753) (lf 3539297) (lf 3288457225)) (node (lf 1315106069256880132) (lf 15906676933) (lf 138549069316126) (lf 1315106069256880132)) (node (lf 1441187619047702584) (lf 16980582645) (lf 936856483759947784) (lf 1441187619047702584)) (node (lf 130305886871693) (lf 3227907) (lf 130305886871693) (lf 130305886871693)))) (node (node (node (lf 2483200005) (lf 114912858317001) (lf 3195173) (lf 2483200005)) (node (lf 10671562903) (lf 761931) (lf 3219847) (lf 10671562903)) (node (lf 1044936280432214152) (lf 16712016101) (lf 138552156323916) (lf 1044936280432214152)) (node (lf 125907571875973) (lf 13872496542763149099064) (lf 96767761170480) (lf 125907571875973))) (node (node (lf 7305658333200028598407) (lf 1744981) (lf 3522881) (lf 7305658333200028598407)) (node (lf 10805747853) (lf 778319) (lf 15033983072) (lf 10805747853)) (node (lf 2007205) (lf 138554573168844) (lf 9150485886046581620800) (lf 2007205)) (node (lf 57729259987013) (lf 14020088509751603462204) (lf 1062963873080770608) (lf 57729259987013))) (node (node (lf 13691363460) (lf 103367511432038938879508502) (lf 3424597) (lf 13691363460)) (node (lf 15100813471) (lf 106994141370981130044981282) (lf 136349643374616) (lf 15100813471)) (node (lf 16711622809) (lf 132507192107185) (lf 936826796945555464) (lf 16711622809)) (node (lf 13893214411) (lf 17249018081) (lf 140753327751276) (lf 13893214411))) (node (node (lf 149536802717704) (lf 5973385241) (lf 3211625) (lf 149536802717704)) (node (lf 1368103) (lf 7986815079) (lf 116561118134336) (lf 1368103)) (node (lf 106115221553312) (lf 16980549861) (lf 1071971069651173384) (lf 106115221553312)) (node (lf 130305886822541) (lf 3547567) (lf 130305886822541) (lf 130305886822541)))) (node (node (node (lf 10000343173) (lf 132505178595529) (lf 3211569) (lf 10000343173)) (node (lf 31337759301653) (lf 679963) (lf 10200834072) (lf 31337759301653)) (node (lf 1368207) (lf 16175145161) (lf 136353267253326) (lf 1368207)) (node (lf 8412634141899923931268) (lf 9445854497302812360888) (lf 1062950677867495480) (lf 8412634141899923931268))) (node (node (lf 4899151881) (lf 102762974726248130400632852) (lf 3211591) (lf 4899151881)) (node (lf 1212556) (lf 1585320401457348696) (lf 16644595832) (lf 1212556)) (node (lf 4228325415) (lf 16175194319) (lf 9298276015816687157320) (lf 4228325415)) (node (lf 12101532535098123517960) (lf 17181941996) (lf 140749836877880) (lf 12101532535098123517960))) (node (node (lf 5301723143) (lf 1777815) (lf 3539287) (lf 5301723143)) (node (lf 15101075617) (lf 7047258149) (lf 105563719991326) (lf 15101075617)) (node (lf 21207416893) (lf 141303419314385) (lf 936838891573641224) (lf 21207416893)) (node (lf 12249052438445024641036) (lf 17248821441) (lf 12249052438445024641036) (lf 12249052438445024641036))) (node (node (lf 46730922074117) (lf 8120901705) (lf 3441009) (lf 46730922074117)) (node (lf 11208532105) (lf 1908841) (lf 138551351017536) (lf 11208532105)) (node (lf 1614019) (lf 2023543) (lf 1153055654153191432) (lf 1614019)) (node (lf 1062962225558880396) (lf 3375385) (lf 1062962225558880396) (lf 1062962225558880396)))) (node (node (node (lf 13221601413) (lf 132506252353741) (lf 3424567) (lf 13221601413)) (node (lf 10330573028832560988168) (lf 1720522) (lf 13087522846) (lf 10330573028832560988168)) (node (lf 1450033) (lf 68727060930661) (lf 136353669906516) (lf 1450033)) (node (lf 5302198343) (lf 9445854496202495295672) (lf 1099008062188847212) (lf 5302198343))) (node (node (lf 13490004101) (lf 1098997070630109332) (lf 3457353) (lf 13490004101)) (node (lf 10551960982613777399822) (lf 123709622460577) (lf 86871619387416) (lf 10551960982613777399822)) (node (lf 1515577) (lf 1958095) (lf 9298276022413756923988) (lf 1515577)) (node (lf 8560262142083443769540) (lf 2097398) (lf 140751448506424) (lf 8560262142083443769540))) (node (node (lf 13892837519) (lf 2023623) (lf 3440993) (lf 13892837519)) (node (lf 160531180961796) (lf 15906709733) (lf 116558836432926) (lf 160531180961796)) (node (lf 35738356260921) (lf 68727597867093) (lf 936849886690082824) (lf 35738356260921)) (node (lf 130306155323595) (lf 141304224686305) (lf 130306155323595) (lf 130306155323595))) (node (node (lf 1220741) (lf 14564368585) (lf 3252619) (lf 1220741)) (node (lf 15637717129) (lf 136905372803303) (lf 131954818023496) (lf 15637717129)) (node (lf 55531042054213) (lf 2023655) (lf 1062963870799069198) (lf 55531042054213)) (node (lf 12322920488879339945998) (lf 3490073) (lf 12322920488879339945998) (lf 12322920488879339945998))))) (node (node (node (node (lf 1089541) (lf 1071971074416656526) (lf 3490079) (lf 1089541)) (node (lf 2080579607) (lf 16711885001) (lf 3473785) (lf 2080579607)) (node (lf 1044936280432230564) (lf 132506789388489) (lf 123158993305676) (lf 1044936280432230564)) (node (lf 125907840344261) (lf 13872496543863466164280) (lf 1062940782262845478) (lf 125907840344261))) (node (node (lf 2617368583) (lf 696403) (lf 3375425) (lf 2617368583)) (node (lf 7969822190145161560200) (lf 8389369941) (lf 14228676692) (lf 7969822190145161560200)) (node (lf 1515685) (lf 139104127590605) (lf 136355548954736) (lf 1515685)) (node (lf 13490512007) (lf 14020088513050675347548) (lf 828759092486406192) (lf 13490512007))) (node (node (lf 5167489035) (lf 974919) (lf 3457359) (lf 5167489035)) (node (lf 10671538318) (lf 140752589619360) (lf 116558433779736) (lf 10671538318)) (node (lf 1581241) (lf 1657386792662171696) (lf 17181179999) (lf 1581241)) (node (lf 8560262142083443753096) (lf 17249050849) (lf 140751448604740) (lf 8560262142083443753096))) (node (node (lf 3288440841) (lf 6510288981) (lf 3195235) (lf 3288440841)) (node (lf 1351813) (lf 16443547845) (lf 109964048269376) (lf 1351813)) (node (lf 1441187619047669808) (lf 16712114405) (lf 1153029265873731592) (lf 1441187619047669808)) (node (lf 130306155323589) (lf 3252619) (lf 130306155323589) (lf 130306155323589)))) (node (node (node (lf 4630683653) (lf 123709085573325) (lf 3227941) (lf 4630683653)) (node (lf 10268893319) (lf 1007709) (lf 3391869) (lf 10268893319)) (node (lf 1450151) (lf 15638241481) (lf 116562057658446) (lf 1450151)) (node (lf 125907840311429) (lf 141303956283625) (lf 1062946279820984368) (lf 125907840311429))) (node (node (lf 1122313) (lf 64327135043605) (lf 3547567) (lf 1122313)) (node (lf 10738630796) (lf 778271) (lf 16107724912) (lf 10738630796)) (node (lf 2007189) (lf 1957999) (lf 9150512907644345892928) (lf 2007189)) (node (lf 12101532535098123534404) (lf 141304224719085) (lf 1153051258790969392) (lf 12101532535098123534404))) (node (node (lf 1171471) (lf 1777875) (lf 3359063) (lf 1171471)) (node (lf 123708011454623) (lf 15436906690) (lf 138548666662936) (lf 123708011454623)) (node (lf 16711622809) (lf 141303419363537) (lf 936830095480487944) (lf 16711622809)) (node (lf 113263389532354) (lf 17249018049) (lf 1153051262549065832) (lf 113263389532354))) (node (node (lf 149536802701320) (lf 6510288969) (lf 3285391) (lf 149536802701320)) (node (lf 1324114368157466630) (lf 7047274567) (lf 123158187999296) (lf 1324114368157466630)) (node (lf 140750441873584) (lf 16980549845) (lf 1098992667415445512) (lf 140750441873584)) (node (lf 1062963875027697860) (lf 3244301) (lf 1062963875027697860) (lf 1062963875027697860)))) (node (node (node (lf 13221568645) (lf 132506252353743) (lf 3309873) (lf 13221568645)) (node (lf 31337759285257) (lf 1007691) (lf 10201096216) (lf 31337759285257)) (node (lf 1958055) (lf 16712016073) (lf 138552290541646) (lf 1958055)) (node (lf 8412670170696942895236) (lf 9445854497302812229816) (lf 10737926204) (lf 8412670170696942895236))) (node (node (lf 10268778631) (lf 134704470204565) (lf 3375433) (lf 10268778631)) (node (lf 1302559) (lf 1585320401457348696) (lf 16912449571) (lf 1302559)) (node (lf 1396180759832100886) (lf 1974511) (lf 9298113889528636407886) (lf 1396180759832100886)) (node (lf 128107132035269) (lf 16980541676) (lf 936856486981173304) (lf 128107132035269))) (node (node (lf 5301854223) (lf 1728711) (lf 3318163) (lf 5301854223)) (node (lf 1008911880453079192) (lf 7315693605) (lf 109961766567966) (lf 1008911880453079192)) (node (lf 173731159212093) (lf 141303419117745) (lf 7231871349203642138632) (lf 173731159212093)) (node (lf 12249124504285601153036) (lf 141304224751857) (lf 12249124504285601153036) (lf 12249124504285601153036))) (node (node (lf 1253525) (lf 5973286937) (lf 3457393) (lf 1253525)) (node (lf 15637733541) (lf 66528037642343) (lf 112163608428616) (lf 15637733541)) (node (lf 1663171) (lf 991351) (lf 936856484028383244) (lf 1663171)) (node (lf 1062963875027648652) (lf 3408153) (lf 1062963875027648652) (lf 1062963875027648652)))) (node (node (node (lf 13221798021) (lf 132506252353737) (lf 3506487) (lf 13221798021)) (node (lf 6789122479188201341064) (lf 6510321749) (lf 12885426211) (lf 6789122479188201341064)) (node (lf 7583834161) (lf 68727060930637) (lf 138552693194836) (lf 7583834161)) (node (lf 6912860231) (lf 8389615731) (lf 936856485638996004) (lf 6912860231))) (node (node (lf 13490135177) (lf 1098995421161226388) (lf 3490121) (lf 13490135177)) (node (lf 10551960982613777367054) (lf 141302345441441) (lf 105563317338136) (lf 10551960982613777367054)) (node (lf 4362543129) (lf 1974385) (lf 116012436488200) (lf 4362543129)) (node (lf 7969930299079227113608) (lf 2097390) (lf 1153051259327840312) (lf 7969930299079227113608))) (node (node (lf 113260302033030) (lf 1630359) (lf 3473761) (lf 113260302033030)) (node (lf 160535408844834) (lf 16443580645) (lf 123155906297886) (lf 160535408844834)) (node (lf 35738356260913) (lf 68727329300565) (lf 114358336585736) (lf 35738356260913)) (node (lf 114912724082829) (lf 141303956250849) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 14295408773) (lf 16711885013) (lf 3375481) (lf 14295408773)) (node (lf 12416589961) (lf 16175145191) (lf 136352864600136) (lf 12416589961)) (node (lf 46734143692805) (lf 2039929) (lf 1098992667818098702) (lf 46734143692805)) (node (lf 12322920488879339913230) (lf 3522841) (lf 12322920488879339913230) (lf 12322920488879339913230))))) (node (node (node (node (lf 2483101701) (lf 1071971074416623758) (lf 3522847) (lf 2483101701)) (node (lf 204823) (lf 14564270233) (lf 3506553) (lf 204823)) (node (lf 1044931881714614408) (lf 16175145189) (lf 131955086458956) (lf 1044931881714614408)) (node (lf 125908377215173) (lf 13872496543863466033208) (lf 828759099197292592) (lf 125908377215173))) (node (node (lf 9597689991) (lf 1745107) (lf 3440961) (lf 9597689991)) (node (lf 2080595987) (lf 8389369933) (lf 15033172003) (lf 2080595987)) (node (lf 1515669) (lf 138554573168868) (lf 138554572243056) (lf 1515669)) (node (lf 13893165191) (lf 14020088513050675347516) (lf 9002839867066505691184) (lf 13893165191))) (node (node (lf 1207006482449645572) (lf 581655) (lf 3539279) (lf 1207006482449645572)) (node (lf 10805829785) (lf 140752589553824) (lf 123155503644696) (lf 10805829785)) (node (lf 1515673) (lf 1657386792662138928) (lf 129756533751916) (lf 1515673)) (node (lf 1663051) (lf 17249050817) (lf 1153051260133146692) (lf 1663051))) (node (node (lf 149534520999944) (lf 5973385289) (lf 3228003) (lf 149534520999944)) (node (lf 1876133) (lf 15369543845) (lf 112163071557696) (lf 1876133)) (node (lf 1441187618913452080) (lf 16712114389) (lf 1044949471886901256) (lf 1441187618913452080)) (node (lf 114912724033677) (lf 3260675) (lf 114912724033677) (lf 114912724033677)))) (node (node (node (lf 4630814725) (lf 132505178595533) (lf 3162407) (lf 4630814725)) (node (lf 10671546503) (lf 761883) (lf 3416479) (lf 10671546503)) (node (lf 1450127) (lf 136905372803273) (lf 123159127523406) (lf 1450127)) (node (lf 8412670172896167502018) (lf 141303956283577) (lf 101165807665208) (lf 8412670172896167502018))) (node (node (lf 1677795335) (lf 102762974726248130400632900) (lf 3227973) (lf 1677795335)) (node (lf 1310868) (lf 1843297) (lf 16643981347) (lf 1310868)) (node (lf 16443187349) (lf 62129856929871) (lf 9298276011418640646208) (lf 16443187349)) (node (lf 12101460469257547055112) (lf 140754468897004) (lf 882806686598266936) (lf 12101460469257547055112))) (node (node (lf 5301723147) (lf 1777863) (lf 3424599) (lf 5301723147)) (node (lf 12953329817) (lf 1876069) (lf 7822320290746845429784) (lf 12953329817)) (node (lf 21206925373) (lf 141303419347153) (lf 114359947821064) (lf 21206925373)) (node (lf 1679437) (lf 17248952545) (lf 1679437) (lf 1679437))) (node (node (lf 1220629) (lf 8120967257) (lf 3375473) (lf 1220629)) (node (lf 1368199) (lf 7047274535) (lf 131954281152576) (lf 1368199)) (node (lf 565315) (lf 16443547861) (lf 140751448113160) (lf 565315)) (node (lf 936861435992506508) (lf 3457297) (lf 936861435992506508) (lf 936861435992506508)))) (node (node (node (lf 10000375941) (lf 123709085556937) (lf 3359031) (lf 10000375941)) (node (lf 10330573011789929414664) (lf 614427) (lf 13087473688) (lf 10330573011789929414664)) (node (lf 1958031) (lf 9150666052579048063176) (lf 123159530176596) (lf 1958031)) (node (lf 8412670172895966150788) (lf 9187586568371679461560) (lf 114362363936836) (lf 8412670172895966150788))) (node (node (lf 13490004103) (lf 1098997070630109380) (lf 3408201) (lf 13490004103)) (node (lf 10551960965571011592206) (lf 193520556818524) (lf 16912449603) (lf 10551960965571011592206)) (node (lf 1396180759429300246) (lf 16175194319) (lf 9298239990318203011150) (lf 1396180759429300246)) (node (lf 119311039013001) (lf 140754468897004) (lf 1153029269094957112) (lf 119311039013001))) (node (node (lf 10671480967) (lf 2023635) (lf 3375457) (lf 10671480967)) (node (lf 303139) (lf 7852564517) (lf 112160789856286) (lf 303139)) (node (lf 4362592287) (lf 2007157) (lf 936839991085285384) (lf 4362592287)) (node (lf 12249124504285601103884) (lf 141304224751841) (lf 12249124504285601103884) (lf 12249124504285601103884))) (node (node (lf 14295441557) (lf 8120901657) (lf 3482023) (lf 14295441557)) (node (lf 12416589991) (lf 66528037642313) (lf 116561655005256) (lf 12416589991)) (node (lf 1613893) (lf 2040055) (lf 1153051256375050252) (lf 1613893)) (node (lf 12322920488879339946054) (lf 3424537) (lf 12322920488879339946054) (lf 12322920488879339946054)))) (node (node (node (lf 1105927) (lf 1080987069898670284) (lf 3195197) (lf 1105927)) (node (lf 7969714099905612644488) (lf 6510321741) (lf 12885450816) (lf 7969714099905612644488)) (node (lf 167133284139057) (lf 139104396091621) (lf 131956428636256) (lf 167133284139057)) (node (lf 98531217785703672605851654) (lf 8389615723) (lf 140751448342564) (lf 98531217785703672605851654))) (node (node (lf 900803497552822404) (lf 729159) (lf 3391821) (lf 900803497552822404)) (node (lf 88521357582479) (lf 141302345375905) (lf 109961363914776) (lf 88521357582479)) (node (lf 8120705081) (lf 62129856946225) (lf 1098994316682887176) (lf 8120705081)) (node (lf 8560226109437932765320) (lf 2015470) (lf 114362363183164) (lf 8560226109437932765320))) (node (node (lf 1006739465) (lf 2023575) (lf 3490145) (lf 1006739465)) (node (lf 1315106069256880132) (lf 15638241477) (lf 131951999451166) (lf 1315106069256880132)) (node (lf 35738356228145) (lf 139104933028069) (lf 882780298319216648) (lf 35738356228145)) (node (lf 130305886871749) (lf 141303956119745) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 1745045) (lf 14564368537) (lf 3408249) (lf 1745045)) (node (lf 15637881009) (lf 16712016103) (lf 138551887888456) (lf 15637881009)) (node (lf 55531042086981) (lf 66528440295481) (lf 140751448162318) (lf 55531042086981)) (node (lf 131405532717199) (lf 3359007) (lf 131405532717199) (lf 131405532717199))))))
set_option maxRecDepth 524288 in
private def p14765 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1144125419f8866067a000c3e700010f8e1f1800085670aa415940b981120ab405c444b84f6112a2f1c3750bc5176615685d88c6f084c31b465b8192030206ec22701b9063e0b9818e832b05cc0ca423d844e08f211cc227047107360ba81cc832305cc0c8419382e6064a322c2810c89179614085e48caf032c32b809a8cb301bc056423784fa08da086c363021a0e4a32bc08509a51956275823b84fa08ea31ac087013108ee113807f0475187e195831d0b25182e18e863486cf02dc14b81f884770d9c11d444988b2123c2248225045e0d5c1e483908913021c158c27105520ac404d43f784e212242ee4237844e0d843058237072201f416f861f03250ac61fb848308b60ac2244c48908c5194e1ad84eb044e194231fc219042618fc273465186ae01fc11d43698c0a13aa198c3690661193e326856c8c0b089c03f86048c9b0c7c1b583b68c970684130464986ae0e5a323c1770379191610b82c285930a141ee821d0591190e1ab83928c830ddc1e483ba887711dc122843b03610ad615482b48c7f17ac274463d8136002c1c4463b855a021405c45ff80de11b2220c5ff088110e624184388c6f0cdc31b43ed87860fb231cc375071118ae13f862a8c6f016c1034231844a08c231ac1c903a9061e11b844b030e0ca206fc2ad01bd18ce12483888c630154274462f84fa182a316c377072911562f484e887d3000422a83e88c570db41814629810a0262216c22500de08ca1f8c42d07e1124624884408c4f0d8c1d843fd87fa0aac0fd842d088d18961ed85688c17089c305444b844e112a06dc22701b5188e1e18621866a0ef223ac47708e9187e19183ae8c3b0dac1da461b878218661bb83ba8c170d8411d445f863e117a246c60b0919183613b860c8c07180c1c3461786ae0ec2040c081000518560e5829a8c27071c14d4611866a0f82306c09900160e1a305c48f08fd15662ac83828c0f0f1c1dd460586da08ea06fc0b901be0592301c5ed08fd105e24884168bc311fc1c3458b85521204241845b057104be09780ae889b1244226824a8adb0dec166456b844e01dc13f823a8ad3087414082c0885710b4215444588ee11122b3c033013515861e282c48abb09cc2adc2f707110c0e11383028ab309140d8455784360b022a9c247012d15360198096856709b41594407885a101a20dc4830835152e22d854989060fda22fc37905990ffe2128429092211841ff845f01720a3c15a453d811617821efc3df07fd11b6113823a8897060c11b41618b2205842c54431844e08da211c46108bd0c0e03b823a821b0c0c0864413808602ca207c2f302760e62206c3390599101619c83fb86ca0b321f6c33507710d7e1e4837706be0ee4198c33105990f7e2488456846b09ac112823485af0a0c16b435186460eca19fc06f015d0bee03a80ae85e301dc05742d781a60b5a16dc48f09190b5e1ef82c485ab11242478436859f120c22542bd844a099411985ef0bb908d6119809902a3112424783f482530ddc1e683ba81c70a0c071410d85f60b32078c35f059903b6230840481c70f5c16240df87fe1244212400f801e037a06ec27b0471036e0c1823881af050c13b809a8017121c004c46107f50016004855b0ac2183408a800b0ab21574002840b0916104c004855b0ac2057c08f833d081a11ec2108151074215ac19f83410ace0b6c193400b8012002c2ad400581e2154c06b80dd0c16036c16a856d000a15a2070c251057900962368422801704343018556801303c42a9800b001215a40788553025215b416b80d701c6103423d8421046a1572004c60501e2154c29e8025039e181c0f185630a920b6400780e10011011e22a8430801303c42a980d7008e00241f640e18082043c2a540258c0a03c42a980d7021a044408785570ad6152c178802506a20ca416782e30ac6003c07080ed0813103c204400b8016049c2a641e383c60a6a307c1e1053508d61d18152832f10840a9400988f61034071400585c203c42a98005001e002c00485630a9a15240b98235032d182e06b82d701b91816093855d01e2154c06b85590a9a002c06d840d08f61084302439b81ae036a1c9c39304a20e6a302c6050ac117fe248847c81e31584092855b0c1a04942ad81130c16152407885ff0ab1183609985568c1714f400c85610266155c07780030c1305d414d419783d6065a303c1df053518160ae814e8913026c1f5c3eb07f910460b98196881f122420743e587ca1042078c0f10c090d461a8856e8c0b155c07c855b0c0704cc2b0401d82e600741738192885f11ec217460188f61032233c3e508ce0b2a2ffc0610a9517f613c82c285df12441ff402380460bbc07645fb82ca17e62408483084d0af615e83b88bef11dc21d45f585060f7416245f3841a07160e58202837f071412781be8be30a1c05145ef88b217b624784488bd707240e945e98342072c10582028bcf0844103c1a1040d179610b82c083db072c0f640a5855a09dc0428143017a026c1ff849107e50276052825301390c5e16e8316864b0c9416645e384ee05041c345e1818e03022ecc1570bb1177e12f8251007a01d40a380a28bbb0aa4132829d0569176e14f82b68bb3022405c45d7853e074a19fc56b0ad20cfc2ac45d5855209c415c45d3853e174615482b184e20ac22e7c0d701bd) (ReplayFast.packedGroup 6 0xa74250840b0219004e276817b09ca12f4019806b04e213bc002801309ce0a7c159845908b617b422884390a92071409584eb04fa13c417b81de84fb09f4317836100de10c404b8177048e06ba095c17902550716008804a802713bc276817b09ca12f40198271038a13ac00984f105ee0ae422d8451087215240efc1b3036205dc1238245012e0e0c037848e8027071427584bd02f6139401984ed000a01ac13882b904fa18bc1b0845b08c602ac218843907e2004c0ef41c5897a13b40bd84e5006613bc14e82b308b6114421c854903fe13c40e2825308c60fc4002801308c907fe13882f7036606c41238245012e08b41c141c582f61394276829d0566118c1f8845b087212f4019800504e2004c0ff82f3036206640cd81c509d107fe035817b097a139401984ed000a0a74159846307e2102c00981ff08c9004e026801288cb031406a41ff84be0d8c1cb417b82f601ac06a846503fe1562173c3570bfd07fe27684bd04e20ae422c85ed08ae1244324836905ce06f4126825104a60a6c06283bf03fe073231cc1410c711926273829f097a09c40bb823100de02cc00d804a88cb01ac232855989d609ec302446589da12f4138817b057211642f68457092201ac06a829d05ce0d041b481bd049a0944129829b038e072c27480c5009a07ec19683be86d309740cc825503420a6c27481c703f20134062434182ee08c4117806f03d70d5c05981eb07690b9e27684bd04e213c415c845b0a9200b4235417b850a0c5403584bd09da09c406a82e709ce0a7c15a845708b2124421f846508160da4273845709220a1418a8459087e1194002803b08c60fc41158559018a013413080670376010c0bb817a85cf13b418a84bd04e212841a084eb053a0524173406b897a13b413884f305420ad422d854900d613c432484888ccf05e42f74649897a13cc27682a104e20ad422d845109e2172c275827b08d1172e15084bd04e2172615a845b0b8711442454465805a11940e181770332068427481c90bd6017c0fc426183320684130459f87920e4a2acc28504ba097c0dd839705ca10422a3c3570ce9004e0338027008600fc00980b289131394019846b810e050404d44698ca6178a035c06b001e1952205c4bd027612221a0c469006f00ec01b8002801f13b427982a1097a09c415a845b08a2003c33c42f98826019a175c19b03f10b9e15a84590bda19ca0bdc4590bda04ae3378230801f0524188837d044a0a8425e8271056a11642f6845b067a127417384e507920e4c1ab822f046605ec13882a90b9216ec0d5809308660bac17c846b0816003c095859e85cf0c4422c85ed054212f41388672817f0a1423281c302ee096c324822e80d713cc277806b09ce0cac18e85cb07c202fc32a42618cce13a205fc37709da13bc273831d0a8e0a8425e8271056a116416d85ed08ae124406a8149064e0c5414282e7072e013405f835704c2192c1d2819909d20a540fc43278456139c25e84e5006605e400285c3032300540c842e786ee0c54142839706ae08bc0bb81bb04ba0312035c4ed09e60a8425e827109de0ad422d843901aa19dc272803300d613ac11d84f105ee06c40cc819b09d2072c02d820280d712f433b84e5006613b427982a104e213bc15a845b0872114403584f106b6065617b855880d712f433b84e5006613b427982a104e213bc15a846307e2116c21c8457092203540ca804d00b601ac274819b03fa0d040d8419581aa065412980c4832b0ddc2768149097a19dc2728033000a13cc1508271056a118c1f88195009a009c033803f00860054173419586ee13b40a484bd0cee1394019800509e60a8413882b508b610e422c85ed01aa06541738049007e00a601480c485cf07d4193830b05c20e5a0cac22b02ee077c00a822f015606541ab82e7026119de33b84eb0306114c05580dc8cef13b427982a1097a09c415a845b08a219dc33cc48b09e119de27684f3054212f413882b508b217b418a81490ce519d60bb822e8ce70a142508377072e0d5c11781770376068c1fd43dd85060f74160467185060f5c160466f80de02ca2f7c29d06b617742f7822e8cdb0c741a2447b850a0c5423d81c08c3f139c277861f09e519ae17281928cd3072c10045e184d60d6c1528233046a17b412485e08ccf07240fc4665852e07e2331c29d06b6198615a85ef0465197e16a81ae8cbb074418c83b68907120c1c145db85ee06ca247c3570479122e1ad85e28903026c2a48480890709140d6448188b60ae2198c331077111ee12d839688ef12f409d863488d3060c2324151812e05441184465862a06fa0f8c0e701ca10420efc17709ca077c0d781f10336072c27441df89ca05dc00a82e3035e064c0cc819b03be080c27444618026005411c44538306112c0fa82e1064d0d9e1558366830f089c0c343ff8552176a086c3d502190b6615483fe857b0a7415e400f85b2003a05dc2ad01750ae615482b8830305bc0c041f9855607e2119c225046508be112822e856f0aa415b40b7855a02da05ec2ad017907f615581fc83ef0aac0fb41fb855607ea1f3c46107cd10f6230843c87c711ec1f1444f8916113a20fc48b083d102e245840a87df11dc1f74433890610ca228c483090110fe247843e859711a4165444f88ca0b2a125c453049510ce227824a87cf)) (q (ReplayFast.packedGroup 6 0x9c01f4435897a07bc272803304ea0da427884ef05ee007c0cd842d836210d41778491081e032c269440f810a0e6e02a836686d3007c06581ef09e6004c00f82bf09de134c1b484e9041a139c195831d09ce12f427280330ae219541bcc22b02f206442e34369897a02140f784e504ea00cc009801f05760afc0cd805504fa0ddc21c85490362103c04d41ef89e6007c1b484f1019613bc009801f042e139c18e821109d20a9c15d84bd09a6021402a865303dd0da618a8013003e0aec15f8377006d0d060fd8329888a100a00fc013003e088411181cb01aa016c14d825901890b8e1d983b105c20ca20dbc431057100ee0bb81d8803f007c25e84ed04e20ae422d854905c606dc016803b0256004c25e82710572116c2a48363010e025c33783b503d2012a171c4ed002612f413882b908b6152422884590bda007c126828504f613c4275829d053606e427381d9010e05042f1822d013106e60ee81db076a02cc1ab842c836f13b400984bd04e20ae422d854908a2116400f81b7043e139c0d0829f037213c404381410bc618e404c835705e601bc0e0846d02ee13ac0ecc5ed087e08bc118835700de0ed405983190086075a0dcc013036e087c0d0801f062a0d8c0e083b505c60ca20dbc4ed097a09c415c845b08a211642f684570922007c06a81b709e20da40dc81c1030613ac14e8340837312f41798638836f004c00f836302920c5423d839703b2063e12b829a803f12f4276827109de004c27982a1056a116c2a4801f09ce0cac111831d06f20e6c2b881b9036e04ac27682a10816063a1cdc4ed097a09c415082b508b611441cd828504f613c424584ea873713b425e827105420ad422d845107360f8e23484f0873700b427682a1008a19521bcc01f0026087c1f0811b86ee00a619d83be803f004c27984ef003e08840e5811b07c613b425e827105420ad4272803308b610e401484eb00fe08ec11c84f102ee176a014c4bd09ca00cc276827105420ad422d85490872114422c85ed03fe13c420580290466025c1ab824707360e4a014c4ed054212f4272803304e20ad422d843908a215240ff84f10816118c1f8806f005212f401984ed04e212841bc82f305fe06cc11683fb0ae50de6250803707260de41fd411b802613cc00f822103960f8411d84eb02360f8e126829a82370ddc27682a1097a1394019840b04e20ad422d8549087211642f6811b0466025c1ab8247072e0e6e17981b0823712f403784ed0542139413882b508c60fc408d8029816612f4272803301aa010c0088067007e0134014411b897a01bc01984ed04e20a8415a845b0872046c179838d036608b429f829a823713b4150840b097a09c415a846307e212840598043009201b408d810901de000a00fc01f09d609ec03f80da80d709241c3401f89e6007c0354327862a0e4a035c4ed097a09c415082b508b61144035815509e2052416ec315031f0ddc1cc41558b9613b20a8c27105421722022c149062a011412d839880d712f41428678808b12f413882b508b217b40a483150726151c0e0403782920e6200fc4ed097a09c427982a1056a11642f684570922035425083e1050a052418a8377072e0d5c117817706d200dc0e04013802601ac16e83db064e13ac22a84e7054618942728179097a00cc33884f104ee032c269808502a2139427584e702f212f401983a1093e127403880730c9a063c2b185bf038a05542ba8421008a18041f1839b003e1674072803e88ab004c03582dd06a30f6c1a842dd88aa0b72055c27701550b76009806b078a0b722bec01b01650b7625e82c10502139401982dc88ab004c277806b0ce213c422a857b89ca12f42bcc03304ee123e17b80aa88ab004c03583c50bc90f76026805508a90c9e13c82c085bb139c27282c10ade09e4275817903221712035c2dd09ca004c03583dd09e60c9c13c84bd09e209dc01984f309d611961ad81de88a701342474327897a00cc1ee84f104ee194c0ef42dd802601ac0bdc3cf0ad102ae235800b0c7101ae2798013097a01ac275827902f613c413b865301561394103c03303bd02ae279806b09d6004c13c80ab09ce0a9c277831d065605ec2788653097a032c2698085040e01340f7c5e308fa11fc17782db016e0a641d240ab88a602ac06d417b8caa01ae27984bd04d6004c06584d309de01ac278835b03de139c195831d02f60c9a103c57b00aa13a419d820683df13cc278835b054a12f4135822b09a613bc23284e500660bdc00282d502ee0b74013805d007e072c00881ee85bb13bc27884e505ee123c2be857905ba0dc2247c05509d2072c19d820485ab06cc16a822e88cb0a04247417b88ca0a041ad82a502f5123e27984f106b60a9425e826b02f6119601681de888710cc13ec40108860d9a0efc46b0016178a0bdc4bd04d6089404282ad06ea178c23e847f089a17b40cc8647045d01ae009828307960b02009c4bd09da09c4035817b09ca00cc00981df09ce0a7c159845b0872152423284eb04fa04aa232c29f0566116c2a4843908b217b425e803304e205e408681b3035e08bc27882470702026a0efc01309da05ec272806b097a09c419181df09d60edc27882b909ca12f401982710863116c2a4846a876f0f541b083b683bf12f40198271053a0acc22d8549021a04ae23584f0821b) (q (ReplayFast.packedGroup 6 0x52c0aa40b1867203c204ec35b053a099400782b50cc6116c0378451013a013e09d8375070d007e03a800e802700cc0ff400f802612f400780e3009e007c31283db09ca0b14163803304f2086c10a84eb09ce13a415181790336072409581af06ae10dc21f865c803f007c05840ad844e0a6c11c80ad0036078402540b189da13ac08f829d001e038c00982b508b217b41198357015e01ec058800f01c6013c02581e986460ed2071c013097a09c413b84ed01c613c20f1c08500aa0ff404c404f89de013c009800f01c613c42bd8013001e0a042b0417d8c0608ca027c01f09d6013c00980be809f013c00784ed053a0ad422c85ed002602bc058806f03d2085a027c4ed053a0ad422c85ed0026150402780bf815e02c400b804a809f003c00980af009e01bc10b404f83c602c201bc01b0325003e00984bd001e098c138827709da00dc278404580fe02ba017c54904f9003e00784eb003f01fc022400f89e6007c0178013017e003c2fa804f09e104ae10d821509ce13a40bc819b0cbe08ba027c1df0979003e279801f0256139401780bf067a0a9400984bd093e127427682b508b2118c2f683f1045e08cc0be817900de01c4273800f015a083c021804f09d104ae05f82a50026043427682b508b217b408f8232817f0d5c1ad84f1062205242cf402f854a004c25e802d0066139408684ed056a116c22880bf09a619e418982a5056a11642f68013029200ba086c21d05020b0a05fc2a5097a00cc272810d017e13c4189802d056a17bc331845708b605dc04a82ef092211440df83870426091420784e8817f12f401984e5062600b400982c9050a052427682b508ae116424885ed045e02fc0bb82130432070427484e700aa0982086c31306ae0d6c27882850292043200fc4f3097a007c095846509e107160cd805504fa10e40d8412b8256004c097c283006d04ae00f84f3054a004c25e84ed056a102c22c845b0bda10e42a4812b09a604bc1ab815509ca0714179810d03df094c06041c5836606c4116855282ab0a1418a810c825f0a9419f8232825712f427982a5056a116c2a4801f010a025c08fc06f008904361bb839682030754029c2950749011600980ae803f007c27684ef09e6004c25e803309ca1914273831d06560114278835b0b3604bc0a0861e808b004c140803787960b1200fc4f3054a12f415a845b08a219e425e82a5056a11642f682db087e115c17784ef006613940168013062a052400f84d3005f0304012c28504ba097c0e08547072d007e25e803309ca0c541428031005e021400f802d00aa0f7402f84e909ce068418e81c102ee075a00fc49f093a0ddc05b83970532029c05483570752053c000c0250001004e0808013003e13ac01b81c509d900de25e804509ca09d415c803709e212f402284e504ea00cc218401f897a011427282750066007c009805309da086c10a80cb09ce13a426981790336015404281af087209f2029c03709e212f402284e504ea00cc14e8431056900de080804500a6007c250803709d60edc22f8236806f040425e804509ca00cc00f810d006e13b2080c4f3097a011427282750066007c009810109d6047c27682bb042a032c27484d303360154042827d087215240d7809702ee01bc11c411f820213ac25e804509ca09d401982a1056a116c2a4823b02550406152810109e20d6c0aa84bd008a139413a801f0026086c10a80cb09ce13a4269817903360154042822f059e09f2080c037020213b201bc01f0622089425e804509ca09d4029801305760854065803709d2134c1b982ab0336015404284428203007c18882a5097a011427282750066014c19e8013093e127415a814908b2116c23183930bda04041f8835700de01c4039822f02f2139c107836109d1011608f8559003e004c10e811f09da12f4138821909ce0a7c15a84590bda014c02286170465011600f8013043a0114278837509da07bc25e411f89e6007c009821d09da12f4138821909ce0a7c15a845b08a20114278811f09d6089c13d86510bc5047e00f8013043a13b425e82710432139c14f85c8808b1954142801f0026087427684bd04e20864273829f056a118c1f8845b042613a41898053067a127c24e8045020200b4037807100e60d82029c01f002612f415f84ed04e20ae422d854900a60f54278848900a6047c2ac405380260afc25e84ed04e20ae422d854906c61394019805302550da603f80b286c713cc08f84eb002612f415f84ed04e20ae422d845104f6014c1f143618826013a10bc23306ae0ed208fc11f0786007a0f7c21309d20a7413882b908c60fc422d845108b210fc19e849f093a01bc03880730166010c31f804f045a02541c3411f89e6004c25e82bf09da09c415c845b08a219e4029c3c9003d013e033806d00a6013c08f83e90829071615d8604820312f41358549059e11dc3218232807f0d841d8401f820200fc009801f057e0b8a080c013003e13bc25e8217041a1394274803304ea066c08084f105ee10b2080c01f0196004c00f821709ca0834274819b097a09d4019803f057e134c042805504fa10e42a481b10cae0bcc09d8363072500fe009801f05760afc27784bd09e607bc272803306d213c417b843509d20834273832b063a17342b88101038a0de42d6857709d601842308581004f) (ReplayFast.packedGroup 6 0xdc26282710a2d00de1358265098d007e0328063023e0752007c01f001d007602a82ea801f02bc00e80d1001d007600e800f05e2003c00e862b09e6053427884ed0542014c272826d056a116c21c845108ae1244177800f003a09fc1138077018e194411c846d09a6013c172803901060094274829b039600dc0594039801e007403b827f08da08e4172817709da13941368227014600b401c81af0326066c30a84e880a713b4150814d09e209bc15a845908b610fc22884ed04de003c01e805306260a8400e827f044e01dc06e865102ee013c02e81c3082618fa029c053003a18ac0074053801e007403b8052835b0a540ea405389da13bc27982a1001e007413f823908da05dc1ab814d09e209bc02984e701b6139415982f708b6114421c848280a70a8415a8459087e0b6c18e805303a1053611d801c813b00d4046809c81e30c7c2b640a184be028200ec01f0039015e062803b80ae000a00ec01d015d00960cd839a803b00ec01284e509d603c400e817702f2139c19181ed09d2066c0a680c7001d053627685dd04ca115c24882ef044a0aa4269805506ce09240f5401d89d613b4132829d004a13942ee845705de11642f6845b087203c421f800f045e0d5c00e81b3035a091c0a684e7018e134c1da831903ae074402f811e829b07a401d401d83fe13ac2768265053a0094272803b0bba11642f6845b087203c40a684f1045e003c0a3838106ae0ed4098801d0b6e0d3c2da41ff89d613b4132829d0076177422c85ed01e208bc1ab81e8829b003c14483d5040207fc0bb817909ce0c8c0f684e9033606c40168311029a027412f839883db083c0f641ff87aa0c440ff420187aa128417981ff02f2139c191835f075d07fe0078289045e0d5c1bb839081e3003c06384ed09d6099401284e50bba13cc07884f106b617bc11282a909a607640d5837503d7115c044844c83b3116c22881ea81e300ec18880f1001e0a241bb83c9073100ee00f803b015d05fe1e0837707710176127825d014500ee0078075001e031c269805d007600e40bf81b9809602ca0bfc4ed09d60094272802d04ca0a7415a846307e2115c24882ef02fe13a40e5818f05f2013419d8208834b0c2c166417f83360154100403b89da009427284eb04ca0a7415a84590076139c0bc81d8807713b401284e509de13ac132829d056a116c228845709220bbc007817f013a13c40d280a3049a093c01d8615044100ee229803b03fe13a20d2c13b06ea156a0bfc00f0942023405980490005017600780c709a6003c02e8035007205fa0c7c255053505fe2508002813f072c104405d89da13bc279802509ca13ac132829d056a116421f845705de003c02e84e70446199c18e8179000a13c40eb81d1013a017c14b8083016d017627584ed04ca009427284ef053a0ad422d84f308a2003c02e809d09e20bdc1ad81ea813b0a240a680a280bb13b401284e509d6099414e82b508ae124417782590536072c11084e908a600ee0cd8200804b003c276805d007a13ac0078313004a01d401d406b831e08c201dc00f050e01ac04f825d0116070c26982190076139a035c00f050e0a7413280c709a600ec273821907ba070c0d084e9056a05fc222845c8077099414e82b508ae12440d28459087e003c143803b042613a40e480b3008617ac0ea8177063207041a983b28077099414e82b508ae12440d28459001e0a1c01d81bc804b003c27584f300d601d414e8265013a13c401282b480d7003c143829d04ca031c269806b09ce0ad422b845b0922114400f802509e20d6c2f78177034a06f40e0821305e613a41c18055039209140fc41a5834218c4130402588b217b4007830f029600920c7c177038101ae00780c709a60f7410c8287053a099415a845708b60bbc2488451003e063c278835b0bde05dc0de81a100d613a20c7c00f050e0c3c0e181bf04b605dc2244103822a040c072800280bb017400f80ae81c70234001405d89d6003c06384d301c601740c781a5043e00f40d0818f09da13c4132829d056a117423a845b08a21164273800f050e07640bb81c105e606e40f5c375070506e617984ef001e0d5c1da831906860cb42ef83be834b13ac0c784ed04ca0a7415a8459087e115c248800f007a139c00f800f050e00140d28261037a070c16f857d0821063e2768265053a0ad422c85ed08ae1244177800f07ba063c01e81ea831f082c2748201048e02dc14b81fb065a0efc0dc818e840302241b341eb89da13c400f8265053a0ad422d845108b217b422b849105de07ac27481a103ff072c19d820083d70f74007828702fe0bcc0ff81bd02ee07ac11741ff84ba06642f88367027618ca0bfc1c30332095430981f880bb13b427584ef01c613c400f8265053a0ad422d845108b20b6c22b849105de003c063849f093a13cc1f0835b0bde05dc02e84e7063a05fc1d283ab073a0e7c0a7837508420e0c17a846680bb003c01e84d307ba003c143805d041613a403581c105e60e0c124824506cd01ae12e81990be20d9c09d806a80bb01742bf41a5801e0a1c026805500be13a40d08203037a071c0bb85d6825707f40fd8247023f0a5c05b40e3801e00f400f861909da099414e82b508b217b407140f18296003a02ec1bd034a068402e40e3801e038c1c7838d004b00942f840e3801e)))) (q (q (ReplayFast.packedGroup 6 0x262033c37500cd005e00b801b047103c60788330829f15b41dd414d84a609740e04013802602e2082c117018903ee14e866081eb032405740f3811e000a06ec26904e6133a051c3d3013f07bc162409786b6180c117409586ea01aa041c033056101f61ad817c80e30854163406b84d20d6c152817c80cf021c306405d85020b12029c15701120b640b1404f831201f406e404786b60e1a020c4c10bca12fa01bc1410bc1003600780d3001a003c01b83c707660ef40208145069605b2020c4ad014500e601c83c707660b8430382570c1215b201bc031001e003401b8041099100de01b80410a3d00de01b80410a3100de01b804187a2188201bc52702a21492009c3df0bb9003600780d3001e00dc0068013008e131c27c80330082123c2904047801e004c006803701f6010401c8357008e146c10384f680830f643134013802600dc26385170a46003427c8033001e11940948520806304a4007402584be0312009c00d006e009400984bf098a133417b85dd06b60762009c00d006e004c27b8033091d004e2ee845b08a210e42a485c3002613fa012c00f001a00dc033833d001e04a4294851b01ea12cc25784b109fa0a942ea80850066115c22c845b07ee0bbc248843f05b6152409d8025012e144c037807300e20cec09083bf04b60dec2b680e702620d5c18b8041020a1424089809e801b003c006803104a2181a023c5dd08b6114401c835701e500c6006828504a200dc007804f098e145c291852101921374042835b054a12a40d481410bc6077c11a847d08fe00c403882ef087e0b6c04a805500ba011c282404f801e00dc0a2800d001e032414281a900a6131426684bb09961254249804e80a7003c14280530a36020c2ea4053801e0a1412883bb02d201ac02985dc80d709441df85dd08ae124407a832d049a0a6c0e3833b0a2601540fd400d801a01ac007411f86020c34166406b828a01ac25580a280d701ac07dc497014501ae03580fb094a028a07dc3c70bba116c22882dd01e7178c25980a380720f1c1d982e10ada181a035c35700730f1c1d8400d801e051400684c50a2e175422d8451006e01ac26285e30072146a035c5170baa01ac07980830a3501ae28b85d502d2014c1e6851a801b003c01b8145001a133429185dd08b6114403580a30bc60b7429440a38bc60f34294406b8a4617741ab806a81270cec28a406b80d618b429480838242014a035c169079a14a4029c45b08a205041ba863905e6014a01cc3150071003600780370352003426380c909761254249800f009e019e09484ca809f02242ee845b08a2115c1778459055208941ad85ef06ea02541c1844d00aa014416882f5033e013c1ce839f089d0176026805500b9011e02080290945007e02a811f03f50036152800f006e05140d48047001a129c25480c9010e137400f82dd0126148200fc35706b60c9c290400d808e003c0a285dd08b61144006848b05ba03d2006c047001e00dc0a282dd003e0a942ee84590bda08cc038822f001a05bc042845b08a20b6c21f845705de06a4245814c803f02142ee846307e2116c2a4845709220bbc19e835706b60d641ae8193029e007c04b806f045a04c407280e700ce0cac28481f1063a171a033c06701f615bc041856480cf019c051401f8bba115c17784910326021422c85ed054a01ac179801e829f0d5c2ee845b0a9202642dd85b300de08b41d181310b6e16f407280e703ca1042079c357064d011e15281a9006e003c02384a70952032404384dd079a14841ad80938282077c11a85e3006201c423e847f05de10fc16d80950082013402a850500bb17a42874047801e00dc0a285dd08ae1164177804701e601740a083cd01e9017602e82a50bda08cc0498071045e00340b782db087e06a40a0814d895e010428481a10129028e05181ba80830c741d583a505320a5405b81d5029e0104028800081e7177422d8451001e05a402e80f3091603d606484e081e7177422d8549010a026c01682a508b217b4117817708a2115c24882ef0352122c0c981c1061a0dc42d38063012b02dc14c804e80bb0f340074047801e00dc0a2805d06ba0d641ad83570bba118c1f8845b0a9211642f6845709220bbc01b8145010e0f3406484e1032603cc179801f012e01bc116813101f603d400281b50abe04cc2aa401f8bba115c17784910326117423a84590bda10fc152802d006202541188177037a011c284831d003e0d22023c4b1095e06a40e7820b0302144c0238055081e067405b82cb052e0cbc0fd40f3810e0d6c1ab82a5067a01ac04b806f045a04c407280e700ce07040dd80f301460cac0a685088147082c05980a30a25019e20880b30086019c0d0c04d00aa17a4289406b805a02540354193833206842078512829b0c742e081330b45028e021805500cd020e0f380b280cb015405b405d86b60d5c2ee845d08ea116c2a4816900ba12cc064808709c20264037822d0262039c03282f301060e8c1a1832d0ada0efa041c5af036a16c2032c45b0a92021c04c806f0262039c072809b005a115c24882ef00a609142078513034207040e1820b082101760b48315072e0dcc029c45b0a92115c20b8087013600b408480eb026d013e16d85ed054a08bc11983a9074a00340a7831d06361084217818080730ddc1e68398806f) (ReplayFast.packedGroup 6 0xd1c09d82f3080a0e5a0c4c377054203bc288412b80fe033c00740ef80aa0adc22b83bf05de1244196812a803f007c29782310112055c22b82ef041e02f429c804d067603ba00fc2af07c2007c289820b0c29007e15082af07c2015415b8457077a124400f832d0339061603f80cf02ea0614320818f0a7214bc0ab8220830b1904150818502ea0a840c7822f0a250616320817500fe033c0ec82af011207b40c7837b0a5a062429582cd04320c840c281e103e908c62ee81b70a76058c2994221834a083c110845702c606dc299422f82ae0692116c1b70a61069615b820f08ad063e19b818e8313015413682b30336115c0c4849106cd042e0d2810a80ff08b403f405384e204f4029422d816a0abc0ac80d4842f0fcc2a482ef08b6085a03fc07f00190886150829d0a75085e2e8828f0c75083e24882ef00aa02f405d82470cc9072e04280bc831f072c107818f0cd107e60a381f882eb03b40ba800e84230ed41a783b0839304fc0e441f383e607d40e58220841301d40594205839608120fec29d045d03be0e5818f041100ae077802a83f300f42f841ef806612020bac17503de060e116836882eb07bc03fc22700fe0a6c1b78175030507be067824080ff089c1b4807f0c1e08f20cec24703f9062620182ef088a115c0ce81f8803f0bbc2488189003d078612d825704a20a6c0f0856d060a06ea0c1c56d030507a619283b483af02240ab80bc82bf1584128820082b7056c0af858883a705742ca40b7888e101c05b404784d2011a0e7c13f039d037e0ab808901bd073e0ab8591024f049c05740a180ea0282076c26f027e03b2050c0a103d903b60ab80ec8393055c0b241b9815e01bc04a41b3884e04740b24183881a0efa0b8c26f02f9058e0c181b281db0dd40448135083a108c07685d9051e0ad202fc05504e60dd40ab808902de02f2028c11d0cd900760cd805e802f007400b804f81a20bea00bc01d002e0d5c2b5851704c204fc00b82a304c2055c0288179039202240ab8419083a105c21f80ed084a02e405e8165052e01840e94017809e098400e8163039e005c28b416382ae04fc0b1404f809e04fc1304103877e0444081416381120dd41348387037211f2028c08902ae0dd4156822504d20d6c0e4841d082e03b41f3842508fa02f40b1838900aa01440a982ed083e05c20e4c08906ea04d2027c261003a08c41be81c9023a147c311804e839302240ab837502ca10940dcc417026906b60e6829a80bf01540e4805e809f177c0f6401780ea09fc0f7801701650076118826301ae013c00e81ad0c4a126411c401d809e00740d6c1cf0435007606b804f001e0f140388375027e0ec41ab801c832b0dac166401d803a130a027c0d7009e133203ec28104220b0202fc21701790076139801d08820e1a027c00f027e017c02780d700f903362fd838680fb1314264826906ea01f202fc17b00bd013e02f804f039e033206ec11d02cd033603f81b880bf003c06b80cd097e03740ca81ff00bd06561ad84c480bf017c2688375027e07a202fc11d063a0bdc1a4847308a211e421e847105b610fc23782ef04e60a9c0eb83a5032a0e2c14c81ad00be056c05d40cd839e033200ec1c90039035e06b800e83ff0f3c31041eb823a07aa080c43f05b6040203ec2a3063a0d6c03e838703fe01bc23f80b3087e010c0d640cd80fe02cc13c8017019907ae0a1808506ea055c12281bd884e0592070c09b037a10ec1fc4071879e0ccc10a807101c20b02005c27700660bdc04d800b03d50a1e1ba813f070d098e13184c6848b050c20d813483ef09140fb426384c2035e0a1808502ae0dd406b8134849f01fc12742618462003a11cc3c3047109561b5840c849f0dbc2364231843a08c2119c0cf05e1033613c846d0cd603320a2c3d304660b12090c14501a60482118c16b046209020b5c145024304840b5423180fe08c20cac2730329093602a81f8846308c4057824182b20032118c1cf046107fe0ff838684730cd432783b8846f032407a823580f603cc060423384a20eea118c0b3045b089c14d81cd0096005c19d8251077d08a614d833b0399088e0a08628843f04441df421d819e0bea0c3c3b504f6061a10dc3c505c5085e19481f88427084c2d640d7810a050c20e8417001203b421280d7017a018c0b242138b1a0afc2d5420b84ae0eea103c2070b2506b614681ac840f16f415f85b8840709dc0a18388837b09dc0de4201878a0eea0ffc48d074907be0d9827f0cd60c0a050c251014100ae046802a83db0eec30883be83d70e14120838a83d30a9c0bc809683cf01fc23641df84ee077a0f2c2770c71067e13b846a82e305c40cf40dd84ee0372066c2790471028e06680a282e7031c057416182e601fc11c415d82c2056c0ae8586836709fc0d941d982ea08a414d41a585fe06920ebc3a7051a0eaa06cc26f0cc5008e06c8022800f036400382d3004610242e741d187f60e5a0dec0850c7906de13682b8836b0c2c1cb41b380ee08e20c0c26f0572060422e41af87e2118a0d0c20d0581067614582b4832709c401981b683130cb41de40f1876603c41d8416988a215240b440db84de162c2ad406784f6112c06d835700de019a0c0c475068905f615082b482df100c2228401055a01540cd8433052207e20b6c33b077905a613b85e305ce)) (q (ReplayFast.packedGroup 6 0xaa039c269012d01c608e80df02ca0a3c2148423056d016e19d805b004901ae076800e80c303240b54053810a0812009c0130083032c02e401d8196027a00ac13d027e132a009c05301a601cc0298001001e0344020815701120abc00984c90c4a12fc1a884c1002e132c3388215003a130a009c00f02ae0abc09e8013002e005431283db00e20fb412885570a0200bc27a401586fa0abc00a83c50bca13ec019802f014a05fc288401380c20f5c009406180c2189c292862509f90186044813d02ae01dc01781a307e60fd4177843f03ae1764030828f052e0ecc18c81d500d60c8c29284ad01620612035c50903f619c2020c00f01060abc00b800f078a055c044806b023a072402081f5084d020e19e811d0112055c041807703a213f41e285e50435020e26583d7092e02c41d84077806609d409e81bd013501ce0d8800080d70dd409f811d0aba17e40e4405382be0002010c03305ee157424284870bee00240c740158a4a005c283401387b61492000c01509c601ac2668087096e12d4010852304e201dc2948083042e08ec28e85dd0026115c05380a905de02f4094800f027a014c0d2809b02a601cc000408380ee14a400a84e302ae00c203bc06b002a022a010c01500d602ec0458528802b01ac2668087097200542918271004214a411d851d0bba116422d85ed0a92052403b8285062a05541ab836501f604ac037817701ea003c09e809b005a06741664077802a148c0108529047614742ee845b0a920a7403584cd010e13fc041820b027a01bc013402180d6133400a8523010e064c27f80210a3a019c13d850b0ba6046c22d402180d6133400a8523032613fc0a0837504e20aa40438225045617741fb8457005a11340cc806b099a0504043845b08a207941798457082e0dd41be8020804f00340574021820a04dc07580210382070c013811704be196c1f08355043207c4083402781860094064834d07c10086128825300410056065806b099a02ec294814104ee0dd40438007034615e401983eb0a4e02ac01380770496066c28a8215002901de1e78542804f0f3c2a240158bfa06a40cc81ab0a9e165c0c88015004e17ca035c06b0a7a138a035c06b009e148c2ee845705de087400781d700aa145419d83bf06ee024a035c04f0a46147403b84e301ae142c1ff845705de01ac28a80550466075c00740938a5205d417d406b809e148c03b84e301ae142c14f851d012613fc13f822700d6192c1bb852902ea040206bc51d0126058c27f407780ee1472049c04f0a4606dc119845b08a2013c291826d001e024c11d8528812715ac1ab82868117022c27180e10126035a070c08b001e138c29180c182ea05aa045c4cd09c6056407080c1011503860078085028609dc29181ef0117055c04540d7899a001c0608145001d030607081ff0a4d008608b80c48003008400040bb86ee052414180bb07960e6205dc12f0196138c06884cd010a0a0c179831509fe09d401981c50a2a0f2c1ca81a106ae142c05d8200811713fc042808b05de02f402680550a2a0cec1df85e706ee148c2948271042e088c0ba833e8117109422b808b0baa148a045c4ff000e024c09e808a8127034c007408b82ca04740bd852680d7097c04584e3077e03bc0494007809e001c02e84d5028a003c09781cf09f90176060825f022e030a003c14501ae001c32284c10502003c02e8561099a0f2c265813f06ea01ac02284c4800f035c14081450ac2191402e816f055e001c1e58529002e043427140078c8a01740b7800f023a0cf4195831d0426003c003813d040d001e07f80f901ee03f42cc85830b0a001c2a8416f801e0f2c28481cf09ae0436060825904be08a41df40d7828a043406b816f09bd035e26480d7025e14920b7c4ad03c101960b7843305260192105c2750a9900be02a819b010a00bc0d1420584ea00cc0e242018476147205dc2a3017507f62a581a483f7141c10a850081c3021413b814305ee00cc07041f586ea09120c7c18f034506be22d8451050d05ce043811a80ef01dc0b9406980d20ada0bfc04d067606ba058c0b102fd078606581d3846a02ba0dec549037906c624d81b0820301dc056406b80d6010c151831d008e0d6c080847e80d7196403541798a4a073c26f40bb82f202ea0e8c37707960eea0d8c185078a0ecc170856d040106be106820482bb007c17d4025804a0efa0adc1d302ba056c2c741a5827a18d20d1c2750acd04660758118833b068c0e04069835e01a2082c3bb077a097c082418f8486091c0d84117822e0efa0c4c0c9008906161e283b082d30a8415b407f841e115c03f412b84ca07f208dc14102d1019e0a08066819f09a423240bb84ce0b5200fc01f03b202de05b833904aa07a205bc1d9077e0dec2b683250c3901fe02a81a505720a3c145823f01760ca4126401f830a01fc00f8175019e046a00fc07f030a05d4067801f031204ac0ce832d06ee0a240ec81e1023a074415b82b90bba0a3c1458243031e015405b81fa83a30cb41bb846308ba10ac23a834705e6055c0b28339027607420f0c5370112055c02a80ef017a0a2c1a0419d86ee0efa0c7c22d02c614d20c4c18902ea01fc06781850237046c00f418982ea01fc0678185003e0ddc150812b051207641df832d02ae062408e82b708c61174215847502ca) (q (ReplayFast.packedGroup 6 0x75c02681ed02da0cec1b983e10246046409c4019801a004c00b80050996000c15781470141005e002821d0995004e00880590005004600680050006126c25d84e106ea0874007813f0022000431184df01b601d426a81f9007a177c0a3808d02050046001826f02e2014c0d7400d80620ddc002800d015212ea006c0030476008c2ee845d08ea186c00082a106ee03bc006815d0c820efc014832d0a020144288400d8052130a005c3c1007d001600182af000a024400580d5001e025c006825106e60ddc0088001015e02fc09681d903d1004609e8087000609c40be845708b6105c2a48135034a055c03784e1015a0544011400d80060abc00280910016035400783bf0222049c0ad400b800a003c001827100b60764005800d022e0efc062802104b2023c02f8009004601bc0fe85dc801b016c0ec8257016e06b2005c10503b20014007813d010e000c13882af000205f422d8549013600b400583e103da0cd42b6802502260c1c09180a48017021c0018271000a003c09e800102fa116c2a4809b03b20ddc10f802d0125002605980490451001e1d08003055e07b404b825106e60b34023824f004500160ac800304e2024400380050192003401c8129000213840be819308b6020c26a4005801200e400280008013001c094805d09c1001e0ac8091000605ac006801f0305001600180af00de03640228022800700440018017000a003c00483cf0082001c009805506b6137c0ab80cf0bc601ac23e806305de072a003c0030026005c02a8005001e050c00381d906b6002415f804100320dd4067800b006a00b426a8177023e06fa00cc005001e04740018005002e003c0ab806a802f000c002800f00120f3c1e58041009e132c2708525023a021400b815702ca109420b820f026a144c1b98028802f00540074007800600140078009079e0f2c02081790026013c00a800703720152003c04f002a001c05e827509c2021c0ab80af00de02642a481b28013000c00e8011000a003c00180130032005c270805506b6050c15280950bc601bc23f8487016610fc0048043033e00cc26a85690bca01f426f84d70c16136200cc0170006013c002800f002a004400981d902da0eec0a7825104ae06b41de824f05820a6c1968023038e077413580b300de17840f18512802f074400140118006013c02084bb03a200140078003009e055c00984cb002a01541ad837504d203340ff811d099100160908003800a131c10e8005098e004403a82090032000a008c0050a7a131a002c0050022018426e4011825214840ac8091002e003400840178252148400b85050186143c017806709f10016048800f0056001426e4011808a00e40578023000201bc01b4005800a148430d823b012212ac008800d03a5004600886410a3d004609e8087000212ac19e837700220efc27c832d0066068c08e83f907de11d4036866d068a010c282831900ca015c0c681f280230cf42558377022e031412c825d050a025c032805707f60c24074818b05d206ec19581db053500160028001004e008c11380110002009c011818906fa147c00d84f90066077c1ab81e704a207b200dc22700ce18dc0d640118af213e4033805b03590016255805700f602cc00d8011000a01cc27c40058af200cc28f81df000a0d5c1084073823e05340628113021e0292013c08706ea05041be822b01221784067804700de00b423e8417004e0e842558159020a04dc03983e080bf01dc04081cd009202ca015c0b502b21374007802b0a4203540e7402b89ba003c263813d0292056405a802b02ae03542c8402b86ee02a200cc04900321414015853d09b900ae03a84ab002e14840a5809707f604c2001c4dd001e12ac07181f909f212ac001809d0056148402f850e8127052403280e7021501ae009827700aa0d6c05d4055804609e40b08097049e0b32011c0230a2e015400780d305ae028c1e9804f000e146c26d82c7098a005c281820d005e143202ac0230a2e013c262804109b607fc0e8851903d6146a011c0b9001e01ac26d80c1018e131409e808704e20154000861b0c46146c28c83750572115c22d8463082e11442a4842b0126026c06e8023032d015603584db0172003c06080c7098a04f40438271094a05f422b845b082e152404d802d00aa190428d8375026e01ce091809e80ab01ac26d81050182031c26283a10172003c09e808700e613dc15783e106ee0a1402a40c180d6136c25281d2817301ac26d84a5046d01ae02c851b0062016428d837700d604f426280a985120152035c0590a36186c000815701120ddc1df8029065a14340b4845705de105c24880b9026a0a5c0fb4059818201aa015c059005501e603c80a88057069c01540c3844e1852011c3e5004502a60728130810709ec0b9406586ee02a202ac0830151014e1ab835b0ad6136a017c19b055609dc0428055005e014c13e837f00c902f626581cf0975008607980c480170084124800a813f03ac04f40bb86ea04fc06640b185c2053a041c3650105015e0798056813f0294183809e81570f0c078407182ae01c2054c3bf03b21032053c5a50b5204cc2d040a582120494083409f85fa0b3204bc33906f60efa049c3750405008e011813681170f041d94083829206d203bc227053501ce13a81ee806b0a94039402b806a) (ReplayFast.packedGroup 4 0x3429e8009000a125c00580010022003c001811d0992190400a84cb02d2116c22880068013001400580010022003c0018013004609942ee845b08a20024265835b050d002600180130046177422e847508c610ac0028497001600040068377002e190408b83bf099203141968259068a0e8c15e806f0012008200bc011001e059c09d83bf043e04540534013800a004c11d84ca8027001424b800b00020044007800306fa05c422d8451002a001a005c011001e0034002800303b214f40098023001602ac26584c904de047415c845d08ea005c1da83190692061c17b84be802f004c1b68022802700640098003001a14f400885dd08b61144132800f000a006c0458016803707641d680b08033004c00185dd08b61144132800d0a7a0044007800507620f0400bc2870995004e001800d0a7a004400980b300860a74007800506ae0ec41da83c107860c6426584c9023a01a40c0804d065a0092009c003000a003429e81d90022003c03782bd06ae0ec41da83c107860c6426584c9023a060403d832d00760092008c061001b003400280030022004c25984cb002e003c00c86230a4a01c409d807502ba02cc04b804b032a01e200cc013001a000c0088017001e055c03f851301120abc00c801f0a120ffc22b82ef082e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14765 : (runProg 5 (evenMask 217) (s14765,get4 s14765 0) p14765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h40 h64 h78 h84 h87 h90 h93 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u95 := (R u127 (R u93 (R u87 Z1613 87) 93) 127)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u89 := (R (R (R (R u93 (R Z1515 u77 77) 93) u94 94) u95 95) u125 125)
  have u85 := (R (R (R (R u93 (R Z1516 u77 77) 93) u94 94) u95 95) u125 125)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R u93 (R u87 (R u85 Z1070 85) 87) 93)
  have u69 := (R u93 (R u87 (R u85 Z1082 85) 87) 93)
  have u117 := (R u93 (R u87 (R u85 Z1083 85) 87) 93)
  have u25 := (R u89 Z1254 89)
  have u73 := (R u93 (R u90 (R u89 Z1286 89) 90) 93)
  have u121 := (R u93 (R u90 (R u89 Z1287 89) 90) 93)
  have good : Claims4 f s14765 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2043 u111 111),Z3463,(R u1 Z18 1)⟩,⟨(R u90 Z505 90),(R u107 Z2273 107),Z3860,(R u90 Z505 90)⟩,⟨(R u84 Z1034 84),(R u84 Z2664 84),(R (R Z5481 u22 22) u86 86),(R u84 Z1034 84)⟩,⟨Z1754,Z3067,(R Z7169 u64 64),Z1754⟩⟩,⟨⟨(R u1 Z89 1),(R Z2100 u72 72),Z3601,(R u1 Z89 1)⟩,⟨Z614,(R u45 Z2332 45),(R (R Z4332 u22 22) u86 86),Z614⟩,⟨(R u87 (R u84 Z1232 84) 87),Z2772,(R (R Z5500 u22 22) u86 86),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u107 Z1815 107),Z3158,(R Z7503 u94 94),(R u107 Z1815 107)⟩⟩,⟨⟨(R u1 Z195 1),(R u43 Z2213 43),Z3680,(R u1 Z195 1)⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R (R Z2482 u110 110) u111 111),(R (R Z4958 u22 22) u86 86),(R (R (R Z773 u77 77) u95 95) u111 111)⟩,⟨(R u27 Z1423 27),Z2847,(R (R Z6270 u16 16) u40 40),(R u27 Z1423 27)⟩,⟨Z1887,(R u127 Z3291 127),(R Z7799 u95 95),Z1887⟩⟩,⟨⟨(R u8 Z356 8),(R (R u107 Z2241 107) u111 111),Z3763,(R u8 Z356 8)⟩,⟨(R (R Z907 u20 20) u26 26),(R u113 Z2553 113),(R (R Z5219 u22 22) u86 86),(R (R Z907 u20 20) u26 26)⟩,⟨Z1636,Z2984,(R (R Z6857 u40 40) u95 95),Z1636⟩,⟨Z1976,Z3316,Z1976,Z1976⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2048 u111 111),Z3488,(R u1 Z41 1)⟩,⟨(R u43 (R u27 Z531 27) 43),(R u107 Z2278 107),Z3866,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u84 Z1040 84),Z2668,(R (R Z5485 u22 22) u86 86),(R u84 Z1040 84)⟩,⟨Z1772,(R Z3077 u64 64),(R (R Z7334 u16 16) u94 94),Z1772⟩⟩,⟨⟨(R u65 Z116 65),(R u109 (R u107 Z2139 107) 109),Z3618,(R u65 Z116 65)⟩,⟨(R u45 Z633 45),(R u45 (R u43 Z2383 43) 45),(R (R Z4351 u22 22) u86 86),(R u45 Z633 45)⟩,⟨(R u90 (R u89 Z1337 89) 90),(R (R Z2783 u86 86) u117 117),(R (R Z5506 u22 22) u86 86),(R u90 (R u89 Z1337 89) 90)⟩,⟨Z1837,(R Z3181 u64 64),(R (R Z7652 u94 94) u95 95),Z1837⟩⟩,⟨⟨(R u78 Z291 78),(R u43 Z2224 43),Z3708,(R u78 Z291 78)⟩,⟨(R u78 Z806 78),(R Z2486 u111 111),(R (R Z4962 u22 22) u86 86),(R u78 Z806 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R Z2866 u40 40) u64 64),(R Z6725 u40 40),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z1892 45),(R u127 Z3295 127),(R (R Z7836 u40 40) u64 64),(R u45 Z1892 45)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R u43 Z2245 43),Z3773,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z929 90),Z2574,(R (R Z5466 u22 22) u86 86),(R u90 Z929 90)⟩,⟨Z1671,Z2989,(R Z6870 u40 40),Z1671⟩,⟨Z1985,Z3325,Z1985,Z1985⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2080,Z3501,(R u65 Z62 65)⟩,⟨Z565,(R u45 Z2306 45),Z3881,Z565⟩,⟨(R u87 (R u85 Z1178 85) 87),(R u84 Z2672 84),(R (R Z5490 u22 22) u86 86),(R u87 (R u85 Z1178 85) 87)⟩,⟨Z1779,Z3099,(R (R Z7354 u16 16) u95 95),Z1779⟩⟩,⟨⟨(R u8 Z152 8),Z2177,Z3639,(R u8 Z152 8)⟩,⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R Z2456 u40 40) u64 64),(R (R Z4359 u22 22) u86 86),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨(R (R u90 Z1359 90) u94 94),(R u127 Z2818 127),Z5800,(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z1862 u40 40),(R (R (R Z3207 u94 94) u110 110) u125 125),(R (R Z7735 u40 40) u94 94),(R Z1862 u40 40)⟩⟩,⟨⟨(R u8 Z305 8),(R u107 Z2229 107),Z3722,(R u8 Z305 8)⟩,⟨(R u78 Z816 78),(R u49 Z2525 49),Z5043,(R u78 Z816 78)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z2881,(R Z6775 u16 16),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R Z1964 u40 40),(R u127 Z3299 127),(R Z1964 u40 40),(R Z1964 u40 40)⟩⟩,⟨⟨Z463,(R u43 Z2249 43),Z3827,Z463⟩,⟨(R u84 Z1016 84),(R u49 Z2588 49),(R (R Z5470 u22 22) u86 86),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z2993 u121 121),(R Z6880 u64 64),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z1993 u110 110),Z3399,(R Z1993 u110 110),(R Z1993 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2087,Z3574,(R u65 Z67 65)⟩,⟨(R Z588 u16 16),(R u45 Z2311 45),Z4088,(R Z588 u16 16)⟩,⟨(R (R u87 Z1199 87) u95 95),Z2734,(R (R Z5495 u22 22) u86 86),(R (R u87 Z1199 87) u95 95)⟩,⟨Z1784,Z3103,(R Z7388 u16 16),Z1784⟩⟩,⟨⟨(R u84 Z181 84),(R Z2203 u110 110),Z3654,(R u84 Z181 84)⟩,⟨(R Z747 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z4364 u22 22) u86 86),(R Z747 u16 16)⟩,⟨(R u27 (R Z1386 u25 25) 27),(R u127 (R u87 Z2831 87) 127),Z5850,(R u27 (R Z1386 u25 25) 27)⟩,⟨Z1882,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z7755 u40 40),Z1882⟩⟩,⟨⟨(R u87 Z345 87),(R u107 Z2234 107),Z3759,(R u87 Z345 87)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2532 49),(R (R Z5215 u22 22) u86 86),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z2952,(R Z6823 u40 40),Z1625⟩,⟨Z1970,Z3303,Z1970,Z1970⟩⟩,⟨⟨(R u90 Z499 90),(R u107 Z2269 107),Z3831,(R u90 Z499 90)⟩,⟨(R u84 Z1026 84),(R Z2650 u20 20),(R (R Z5476 u22 22) u86 86),(R u84 Z1026 84)⟩,⟨Z1742,(R u107 Z3033 107),(R Z7158 u40 40),Z1742⟩,⟨(R Z2018 u40 40),Z3436,(R Z2018 u40 40),(R Z2018 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z2044 u111 111),Z3464,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z512,(R u107 Z2274 107),Z3861,Z512⟩,⟨(R u84 Z1036 84),Z2665,(R (R Z5482 u22 22) u86 86),(R u84 Z1036 84)⟩,⟨Z1768,(R Z3073 u64 64),(R Z7303 u16 16),Z1768⟩⟩,⟨⟨(R u1 Z91 1),(R Z2101 u72 72),Z3602,(R u1 Z91 1)⟩,⟨Z615,(R u45 Z2334 45),(R (R Z4341 u22 22) u86 86),Z615⟩,⟨(R u87 (R u84 Z1234 84) 87),Z2774,(R (R Z5501 u22 22) u86 86),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u107 Z1818 107),Z3176,Z7548,(R u107 Z1818 107)⟩⟩,⟨⟨Z247,(R u43 Z2214 43),Z3683,Z247⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),(R (R Z2483 u110 110) u111 111),(R (R Z4959 u22 22) u86 86),(R (R (R Z774 u77 77) u95 95) u111 111)⟩,⟨Z1432,(R (R Z2861 u40 40) u64 64),(R (R Z6289 u16 16) u64 64),Z1432⟩,⟨Z1888,(R u127 Z3292 127),(R Z7819 u40 40),Z1888⟩⟩,⟨⟨(R u8 Z359 8),Z2242,Z3764,(R u8 Z359 8)⟩,⟨(R (R Z908 u22 22) u26 26),(R u113 Z2554 113),(R (R Z5220 u22 22) u86 86),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),(R u90 Z2985 90),(R Z6863 u40 40),(R (R Z1648 u16 16) u64 64)⟩,⟨Z1979,Z3321,Z1979,Z1979⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2076,Z3489,(R u1 Z43 1)⟩,⟨(R u107 Z545 107),(R u45 Z2299 45),Z3868,(R u107 Z545 107)⟩,⟨(R u84 Z1041 84),(R u84 Z2669 84),(R (R Z5486 u22 22) u86 86),(R u84 Z1041 84)⟩,⟨Z1773,(R Z3078 u64 64),(R (R Z7335 u16 16) u95 95),Z1773⟩⟩,⟨⟨Z139,Z2155,Z3619,Z139⟩,⟨(R u78 Z708 78),(R u45 (R u43 Z2393 43) 45),(R (R Z4352 u22 22) u86 86),(R u78 Z708 78)⟩,⟨(R u90 (R u89 Z1342 89) 90),(R (R Z2784 u86 86) u117 117),Z5758,(R u90 (R u89 Z1342 89) 90)⟩,⟨Z1840,(R Z3184 u64 64),(R Z7674 u40 40),Z1840⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R u43 Z2225 43),Z3710,(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u78 Z807 78),(R u49 Z2505 49),(R (R Z4963 u22 22) u86 86),(R u78 Z807 78)⟩,⟨(R u90 Z1455 90),Z2870,(R Z6742 u40 40),(R u90 Z1455 90)⟩,⟨(R u109 Z1918 109),(R u127 Z3296 127),(R (R Z7839 u40 40) u64 64),(R u109 Z1918 109)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R u43 Z2246 43),Z3794,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z936,(R u49 Z2577 49),(R (R Z5467 u22 22) u86 86),Z936⟩,⟨(R (R Z1672 u94 94) u95 95),(R u90 Z2990 90),(R Z6871 u40 40),(R (R Z1672 u94 94) u95 95)⟩,⟨Z1988,Z3339,Z1988,Z1988⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2081,Z3546,(R u65 Z63 65)⟩,⟨Z568,(R u45 Z2308 45),(R (R Z4061 u22 22) u86 86),Z568⟩,⟨(R u87 (R u85 Z1186 85) 87),(R u84 Z2673 84),(R (R Z5491 u22 22) u86 86),(R u87 (R u85 Z1186 85) 87)⟩,⟨Z1780,Z3100,(R Z7358 u16 16),Z1780⟩⟩,⟨⟨(R u8 Z159 8),Z2178,Z3644,(R u8 Z159 8)⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R Z2457 u16 16) u40 40),(R (R Z4360 u22 22) u86 86),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u27 Z1365 27),(R u127 Z2821 127),Z5814,(R u27 Z1365 27)⟩,⟨(R Z1863 u40 40),(R (R (R Z3208 u94 94) u110 110) u125 125),(R (R Z7740 u64 64) u94 94),(R Z1863 u40 40)⟩⟩,⟨⟨(R u8 Z307 8),(R u107 Z2230 107),Z3724,(R u8 Z307 8)⟩,⟨(R u78 Z819 78),(R u49 Z2526 49),(R (R Z5212 u22 22) u86 86),(R u78 Z819 78)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z2883,(R Z6787 u40 40),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R Z1965 u40 40),(R u127 Z3300 127),(R Z1965 u40 40),(R Z1965 u40 40)⟩⟩,⟨⟨Z474,(R u43 Z2250 43),Z3828,Z474⟩,⟨(R u84 Z1018 84),Z2628,(R (R Z5471 u22 22) u86 86),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z2999,(R Z6883 u64 64),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z1994 u110 110),Z3432,(R Z1994 u110 110),(R Z1994 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2089,Z3575,(R u65 Z68 65)⟩,⟨(R Z590 u16 16),(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),(R (R Z4196 u22 22) u86 86),(R Z590 u16 16)⟩,⟨Z1201,Z2745,(R (R Z5496 u22 22) u86 86),Z1201⟩,⟨(R u43 Z1789 43),Z3104,(R Z7393 u16 16),(R u43 Z1789 43)⟩⟩,⟨⟨(R u84 Z183 84),(R Z2204 u110 110),Z3656,(R u84 Z183 84)⟩,⟨(R Z748 u16 16),Z2479,(R (R Z4922 u22 22) u86 86),(R Z748 u16 16)⟩,⟨Z1413,(R u127 (R u87 Z2833 87) 127),Z5860,Z1413⟩,⟨Z1884,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R (R Z7758 u40 40) u64 64),Z1884⟩⟩,⟨⟨(R u87 Z346 87),(R u107 Z2238 107),Z3760,(R u87 Z346 87)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R u113 Z2549 113),(R (R Z5216 u22 22) u86 86),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1626,Z2958,(R Z6842 u40 40),Z1626⟩,⟨Z1972,Z3304,Z1972,Z1972⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R u107 Z2270 107),Z3854,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u84 Z1031 84),Z2659,(R (R Z5477 u22 22) u86 86),(R u84 Z1031 84)⟩,⟨Z1745,(R u127 (R u107 Z3042 107) 127),(R Z7159 u40 40),Z1745⟩,⟨(R Z2020 u40 40),Z3437,(R Z2020 u40 40),(R Z2020 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2046 u111 111),Z3465,Z35⟩,⟨(R u43 Z519 43),(R u107 Z2276 107),Z3862,(R u43 Z519 43)⟩,⟨(R u84 Z1037 84),Z2666,(R (R Z5483 u22 22) u86 86),(R u84 Z1037 84)⟩,⟨Z1769,(R Z3074 u64 64),(R Z7316 u16 16),Z1769⟩⟩,⟨⟨(R u1 Z100 1),(R u45 (R u43 Z2103 43) 45),Z3614,(R u1 Z100 1)⟩,⟨Z617,(R u45 Z2335 45),(R (R Z4348 u22 22) u86 86),Z617⟩,⟨(R u90 (R u89 Z1335 89) 90),Z2777,(R (R Z5503 u22 22) u86 86),(R u90 (R u89 Z1335 89) 90)⟩,⟨(R u107 Z1819 107),(R Z3179 u64 64),(R Z7643 u94 94),(R u107 Z1819 107)⟩⟩,⟨⟨(R u8 Z251 8),(R u43 Z2222 43),Z3684,(R u8 Z251 8)⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),(R (R Z2484 u110 110) u111 111),(R (R Z4960 u22 22) u86 86),(R (R (R Z776 u77 77) u95 95) u111 111)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z2864 u40 40) u64 64),(R (R Z6291 u16 16) u64 64),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z1889,(R u127 Z3293 127),(R (R Z7822 u40 40) u64 64),Z1889⟩⟩,⟨⟨(R u8 Z365 8),(R u43 Z2243 43),Z3767,(R u8 Z365 8)⟩,⟨(R u90 (R u84 Z923 84) 90),(R u113 Z2556 113),(R (R Z5464 u22 22) u86 86),(R u90 (R u84 Z923 84) 90)⟩,⟨(R (R Z1650 u16 16) u64 64),(R u90 Z2987 90),(R Z6868 u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z1981,Z3322,Z1981,Z1981⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2077,Z3491,(R u1 Z44 1)⟩,⟨(R u107 Z547 107),(R u45 Z2300 45),Z3874,(R u107 Z547 107)⟩,⟨(R u87 (R u85 Z1175 85) 87),(R u84 Z2670 84),(R (R Z5488 u22 22) u86 86),(R u87 (R u85 Z1175 85) 87)⟩,⟨Z1776,Z3089,(R Z7339 u16 16),Z1776⟩⟩,⟨⟨Z141,Z2175,Z3620,Z141⟩,⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(R u45 (R u43 Z2395 43) 45),(R (R Z4356 u22 22) u86 86),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨(R u90 (R u89 Z1343 89) 90),Z2787,Z5771,(R u90 (R u89 Z1343 89) 90)⟩,⟨(R Z1858 u40 40),Z3195,(R Z7684 u64 64),(R Z1858 u40 40)⟩⟩,⟨⟨Z300,(R u107 Z2226 107),Z3716,Z300⟩,⟨Z813,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R Z4964 u22 22) u86 86),Z813⟩,⟨(R u84 Z1459 84),Z2874,(R Z6758 u40 40),(R u84 Z1459 84)⟩,⟨(R (R Z1939 u69 69) u117 117),(R u127 Z3297 127),(R Z7845 u64 64),(R (R Z1939 u69 69) u117 117)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R u43 Z2247 43),Z3823,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R Z959 u20 20) u23 23),(R u49 Z2578 49),(R (R Z5468 u22 22) u86 86),(R (R Z959 u20 20) u23 23)⟩,⟨(R (R Z1673 u94 94) u95 95),(R u90 Z2991 90),(R Z6872 u40 40),(R (R Z1673 u94 94) u95 95)⟩,⟨(R Z1990 u110 110),Z3375,(R Z1990 u110 110),(R Z1990 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2083,Z3550,(R u65 Z65 65)⟩,⟨Z579,(R u45 Z2309 45),(R (R Z4063 u22 22) u86 86),Z579⟩,⟨(R u87 (R u85 Z1187 85) 87),(R u84 Z2674 84),(R (R Z5492 u22 22) u86 86),(R u87 (R u85 Z1187 85) 87)⟩,⟨Z1781,Z3101,(R (R (R Z7362 u16 16) u94 94) u95 95),Z1781⟩⟩,⟨⟨(R u84 Z175 84),Z2201,Z3652,(R u84 Z175 84)⟩,⟨Z724,(R (R Z2458 u16 16) u64 64),(R (R Z4361 u22 22) u86 86),Z724⟩,⟨(R u27 (R Z1383 u25 25) 27),(R u127 (R u87 Z2822 87) 127),Z5841,(R u27 (R Z1383 u25 25) 27)⟩,⟨Z1875,(R (R (R Z3209 u94 94) u110 110) u125 125),(R Z7748 u40 40),Z1875⟩⟩,⟨⟨(R u8 Z309 8),(R u107 Z2232 107),Z3756,(R u8 Z309 8)⟩,⟨(R Z828 u72 72),(R u49 Z2529 49),(R (R Z5213 u22 22) u86 86),(R Z828 u72 72)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z2886,Z6799,(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R Z1967 u40 40),Z3301,(R Z1967 u40 40),(R Z1967 u40 40)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R u43 Z2251 43),Z3829,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1019 84),Z2633,(R (R Z5473 u22 22) u86 86),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R u43 (R u27 Z3009 27) 43),(R Z7016 u40 40),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z1995 u110 110),Z3433,(R Z1995 u110 110),(R Z1995 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2092,Z3578,(R u65 Z71 65)⟩,⟨Z612,(R u45 Z2330 45),(R (R Z4329 u22 22) u86 86),Z612⟩,⟨(R u8 Z1221 8),Z2748,(R (R Z5497 u22 22) u86 86),(R u8 Z1221 8)⟩,⟨(R u43 Z1801 43),(R u45 Z3111 45),(R Z7468 u40 40),(R u43 Z1801 43)⟩⟩,⟨⟨(R u84 Z187 84),(R Z2206 u110 110),Z3658,(R u84 Z187 84)⟩,⟨(R Z749 u16 16),Z2480,(R (R Z4956 u22 22) u86 86),(R Z749 u16 16)⟩,⟨(R u27 Z1419 27),Z2840,(R Z6006 u40 40),(R u27 Z1419 27)⟩,⟨Z1885,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R Z7765 u64 64),Z1885⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R u107 Z2239 107),Z3761,(R (R Z348 u69 69) u72 72)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R u113 Z2550 113),(R (R Z5217 u22 22) u86 86),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1627,Z2963,(R (R Z6850 u40 40) u94 94),Z1627⟩,⟨Z1973,Z3307,Z1973,Z1973⟩⟩,⟨⟨(R u78 Z503 78),(R u107 Z2271 107),Z3858,(R u78 Z503 78)⟩,⟨(R u84 Z1032 84),(R u84 Z2661 84),(R (R Z5478 u22 22) u86 86),(R u84 Z1032 84)⟩,⟨Z1746,Z3052,(R Z7161 u40 40),Z1746⟩,⟨(R Z2021 u40 40),Z3439,(R Z2021 u40 40),(R Z2021 u40 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2047 u111 111),Z3467,(R u1 Z38 1)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u107 Z2277 107),Z3863,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u84 Z1038 84),(R u84 Z2667 84),(R (R Z5484 u22 22) u86 86),(R u84 Z1038 84)⟩,⟨Z1771,(R Z3075 u64 64),(R Z7333 u16 16),Z1771⟩⟩,⟨⟨(R u65 Z115 65),(R u109 (R u107 Z2129 107) 109),Z3616,(R u65 Z115 65)⟩,⟨(R u45 Z631 45),(R u45 Z2337 45),(R (R Z4349 u22 22) u86 86),(R u45 Z631 45)⟩,⟨(R u90 (R u89 Z1336 89) 90),(R (R Z2782 u86 86) u117 117),(R (R Z5504 u22 22) u86 86),(R u90 (R u89 Z1336 89) 90)⟩,⟨(R u107 Z1828 107),(R Z3180 u64 64),Z7650,(R u107 Z1828 107)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R u43 Z2223 43),Z3688,(R (R Z272 u14 14) u22 22)⟩,⟨(R u78 Z804 78),(R (R Z2485 u110 110) u111 111),(R (R Z4961 u22 22) u86 86),(R u78 Z804 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R Z2865 u40 40) u64 64),(R Z6658 u40 40),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z1890,(R u127 Z3294 127),(R Z7829 u64 64),Z1890⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R u43 Z2244 43),Z3769,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u90 (R u84 Z924 84) 90),(R u113 Z2558 113),(R (R Z5465 u22 22) u86 86),(R u90 (R u84 Z924 84) 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(R u90 Z2988 90),(R Z6869 u40 40),(R (R Z1651 u16 16) u64 64)⟩,⟨Z1982,Z3323,Z1982,Z1982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2078,Z3498,(R u1 Z45 1)⟩,⟨(R u107 Z556 107),(R u45 Z2301 45),Z3875,(R u107 Z556 107)⟩,⟨(R u87 (R u85 Z1177 85) 87),Z2671,(R (R Z5489 u22 22) u86 86),(R u87 (R u85 Z1177 85) 87)⟩,⟨Z1778,Z3091,(R (R Z7353 u16 16) u94 94),Z1778⟩⟩,⟨⟨(R u8 Z146 8),Z2176,Z3635,(R u8 Z146 8)⟩,⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z2435,(R (R Z4357 u22 22) u86 86),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨(R u90 Z1349 90),Z2790,Z5786,(R u90 Z1349 90)⟩,⟨(R Z1859 u40 40),(R (R Z3205 u110 110) u125 125),(R Z7734 u94 94),(R Z1859 u40 40)⟩⟩,⟨⟨(R u8 Z304 8),(R u107 Z2228 107),Z3719,(R u8 Z304 8)⟩,⟨(R u78 Z815 78),Z2522,Z5023,(R u78 Z815 78)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z2880,(R (R Z6773 u16 16) u40 40),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨Z1943,(R u127 Z3298 127),Z1943,Z1943⟩⟩,⟨⟨Z459,(R u43 Z2248 43),Z3826,Z459⟩,⟨(R u87 (R u84 Z968 84) 87),(R u49 Z2579 49),(R (R Z5469 u22 22) u86 86),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u90 Z2992 90),(R (R Z6873 u40 40) u64 64),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z1991 u110 110),Z3395,(R Z1991 u110 110),(R Z1991 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2086,Z3572,(R u65 Z66 65)⟩,⟨(R Z587 u16 16),(R u45 Z2310 45),(R (R Z4064 u22 22) u86 86),(R Z587 u16 16)⟩,⟨(R u87 (R u85 Z1190 85) 87),Z2675,(R (R Z5494 u22 22) u86 86),(R u87 (R u85 Z1190 85) 87)⟩,⟨Z1782,Z3102,(R (R Z7377 u16 16) u40 40),Z1782⟩⟩,⟨⟨(R u84 Z177 84),(R Z2202 u110 110),Z3653,(R u84 Z177 84)⟩,⟨(R Z746 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4363 u22 22) u86 86),(R Z746 u16 16)⟩,⟨(R u27 (R Z1384 u25 25) 27),(R u87 Z2823 87),Z5848,(R u27 (R Z1384 u25 25) 27)⟩,⟨Z1881,(R (R Z3210 u94 94) u110 110),(R Z7753 u64 64),Z1881⟩⟩,⟨⟨(R u87 Z343 87),(R u107 Z2233 107),Z3758,(R u87 Z343 87)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2531 49),(R (R Z5214 u22 22) u86 86),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u27 Z1578 27),Z2946,(R Z6800 u40 40),(R u27 Z1578 27)⟩,⟨(R Z1969 u40 40),Z3302,(R Z1969 u40 40),(R Z1969 u40 40)⟩⟩,⟨⟨(R u78 Z498 78),(R u43 Z2252 43),Z3830,(R u78 Z498 78)⟩,⟨(R u84 Z1020 84),Z2645,(R (R Z5475 u22 22) u86 86),(R u84 Z1020 84)⟩,⟨Z1731,(R u127 (R u107 Z3031 107) 127),(R Z7033 u64 64),Z1731⟩,⟨(R Z2017 u40 40),Z3434,(R Z2017 u40 40),(R Z2017 u40 40)⟩⟩⟩,⟨⟨⟨Z88,(R Z2099 u72 72),Z3599,Z88⟩,⟨Z613,(R u45 Z2331 45),(R (R Z4331 u22 22) u86 86),Z613⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z2771,(R (R Z5499 u22 22) u86 86),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z1807,(R u45 Z3113 45),(R (R Z7478 u40 40) u64 64),Z1807⟩⟩,⟨⟨(R Z189 u72 72),(R u43 Z2212 43),Z3672,(R Z189 u72 72)⟩,⟨Z755,Z2481,(R (R Z4957 u22 22) u86 86),Z755⟩,⟨(R u27 Z1420 27),Z2844,Z6022,(R u27 Z1420 27)⟩,⟨Z1886,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R (R Z7776 u40 40) u94 94),Z1886⟩⟩,⟨⟨(R u8 Z354 8),(R u107 Z2240 107),Z3762,(R u8 Z354 8)⟩,⟨(R (R Z906 u20 20) u22 22),(R u113 Z2551 113),(R (R Z5218 u22 22) u86 86),(R (R Z906 u20 20) u22 22)⟩,⟨Z1630,Z2983,(R Z6856 u95 95),Z1630⟩,⟨Z1975,Z3309,Z1975,Z1975⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R u107 Z2272 107),Z3859,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u84 Z1033 84),(R u84 Z2663 84),(R (R Z5479 u22 22) u86 86),(R u84 Z1033 84)⟩,⟨Z1748,Z3061,(R (R Z7162 u40 40) u64 64),Z1748⟩,⟨Z2038,Z3460,Z2038,Z2038⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14765 ok14765)
