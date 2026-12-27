import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 134155988795496) (lf 57349)) (node (lf 7449436175) (lf 1008906378532012060) (lf 7449436175) (lf 7449436175)) (node (lf 8191291231262545068174) (lf 116007872430092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630956) (lf 1098968479770247204) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 1071979320820219984) (lf 581655) (lf 581655)) (node (lf 1085498367919390896) (lf 846773497975144484) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9371765736944066543656) (lf 1581121) (lf 1581121)) (node (lf 8389369885) (lf 90169349013516) (lf 8389369885) (lf 8389369885)) (node (lf 13872496543862660726840) (lf 846774597889441834) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31339370061863) (lf 1144024269602144328) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906181) (lf 7822347328837284118582) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1062927584633225230) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 11945836594) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 1117004865827602460) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 122606956314666) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 103365905481776) (lf 1957999) (lf 1957999))) (node (node (lf 13691363466) (lf 3506559) (lf 13691363466) (lf 13691363466)) (node (lf 855784546461073558) (lf 113262583201856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 10738532360) (lf 2023575) (lf 2023575)) (node (lf 66528305913909) (lf 1098968476816965668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118757994446984) (lf 113262784528428) (lf 118757994446984) (lf 118757994446984)) (node (lf 565315) (lf 918834384642424876) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 7010555458514021908492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 8707718980185845383210) (lf 16980599027) (lf 16980599027))) (node (node (lf 89464347826477860678565896) (lf 1080987068958376032) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15772262603) (lf 9150539929242110165056) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 6493992585651732906004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391773) (lf 104466221613112) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 7717969971) (lf 11274649640) (lf 7717969971) (lf 7717969971)) (node (lf 132505178579145) (lf 14966620196) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 107764757299268) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5436219407) (lf 123158389325852) (lf 5436219407) (lf 5436219407)) (node (lf 11511308765289750364200) (lf 116561923440716) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16711885001) (lf 6272532573176966791180) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461525) (lf 134151425392676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417827) (lf 1080971125033140276) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 1117009263874179116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 1062952875548573708) (lf 1925349) (lf 1925349)) (node (lf 139104664395965) (lf 1044931877552980016) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 368683) (lf 12885426204) (lf 368683) (lf 368683)) (node (lf 100344827939107644646129676) (lf 9150539933640156676168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 792714902036152340) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506477) (lf 16375513144) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 13422362668) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 14161510456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225344864161882050265136) (lf 6494001601647080685604) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 139652204838996) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 765699906978791436) (lf 2056403) (lf 2056403)) (node (lf 7986798647) (lf 1044938478783889446) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 954870336271843392) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 10738581518) (lf 7047258149) (lf 7047258149)) (node (lf 1148555360443678942) (lf 107763951239216) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 59926672416781) (lf 1144006672784883740) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 9372026969911710318676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 855787293226024980) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 9003074061943710777406) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 918839882200645660) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 950367282910494732) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 855775199403425830) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 105565330604086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 5239505895649074839560) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 9002803831672416895012) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 16913031292) (lf 1499287) (lf 1499287)) (node (lf 175926223028280) (lf 9371900844932887904296) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 6494019602851450667020) (lf 14832804045) (lf 14832804045)) (node (lf 136905708437736) (lf 97867943788586) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 57728185999399) (lf 1008918479804039244) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 9298276005921082507318) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1071960074937548814) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 12617924658) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 7583703081) (lf 1080977167783411740) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 1728672) (lf 7583965261) (lf 7583965261)) (node (lf 8523735147) (lf 103366039699506) (lf 8523735147) (lf 8523735147))) (node (node (lf 647183) (lf 92369915805724) (lf 647183) (lf 647183)) (node (lf 1107989974220062870) (lf 136352327729216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 765686707202113544) (lf 5973385289) (lf 5973385289)) (node (lf 112434676543674628493180980) (lf 1062952877159186468) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403070090) (lf 131954482479148) (lf 10403070090) (lf 10403070090)) (node (lf 1630403) (lf 1116992771199516716) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 96766418878476) (lf 123709890896033) (lf 123709890896033)) (node (lf 1144052860663513322) (lf 8707800044979138199594) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 97318121824393) (lf 1135030264486920288) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772246155) (lf 9298167925027583557696) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487591464) (lf 7010501419716539875348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522845) (lf 134153036005432) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177462849698) (lf 109962437656616) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1008921229322191048) (lf 14161362986) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 134153036365940) (lf 1974385) (lf 1974385))) (node (node (lf 5436219401) (lf 138551552344092) (lf 5436219401) (lf 5436219401)) (node (lf 1414197357364789274) (lf 138552156323916) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1007709) (lf 7674485122781442850828) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513108) (lf 846773498109362214) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1144037459110920236) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8707718963693170966540) (lf 1925351) (lf 1925351)) (node (lf 1139548161054572732) (lf 855787295105073200) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15704875170) (lf 14227767324) (lf 15704875170) (lf 15704875170)) (node (lf 112713566560397) (lf 9298239987019668127816) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 9002803822876323872788) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326259) (lf 12752224318) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 11363716797751741530148) (lf 15033172012) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 134704738771141) (lf 129757338894444) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 91270471270436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509573) (lf 13423108168) (lf 46731190509573) (lf 46731190509573)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 1044923083876270092) (lf 2056347) (lf 2056347)) (node (lf 16712130743) (lf 104464745218086) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 9298239976024551850036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 6494019603950962294798) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 114361021104176) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228259883) (lf 112155286667292) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898083468) (lf 9372026976508780085344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846250155) (lf 9002866873271107174420) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 4362477609) (lf 1144019866924613660) (lf 4362477609) (lf 4362477609)) (node (lf 5436465229) (lf 1098994316951322636) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 801734202898137130) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3020136461) (lf 3473789) (lf 3020136461) (lf 3020136461)) (node (lf 31339772796967) (lf 116560447045686) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728711) (lf 6493884492663606050824) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 7010564478907416199204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659209) (lf 1008913530189774888) (lf 10134659209) (lf 10134659209)) (node (lf 106115691421873) (lf 864790088797028396) (lf 106115691421873) (lf 106115691421873)) (node (lf 794719) (lf 7010528436916257636364) (lf 794719) (lf 794719)) (node (lf 136905574121688) (lf 11408965674) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 57727649128485) (lf 1144026468625399884) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 7600977398250670227520) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 765699907515662356) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 8707718984583891894322) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685160) (lf 1144030862041055260) (lf 131954281685160) (lf 131954281685160)) (node (lf 7584096337) (lf 950357388916310052) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090831) (lf 11946688562) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13825597578) (lf 107214597963804) (lf 13825597578) (lf 13825597578)) (node (lf 66524279136309) (lf 113263120072776) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 882808890184990728) (lf 8120901705) (lf 8120901705)) (node (lf 139104664576213) (lf 8707718976887310499876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072873654468620) (lf 139651063988268) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 1008916274136809516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764448) (lf 8707664920497642422284) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1711436586065756252) (lf 801737494453698608) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 128104984289445) (lf 1144046259834699888) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 9372062987713613070400) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 6567806583544469602324) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 1098982770468175928) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 123156577386536) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 116010288349232) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 1062957274937262148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023082331209736) (lf 11274838056) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 139101174472885) (lf 131955220676686) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007643) (lf 6272559594774731063308) (lf 1007643) (lf 1007643)) (node (lf 9298262528114529304756) (lf 801731996895559718) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274378863047984037892) (lf 954863187500105782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912794631) (lf 8264961099116549947444) (lf 6912794631) (lf 6912794631)) (node (lf 1925315) (lf 8707800028486463782924) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529118) (lf 1062952877964492848) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26941055131685) (lf 16912449564) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 9150593979034708475980) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255283307) (lf 8707664924895688933396) (lf 8255283307) (lf 8255283307)) (node (lf 3522869) (lf 1044949475376562256) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900812293645844612) (lf 3506545) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915996995733) (lf 17046683692) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 1827004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 846770199440212004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980840616371454885892) (lf 13825761358) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8523341879) (lf 138555109113976) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 6493992581253686394892) (lf 6510321741) (lf 6510321741)) (node (lf 17114783927) (lf 6567833617236861780010) (lf 17114783927) (lf 17114783927))) (node (node (lf 1035920284480454790) (lf 918844288233209928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 7822284278442500816950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 7674638246268285353998) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 8781713125362212110384) (lf 3285391) (lf 3285391))) (node (node (lf 7449485351) (lf 136347495268380) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929465414) (lf 9298276037806919712880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712141) (lf 134150351650836) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522881) (lf 8707908152260916215888) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 925745) (lf 927853678659469340) (lf 925745) (lf 925745)) (node (lf 62128917192783) (lf 9530138638) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994218402152652) (lf 1044928582776586282) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855638) (lf 138550679928886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 81372987424776) (lf 2023647) (lf 2023647)) (node (lf 68727329415253) (lf 103365099323428) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563942537) (lf 100066497314860) (lf 14563942537) (lf 14563942537)) (node (lf 106115624304816) (lf 1008905279020367916) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827023) (lf 93467883945996) (lf 1827023) (lf 1827023)) (node (lf 1040507) (lf 1062952877561839658) (lf 1040507) (lf 1040507))) (node (node (lf 31339370061833) (lf 1117009268907638868) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 9298077853035035983936) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 1062937482922655764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 127555295051826) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685160) (lf 1135039055815114780) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573321) (lf 1062965521542905892) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485263) (lf 129753110380600) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288457229) (lf 112163272884252) (lf 3288457229) (lf 3288457229)) (node (lf 35737953542185) (lf 136352864600136) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777877) (lf 7674728314962298044424) (lf 1777877) (lf 1777877)) (node (lf 139104933028021) (lf 8707800041680603316260) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15033958561) (lf 954870335466537012) (lf 15033958561) (lf 15033958561)) (node (lf 125908377215173) (lf 1144026463994478636) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 1062926485121597452) (lf 876647) (lf 876647)) (node (lf 139105067245757) (lf 9002812845468741419056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1044931881915957412) (lf 11274616860) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947140) (lf 8265069196502723313736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 8707628896098669903892) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326247) (lf 15570108472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 139649252048936) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 1098994319367241776) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 15570567272) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 16912982196) (lf 123159530176596) (lf 16912982196) (lf 16912982196)) (node (lf 2056413) (lf 8707529812508821061644) (lf 2056413) (lf 2056413)) (node (lf 8121147447) (lf 1044926379994841126) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026919682362613922) (lf 1135014320695902262) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13893165191) (lf 9298023803242437673012) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 8707718983484380266544) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 59926403964965) (lf 954855485616750620) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 8855446074954330406990) (lf 121509793800333) (lf 121509793800333)) (node (lf 7181262891) (lf 855765297222058004) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 15839232108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 950373883738456132) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 9002776810074652622884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408773) (lf 15033172003) (lf 14295408773) (lf 14295408773)) (node (lf 139650863194294) (lf 1116985074618040360) (lf 139650863194294) (lf 139650863194294)) (node (lf 8389369941) (lf 7010501415318493364236) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164312) (lf 8707655929791062081578) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 26940786663461) (lf 1008916280780783688) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 7822320307239519846454) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 846774596010393614) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 134152230699056) (lf 3350935) (lf 3350935))) (node (node (lf 2886000655) (lf 864791188308672540) (lf 2886000655) (lf 2886000655)) (node (lf 100949364644899552838074382) (lf 87970326142988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 90170691354660) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 129756331606096) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 134156257230956) (lf 155655)) (node (lf 7449600039) (lf 1116992771199516700) (lf 7449600039) (lf 7449600039)) (node (lf 8781650092566125297806) (lf 122604942196748) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 11007164452) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3539321) (lf 11476787339) (lf 11476787339)) (node (lf 846776247694688404) (lf 136351522422836) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974871) (lf 13959323728) (lf 974871) (lf 974871)) (node (lf 1085498367650955440) (lf 7010555471708161441828) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3691175943) (lf 16644333688) (lf 3691175943) (lf 3691175943)) (node (lf 35738356228145) (lf 8855301938875533361192) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 747674507715854348) (lf 15101305045) (lf 15101305045)) (node (lf 13872496542763149099064) (lf 7010564482205951082538) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 26940786663433) (lf 927853686511222860) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9371900852629469298742) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 9529917454) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 855787295239290930) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703085) (lf 1135019264605519900) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 122607358967856) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 1044931881311469616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112159649513604) (lf 3539327) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107989974220161190) (lf 116561118134336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 6493992579054663139336) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 11006312484) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118757994430600) (lf 116559171977260) (lf 118757994430600) (lf 118757994430600)) (node (lf 581699) (lf 954863182198259756) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 7674638245168773726220) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599019) (lf 9002866885365735079978) (lf 16980599019) (lf 16980599019))) (node (node (lf 97318121824421) (lf 1117015860944044067) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 6567779561946705330196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440925) (lf 114361826410552) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 98967321215016) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132506252353741) (lf 122606955462698) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374734) (lf 127555966599272) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3288440841) (lf 131952334995484) (lf 3288440841) (lf 3288440841)) (node (lf 4228276267) (lf 123158993305676) (lf 4228276267) (lf 4228276267)) (node (lf 1777865) (lf 6493893502061884063756) (lf 1777865) (lf 1777865)) (node (lf 139104664461493) (lf 6494019617145101828134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 1116999922052169780) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1144030862041055276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1071960074803331084) (lf 1990885) (lf 1990885)) (node (lf 139104127525053) (lf 1062946276330897456) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 352267) (lf 13422362652) (lf 352267) (lf 352267)) (node (lf 100344827939109294114897932) (lf 8855446071655795523656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 846773496901402644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522863) (lf 936853188714823742) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4899282953) (lf 3342701) (lf 4899282953) (lf 4899282953)) (node (lf 64325255864341) (lf 13690830892) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 129757338239032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 747687701855387684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29139004465171) (lf 12886237248) (lf 29139004465171) (lf 29139004465171)) (node (lf 8523358271) (lf 131956428636256) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 792721504743063564) (lf 1728667) (lf 1728667)) (node (lf 16712130803) (lf 1071960076548161574) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691323431) (lf 1008913531800387648) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 9371900851529957670964) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 846766899428884494) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443547838) (lf 8560226095687728234544) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 59926403915789) (lf 98959536521244) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 9298276022413756923988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 1098981673104474132) (lf 16846282987) (lf 16846282987)) (node (lf 3522875) (lf 129755123646526) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 4362477613) (lf 954868679756480540) (lf 4362477613) (lf 4362477613)) (node (lf 44535523156041) (lf 950373879980359692) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 1062940782262845478) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 109963377180726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777863) (lf 720652915320127496) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 96768029491236) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 17046986878) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028272) (lf 9150666016837537234984) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353237) (lf 6567806579146423091212) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437720) (lf 855777391849963562) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 57727112241161) (lf 1080976073842098252) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 9372062982216054931510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 12617629710) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 7231979458684443410482) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 1080980466318344220) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192777) (lf 1826976) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 936846589766008882) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597698182) (lf 107213658325020) (lf 9597698182) (lf 9597698182)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 7010555456314998652936) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 1071960076413943844) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1279038238836817932) (lf 136352529055788) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663171) (lf 1144014369366392876) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 801717703244398604) (lf 123709622460577) (lf 123709622460577)) (node (lf 2072701) (lf 9003074050948594499626) (lf 2072701) (lf 2072701))) (node (node (lf 128104984289447) (lf 1144037463741677664) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 9150666030031676768320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205353373736) (lf 9002749779680795328532) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 1540152) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 112161460944936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080978823360118984) (lf 14966669354) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946281) (lf 1540256) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457404407816) (lf 139651063988252) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1414197357364723738) (lf 139651667968076) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 761883) (lf 8781289767206029213708) (lf 761883) (lf 761883)) (node (lf 9298276040563618513076) (lf 7010555472807673069606) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 1117024657037197356) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 9002866868873060663308) (lf 1990887) (lf 1990887)) (node (lf 1139548160517701820) (lf 882808892869345328) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128654337392778) (lf 15033171996) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871693) (lf 8265069198701746569292) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052578913616040) (lf 96766955749396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375413) (lf 936856487249707076) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11342520453) (lf 3408241) (lf 11342520453) (lf 11342520453)) (node (lf 11363716797751741530132) (lf 16107044908) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134704470204565) (lf 1540179) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 6494019616045590200356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 516151) (lf 136355548954736) (lf 516151) (lf 516151)) (node (lf 9224371956932425629850) (lf 1062937482385784844) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783987) (lf 7674728331454972461094) (lf 17114783987) (lf 17114783987))) (node (node (lf 127005875314855) (lf 1144019866924613667) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754491495030974873608) (lf 9298276004821570879540) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 846770197963816974) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 8707908134668730171440) (lf 3162371) (lf 3162371))) (node (node (lf 3288686607) (lf 116553870049308) (lf 3288686607) (lf 3288686607)) (node (lf 1695823) (lf 9298276029010826690656) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 104463537258516) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 114362363281476) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 401449) (lf 1117002666804314140) (lf 401449) (lf 401449)) (node (lf 53331750412361) (lf 9395920908) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 93469226237994) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167620109) (lf 3506557) (lf 5167620109) (lf 5167620109)) (node (lf 34638441930791) (lf 123157516910646) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023635) (lf 76974940848136) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 8707664933691781955620) (lf 2007157) (lf 2007157))) (node (node (lf 10805764233) (lf 1144021519011135528) (lf 10805764233) (lf 10805764233)) (node (lf 106115691421857) (lf 900818886352863276) (lf 106115691421857) (lf 106115691421857)) (node (lf 778319) (lf 7674611223571009454092) (lf 778319) (lf 778319)) (node (lf 2056315) (lf 855787294702420010) (lf 2056315) (lf 2056315))) (node (node (lf 31338833158153) (lf 1008919579315667022) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 8265060184905422045248) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 801728704534691860) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 8781505960878864318514) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 16107577512) (lf 1117015860944044060) (lf 16107577512) (lf 16107577512)) (node (lf 114912858317001) (lf 122608164306980) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 12617777208) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13825597574) (lf 107215269134364) (lf 13825597574) (lf 13825597574)) (node (lf 35737953558569) (lf 116561655005256) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101272277) (lf 936852085713534984) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 9002866882067200196644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164980977407000588) (lf 878301994975412276) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 1117002666804314156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 9002812825677532119052) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1711436586065690716) (lf 846774598292095024) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 128104447385737) (lf 1135043458626453624) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 7600977402648716738632) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 765693304271880212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 12751192120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 131952670539816) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 122607358115888) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 13154648132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (node (lf 12886450356) (lf 136353267253326) (lf 12886450356) (lf 12886450356)) (node (lf 104576584825608356753915930) (lf 6493920523659648335884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040562678857908) (lf 846774597621006374) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88255274414891845003001860) (lf 954870335600754742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 9371765743541136310324) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 114358605185036) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902398014) (lf 1071960077219250224) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 26941055131661) (lf 17046683676) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 9298167931624653324364) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742795) (lf 9002812830075578630164) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 1062963873886077008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 100067638165556) (lf 134702859460787) (lf 134702859460787)) (node (lf 9002984002601856041108) (lf 1062972120357503038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 7010528450110397169700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 13826023502) (lf 12147925139) (lf 12147925139)) (node (lf 140200686117047) (lf 139654620758136) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 6567779557548658819084) (lf 8389402717) (lf 8389402717)) (node (lf 16577781943) (lf 792726996664057898) (lf 16577781943) (lf 16577781943))) (node (node (lf 8486322021408760414342) (lf 927851487487967304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614661) (lf 8265006136212335362102) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 8707655914397899292686) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 9003074054247129382960) (lf 3293443) (lf 3293443))) (node (node (lf 4228259855) (lf 138546786959388) (lf 4228259855) (lf 4228259855)) (node (lf 100948774286038799349235726) (lf 9372063014101892137072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792478765) (lf 765702107344224292) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 8781695128555888640080) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 35737416605737) (lf 954875276826345500) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223439) (lf 14966439950) (lf 6510223439) (lf 6510223439)) (node (lf 1135039063399416012) (lf 1062942981286101034) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9463480452) (lf 3408255) (lf 9463480452) (lf 9463480452)) (node (lf 93696104730989123407757334) (lf 139650191573046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826967) (lf 765699906710355976) (lf 1826967) (lf 1826967)) (node (lf 68727597867093) (lf 855774093315080228) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970997764232) (lf 107214597963820) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115624304800) (lf 1080962874132037676) (lf 106115624304800) (lf 106115624304800)) (node (lf 2089183) (lf 6567833600744187363340) (lf 2089183) (lf 2089183)) (node (lf 1007731) (lf 1071960076816597034) (lf 1007731) (lf 1007731))) (node (node (lf 57728186064937) (lf 1135023667417153620) (lf 57728186064937) (lf 57728186064937)) (node (lf 5167996939) (lf 9371864829330008408128) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 1098966279941685268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 9003074055346641010738) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1144046255204073500) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 1062972118612672548) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 134151156957240) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435940877) (lf 116559171977244) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023605) (lf 138551887888456) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272265) (lf 107761266884616) (lf 15101272265) (lf 15101272265)) (node (lf 136905641205973) (lf 114360215797796) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 303139) (lf 1008905283517022260) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 1117005965339246636) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 1098955282677432332) (lf 942183) (lf 942183)) (node (lf 139105067180221) (lf 97868346441776) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1044928033423917192) (lf 360476) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 8855365006862502707272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 9002776801278559600660) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408169) (lf 1071986461069115448) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412517) (lf 12080021548) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 14161412144) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1099008062188847212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403111059) (lf 13087703092) (lf 10403111059) (lf 10403111059)) (node (lf 138551351550132) (lf 131955623329876) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810587) (lf 81373255860236) (lf 1810587) (lf 1810587)) (node (lf 8523800691) (lf 11140530214) (lf 8523800691) (lf 8523800691))) (node (node (lf 1026913085091496068) (lf 1144021519950659638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 9298059832039456702516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 130851279847436) (lf 7315726437) (lf 7315726437)) (node (lf 140204578889967) (lf 9002866888664269963312) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 59926403964941) (lf 1008898681950502940) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 9298167932724164952142) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1062930883168108564) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 15973449838) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 113261777895476) (lf 103915996881045) (lf 103915996881045)) (node (lf 974937) (lf 1062965523690389572) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 93469494558756) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14295670933) (lf 15033720928) (lf 14295670933) (lf 14295670933)) (node (lf 17047224511) (lf 8264952085320225423400) (lf 17047224511) (lf 17047224511)) (node (lf 6241820701) (lf 7674584201973245181964) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466164280) (lf 9002803834970951778346) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31338833174565) (lf 1080973874818842696) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 9371846809433940754486) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 7010564466812788293646) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 855781789896474674) (lf 3514795) (lf 3514795))) (node (node (lf 7449436199) (lf 900819985864507420) (lf 7449436199) (lf 7449436199)) (node (lf 131405666967751) (lf 950349690724188172) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722466349) (lf 103365100175396) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 130855843250256) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449403407) (lf 1144014369366392860) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 950363984375562252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623227781164) (lf 765703206855852070) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675319574692) (lf 138550545711156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038938879508502) (lf 15839420524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085497268139327664) (lf 8560081973902582349860) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1237139) (lf 16644595832) (lf 1237139) (lf 1237139)) (node (lf 1441187619047669808) (lf 9371810772940340330536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 7010510422517748121612) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 8707664936990316838954) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727649128487) (lf 954875282128011340) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 9150593966940080570422) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 855787292823371790) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 936852088532107314) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 4362477609) (lf 1144026463994478620) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 116012436684880) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523751535) (lf 1062946279820984368) (lf 8523751535) (lf 8523751535))) (node (node (lf 13691363460) (lf 1335324) (lf 13691363460) (lf 13691363460)) (node (lf 1107989974220161174) (lf 123158187999296) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 90169080578056) (lf 1777753) (lf 1777753)) (node (lf 68727329169461) (lf 855787294299766820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 116561319460908) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 1008906378532012076) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 8707655913298387664908) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114816755) (lf 104465013653546) (lf 17114816755) (lf 17114816755))) (node (node (lf 92919941079177) (lf 1117015860944044099) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 9371900858127027437632) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 738671706507608084) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473693) (lf 127555966140472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 133602945179827) (lf 100066832859176) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353737) (lf 122608164356138) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788341966) (lf 129754989854828) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435924489) (lf 131954482479132) (lf 5435924489) (lf 5435924489)) (node (lf 1414164371210584090) (lf 131955086458956) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 2040025) (lf 846754804666581004) (lf 2040025) (lf 2040025)) (node (lf 139104664330421) (lf 846770199574429734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1368227) (lf 1135014320561684532) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1080987063388209196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 12617613324) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 1098975073886732336) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 876587) (lf 13690830876) (lf 876587) (lf 876587)) (node (lf 114912724082885) (lf 9298167929425630068808) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 7010555462912068419604) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162419) (lf 1071961177536184382) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152082650513412) (lf 3162479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 13825065004) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 1728568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 7010510435711887654948) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362592311) (lf 136354475212896) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 103364831576076) (lf 2056395) (lf 2056395)) (node (lf 17114800375) (lf 12617826342) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691307015) (lf 1080971125838446656) (lf 3691307015) (lf 3691307015)) (node (lf 57729796874249) (lf 9150593965840568942644) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 846767998940528654) (lf 7315693637) (lf 7315693637)) (node (lf 1148555359906676926) (lf 8707800048277673082928) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11068532859376786292748) (lf 100059182366748) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132620) (lf 9372081013107238862932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 12617678868) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 130854635290686) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 401453) (lf 1008911876090232860) (lf 401453) (lf 401453)) (node (lf 53331750412365) (lf 1062926485121818636) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 11141382182) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1946263563) (lf 3416479) (lf 1946263563) (lf 1946263563)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 6124949611188743929864) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 801730897383931940) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 17047249022) (lf 12282159239) (lf 12282159239)) (node (lf 1441187619047669808) (lf 9298239969427482083368) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980353229) (lf 765688906225369100) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521933528) (lf 1062942977796014122) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31339370061861) (lf 1117004870861127756) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 9372080996614564446262) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 114358739402766) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 7674701316454277955634) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607913) (lf 1117009263874179100) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223433) (lf 950356289404665892) (lf 6510223433) (lf 6510223433)) (node (lf 110621361578709332567834702) (lf 1062947379332612146) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 113259295359110) (lf 107214463729692) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737953558581) (lf 139650862661696) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 96766150443016) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 1098981674178215972) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164980977407000588) (lf 138551552344108) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 918844280247222316) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 846774595876175884) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14020088513050675347548) (lf 129753781469226) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447402121) (lf 1117024662070427760) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 9372026958916594040896) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 90169885884436) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 1062953972912341048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 1089970077883973778) (lf 113260972589096) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1080987069898670284) (lf 950357389721616432) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 1062953976402378814) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023082331226124) (lf 11274616867) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1414197356559417370) (lf 116562057658446) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 1007691) (lf 78074720927756) (lf 1007691) (lf 1007691)) (node (lf 9298276040563618382004) (lf 8560081975002093977638) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29140078370853) (lf 900827140072210486) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912811079) (lf 1144046255204073516) (lf 6912811079) (lf 6912811079)) (node (lf 1892547) (lf 104463000387596) (lf 1892547) (lf 1892547)) (node (lf 1139544861982818492) (lf 936852088397889584) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 128654337392778) (lf 16107044892) (lf 128654337392778) (lf 128654337392778)) (node (lf 121510062301381) (lf 8855365009061525962828) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 801722101290909716) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 1044942878306795588) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 11363716797751741415444) (lf 16643981356) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002018649834406084) (lf 1728700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107185) (lf 6567806592340562624548) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182836931262867980292) (lf 13691543628) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8523341879) (lf 138554572243056) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 10738565132) (lf 1810525) (lf 1810525)) (node (lf 16577880247) (lf 8707800042780114944038) (lf 16577880247) (lf 16577880247))) (node (node (lf 819747502366670982) (lf 1144019866924638272) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527523827993837576) (lf 7379562420672666271798) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 7674611224670521081870) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 8781695110963702595632) (lf 3227907) (lf 3227907))) (node (node (lf 7449485355) (lf 123151745122332) (lf 7449485355) (lf 7449485355)) (node (lf 61028331806735) (lf 9372063005305799114848) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 9003074038853966594068) (lf 1941613) (lf 1941613)) (node (lf 3473729) (lf 129755526299716) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 532529) (lf 1135017065582231580) (lf 532529) (lf 532529)) (node (lf 62127843434569) (lf 14161117196) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167116) (lf 103365502828586) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 3539325) (lf 5167751181) (lf 5167751181)) (node (lf 93694038668630720082395158) (lf 131953610063926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728663) (lf 6493893499862860808200) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805747849) (lf 98966985670700) (lf 10805747849) (lf 10805747849)) (node (lf 106115691323553) (lf 918833285130780716) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 8707628891700623392780) (lf 1040479) (lf 1040479)) (node (lf 8523849851) (lf 882808892466692138) (lf 8523849851) (lf 8523849851))) (node (node (lf 57728185999397) (lf 1008922877850550356) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 8855355995265201438784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 87970862792724) (lf 15503777959) (lf 15503777959)) (node (lf 3178773) (lf 9002866889763781591090) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 4630683653) (lf 4630683653)) (node (lf 16107700401) (lf 1135030259721961500) (lf 16107700401) (lf 16107700401)) (node (lf 123709085573325) (lf 950363985986175012) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 104464342564920) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113259295359110) (lf 109964249595932) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023607) (lf 123158724870216) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 1044938476770623496) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028069) (lf 104464611000356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1279072873654419468) (lf 878307492533633076) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115943859833552900) (lf 1144024264971190316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976446263456) (lf 97865930522636) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14020088513050675347548) (lf 7010564485504485965872) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104984289417) (lf 1144050657881211000) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928820162573) (lf 8265060189303468556360) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899593) (lf 846770198366470164) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 936856480001851448) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 136350717116456) (lf 31339638579221) (lf 31339638579221)) (node (lf 1745107) (lf 950363986791481392) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 13959954512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 1335340) (lf 3422724115) (lf 3422724115)) (node (lf 138551351550132) (lf 138552290541646) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810643) (lf 846758103201513484) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 103365233541158) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 1008913531129298998) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 7822284277342989189172) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 1098981674983522352) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 59926672416811) (lf 819747494782369820) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 9372026965513663807564) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 97866467393556) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 13960183888) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006739467) (lf 3342709) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 14161526846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 7674611236765148987428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (node (lf 12886466742) (lf 139654889193596) (lf 12886466742) (lf 12886466742)) (node (lf 6510321693) (lf 738667308461096972) (lf 6510321693) (lf 6510321693)) (node (lf 2039929) (lf 846773498377797674) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981061849222) (lf 954873083104755784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 9150449851752004452406) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 96766553096206) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 129754184122416) (lf 3318163) (lf 3318163))) (node (node (lf 7449485327) (lf 139646432804892) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644900102929465358) (lf 9372081028500401651824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 792723705108496420) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178821) (lf 127557308317776) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 3288703017) (lf 1008918473160097820) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 14966489108) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930598604) (lf 1098971778305130538) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015642841255) (lf 109964048269376) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 87970057486344) (lf 2023623) (lf 2023623)) (node (lf 68727597867061) (lf 1044925280483213348) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118757994446996) (lf 109964249595948) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115624206496) (lf 1116991671687872556) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843297) (lf 792710503989641228) (lf 1843297) (lf 1843297)) (node (lf 1007723) (lf 1098981674580869162) (lf 1007723) (lf 1007723))) (node (node (lf 57727649128457) (lf 1144030864524427348) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 8265069192104676802624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 10738630676) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326229) (lf 129754318340146) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 1144050653250650140) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 1098994318561935396) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 1310776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288457225) (lf 116561319460892) (lf 3288457225) (lf 3288457225)) (node (lf 66524279119913) (lf 139651399532616) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711950553) (lf 114358336749576) (lf 16711950553) (lf 16711950553)) (node (lf 136905641205941) (lf 9003074047650059616292) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 319523) (lf 1008913530995081268) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 1008922871206674476) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9395699724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 103365904629808) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1044931881915941000) (lf 12080021532) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827885064449117683724) (lf 9150512912042392404040) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 93468420816916) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375405) (lf 1099008059235991608) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 12214255660) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 14966718512) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 15839002732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 12215148598) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 738678309214519308) (lf 2056415) (lf 2056415)) (node (lf 8523800679) (lf 855787294433984550) (lf 8523800679) (lf 8523800679))) (node (node (lf 8412526037914533249156) (lf 900827140743299136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7822347327737772490804) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 134149814779916) (lf 7852597349) (lf 7852597349)) (node (lf 140204578889919) (lf 104465416306736) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26941055082509) (lf 1080956277062172700) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 9150666041026793046100) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 1098959680723943444) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 16376103028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460773) (lf 116560312827956) (lf 134702859460773) (lf 134702859460773)) (node (lf 729111) (lf 14161576004) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 6567833613938326896676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (node (lf 139650863194294) (lf 7084369471799921393704) (lf 139650863194294) (lf 139650863194294)) (node (lf 8389369933) (lf 8707601870102859120652) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 96768432144426) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 22542605918217) (lf 1117002671837872200) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 7822338321638029361206) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 103363622928398) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 1062947375842525234) (lf 3178761) (lf 3178761))) (node (node (lf 4228210703) (lf 918834384642424860) (lf 4228210703) (lf 4228210703)) (node (lf 131405666967695) (lf 1004392886252634124) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 936838893184614436) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 8781713156148537688168) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 1106053) (lf 3539273) (lf 1106053) (lf 1106053)) (node (lf 11142328850567661928462) (lf 900825483422728220) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8781650092016033906830) (lf 1004407179904008204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 103365234393126) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574676) (lf 139650057355316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777875) (lf 16376389748) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 8707655926492527198244) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237127) (lf 16912769148) (lf 1237127) (lf 1237127)) (node (lf 1441187619047669808) (lf 8855392010868080934952) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 8560036924712169029644) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 9002812842170206535722) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31338833174537) (lf 954875284275494988) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013001) (lf 9371954895824997842998) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 936852086116188174) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 1071960077353467954) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3473749) (lf 872488965) (lf 872488965)) (node (lf 62126769446953) (lf 1008919572671741980) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223437) (lf 1310803) (lf 6510223437) (lf 6510223437)) (node (lf 7584211023) (lf 11812470832) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 1597468) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 131954281152576) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 6567806576947399835656) (lf 6510288981) (lf 6510288981)) (node (lf 112434528969722038816768052) (lf 936852087592583204) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 237595) (lf 123158389325868) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 1080963973643681836) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 9002803818478277361676) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114816747) (lf 107763548586026) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 9150593972437638709312) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 846766899831537684) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490077) (lf 130854501072952) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 819754100241744018) (lf 105564391079976) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8855446076609906966728) (lf 1004417077522071594) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144045712696983758) (lf 130854501482606) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5436219405) (lf 136352529055772) (lf 5436219405) (lf 5436219405)) (node (lf 1414197357364789290) (lf 136353133035596) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 761931) (lf 7010402336126691033100) (lf 761931) (lf 761931)) (node (lf 134705544077493) (lf 792724797640802342) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1400995) (lf 1144021519816441908) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1117015860944044076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 7231979437793722482700) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703804) (lf 11811618864) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11476942986) (lf 13825064988) (lf 11476942986) (lf 11476942986)) (node (lf 130305886871749) (lf 9150666034429723279432) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 8707655917696434176020) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309875) (lf 1098982775300456510) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 11363446580124630417428) (lf 14227767340) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 102762974726246480931749908) (lf 1826872) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312604388730732592) (lf 8560036937906308562980) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 29139004465157) (lf 13087801408) (lf 29139004465157) (lf 29139004465157)) (node (lf 69823350956087) (lf 138553498501216) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 882793497290637324) (lf 1663131) (lf 1663131)) (node (lf 16712130791) (lf 8781505954281794551846) (lf 16712130791) (lf 16712130791))) (node (node (lf 6912663591) (lf 1116999922857476160) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485877828) (lf 9150666023434607001652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 8707610878401625505806) (lf 7315693605) (lf 7315693605)) (node (lf 1148553160883421374) (lf 8781587024572645507120) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 3288686631) (lf 109955994976284) (lf 3288686631) (lf 3288686631)) (node (lf 8707854107422429315212) (lf 9150666047623862812768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 8707718968091217477652) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 134153170223166) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 7583703085) (lf 1116998268757737500) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 1062965519932293132) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 792727003643379754) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1946263557) (lf 3441021) (lf 1946263557) (lf 1946263557)) (node (lf 34638441930803) (lf 113261912113206) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777815) (lf 6272523563778688778248) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 846774597486788644) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805764245) (lf 918841537642201128) (lf 10805764245) (lf 10805764245)) (node (lf 175926222979120) (lf 819754091852234796) (lf 175926222979120) (lf 175926222979120)) (node (lf 1135030266232471756) (lf 846770197829599244) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905708339416) (lf 1098971775351849002) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 26940786647049) (lf 1135019269370642508) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 738678309751390228) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 8560145031993947045938) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 12886352040) (lf 1135023662652096540) (lf 12886352040) (lf 12886352040)) (node (lf 7583965257) (lf 1004399484933111844) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735787) (lf 1098976176351641650) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113259295359110) (lf 100066497314844) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772813353) (lf 112163608428616) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 9127264264) (lf 8120967257) (lf 8120967257)) (node (lf 136905641320629) (lf 12617809956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279072873654468628) (lf 139648916504620) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 46734412161093) (lf 954873077803057196) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 7010564465713276665868) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1711436586065756268) (lf 134151828045866) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 97318121808009) (lf 1135039060579942512) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 9298276011418640646208) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 6494019607249497178132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 1071961172301299768) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 116559507521576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670280) (lf 1004400585250062384) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 12751994942) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1225023082331226120) (lf 11275624488) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11585104751532353863706) (lf 123159127523406) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 614427) (lf 6051198665889813790732) (lf 614427) (lf 614427)) (node (lf 9150688575524852891828) (lf 96768163708966) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88255274414894044227608610) (lf 918841538581725238) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 1144050653250650156) (lf 4899528711) (lf 4899528711)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 1044938479454978096) (lf 2089087) (lf 2089087))) (node (node (lf 128654337392778) (lf 16643981340) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323589) (lf 8855446073854818779212) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 7010564470111323176980) (lf 7449976939) (lf 7449976939)) (node (lf 3424565) (lf 13154877508) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 103915996995749) (lf 16912449580) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 1540191) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 765702100364902436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981059645083369476) (lf 13691805772) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1040447) (lf 139654083887216) (lf 1040447) (lf 1040447)) (node (lf 6510321749) (lf 6272631652368769122316) (lf 6510321749) (lf 6510321749)) (node (lf 17114783975) (lf 8781713119864653971494) (lf 17114783975) (lf 17114783975))) (node (node (lf 1035927981128999074) (lf 918844280247222307) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877768) (lf 7527136373262611120182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 846773496498749454) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 127555160834096) (lf 3252619) (lf 3252619))) (node (node (lf 3288653839) (lf 131948911886364) (lf 3288653839) (lf 3288653839)) (node (lf 61028197556239) (lf 9372081019704308629600) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930667) (lf 129752305074196) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 134153572876356) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 7583834161) (lf 1144024264971190300) (lf 7583834161) (lf 7583834161)) (node (lf 5436465225) (lf 1004417075643023374) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399416036) (lf 882798996190953514) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 136351656640566) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827015) (lf 78074452492296) (lf 1827015) (lf 1827015)) (node (lf 66528306159701) (lf 97867541135396) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14563942549) (lf 107214463729708) (lf 14563942549) (lf 14563942549)) (node (lf 106115557105825) (lf 954862082686615596) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843423) (lf 9002776796880513089548) (lf 1843423) (lf 1843423)) (node (lf 1024123) (lf 936852087995236394) (lf 1024123) (lf 1024123))) (node (node (lf 57727112224777) (lf 1080980471888609364) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 103364831641620) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 104465550524466) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 131954281685160) (lf 1117024657037197340) (lf 131954281685160) (lf 131954281685160)) (node (lf 132505178595533) (lf 1004407181514620964) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735759) (lf 114359947362360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1006739465) (lf 112155286593564) (lf 1006739465) (lf 1006739465)) (node (lf 66524279136297) (lf 131954818023496) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 12617580552) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028053) (lf 7674728330355460833316) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15101075617) (lf 918841538447507508) (lf 15101075617) (lf 15101075617)) (node (lf 117111747322053) (lf 1117004865827602476) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 855760899175546892) (lf 843877) (lf 843877)) (node (lf 1711436585663037532) (lf 8707664940288851722288) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 792726454291169416) (lf 1144052856904466556) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551661581) (lf 8855355999663247949896) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 7010528441314304147476) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 1062963868517138488) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 138549740404776) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728707) (lf 1004407182319927344) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 1062977066146562152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403094675) (lf 1597484) (lf 10403094675) (lf 10403094675)) (node (lf 16913006781) (lf 139651802185806) (lf 16913006781) (lf 16913006781)) (node (lf 1810635) (lf 7010429357724455305228) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 855775192826708006) (lf 8523817079) (lf 8523817079))) (node (node (lf 810740302977712260) (lf 1135007172595253302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512007) (lf 9150449850652492824628) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 9003074034455920082956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884494345342271550) (lf 12617908272) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 24741897609229) (lf 918826688060915740) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 8265096221399022469198) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 103364025581588) (lf 7449960523) (lf 7449960523)) (node (lf 3178809) (lf 15570796648) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 109963242962996) (lf 134702322573477) (lf 134702322573477)) (node (lf 729171) (lf 14966833214) (lf 729171) (lf 729171)) (node (lf 132507057856689) (lf 8707628904894762926116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12147925125) (lf 14228676692) (lf 12147925125) (lf 12147925125)) (node (lf 139650863194294) (lf 810740295393443880) (lf 139650863194294) (lf 139650863194294)) (node (lf 6241820749) (lf 846766899294666764) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 7010555475006696325162) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1384489) (lf 954873085252239432) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 9371810780636921724982) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 801718802756026382) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 130853695766576) (lf 3326211) (lf 3326211))) (node (node (lf 4228210727) (lf 1116991671687872540) (lf 4228210727) (lf 4228210727)) (node (lf 100949364644900102929432590) (lf 9372081032898448162936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 801730904363253796) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 8781713142954398154832) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 4362477613) (lf 1080976068271767580) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 122606553661476) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366860) (lf 11409817642) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112159649513604) (lf 3473791) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015642742935) (lf 112163071557696) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1062937482117349384) (lf 1630359) (lf 1630359)) (node (lf 66528306045013) (lf 1062939679261130788) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 118757323341960) (lf 112163272884268) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115489988768) (lf 1144013269854748716) (lf 106115489988768) (lf 106115489988768)) (node (lf 12986944728738600517712) (lf 846773496364531724) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 12617859114) (lf 17114833147) (lf 17114833147))) (node (node (lf 57728185999369) (lf 1144030866671910996) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893214411) (lf 8265096213702441074752) (lf 13893214411) (lf 13893214411)) (node (lf 66527500509225) (lf 6272631656766815633428) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375389) (lf 134152364916786) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 63225610018867) (lf 1144052852273938460) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709085556937) (lf 14161313828) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 104466222415934) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5435940873) (lf 123156241842204) (lf 5435940873) (lf 5435940873)) (node (lf 66524816023593) (lf 113263388508236) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843417) (lf 134149546344456) (lf 1843417) (lf 1843417)) (node (lf 136905641074869) (lf 129753378816036) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 352291) (lf 1080962877555081268) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 1080980466318344236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 936852085981970444) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 855780690384846896) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1400875) (lf 12214255644) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 6567833605142233874452) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457325) (lf 15838576696) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638464533) (lf 12885426220) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1062972119552196658) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 16375873652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 4362592311) (lf 138552693194836) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 747685508469276684) (lf 1826971) (lf 1826971)) (node (lf 8523800631) (lf 936852087726800934) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026919682161262724) (lf 918841539252813888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 9298086853637220974644) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 765699907113009166) (lf 7047258181) (lf 7047258181)) (node (lf 140204578824383) (lf 7674728336952530599984) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 59926672416805) (lf 1116985074618007580) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 9298239993616737894484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 9932570644) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 114361960628286) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 123157382692916) (lf 134702859460757) (lf 134702859460757)) (node (lf 974919) (lf 1062965524495695952) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 792723698129174564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087049461892) (lf 16107462768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17047216310) (lf 8264961092519480180776) (lf 17047216310) (lf 17047216310)) (node (lf 6241755165) (lf 9002749775282748817420) (lf 6241755165) (lf 6241755165)) (node (lf 113643491687329514818043960) (lf 801734195918815274) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 9371864823832450269238) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 855761998687174670) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 1098976173398360114) (lf 3211529) (lf 3211529))) (node (node (lf 7449600043) (lf 954863182198259740) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092566125297862) (lf 950357387305697292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630988) (lf 1062939682751217700) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342661) (lf 130857453863016) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p31630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec2385177896245d62cc87008a3f12b4215851ea2e7403401151718a0a110c296516f8b6645b42ab515f8a2a1b7c8af516d8c0e1c8c3a2516b8aea05628b4c4ad085a14828b3c50b08e1459644c88972211425e22a9096a2c70b8c28a883d108a226442387d9112e1fbc165875503da0c2a8b0ce331c9209846fd515f85e21d4a8aec4e90e91456e2fb9002a2b31b9c3718556a20b0b9c8829108a183430444b51578fce0c1a8aac6e522a7131438551518c6e0ffa8a7c3fd0c81453639387250aad452e22c87250d21452622a850908e1451e22a8470a28b0cdc23651438ade185a8a0c45508d944fe4238844a157176c33490aaa27b0364123513b824e04ba89cc2d71c9544de2838748a26b085418550d78b66435a899c8990fce0c2a826c5870ade413240bc4d307e620c44468816a26302840498d44a25f3e2475782531f5544b62b8870ea25708f47c451298d5e1af42ab5127842e0c32890c6e50a361aac35a871f2241437622990dca1df13cc8775125907e223444591238e2e1cc2890c761223f18bc3198556a23b131408e511b898a4352880c515220144668089117861244564229113908e1fba888c4c10b721c3a887c83d221b226444b510b8a1a18443a551098a2a1b7c1738752a20f1d4c882c89711321f9c18451038c4a1d52880c4f321724394445847b111a20fc29150ff8dbe0b9c87250df8a2e437a87ec217061543ee1a98392a1f340f439850f7911a222a87ac88f104a1192879c829108e224c39850f186e22006411888d100143be38b873121db40f4808482590fe2092875c4fb21cf114c87350e985ae1ae416950e7894e11948229010a1cb145438a90b90ea6438e44590e1911a226a86fc4bd218d4376232882510fe1e8c09750db8b0e1d8286cc7310a4640f681e888aa1af1b9428d85ad0aae1c9c3178760a1ab042408e50d388aa1aec8258556a1a31a4c39850cf8d561ad42ab50cd8dd21c2a865d03f025d432644687a0a18f141c29850c589421c2a861c845108e2202860c8990fcd42fe08486f1054942f615a8e34a177146c3728762a1731c5439843a9875213aa85bc6e5216b1afc859c4b70e15054601b8150a163142419b846e8b2b01fc32245938b2a164c2514875828a165443a50af8a9e154c06f824ca15b154c2a4805302e1171e2b785c286eb15cc1ba85c6a15715bc30c41cd828e0732854c5e1039b01fc0e650818b1a4202853c73f0aee1872852c5910c7d428e04284ea814b15dc3a440a1814200240524b118982128a57bcb11161e0acc57b43e98b22179c1f48174a14317840e450998292426284fc57d0d9542762c681ab20e114ae245848d0a55426e2c3863ea133036413c8b0aa12f140c23850958106072a849c321076e0cd23fec83b0ff942461e583dd09d518063258600a11f0d5c011508d80ee0262845c32108be0cca844c1490a92153c0ba8013049d18062e78600a10f12d425150858ae21712841c04908d603fa826c6690b8921d602e81728ef3012482647118ef221d2384c709091a1c4242ac87710a9420602b81748ed71dac002507f90ee217a83ec7430e7640321a3c32707b60d1a83dc3210ad2117c19a50798286011c13d815e878f0f5c1e384ea8f8b22143e2507789ca0f923a6c39510e51d1e3a384d90e9941d61938346a0e7017425147fb8b0e17123b8c0d50ff61dc43cc80eea0e3015c0b8484d8286213230fc1430c3d218e3bc88628f6b22143da506f8286012c2c0815ca0db216c301506b8bba177c2755069828615fc345815f0016092a832c1a3028641a40ad853f0a824192834c007001205c42a481caa0cf0c9c025858106851e6e193804b0b020d123bac0ef072b1dd43cd40038282062414883950006090a832c17107d300440e543e387d2135c1f1478790761e1a831c78520c321dc3fc505f8286012c2c0815a961b217c3d6c8770f59021e2f5808703992c2e345824c909b15fc345824d0016057a3b7c76f109a14f230fc2470492002c2a1815e8c37186c2a0861e816715e43a240b1816200440594af995f22c2c5db841117752c2e214841d17652be62178423082e2f322cecaf90b3a2cca583cb0d16161a6c583505d8aae18d430c505b8106073e2f081ce900b0c3443e887f0fd514ae28b852b0ec213941ff45cb90de20122e4c5cb0a7e172282cc51708aa12cc25150578a2e12f4298438180fe026a1bac38106ea128a82ac5e70c81414e6028c07094541462f481caa09f412c31e43958b0a05a21c7c39509160e3a826c32708d615f41a3504b8bca178c27550498986047a823c4c30241411641f85ab911a208a2d4c5ab0a6e16a2821c82510fe1e8a820c4f5025a148481fc7a1207b223441f481d87320eea3bdc77b103940ee09b89c0a07303ec08f50378a2e10e41a98404a06b0d4c28b8439080140ce281850715bd40c628b843f0a0a14b2817c39f07bd40b6347824c8c8b179c0e746438c8a1524321502b8de20bea814c4c50241409e37985568247049c164411b8246123c08d5025810a0732811c5710b814086305901f8c26155a80ec22b0852024c066501b855a0b7c80cc23d0531405e24e848d202b01bc1c85013847a09aa808c511094e13bc291500f89e2109c1dd500d80fa0204275500b8aa61504023815ea0130364125500782760542802c0410139) (ReplayFast.packedGroup 6 0x458c185847b0fe21d4c3f988a2966b1ae490b8b1f1663129c8b14b1394be2bdc52082b91626458c5384b198e461c842ab4af789ea297c28e82671482245c9238b35169a089c18787e90fde223442387a1108a44ec80880e11679245e2889183108a211c3f78b35061e089c5a642679676131413349158fd6200e43f88028fb7481438442679676099c3ed85b90e3e42ec91882f48fb7290452f8b3b04ce1f6c38f86e50a361d8415c870b0d721aac35a8915122e447a3edc71f0dca146c85d87d50fb60bd40848c6109451f6e38f86e50a361d8431b863306520d6c00a92328fab43a438542679662492459d85b914be2904916923115ee444c5a48b19164a0b8c8fa86df245e08f43ed87d9111a22643f487d50f960c1414b817904cd2bde52082b915ed444e2dc922d09ea48c459a8b1f1656459c16f913b0f4e444c8e9516781c203ac59ed16716852cd6171924c96632cec52f8a41166a049c8ea82b305722cc428b85070a5a110c0508b3d05f22bdc5959201245a0b8c112867b1a412cf605086e9246e1c3c1698b150cf608940498d1e96632cc459286e9246e1c2c58c86b723ea2cf42549218a3ab297c59d8a41042208bc8ea923705a63cf28eaca4104220bdc8eb4b35966a0acc15c8b1322c62cbe5959237163d2c4e25384ad165e11c45894b3585c2475459a924d8e32458c23d9106a3ab13d4288821123aa0c12925c84922761ea63f987a8a487490c5984b3b94be290459d924b249229a2925d1d914d949262839190a48f2d1c5a7871905c6458c23d84a7220e2d0415c847116392cee4038a4114be2cec53452458d661b0c88f51ad8a2a46b2403c507100d46b638c91aca4872d1c5a4859f09620afc36b871905c61c0443c92419132145444b8752a347145c8634b3b8a22490438f8b3b23462cca59dc511095a2cec36a9243057e460c2cf923ea4872cec3788b2905be13d4288924323ab1fbc423884522d12cee28d87630ec20b7431b8b3b108a211c3f791d514d92cee25684f50a22460c29084131675490e8ea8b2923cf0acc8f35241a4822ccc59a84af22c5490628884ad22c62d3c8d1c2bf2306211442387ef2345458e09384f50a221c648b18522a47f430c380523d9132225c8af523b907a48e644c889722071c6488152378dd248d635c870aa2070bbc28a9102a2bf1c648af50e18dbe48bc8e290e10fb548ce26286e522421c2a918c6e90e1d48be38c82ed22f148b635c8708a457110433e5229907e22343d08130a44f12e423851c58e3214548e2446388a6118a912c0930261472e25784f50dae1c6428a91caa447018c0685221a1921fa290fc8690cc948761a5836e8f1320543c4521b896e459a90cc6930d6e2cf486ec4fb21b9485e35c86b7162d48560a18284a4271c3c2c584a2a42303ac86e520f8dca1c2a906c32f06cd482e075812ea3ff0a148ff8286a41309740974773800a20ec3b952078a4640442528b4108e31b142384645828e1912902c6690e8d480e0498b38a403024c59051ff808e056a8a8c35322a147be864878a9053211c414480794da297c28b8a41097e14b4112880714d608e42cd8f6f0b9240c453180a1012634a2403c409232210f42218a6114ca298c03191ef0126201c06887938fe61e4a40ac8991029475e1178f3f05d2475a8fed00d23f700e404d51f9a3f219920e7c147039d47e68868868a2971c1c8a590d6a3ef1344264812ea3eb03840758b3d22cf11548b3429b88fa11ec14d51d9857e47628f9c453095603ac35084fb08c9451622a9144a3e3024c20880cca163115485851ef8b3e12c4031834b082e0dba8f6c045013547ae42491e9a31e0c3a8f3c21105ca0c128ecc5112306211442387ef23b1479633291e390de21b2862c48f2189478628686110e89477e37385ad0e0d11b6286874486730ce423651db8e8e476c38551678d6e459a8eec225061e1fbc42388450a4a40448b484090862106c2138b4116662d2c59d8b370a160cdc308902e88e311542858470a3b7183430391588f871fcc3e151d984220c3a8ebc2e51655475615f91d384220c328e8c45508e1473e37e82a38546222a8e6d0f70fd1441e28a9106a397148c41e8899112e47128e4c715238f1a7486c51c585de1d4a8e1c39f09d547061708845108e1fbc87e517f8a2213cc38a917e904713e441151bf81d613ec35090dc8547223443d42a18542128415151bd8f4e211c44948238e2a1b5c22984ab0d36208a8ddc71723731a7439851b78de246228dac109236712e408e51898a3646228d8c0e1025d46be229869b08c946b636b82e3220d46a628b91a8a3570ff405851a9897e14c28d3c5150dae0b8c38c822b0ea64696860830aa3470b8418451a18a22460c41f888d0f4213d4070913aa33f1a6c891519d911a1e84097482388ca208c414888d108e21ec44d88930df21d44325872ca33716ac43d51998dae439286cc511095e13cc86c429985320b243ea9197911a1f6a8cac453065e11823e9c8990fa5464e37586ef0aad464628b8445097614b28c7c7f30fe1463644f881b90de206a807d00f2317133c09851898e3e1d8a8c3c09319d946160498ceaa0331b641589018a30712bc27a8522a303144436c871905da45fe3a9910f0a4545f615a8511095e13d42918845108e1fbc8bdc2df061145e611e812288e3)) (q (ReplayFast.packedGroup 6 0x499636b92638e2a1d4a930d1f70e61497e2fb86628113022401146d38afa0d0a366c6d30a861b3292ec4bd0a69496e290904508c949662f68746a4af1c7c3b247738ee620ca92ac6250ead494e3788762a4a312ec296524f8ae60d0a926c07f014548c691886f8a48f140c259852ca487012c2c0815ea467430c293523188fe0d9a908c71f0ec1460e8b38760a3030e641f840fda282451c07e834287730ee42668732a2d31274387515180920d0a873c62505e21d5a869c5050a5942862b9833ea1270d4c1c5505d8a0614c2820c0e12291043601d803f08dd01560868055094540e619d914091330384239488d8d5a434a443c5db20b922162628b2e90ff13ec908477184ae1dc243ec511208121de27790e690df12bc8c04867855a404a432c43b22a12176288916882a315b40a848598a0242e2427c5112305212e0a290a08c03156c3004847828e428241dc56521250fa60a383e8839305140e447f3897240e2293c5110a4d090e0a0824286630c84198433386420cca19ac3210669053e09d814e87e7144c1f9446588a61192230c45308c1119e22984668a4b144429247538a2a1d4a3aac5150ea91d4628a87508eb314543ac43f98a260fe21fbc51307ed0fc628983f087eb144c1fa41538276054a3f1c7f30fc51f463f987d0905b211c4164791908e1e423d3c8470f4d1db643b876c8f2f21dc3cb47f7910e1fda41cc88710b9204643788108f7f21bc3df478f90de1e3a242c87f0909203e43f887c8f9f21fc3e74809911a2022405c88d101d1f3644687cc8fcb226440547d991321f623bbc7e50eed20de3f288588fff1f943ff478190761e023ccc8670f3114f6442853c8ed722143b54835910a219229ec84b0a7920ce427853c89a720e42694831906a134a417c83309a520b641b84d2901720bc26948099062134a242c82d09090e76404839c8eef202c1ce40058eee00123b6c76d000905a62c2813d827a05a228fc5110a3d14862888520a43348142a781c7242f00641265145896a14248a247578a2a1d5a19cc50b0671436e28d90daa40f1314918513d829244f2863c51b218d41ee01a907aa10305148405095828e4252838c14520e116560a38594a0b7051c82d4b0b82922c2a426c277109941a613b9068a0a3051c828502d829240b20afc14302bd05760a1815c867f0c9c19f4345864e0d12348c4590d2140960a3902482b3050c0ac415b8286056a0abc14302ad05ce0a2817282eb05140ba41c7828e071a299c5170a6514c628b85308a5f145c297452d8a2e14b20b8c14502e105be0a2816e82db05140b6447588aa11d2237c45508dd11ce22a847287570cac1d54341864e0d021a1c3270685100628c84008a6b145c29a435b86520d6a902c1470391072e0a381ca8807146420143ff8a320ffa202c5190809101e28c84068ed3146c3b447618a361d823b2c51b0ec909360a4824c849f0524127424b8292092a123c149048d09260a48248a013052480451f5821240a23b1c51b0ec51d9e28d8766a1eb12ec87a50bb8e3e42ea8eec2f3236d42a60a390a8a13b051484e4087828e021a818c4bb206145be385870923be1b8c8b751d786aa128a8eac5f71cb9474e1cf83e4a2e316e4383516b8a96170a19cc4550d820ce286dc6ef21b5459e36086b1223d181e3039192a2c714641a984a2a2670bc48bf4e9984c6099474c5113872e022c1f24b338d4a2cca87ac5170a0a10fc29750e98a2e13042228534a0ff20fc445c88d11161e8628091228a47140428887a10a45318611486648ff3180c83f87f88f4320fc44687a1168b140489d4b1f8d4a2c7a59fc8931027211c4094b3388a614045994b3d9052224a59dc51722e12cd62ba85c496671cc407590f4965f1b94385870f0d5e435a58fc50124212c76288852296371a6c48b492f856e1b6437e49178e2e4362436c2ef22fd2116282843507bd201e446888b0e61167643d86f888e303ec8da42678a361fac3f6887f10de21f443687010cca1b5431087608463104c90e422788e2099c52f8a410462123425284c5097e130c2e4859d168e2d1415f859b044e08e47a0459d8e3e146c520851109ea201c1138523108a211c3f7887106160c3c16e82bf0ed22ccc2ce862108561992403d1d916951f560a1916a8463099c23888070dca08c452f8a410faa245c1138f56922f297c520826708e2201c37287d50422245c15982b9125d245e1188f3c900f297c1338917100e29a248bca410a2213d448b82bf05722d2c58e8227240e2c4e42288470fde2bde170830a922f13d4288821123ba14448f591828fe303848a3447194be290423887f1098a12fc26192428fe3099c52f8a410fe2245c15982b9044a08e459782e31eba3d5c17c86e90fa924be59392371635245e5388a4114be099c3f882e3044a08e448b82f91e7d245e37487d51e791fc652f8a410fe20afc536489781c204723f8ca5f14e246b4536447184ce297c5208471098a12e444b8b4f057e245a238c4f514be14741338a4115ee0afc15982b9248e049c5898b350fe211c444b8b4d126224bc5958b43044e1ba408490110e1a20fc42285af111a211c3d087ef227604c418580e101160b7482482a507060e24122920320420f8a44bc5110e320b8c8b1847b094e1d4c59f8897044e44ca3f8c51116362c7c113871905c6) (ReplayFast.packedGroup 6 0x2a0c11e8a96a8132d9411e8b849eff3cec74b81df1f3939b67368f7f03b2075c6984f7f9d26076c6794e6d9e0a39b40f18d0a9ba7374c7bf8f3703a23a4a7bfc1d503b239f274ac01901fd374e7828ef103be39b26bbcd771ef5373680693d7013535de0fb81fd1da204d46bb4da39b9a374c74a82631b45374e130825f1ba537367bf8dcd04ca3a327cccf811f3e1bdc7cc5403a80633cc0e88d1aa80f12ac8df5405a3ba0b449ef8e30a807075c0e98e7ca803342c77881dd1cd94ffe2bd8158a7fb010407f52d5801a003c8c941358b224b52095c12b099604d29fdc4af16394fe60e08f1e8c1b142c30686c10e894fde3b287670dde45329b9c5bd26e54fd62788520a7e713c42128520a7e31a4c48b500f907e202c86484f5201d4fbe34283fd0cfd4fb60238474a7d7011c025846ea7d315342a88640a47b05d437785910ed148ce91e883ca3071d2c8c18748a2eb12bc215923322e94f9e2798520a7cb13341f853e38aee1b2a9f0c22319c54f7e124868f0d1a1d8a9eecb19260d0e9e1d38022a16312d485853db812635329ecc4b507254f5e020804508dd49be315834b073249bc3ac51838e3e181c8c153d5a3261d9a9e9c04327114f4603d80aea79f1cb404a92f2a79b3da40618d52a797169441b87b2893f123c24f8390a793153c36753c784323d5a9e2c6df22fd4f0e9918330a4b300640e5501f8bb6407a43ec4a709f6109c049852110fa20fc267880b0b560efc92c8464a78347cc075823d0fa14efe3c08856a77b0ff422653bb807202729dcc39907e94ede1068f56a44b13fc91253b58a0e4cb68c4871f0dd61d24996874aa6ef14149bb53b38bee1c5c39953b1865e1a6c7f753af8a9e1862936c4f7065e49b29d6c69d122d4eae27991cea75320b444950f389f21a6c8798464a74f0bac0e08f24a7334e6469381d71df54e966ae8f7903ba3b029d1c7ad0f094e862fe8732971b1b6436b8b8ca39f1a748e7539ba7364e8c9d08ef4a74707440ee8d0ea743075c68f539b9d024e6c738539f83a2077c78c539d83b23d429cdc1d319ed4e660e881dd1a2d4e5e02393958afe057a9c9c4c916394e468878520a71f13dc2324385870a0de425145898b161624251538d89de11929a6c57126994e2e7ee8f8904b63aba920d2410a414e262bd815ea70f146c17f5385865e118a9c1cb3d21714e0689f8520a6ff1bf48618520a6fb00240e5537b865e4c529bcc43d0a654dde2218532a39f473c8dd5375824e1404098537386a610ec1c95371886214929b7c06f0212411a9b6c12702614dae0499369865e353a9b3c611205d4d963749110a483490441e53638b5a1c229b0c7a70fc14d7e27d924b20214d7623287d190561f44135535b907a44348e25359898216e41c553578b1a05d29aac4bd219949663499258a6a71c5c3498806a6a348ec808534f8086026a9a6c56f0e8d4d2e8818a70a693165c1048666a68f1c54599534589ae14b29a1c6770e112cb6213842d165941d601f9074a6830cac275533f8afe1b2299ec22d06314cee05483f6a67313bc29051338dbe44ca35ec6e9241e0bcc38787630ece1af499bc58722994cd63b18767241e1c3c39387252667161c2b88556a663010c0af532f8dae4712996c5770d9d20ce41987fd06614cae2df870ea65317dc4f4532782b6001c0b85325831e3d1a991c7ff0f654c867b0845f1b954c7e31d86390aad4c768a391410e8a03e498dc57906854c661ad84a2a62f2224396526d88c249b41e1531589ee20749368460a337466c37c5313865e339a988c57d067d4c3e16487e38fc62252986c3a307cd4c2e09c811aa61344fc58e53078d121b2a982c10700e14c0e3c98894a603142c35b92e0a5ff01ec04d518ba3160eea868d0d10e114bf624e8392a5f7042409052f986a60ffa97bd02125eb2c643a25261a19243dc93052f3899a0efa978c80f100648c2977c89325db44fc29252eb8c6e1d82303c60d0c0d4ba61cc87e4a5cf131496d92e589420472971c5bb24594b86262916ea5bf01142be8344a5bb0d2c8c052db898a4b662dd870ea197432c29052d7868a15e41f252d580ae05d2969c6f71c714b461cb80a907e540be21b902ea0db14f483652cf8dca1c3a966c71f25971b943b052c980c2046a963c0e116894b161fb80bd0cc94b0e245849f023d4b0636f9262800b1ddc00252bf8b6e155a95ec4c5023d4aee037811aa573160483a52b780de412295ac4a102414ace40d8842a563165c33352af8bb6186282ec4b320b94ab625d84450a694aae196869322814aa62829056a54f1a4c3d050f1865e13dc8788462a54b01141a1527f887649fa951c5bb0e114a8619680e108dd4a7e40887a4a53b16fc2db8342a52b1b5c94a529b8bee024c6ac5299963213aa94bc4830df94a563118750a3db01ec8f652938a0e14b2948c04101354a3e37682450d214a363499146a517155c318c3a50c620ffa445c88b113520e62e7855b0b4a180c41c8852a5131c54400c6d70ea10dc61b8880108c14a1e0418644a50b1c64941c6d70ea54a0631587568fe31a4c3f8527f86a6100293ec6d722fd49ee1a583f2a4f300fc1a052778aee185a93ac07b014549ce25e852ca08b41142305271a21e2c72937d18d07e149b64088826a4d71f4c80c526987ee46343aa5267907e14823bdc77b10e1))) (q (q (ReplayFast.packedGroup 6 0x5136551832f1539512e2c6805302e551262c8816ea88f015c0b654458b9e180aa21c03b00e151062c69432a87f014c0b8543d80a605b2a1dc053287316340b8543785de2962526c0a9149950d61708c76a86705c400b8556a8630bec152542d835250ae029859102e150a628b8138827b013c09e54258ca650862c185a4966f1afc59b5339894e4ce23dcc8370f713ab62c89070816b015c05a4483898a1c3a14bc25f1d590a5614b848305294f9e0159006a797017402b8400a76b159c9788b0d961a180a996c5830ac24f2c978514f8bb61644335914ea5e300c480352d586fe419a29bc5370a72180a94cc62708320fd24c2c987130a008a936c4bf026e047291ec4a10ec21d8c2c8829f02e9480601c927497772eec5db84131799464e12f82551cf94226844825f04aa3a4a844ce9f04b23df25d9c4251765407e207841517692ece20c842b17652eee206841f17753f4e2ed86149f873674701825f1c793e8e25b850b0d6e45027c2c50d25313b7e1c18573007e0d1259bc4c501f6452459b84729da712a49364e8f8ade15dc38346ff895a4f9a2cfc6d90b3e1bfa6bbc4b10b324bc2696c4f5222e2c725a3cd1f1d02078c7a84b378dd20424386811f123300fc2b98383068522d62f0857b0c310a3e46285991169017e8c486eb051e246402f8021285247741278f88961f478c4214919828e0a3c0a4814328522be46968f8323ba0bac48c4af9801a006c04d46138af215f43a340f79eae3abc0ee8d4480bf0a3c02f83188113002c04e405f8e3e0a3c02f80890a1a184c3a54089a112017c0448e8f1da6462414786eb23ba03dc76f8af9051e1c7c8c4848d016650a43b290bb23ba4ed45878b371a6a48041588d771dfd2cde4f88b37168e4cb45a04edfa112017c76991890dd647741249189051e1bac8ee8af98d861d1c2bd8af904653b4e38f828f28521d948ee866d0e8e1b0c8ce93df1e023e0c0fb8ed29d1f1c7c8c4805f051e1bbc37587651d1e1d1c361828f285247749ef8f889d1f407c050408980be462437786eb0e3e1d94044901f01423b7a696ce8f1e02075c6964edf851e02242bd80f71d4f50847574e6d9d4e075c69f4af9a85a246e14586cf81b2093a07bc71f233a1d92044d429051e1c7c3b291dd0e8e1b0c2bf891b233a4f7c736405fa3121bac38f8765223e017c119406780ce022468781d919ed02260ed92d480cf350475481d71e31017e8c486eb21760a3c38f87652326176c3a5850b0e8e1b3c286850709b6447c98f908928521274250848d23ba113402f9069035e06c47c2405f8142179c2f2805f01120a0c07b80668113028422685e70bb609e408f806f15f2022469f8f1703b63f4a044c0a11f8634fc7d18edf05264802033c28301e602c4044405f80ce02c402f5089a8520a3c8c4849d091a1c7c3b291dd284a18bc31c85db28561d2c91e90890a0e14340298319089a06ac7c2c39315f23e12a12d18923261c7c8c4848d0166477414786ef0dd650940b7923d0352001c0099431049e50b2a18d18909421234a17c0ff023d50ae377816ea8531c7c3b2942b051e4674a1440a3803a003c051542d82aa1b0c1424979934e16644bc53db8af6056a92dc99324b625ec2128970a4b710ac20f898a932726844bc841513252c56253925a961f2c3c4f18b1505d64f6a900d20113c950ae1478fc8a8530b0c78f542781260342a12c28f0631508e21a852ca84335140eb8f1ea83f04dc8d1540b8afe0562996c0eb10f94b560f18e709c13010c0ab491b851e4624249848d0e3e42ec28d80a10a1a3734996428fa1764774168891b28160a3c48d8e09062e477416893df2312124c250848d0e3e1d9485d851b284629b4a1292d5233a342a96ac091139d246e48d8e09062e477416893df2312124c250848d0e3e1d9428d942328423d1ca13941f233a34340e881d519ea4b5469c541f83a607740f0941f25aa3a8aa13ca5b047a3e02a10c2b12842296aa12c1d503a6500c96a8d30a8470284286900d013600e4020811ea8431c7c3b2919d05d63c92a0fd19d1e194b562ed857b25aa057a69bce9b1f5a4f4c69b4f3b83a207540e98e8d1efa4f4c695428f9c120c5c8ee82d127be1c7c3b2828f233a2c9a147d1dd05a2382418b891b27be3d741478f3aa8374034948491b85a247749ef8e09062e506c48d94119e763d1c12b825504a63de46e593971d1502ce28586c101664502593cf311e7e0b0c779491b9c12246c1068b2690ff049c43f4b27a3ba04dc592491ba8364624375871f0eca477410c941f095e08344f2891b12322c9c0939410a83f42ec8ee820d1651499e8649266a83b050c0a38e7aa83747741688a729d7b39e475e81d51d11506667f8ebd03c23a22a0bce8b1a02078475f54159d1607a473d54139cba076c70f4e099c121c7c3b2919d0382387aa07cf1104a639eaa02c0870bce48fe81284ea9e4b3c947ae81d103aa074c75a8fe327a635328cec5e724093826a0791dd231212348d1871f0eca0b44a028e09164a12bc4f2812709ea246448d8b0f0dd61b548ce8a41057a48fc5939411a23e18348df8b22a47f12bc2cd923f163946764f28127063a12bc27a822d164e10c42908e3d107e09548ce4e098942123418e8e3d051e0a4415b8e09148206a4090540fa3ba42ec168940b280950360d78156a817) (ReplayFast.packedGroup 6 0x4ade08492b6aa5b13f49d0552b89fa448a31dc63b0c721ace36186b30aad54a621e9246aa4f0aec8d6520d88424832a92c4bb087214b2918c461104e16ac2e5887b246120162cd86fa8dfb201437e552384560c3a40ec41110394aae407929687832cfc1e04c1988220fca40bc34b1832205a84bc7eb061d2f7e259909696c32f7c5b08b68a11f12ec1a9843907191c0e194908e84cf16641334367901e200c38192ab06cd54864128460a6f310a404a85fb077d14ae31b843d26f214ac296551fa23e1d82a8ec6f10ec1029e1cb80a72069546e3499492aa331b6415a86fc8b8315bc2e055178d361cc2a8ac6c1228d0fe640a83f8a61f4c3c8914bdf96c21a845ef55138a8a15342e1548b8aaa1544195948aaa2315142a685c0a9131534194855106565222a87d43f024153ce0d794f2aa1b0144055550b85520a84376824caa130dfc1be81bd2573012c95c550786820cfc833803f0ae606f2a82c66b0ec120be242882eaa07184c19f42cf808e05720a0c13f02820b3aa80c0472711246e48d8284a9ff036412654fd82da05bc02d8592a75f12cc84b86d328e50d0e1bf810d0685131e2a193ae8787021c27543bd877a131c1e154fb891a123c153524f86fa493a8d7c4ab235d53e6246848f054953de2a0854f0d951cb638a872ca4a70bcc92954f58a82153c36454f38afe414a085c2a10552042c12654db8372536c0de54f184a63742a77c6f10ecd1cb639692648913122427554df8d16537aa76c5770af211d25dfc4ab09622efaa75c40d27e953a62bf815ca9cf1c7c3a554e58a320d4c84354e385de4902a70c5fd012a0efa822c41f065e411429054df8afe1b2aa6ec403080e0d4c2284b618d361a745b054db80a605d29e7d0f7101613f42fe93cea9b3107c92053c98a824f22a6bc143050553560e082caa9a7055414554d1842e0b8431383070cca478c3f651cd860e4734397525f8852189ca68877b24bd534631393b8a99f473418554cd800e002405550fb897610e487d54cb844a087c52054c98e664bce26492f2a69317dc3974ba3902621c25acc1b7269206ea5aacb590d3a1a6c5aa4b5996b21a845d154c7839615040af54618bf6198a7dcc5c70ade51627b9cea31e8e3ee4a308d3c9d7b3af47b981df03a23caa7b9cf7303b23beaa62c487092a0472972c48d25c9333e66c8ccf03be334aa61c149028a0a9aa60c051007201c2a5fc8bb117a008aa5ec8b1115e008a37dc6fb08f61c0aa5dd10d294552e614582830d16093aa5bc8dd11be008aa5ac9071212008aa59c2e30dae13dc34d90e4a9630b8c16f8a04881f188c2078662a70b13dc9c254af85be0b8c54d5433828a50caa20c14528814ed60f193b48b3f0adc2cf53b389fa4eca878c4a921e152b62f0861897772ecc5dd501f8832407a873c6df21cd2c562778b14852f098c14b539d83a24e721cec32507391dde1928776928b146c4a2492d85a224b2163c57d058d52ae38a9108a8471414a11523d80b648f2a06c03d281952a604181c6a94f12f490748658a3621920a8c13b02a120ee019883a904714544115473896651caa0fc4bf283d4e5e1409396a94b141c9394339896a0ce2a51c71905c64a0aa50c10924d952662559498a93f188c9f28754874f10142018359074d527609b905ca9371bbc375914d223e1d92843c455210d1fce084806f0fe5526658f84d11665251622b8329098a1b94251492d8d721d1a494c929125a263c2fd89ae9273526449c869b12895266350869d1335525e0a69416a92b12642755381a702224a879c4a721e524a6a4a85f70bfa24a2a4ac98b0bf2247a396c89b21ee1cb2422c32706562112a49c4b30a064502800c69b2001248649089310c4624a2a48c5050a61523e3728482a91b0c9c2aa8545097211bc8a080fb0d95522e39484ea9fe301bc1c84ddd9fe23d8c3278ff29b57368c6ee82531b55522631f8406a90f06bc0ad497992f226821c8c3270652130c1c84f17893e411a736ce6d1e2d52169f492caa907003c00e809aa90307440ec8f42a02b130c19383290b7a4052775c51b08ae0ca44c1c6f11dd525ce4c1840d083e25ca4c1c983082625c2a3fc3270656143430883e6a8fb347469c81d51a194d66193832926b151ee2779229267151e62629236a8ef06c48ff54758362515a7e9c4b708dd3d7e262845706521ba4775c10909453ade17990be9d571ae48aa4cb99f0e3e9c1298eaa8bbb3f4c30a85dd0ec1060e7af8eeb030605e465c945d1d6d497e214925ea12710ec84954738a0611ba235c0910126298a163c46b06890b1616384d105894afe2d892be8bc7161c2f18556a66b12f437293348e6f088ca39472f8e5e132439b54738bf2198aa38c4bf218d51be28c80a914c90d1e0228579068d4c9e2c681a30aea4c9aa36c1b102b551ae1778a70a8d3146c17582ef153531a60ba81ba9843071c90280091841311662281d918d150d6180851b05f650d2a33c1470396154401153db80864f6a610c54102b5307e6108c1e984701fc0e34c219846074461054578aea414e021815a892f125c24c849b0912515c829546598a6078463154638b1a05baa30c19103ba2902a2fc27f0e1551762ba81b328b700f40ad544b835a512aa2cc5490c31515e0f18c72a8ab06d433d8238a8a719dc11c5451871201c2a27c58d02e5)) (q (ReplayFast.packedGroup 6 0x20ce1908832ac8f1b943b354eda9da11d48a383db096a4a92b22c58d20e1590e6cb8e4904c638cab20c37d067d58fe25f85348b9319ec1c285c8ac7b38fc1618e14a3af042426191d690eb21d40b9805b0945171e33b85c6ac77004400480709ac3389c6b080b919d958e63279444ac6f1934a22563581aa03bab19c6870485054e2b081528a770a4429d56319c96393c1888e268e07130c381802300d20e32aa7c0e1271946a609b91a8a60b13fc5ef949301c20cb4aa7812a8e9b0474982811a8d53035422f868701de1d34354562fac5e097c12c8f80ac5f377c1298dd4ac5b0964718562b9d5e379412c8f88ac5332dc1b18fceac4f0e94203562581ae04a2b11c3b72769588627784f109ea286a29dc7b50f8a04f429d8242a18712bc2cc851f21861be2b0fc9451285587601e961b8aea0572b0cc45b08aa03fa7b7d6191ede19447b456198caa194c7fa52678d160922167c4fd0126499c9ba428185020b3a67bc41b2bb920ae8f980eb10561ea40954b47968e33da240c47d09020dba8e8c4b923a1585e11e82af1da158561578163047a3b42a5dd4bb2c2712bc293557d8a02432487b8b4522460384abe507fa0fe4042addc6e70dc6155c86795baac2318dc966560f87fe100c1ac80aa8d971b447e986caac1b09bcafa824d0032531ab05c19125e1582673f8e9d030a398a6d2cda504ba3a825a3d609168e07746a0560983c6077c68f4cf79d5233dc5a356078b264c6289bc71f226d17a62f49204ac0b13c42138524ac07144c27892e8ac034694a5155ff8732104405483f50f131e248f855fd9be23f0412f8ec0abf7115422c86d0a4ab0ba492a55f98b7e01bc87d512785ca449aafbc6f1039617a43b055f5801600240e5854f049957ce013855b076e57c61b18330abdf091c12480130a9605d2873d5bf21cd33560758cd4abdb1b9496d51eb845647ac9b855eb89522cca9d5c4af27550a0e1418286abd3014c0d48170a30b02848c249499292579e08495e58dd2530aaf1c2ad0609578617a90baabbf4484abc45b58b6a16bc8a655dd89e61492aedc4f32b4940e635d84b72071167e258859ea71b129c9c64bbf895e2efa9c2c4a927094b1620e92c49b9b11546e6531d8a164c72a08c251282149be205926e86e312a41b8512589e64494a9e55d7896e575aaecc68b0da1575e35b90cca2d3122c8b455d58106015aae9c1ab046d201e40387e8aba31c54ae7c2ad220933de0f08cf6ab9b1b9c38755cba27e02ec29255c9808e057a19dd3950676057aae3c32b064e0f9a6b8c7150e65332666480c31ae1571622d845904950c36159830ca93f1d5c23f949eab8713cc2778be2ab8312dc8a455bfa5da2282adec017003a0ca40558400ab7716cc38452b781c24adaadcc2f52b254d0688a8526893f01bc2de84c3093e047a99fc4572681201615f880485074cfc14155b78742163c32055b587ce0f8c1cf844eab6739ec75f81db1a0156c60849430ab5f13cc85c55ad8c2211041ef55ab80aa01c2a6bc14929ad56a61cf8402ab4f40f4399554b873e552c20355a58e2e568e2fc8732ab4317e47ec559f873e10dc1f251c38a32470a19ec33d08dd5676858909922890e6e1cd8772ab371fdc429546184465182accc5f90446199a219c39f08664be2acbc0612a65563e37882f30ecd21961cf8864a337563c44d5173a336119224ac495020e45ca95ac48d2569565638f910aa48b1c7cabc92450ec1564e38f860d293556468a38475096a419aa4dd49b0ec5563e8cb82caa047441cac183088b83436c2e090230e890b1e02482c6ab1b0884185558b83c63892215c42b0a4d56262c08344a97752ec41e558788de1b4c8a35585a6121fba9c9c4af272546c68d89146a7271f9c3f7910d227e4e4a155c149028a0aaaac1c7e9219247daac0cb0f0cc955fe3628bdeaafb1a4c5ef557b85ba46daabcc71f23c155de26c8762aaeb1c5c27c8806aae70d2c2058368aae315e42bb9140a43b018490e556f8a0217f4ab191bd0e6545d636c9174aadb17b4a3e81db03c23bcaab5c893227e147a918c69b246155a625582a389f21a6ca8c82a3224538d6185922102610bf617e8e34945f00ac0a94a15945e28541978a22a7274e4c94152d7a5ae0f82ab3c1ed0595559634985970df5558e27f80970261558617d8e4e8eeb03543ba555f84e650c219dc33b08e9557641687e0aab7448c3e3c22b299d1dd63ba87c6aab3087c185477b8c4e1deaaabc7a12aab022c44987a726e9554e048813080af015c05553d7a7ae0272aa8c52b0c6e10f426b84d907fe12743b054c98bee1404049842902621e943d48811112a532296ec40b25b9553e1cc929f07755536257953ca35f13e48d7554b892213aaaa4c4f92245551e38b94cf0e61551621a852eaa87038486e553d89e62c729bfc4af26fd1dee332877b07ed0eae275904b075547a68f48882a52f11f494b5097aa7a08ac84b509f88de427c8a343b989fa0ee2aa0d1bd026154fe8f18890a55711f4955553d8b3212c4407836708fe45daa9dc3012a730b547255231884248c2230c32f08c148c627b832f0b3248c260cc3991831118625584f708c154de6948cad016e35d29b9c06f26e5475e37991d6a10f146c08486f1210e0ddc82455358af20cfa918c4b1246154ce084811eaa631c7ca97c2f50ec5) (q (ReplayFast.packedGroup 6 0x380a3dcce1503ae37ea2b4d6f3253a4ae47dc86f514363914720857b2592011c9cb950102b6392413a8177034606c42b48e291c66381c3dc8e42943753dc7dc929d25725bcca098a1b277e1c2433b96910362514c168861aa77f15ec39f827d0c3a153c3684a1b83b61bd495c80271ca2286c13e96912816395cb8181770346157c7058585009e169c9df80649437076c6cc92b91ca2286c72d54f7a53a4ae4b798e152592504e9cb907904f615642bd96888f73161414883630f713ee6a09857b253a4ae403094f71f72390483c811a9f735bcca098fb90af64b2402396f920f254040ad8e491c8609d40bb81a30ad20d8c7148e331c0e0a442c287b9827a1ee42d34fb98cee06c47dc5689ad22009c02396f902ae05dc0d1963d03b6395c72897031c1616142d388530fee0254198563d9c36386470b8e052be60d8c2c29688a53b4a74b1e941329ef15fc725827d29ed58f62bf96f30d7e12dc35b81592d220b64722861b045a4b3c38786e920d20bdcb1e8e28a9ef1cfca7b861ca53b5bccb7f96fd1c8a4a74510c091012a288294ec4b72e0a11cc82f804b253a1c22b82c57b008e056c0d88708adfb5bf4b7957039cae0d8c72856fd818a5bf4285959120f21604b80c4b922815bfeb7996f92b22142c06296fda826186c33c8e54adf3011cb7c96fd1c8a15ec0ad81b11c66390c37b8e48adfb41e42ba857b25a55be60ed96f91c3a41e42ba8e192df71bdc70952d39cb64b4c72b4e459c8a5be60ed8e149cb3397c72c86f71c795bde37b8e18adeb5bd467081d119b95bd60ee81d31be55bce0508ced1c4e074c70f56f18a9e187250dc45f0122025450d56efadd60284b7456ed84fa4e52b75d6eb03c2076c70756eb9c36074c71256e999c633ac0ea8ce0adcf4884b2a430d844a0c32b72cb13109d5b8e8c796e185c244d2b6fd05f08e55b763499152adb755f43f456d989ea049c04892290a495b5e25d8439268a4be2b6ac2e31a594cae26086e926554c8e9918150a7db012c9f656d38dd2131490390850e155b4637882a8ad9f0d2c20b83f6a4d318ac93454e1873253828a5c6e522955b3620d94baa74314049d0535ba6b64feab65c2ef2ce92cfe59f8732aa5b558c268952cad931afcae056c780220272b62c505086a0f82b61c5bf07255b068f7812aad7f13fc049881cad7b049c3f256bb824e4892b5cc2e321c95ade8de8858a5eb12fc283852d0d6e3e8c90d80f922a61c24373924f0ae60f3c97a56b5825e5ace3cf90c9221a20fc3a9847b16395ac635c9152ad5f046c9728389090543c638491530b2e43c29bdc4b10d364dea911c21d24455ab635f91d0ad5700f408d56a98e324714aa4c2ef1136465cb3a4b13842a2c4a416c71708a61a6c41688932a915a9e349920e8f231e443f7528185de4a021c9c4c107255a961fe8642850315fc14055778dca55dc82b41458292051415055f18abe57c2330c5f70cc11e261cc878907e55a8e7ed8f1f2d4307ec772569f8e2a469494155d98dd21314903870b0ae25762ae2d5c520121a3c275569d820a03cc88e50f1a5ca4ad4070806121e15a6e1709558a47f021c2f0923e98c3166c6305699889a45142274ed7856a44126bfcd7f1e1607e476b569784a63e6a4a1d063128556ae53b832f14f9532e22c824ca55706d408d526b82120aa4090811d239f014ca21477b81521dea14cc7170d3a0aec11e86d90532132c8dc91cf111211f493542998db20b2414c92ab0fb94e7e540823d15292c0ea658a5f043a088c5814bafa0c62a0a4a1cbaf150924e649c8942a0c7418c57886a515b9418e34e86a115bd2fc68318098975f1a6c53e49838a36260a5aacb551be92d5e0ed8e6a96ab383c0eb8ce2945f2d545d78ba10d4a2d5a2b5c56b145d250e4cc89430d4a26ca5b0cb6117e22d9c3528bdca73b042417a4495820a1252874d1f50212447401d86e9097e145c82b92db21d21354ad55393a7260c2a588c5e9233a1d822e1c5c50b861ba45884ea99d524e7c9ce8ef49d533a0475481d51ce15a5634d87a1167a46bab49cfab1d5e05ec7724fa9814214348064e999fba1bdc7eb4dd79bae3a647d4569183621f52816c2f30de242fc8168762ad1f108c1b8c32f06e15a36241857122a9482e27d920aad171314995455d805215741b1845f06665a26acd85a6ad0f159c0f192f0ad0b2054886918108fe1d42b41c6d721855a0637482a4aa8b1414aa255a38a02568ab3fd11b23ea00ec07f50e3a1c64ecab3ec2d11c9559ee81e93f490db12bc36b886ca6ab131408486e90a2e4d5409b94a1235258fc24191f5213213541c285710b120a9c0d685c4acf313648d4567785e63f22b38c6e92ce159d609394d49dd331d4a7e8ee8ace71c5ca6a5671a54e454ab37c717024559b67d983111e8d59ae1568308a4fb12bc93e5585ab0a0c2a984c47b261159a63498858accf1e84070823b0d260a22b32c1151949598e15a917aacc31b7c1739022acbf440cb2ec8a3231e5952b2dc05d02e1596625e92ceacaf435c39292caa7571b649d55655842e2bdab29c2d51f554c3e38b930eaca31c5c11e930ea4e347d488d8109098a1b9438f920f2596481c35586b52132161c2ab82a7035a42b2823c4af24e2528a083c10700d2411ab27cfd91d5e076478f564d8c1e155ab25c10d2b0d5926281810d275d) (ReplayFast.packedGroup 6 0x128c3218f770c4a29aa88ac4bd21171ba496c464387f6190a83dc7191c8941d6004815ea0d32c4c808504f923a581280dc0932c0a40fc095501781f611ca7dcc0fb2d913b6625e92d89ca70cbc70c8e529c87443440a8623083a527a4f9ca6121ea3b64a0f92ad0c363ee44f48e4313e53ee687a80a1230e298a78bc4d124493b6625f91a322713b4640683be9d8f1a4c8e84e5b887258fa72bd3a92765394617196009c8b46943aa4e43a3aa27ba71cc43d0a6938b60508ce6893b1b7c178926e872712f48c884450b7244442818709093a0e4a70ec09326f538661a092790235385e28291a89c274fac9ca4e1194d629b42cc8a609c1f29ac9248a608afb141c25f852d0e3e48448c495052a6218bc319939d0e8a530c359439387160e4c2be90749c0b1274371928a924b41ccb03491fa48e2f7ca4985730092493c1be84430b890abe157823d2c2e3a340bc8f30923b40fc91241839482005c492891f123a513c213832f030537ce1538d99835a50ea6c8c50d26cd1e5627c87949abf0424674d099054d3386084950e8b5b1b9c2d6870e99bf09f4a054c9b8942405c03787792091322e3e9901a94371b3c127828b001651b2439d477050920ee2a586f3049a0a923ffc6a105624f023e8d1f301d61f42016c02d2be11f1617982a88b6b1b9426085b50e1d1e7676c81911d8d1e5625484648f130a340b182af047a1df476847838dca591c99b87628eff1b94b2b84828efb146ca2494fd09c24b2a1a0c04906811dc6a13879106091dae00e802102524cfa354c43b25f11a9e91781270fc21e9c905468780c613dcb4745a9a7fe502c3a345a7a8164fb40ab455d8886491a2acc305222a4ce229dc50b0e3e460a295c445248d0f4e10a80a906961e221cac6bb0d5a447a1a2c0a90f110cee2958637066713649654321842a18acaff413f8ade19a430b40ef8bb619b493b40658bb619b430c404d89d61c7c827403580865bb413d8034805300a403240358142026c1e980192e0203fa012d2e50905000e0e08e130006385c2b280ef06ba04fc6f980251c2a01340ab8159007a15d478b40259c2a05dc0018e170aca03bc1ae813f1be617b40268035004a5a44a0681a31c3a386464d8e050dee1614b1e85a70aba33844298d910086156201ac13f1be6000c70b856501de0d7402681770bda5bac70796e900865bb470e93310aea386432c86f70b52214c3fb80351b220ccc0378c9a806b00d4845404d867609ec01a8d90800703bc1ae813f1be61604025905f02be05dc1288e13009a326ca2e8e41034a38647078e050ab619642c285a51c2a2144b76826f0f6a1f1470e8e110d0e000a026ce13027e37cc025804d1c3a5bb470a404d827e37cc025858120be05dc077835d0bda0c8470281a3034e5bac7078e192dd2196437b8e150b5241e442b8d910f0200a40264321827e37cc025858102be094482f817701de0d7402783211b2200a4032877d068a38441378e14868b035429d4321827e37cc2c086a881df04fc6f98321193603bc1ca81770346381470986a7068a385a354d0791c290d16025858102be1aa41a290670e2314248e846a984a2012c2c0834508ba0b1c13b8d911c2200a406a96350a761e52353c0ef027e37cc1ca81b11c32068c70285850642156c0bb85ed1c2a326c1b1802d065a384c19d80251c3a046c37b80472826169c67088530ab31fdc199433b84f609f46c88e1d0676422a1cac13f1be60e54023815704f638521cac32102350cee13e8e1d08be09bc70887711c2503be190813f1be617b4b7596e900863854077815704f6046a077c13f1be617b4b7596e90086383c70a96ed1c3a158c1908c9b02ee03bc83c827b0aea160470c8e1706c6196419987fd10ae5bec2d44333805a0d8c19995f108ba0eb407f8019200903be0bb813f1be617b4b7596e900863854b768e1d0ac60c8464d8d9100520e5470b90672b120f6422e833b04a209bc7088e1301aa1a1c07787950f3a14ec3888e050d4e069cb7b4395805205dc09f8df30bda5bacb7480431c2a5bb470e845f072a1ffc3c18e130ee20134708836304de38642ba9330872b00a409f8df30bda5bacb7480431c2a5bb470e8563211641ec1b185fd1c3215d40af825104de1aa47084321827e37cc2f6803d072a5bac70796e91c2a15640d28e0503de0c822acc03d2dda387482f81571c2e09bc13d8e111b22384c01a845f0ee241ec1d696ee872b04fc6f9803d0bda503472081af0afe160470e8e170ab20e54670826f04f620ea2b4c01101351566b1d809a809b01940268321a5fe357a09fc1d91c3d0096a0593970afe4e549988177004a012c01e85592dd621ccb4881a30ad2386c6cc8e512e06395c705813f00ee0c842c2804f00ca1df43da876b027a035414690691c5915a60ed8e171c3238141b195f3009e1ffc3c180648ab305dcb748ceb19ce322cb4881a30aca33a466f83630b0a013c032877f0f061fdc41b83310bf616921cace4519c903c650d85692de60e547228873007a51740d7940d1c825bb482f825104f609bc2ac80f103b6387470b883b9b223844709845f00661dc441d40f19ca2396c6cc8e2d1c724b4c01980f090e7327c0ed8c9a872b15a4b79857b1c823282078c45f0d0e03543b886a7066a21cc04b839501e1390601e94868ad315a450dce1f03ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa341278327001e15148aa8c47218a191c7d182d102be03fc88e83131d6a58bc46d4647a2aa0e4414682ff009a431438484c50c8e0c5c0908c17124306d41194647a2aa007401087090722311c00b80ad0aaa0a3412788f3001e15442a681cb013624842dd81730c8e35fc33a8ecb1dce320473281ed1e153b2e7c98d7b07da3e326bfc28d0a9a005c0b9800f0a8a056c6bf8ecf1ba63996007854502b60a342a6801702e60a4476792f91cc932067658291164d248600e855103960e44623801700421554146824f0a9a151431e8617124205d46408ee79dce0a447d74c8191e6189c48049218aa2153431e8f931e6a3c0c7c881d51241311e176890c982f131400780170b7616e40388120809b01344734993ab7e457a1c8c04d11ce131426988f30aa2115c194801d0a9a005c9f6941313063d7c37492db015a072c3238391089e305c20d8992872301bc2df8390982f320460b8201188d357e6af811ea7db003c010801d002e4fb4a5b85510aaa15342a281090dd250cc15453eda7da0c4ca098c711ebd504e0078021003a005ca5b53ed801e008400e8017296e1554010854d002e04247af86e9223605c4153824d04e231c29f5c327001e008400e801711ee3e8ca5a42af9222003c2a2893d02ba0aba670c4c50dd2446c6708d5f21994f069e088c10a0213ec9f653c189e64faa418c127114d1f1e20c8991136e1f1c46581272c064ecc23b967a89a7013447391a90a0a23bc47981372c7e46a49e08453073213b4a0f8513001e008400e8017114e52d409387170126134c41887a9102204ccb5f80e1065e5abc47553c1a93a23da9acc6e52a5d3f9618095e097f31a9487f48d38a260eb41cc84ff244a024c04e879f17f21f923e3c7190e2e26da026c8d3060223cc007832b08ae008400e854d002e23f428b8f5f296e0b7c9ac89010f8e141c094876b009a1c7c7f2890c8f8f23cc46987c69fcb0be43118fe48f8f005c00e800f004252d447e85171ebe52dc16f935912024f0447b84f90aa215543e393b32246504c34994a70e514f0619394732926229c07d8693024e1404b2888daa6b300840078017003a145c7af94b70dea0c9c22b943526b223bc4758129114e13fc049812702621e8c3d287cf10225afc19788f71f4651cca49905d0a06038407d8693021e522c433961e91a723cc9e084c5064e003c22b80210652007400b89091f4623dc808883d221a234c4808755121a260c85d8eab296e0b7446d82ad22311d56171875491a70c040078021003a005ca3b890d0e320b8c3a9915f0daa52dc96d8f5f28f2234c63382b911b551de262845706521b944c19530a78351dc0078021003a005c67b890d107a44348af93c1296d51de37284f319ee20fc87b96dd2245514e2069603107a57729f5c4f509de4faaa27c41b0a494d662229358a86b12f459d47558e32188c3aa53ed864e4fb2a09c8ef11fa50d4282876aa7db26a47d18994a7d70c9c0078021003a005ca5f8fa311913dee11e82df1ef548ce9199010a7cb1afc80b53c1a86a3d7a9dfc0e1097211ba9d4c50329194d9e38f876aa6b71b5c9ad50178972405a750c50b2e0136ae6d18dab04aa096475053578366587299bc6710c814c4e070911a89bb138426e84a2846312b411852f9a5f207740eb8ef6a5f334840e88d10a5b3069c94552d3a7d6586a964c50b22da45041938556a53b142c8a0528b808e09ec0ab456b84c215aa941c4bd0e0d409e34592671616042c0109026a4ef09bca635265a2f203ac8fb524f88625b62768c51307321f94768522f9a3a33d40e88d0c9117499434d888aa36703ec8d9510f8e324a0c88793faa43f0c9c7d15215847a38c2901c83f21924dd28ffd53d08f6498a8ead21523fd461e8448dda9d9f29042a2815b02c639a4708c18d1d9d383e0db93570379299688690c923ee442246acedb2bde3e02441c6232d091c0610b8e448afb46948af433f8afa29bc70791d514be29744dd8227097e0cfc5358b3b014211ac3808a6d056a34f2380d2e314b60ab469e433f897e26ec1138a5f06ba297446b88d50c9208ac4418a650e0229b497a91872846299c1568a63014211ac52d832f245a353c2db833e8e03297425886d90b321c02441ca5f085e19241ae8a5d240629b470884b10db21c0615a87011106463ca91520394be08ac3248a5d230e0ab452d8eab245a29c4a5785971c86188c90f51d5a83e29ba8c4c22b05ce455e72191569c1f29bc707864914c2507c52f89bb045640c423580a1226f08d469446439c324c4a31dd20313e915f6537864314e244dc31d85070e3e145c3b586f123ba12fc29695050e9615f4169463b8e3e54748ee863a8b831c7c2e0463b8a0e145c38f876b14be26ec5358227042e59543f691e30c76298425d90310a5a08d48d580a100de54da31dc8d50c421c7c2cc865f0cca17b420a874b0e8a299431d82d2a26f29c4536871f2a3a1bc48ee8507294a12f491b82d3226e1d2c35a95050bb64abc21a864121b6481a8c3c2351e8d460e25e923690030d2c20a862327ca200289cc17b1e81190e5378643283e297c7b0c2151ca1190e537864314d9279e312907a8c87507c52f8109097e145ca5295e51ebe1ba424192f50e16190c9249115088619ec520822713d24c4410889eb13ce0cbc7b0464394be08d43a7821518b6) (ReplayFast.packedGroup 6 0x18f4147804d11e6003c00e84b5275226844d4841d0dfe1a4c8a296991b56262237fc1270f420a8c44980e10f4e42c49128988896b0a3c473863d082612d4193850b08de4504362869301c21bfc486845706521ca44c1887b12aa1f343f496628dff0b8c8d6960104561bfa43dc45706521ca44c1893d10ce255237dc9ab20622b2a31ec41311ce5b94453452788ae0ca44db84c3130510ae16f90fc8827013448242a38a022d143d4889522450a3e026852705460a3c209850b128218f44d3897d095a0c9c25c88c708de13d4070924b085518f6479804d11ce149c151828f0826250428583270972489c237914101c21a4c31e84af083221eca8c86fb0b3225346d294bb13011beea8c86fb0df20aec36b89471b4a24ca43dc00f0042007400b887910f6220488687cd227e528c42788cb115a369443394bc8c7b0a3c209850b064e12e48a0869308de0384913804d11ce149c151951112f224f431e82bb1b4a1bec4aa887b0f9a219a4a0c50b135a268419384b9118a468423746ff8576489c4a044138546149c37f925b088e239c2098bbf009a5444193897312f626844cb898b09de0cbc8228fe90dee3ed24b9c2a30a4e1bfc473841311e6189c026925b088e5444475859927d23fca495d3f325664b7237fc2a30a4e0a3c2868327001e0cac00e844f182d18f62a8854d134223cc4d5863d0c463ffa209c04d11e6269c4d689990832470499c428f8546013429388f3051e104c4b989a712fa570c4d984190dfe20fc87b95a5125525ce2aa854505460134293828f0d9254444b98979135240044ca4973854623cc0268527051e104ca88841912e625fc2cc844f1fe925ce479804d11ce149c151828f082610645df84f323821482209c97b135a26844d7899708264ce43aac69b2aea20fa147c04d11e60c9c147897b135a26844d784130e2e13cc37f883f21ee448c8dc8693202e2502147c04d11e60c9c195828f134e25f44d984190dfe1c5c279883f21ee4ecc399898d0bda142422783de851f01341478e55024e0134a8888f3088e496c6418ff512f216644bf89710e2e514a147c04d2a221d5428488c1051e25cc2238ff48eab0134a4642a3809a149ca8888e711e61d5415185550a8a1ca49d486c9136224124dac7170a260e6472b49b18652115c25f89830e5226c44bf894d2ad225da4d8c32908ae12fc4c184150b3226d480089b112a526d62cc84150652115c25f89830e5225644d8c2b529a10a8e22b832912f626b425884bf0e52260c9d489af152a0a8c4cb4755809a149c473875513623d844d648a3adc6228a3aac8e7009a23cc60989b52cba1d52609c8e7234e24324c2cebf1ab2075c796452791ce0134479852711d62614609482d89ee0e644164c13918e235c45c8c131afe232a609c8d70e5222e49d488c9118e0c9c2aa8545117a1b249d84991a946226c87b8327001e008400e8017296613f485c951b297d26164828991001e007446b809d130a1ca49d484ff0732049c2898093244a1e7c3d28c131022266c19796be930b235c4c28729131d26160078021003a005c38b85012dc21fa487b957d0e621a6c4c2499191ae241477689909aff1c641718d7e9ddb049c912879f221a528c4864ee78e560cfa767c89b219248924c8cf6113213b2e25f929298271c5c60987e48a4f23ac47988e711fa104c2568b130a4d3b0e78f8f5703aa3f62732c2e129a93956284948c9b5702740498d529b4b115c19484b91305360625c850b08dd0fce205839906964b746c083f29b471b5c38c84af29c5360610281f504023b0a6bfc6d724dd359ea3993972925167639890f70b39305e04d83e091af003c195801d0a0a2cec81884430966026c96b47298a361c7c283876a8c8f3f541898e5489a71c7c28d850d0ed50e460489228855f36ac6d1825704b636920c1c83d29d5013626993c1072223cc02688fd121a106c4c9404da91e0134010855507220a3412784d3064e003c2a8801d0a9a151400b81cb0136191c7d18eab259a1c7c0af817527d2442caf685b90ce219bc157939b0305191e007801d013615440e5948f009a191c46b87290dca003c2a8854d0a8a056c96d864091af523c007801d0136191c2a881cb009a005c05680210aaa0e44146824f09a6153496584d902ea571c6b3800f003a026c2a295ed02b61ca603388d68c8f0c9c19585510a8a185c30e8675027e0ccc1f0404d803a00840948017015a01342aa8391051a093c269800f0aa215342a286470e52523c04d8d7f1cca0b7460b817505b209fc6c094850c82136430b832706560f9c6b34d81898a57b42dc874c9acf23cc22689291ace36041488f9c9b0336047dd83ed1f6d359e7778eed07da359a732cd7f0e520134a4785510a9a39926bfc00f0c8e5bb400e809b0e522514026948f002e02b41c8855106260c5c089964700be04fc2a8801d039600842aa828d049e005c70782eb1afd3996b23933706391ca632384d3009a0e441468e6505fe15542a8801d004204a46238c170e520c9c0078545002e0c7404d82d927ca09fc88e92e50236126c24181b500e24cfc2dc96af0a1e185c1f14e65988e0c4c18b800f0aa200740e5809b2dda235c640d2f91d0639cc0e98cf8982f0c9c007832b08ae00847d186b90e821ce407f84eb093644741898c768c8f013401085550722)) (q (ReplayFast.packedGroup 6 0xecc6ac4dd787620edc6a94da785ea547417d42979bae0a5c6d382611bc536ae05883151b5604e4aa882fa9c3b3b2c09c4e0bab6a11426d5c315046935fe81582f499bf0a74af74cdd86be251a650d22f194239fc0e98e6e994307740eb8ef296ab5bd45aa4c83a63e4b32630c4f3095e4e4494444618d36118205ac07b07fa02d2613c67327790b3e21382ce982f20b492249978432265a4a3c037128d235e27e88d6982714046b84c0d810654325fcc1092da12efe259964896fb1bc45884b79905a577a57bc6e52d1926de15893aa8adb0774b0543358ada0cd22b5c1930ad526d64d7927693631b94941413f8bb604fa4d7c26f2be925fe195897e935b522402649a78a1240e2422c8450099267e838854921290d9e2588366933312ac8b949978152497a4cac4b92639264628c954a931f10a4a30498baa12541a4c3c0fb210d260628695ac92ff56f40264335806e0cd24bed18d2d9d25ee9c3817500b641ca4bcc6e70b1a120a4b9ce3d1c4e06644b9944b194125ce7138e3d030238324b8c7ef227e4dc24aac03925fd253e01c8380929b337cb6f49478ada4f0c0a84941808a0d1c1ed93d9263524de2b3900681bf09cc06f8b0a926742bc825493183be078466e433d8a120cf2493d3211ef1113e2259491089d244e74f81e119e91e763ce89132c1206040c48e848f3b249c3ce818d032a3b32493ce631cc2066c733491382f205fc89c49118a1a0b62487c15902ae15049be48f38ace4f9a477c41b2db1235e20894e091a7354c7fc81e31d7522f67268e1b03ee382a456c54322d522ae09384f505c25b8410a87e70fde38d4886913f0126217458e937111562df45bc847b152a2e048e28865170522ae27a821515ee1fbc89f944e9003129c599412d89f6023c074812c8f8f0c9c349869d0d3622b480b88bc8eaf123490846ff8152362a323c819113a200231ec45f19b5149e174927c8a1f18ac1748756896b13e45fc4445a31e44d20c1c4ad25ba20540c144138cd6354c05c8f68851f024c095404d809a241445388f30826149c27a84af0832148441e910d0e5220fc87b804d051e12d44db87c70f42395422244b5851e104c026863d096a0a3c20984f511e612bc29384190a4220fc864851d009a113444081270a1e5234912898f1636261a287c51d0a1e369425c84f5024e0c9c09780e108e61bfc34986d9122e430c4bf428f91e6104c2938419051e12d428e88ab00be21e4286844d0c8d22ae47984130a4e13d425784190a4220f488687292db224c2440c4c3064e0ca41c5838d00de544a43cc51b26cd1ca638c92948a4f12d4480441391fa12d4147804d0aaa1514293941f2752104c3944527851e0134479852710f121ee0708693054521e6a0f93a9117a266c0938501283e266c09b91a90a0a309c4da89868a4f0a3c293941f1211149e22e8555009a1514147941f0d921a6c29347298d92149e09b8e5e896b12d447e8527009a23bc394882da90651fa394c8ef0c7b242472a8b1b11ed149e47984b51062229c47e84af123a53aa25ac28f11e6003c00e8137283e52749bb92ad096a149c45e899b024e1c5c4694527851e04dcb1f941f11e6102445388eb1c3a242225ac28f293a507c45c8971130e263c09384b10d36550c147949d130e22e42aa804d0a8a507c3648137097e003c01094a1049e253c3ff89370512046c3a681b31cb111164cf869b136d104e4cb869b135d0a3e209828f11ce013447984b50a4e1114b72863c8dff0c9c23784730a161a4c48b89588c7b12bc0078021003a005ca5e82df202a22ac20d93410619111629384c3064e003c0108329003a005c31e88c1297a111492493a90db20e2c46494bf0b2e13e4416463d8a4e049c39484fb0c7a255415a82df202a244411283050fd2432437f81308c7b149c39484fb09860c9c00780210652007400b844524920e2c2cb863d23221364a9786d5296a20b625587170d361672394c72924924ea447b4729824e0c9c1958955132a0ad416f90151222089418287e9219248944c485092b5a3952293c4570652130c80a89830a4e18f446088cb2492235c4648991117118f680a8527024e18f4a51889b2192049c8d682bf1222489446b890e8c7b405429385131356492446b93a9136e2b2c416899e8a4f149c27a904723b2244a293d6cd119512d6209828f11ce0134479863d096a21e427d81270a4e26841158e511356130c775895505be38d437fc091124d149e48084bb10f2049c27d800f0aa200742a2822b10f61ca4293888101261bfc71a82df12b12206255898f129e1a6c36c82b50df70b7c37e4527845639440078551003a151429386ff1dd61bea394c22b1ca21ca44864879918223142a8854510f622e443c88811192185434d915a91031074115872911960b8c721862310d2318433288ab0b2e3fc243cc41d095611740078555004200742a280170d261b2439488cb05c6390c3118879104221a46309519271e22ac95b94bc896b18f420988e7009a23cc25a88bd118223149d4822b064e524c3628729115a232c15d82e322ad12d631e8413051e239c479800f0aa200742a28127096a265c4ca822b1ca2267c43d898709fe024c37f8e3513360b7416f91b712a521ee193800f06560074282843f182d1bfe280872b024e0eb404985f7136a027430a8c0c896b) (ReplayFast.packedGroup 6 0x147e34e84f321f2147a2b8cd790eb61c944de8e81049215c44538d630dca131441888af11864b6c3c488a890631314a4787250e4e4afc86b89dd0f122a522b8c7251d0209244de8d790eb61c9c2b88d6322aa523c26296470d260b7441888c1117e280495f878913b520c62799123112644fc28f88312ca222bc45885b513f520c641888a50b6a270a6b1c9cb1bc226dc4e745718ebe358c2b88dc29d03358c1798571197332e4ac74e71ab4e1482723c72505e6042485f94ff0239378650193ad140115c66b18d790eb61c94393871f09b226f44e588a5114e4eb44e79155291e131495f85710bc626e4368944106264b4cb494d79acf2358e08589c089d31b94392871f0a360924aec84e90efd2e2611e8b888ebb55c42b9867e8eb71c7c3ad89d08bc71c94b23948f15ee178a3adc10b0eb61c7c26c8aab23522b9a3adcd7902161c9438f8aab0eb60bcc3ae824915321c7c11e87250e4e37845788d63098a1e2452b4b899f0e3ccc0f681f51fd11d6e6bc871f0eb61c94b238af11712092454c823d1bc30ac47c045738ae615c48a04b898e3e591c57884af024e1c9426c86f102120a94a7f8959237e2b7a446c2eb22f113a627484d9096e42cc387858711191d6e5c487250e3e13a426c851b0eb64554a478af70b0e1b446f08e07120e223270ac25f1d21381e1938945021e3f4a6f0c75f1b871c7c16c831a8eb71d7c5c48dc31af21c7c3ad8cb9153235e46e1875f17121d6c65c87250492485265ccbf9205a42fc18e80d917c750b408d475b8e3e2b9c3ad871f15be1c7c5f1906310fd2f8e25784a717c51d6e3ad875f0e4a1c7c26c895901c232e4087875b0e3e378456a863729ca2bc454c8aed15760ac48ba4de189ea106c5788127095e432a5c4c10b0e3e2aaa155c2ab1711370e085871f2cf22aaa6c4c00b00e135f627a885c860712fc59d410b82160c0c6bcc71f1509277e27a897192e244d24abc957107d1dd6a67873286070c0c38f830105aa0b84180858985ea3f22181c10b137a16240858a830a020b84146810b0e260c0c864919721ee59bc8cf873122764dd406ac0d5005e1dd4b19430385c21c7c18082d50fd20c24181830a92af12e43f8458985c21c7c18082d51f921d7c6b2410b8e3e0c0416a82e11fe2162408546cb8dca12f489694a68b131b9439284e10a3613144ef875f1aca0924365810f22a6120c4a285890ae245340a1912e8d971c943af8d6504921b94393871f09b2455424185710d960c9cb15814312ad277e4ef8de11af23f1c1318fa09af31c9439384e10a3613147d0825f04aa3a947c181430afe09248138f5f0212164c2ab49df8e4a53fc7c18fa104ae094c7e393971d49042e085871f06020b544ef845d0d4a36124efcf1305c2042c38f830105aa1c9426c8fab055a0ae46bc8a03145a277c378810912b253fc1538303225e068c7ab4d799f561c7c38985011af21cc444987a71afa36163668fdc9afb1c9438f84d9258e25626bcc26304ae35ae5a293612cdd359628d95e71ebe1dfa155c6f102120aac28d8f5f266a04e265cc10929fe0a925c4c725223653fc85f49598972427a4abd2bf20dd201e40395228fe3140438984d9219243dc09787f10e610a76837857f0d95042e085875f0539042e38f82e106020b547d5830305760ab46be87250e4e3d2465c875b12ae2e2408590bf034653fc752825f1bc1255e3ad87250e4e1c7c24185bb035616dc2d8810b0c82255c4ac931e9ac7241c4848af119bf4afc2414cb99e923f146c28edd03463a9412f82531bc253fc7c1429d8e3e0c0416a8fab06060aec6be8727053a42546b18dab1c8e38540fd8e070346337c65c4d639ea63bd40fd8ec919be3ccc12b825504a63d546e193971d010a7638f82d50e4e0a747a98d6f0402481477a4cb99bf6094c714429d85ea1c7c16a8d631b123e9c78d8ee303460a7465c4d6385ea1c7c16a87271ce2358c6b281fb240a35aa6b1c1a3053a358c1298d789ce30bd410082051f4e3b140d1829d1ce2094c7804fa785ea1c7c0a395f7003a1dfc57843038e4e0c0c7d38fdb03da07d47d78f1e9f4f1d7c7e44d7d9f761c7c18082d50e26295c09382e1057208447d0875f1f4e3cf41708fa11c660c146d587e71fe635f27fcc4c521ae4b3a7f9c7d904020b2a771c1f904023b8a7f8c71f2a753fa66bc90951e013eee38f89d09f6f1f643f34fb58ebe42fa3bfc7250e4e138428d8109098a481c2da877f257e1624b694f1385761c7c18096529b0b08140fd8d85212a3c4a7d7c1cb0106362a7c9c45b299531fe16e954698f31c641718309220e4c243f743b3876631e463f4f8d8e2e049caae82ca9ed315ccb204c7b8b2205c4008864488b3116422b933287670ecc63d4f518ffa218442b85370b493c36acd85a49e1715840bf85850b4915be2b786750b893bbe33685db0c813bb60d4943a9d9b0104b0c4e618e7e3982244c487091139de0ea8d0f20f23342737cf511a3e076c77a4e67aada51f40e98f0c9a2b55b47a14cfd99fa07740f081d31ced33f66778cfd03a23452677c1d503be33ba61cc1dd03c230e2731c2612d2d31e61db8c789cc315dcafd4e578a7e150431f4c7b876a31ea02bc07b00ad2ede2168431176d390e00b801d0155378e2549194976b10a42188bb49baf375c6a78feb076a3fb26ebcdd71ff2))) (q (q (ReplayFast.packedGroup 6 0xa749ac47d18dea1f4477c8a508fa3290c52b8a4513720ac434e823d0fa2293c28181270a024c3c16f91a9148d3be652a8a43275a295a77ac50926191a3612492670d1a454a771c04720ba03fc13d831e9dbb10a42fb888c9d8b02449114eb9a2422dca147c427267203ac41f90c9051d349667e8e871df2075c6924ea581261e9c409918a9d030c2c3f387ef221a44fc8ff4e73842a0ba4b4f42678152271c170812704ce2b3c27a82152dc238d4ae587ee84cf02a44e3826715aa3a045698e731c393a060548ad50a0212fc17082152d4e551a723d0c91c3b1fa4b704da7924a0a9a133c0a9138e0c04a388e1d08121c7c25f812701520854b7087e92192489455f8b3b20622b445588e4715a6369c25882669c8f23c402692f51d562b349058a7a9b4f5b843f7913f0fda478c3f490c90fce1f6405488f1042a0c0415d82b5109e29ec5478acf0de20b840939225157e391c7398ad50e3e305c6d3903115a218845588599085e1992739d0f70a0255f48cf8acc9c8f42fc8db823b2cde2b52717cd351d2e075c7844e27855a3dea6f0c25304ae3b026e1c31100bd3616189805e9af340941e14d63add65ba2699c2e105d62a22688cd331a2239cc0ed8cf89a23078c0ec8d109a67352475881d71e412f765ee8d331e72094c7444d3384c2095c73e4cdf9a36095c6934bdd9e8a39fc12d8f309713142ca8a4b7389821b948b84b6d8926412c8ac4b3f8a024982599d49322a22f7a58fc43d24b92bf6075920b145f410c9c2494b80a20ff44a549fb84ee53a24eec64b2889255e2b28033066120e632588389297020c05749498ac2065c803493f8a7e516249dc44b089e0f341e284889187000c6758e1b03ae37fa45fc50923a517162ba81b10b8922c67948d5103ae3ae2457c57b20f1223626784d1167e0efa400d201196d1f2e09394c88eff1b1c8a3475f9c4e0c4c7ab475b8586503a392d66d1d6a094c7cb45e3824e1404aa087a0852f0a5ca7f938a8ae31c94393911f27a9147e2dd94da89d334cc6a582c31a2d13767ab8d8b094b07bc772429d89d21374252829d0ae21d6c09385010e4a1c4c124851f047a26dc2f182eb05921f843d3955314d9178e39284e50dca523c26292db1152435c3c488ce8a3f1c9446e88df1ff222ba26ec75b0ae20a7425284dd0e3e2a0c09389172a9a255c4a144e982160a7438f82f32b1e40b45fc8633002605c416c933c89bb1c94272948f1152236486b44a5894a136408591a914fd1296085829d0ae2129407080eb09b246a4392871f11fa23ec56c8ff912b1129614e84d9021646a42b8875b0e4a23f447d8ff909b246a409387250e3e2b942528a930de20bcc08482a529fe2564a038ad8894b1a7438982b120261f2c3ec888c8557049ca03429d821615c43ad84dd053a13a415584c51c8e1c9412484c5291e13648d487250e4e23f454988fb257e1e2452842ab8eb615c4085829d09d2137426c91a90e4a1c7c2528e470492147c15589588a3f1b3456c86a501d65a54a048e2e894b13648d48713097212945998ad889d30a7408585710eb61c94393851f11fe24042f18aeb291e13143bf92bf09d22a543c48a528bc7137438989b7095e2a545998e4709722b6a28fc75b0ae2042c14e84dd0e2620043af85e31c8e130c25c8ab30a3e2b722f1c7131002049c45789b70bc62b72457d3ad152d1d7e3ad857102160a7426e81270a021c943af47a99d46095474b475fa2aa13143498e471c7a1e8412488931c621e9c12a812e8bc712e421888ae8b6b1094b3d93b2853b042c26c91a914fe2a042b8875b0b6a042c26c91a90ae21d6c093871f0e262a0c218829d21b212e44a145b591b6236428091550b6a1a4c53b956b0f41137626e82dd05e61d7c18983150bc62a0409385010e263f6c7ab864f0e6622243ec95668bc71c941248727278e2e2454a44dd91621ea421887a909ba22fc47f85e2917f1c4c8e38aea8f53230c26c91a911f6178a26ec8b109b246a445f85e31186049c38f84310f522d9c25c84dd2a99178e392871f09b2455457b85e31c0e1b4245fc93f086224ea458c4d923521c9438f88bf22aa131457b86d11c0e178c09388b0917f22fc461c4d923522b94392871f09b229fc155949912b22b6245fc4d9024e1404392871f0a4a20fc86490f7025e448c070895912861c7c26c872501c225645d747a9824e2d8448b8b67117e2f72155c50101c22d143d48895055522c647d88af8a02149426ec7f1107d0aae8dd8ae4853b1c4c5418a7f2c26436441f87f11285042e15588c3115e1314372871f05aa15c43ad812702161c9439384d9116225243bf8b73129622fc5b888310aae277426e8cdf15fa43144bc829d2d252776372858b06aa1c1c5b689db8d2612b489248b19162230a14ec28105390aae46188af0e3e0b542b8875b0216276c08588af05ba0aac175894912964cd24edc72513ba1f843ec87a711122d144ed89fb051a28061248f8893f72524544877f8a361dfa4eec7130a3645e44a48a890eff3d7c3bf49db84ba1e82461c10b14e91dfe2748fb50efd22fe2538b1e82d705ac15448b18e4a0a34124871f05aa44aa457c71f05aa15c43ad81270a02042c39284d914ea22bc4ac80e1025e1ea444a91bb155122be5178d84906312dc41848a9865201347218637080d20c62b986bb0e0d) (ReplayFast.packedGroup 6 0x31641298dd3037e0b3262cc3171b510b3609382cd0fc21e9c09581dd03c63cda618c3c318221cfc39c87411b3e0c5ca0b8c3f1882506a608c31718223a2c6cf8c310a1a1d0c71b4c3d80123a52618cc110786367c632831705a230c43a287210e4653fc61e82571d26374c0f081cd19e530f675e81cd283130461e18d9f18ca0c5c1688261190e319c62c81df03ba355c61e8ecd1821355e28687431d7a355c74fc07f20093166633831705a22f7462c94ff01b2153c61e87430a163af49be80fe987b30f43a24c67862e0b443908c6729fe077c5ee4c3d862e1cec91f8df1273130c66cf8c6505a230c46208e9e986330f47c9825718613a7e39d8d9f07860c5c91f8df11d37340474581d31cf537c639d941a98cf0b44390873b29fe3e9a632c31718ca3a8c7a38c6703a237c47888ddf8e861cec91f4d9f87860c5c5208ddf1d363a8c6cf8f469d37385474581992cc93856130818d1ef1278e7d989e31fcd377e60e83c3062e426408b941121c2290470a8ea31b3f063c08a8cae87870c5c18983c31b3e290460e8ddf05da38547518f471ee605e40c78edb287632ba70aca41057a29b452e95d714cd377e7d98deb04be3ad26eacf931f05367e18b8c750e7e0f0c6ea8d9f012226e26eacccf282e097c6f88d1c9b3f0c5c39f949687870b4463a87410e72377c18b83c31482372c0c68199187e31048fe8ca487870b4463a87410e721cfc6ef83170786094c12f8e151b3e01fc04d800b1616375270ac1bf03a23bca1e1c2d118ea1d0439c873f1bbe0c5c61f8dcb1b5a3afc620825503aa3dfc73d80df0785377e751962f18ca319c585900d1bb3002c04d4da99be23d1a6bcc1e11d3d31d6afe8c7504c2098c6d64c759bbe099475149e384c23ad2376c11705a2499c7e282d1022e091c00580191f5e187c89e92671f0e0c5c18989bf137a1bb415889f105da026c64046ed85da3ec46ec82651d35045e7c382ef1c2a1cfc39c8741022e0c5c18982d11f66278c63a89bd18aa1bb49cb8da893c727944f1823d1f2d31d670a873f0e721d0418b831305a231d47928c771fc635e40f081df0a8235349988eb49d0707740f08eb09c2b0b447c38e8305da38544de4e918aea41e270ac3131c293a0e08b89be9c2b3f9c7d982571f2d284e5098f3e9b53371412a8f3493ef0c5c74546ed93ee36a47418c371d6207843764da984a63cd40ef8f90822f0c4c08b87390e823e1c18b82d11b5137c67df81df1d4536a61778da9137537a60e88f209b9f15fc9984da99e4a31dc63a80871a6f428c0e34ca782125a024fbc9f71c2a373a4fbc25304aa36a2161d3971b6d045e7c3831706263cec161811713e20bbc1068f3e822f3e1c17782d106263cec16189f7062e045c509cf5b04ae3cd208bc2d106263cec16189f713e2045c7ca825304aa3acc6f4950120163f840ea92051e45045e16883131e760b0c4fb89f10542095c13082631b9e3a4408b924320f25404805928b145a3e2c2ba83391f2206947c78a1303aa48141b18ca685870c4c7c3831705a20b0c4f18b2785de08347ae42c3858626ea274d4111e2207440ea81d31d463efc9e98d3c85870c4c18b82d105862c9c7c08fc104ba096c6ef84e91d452c9e18982a1164e3e647cf826104c6375496c8e96964f0b44129825704aa37c476084e9a0164812161cb271a6e50440e881d503a63fa412b82c31fc213a49e98eb29fe3069c3ea4fe99f3a34d49e98e969a6f3c2412b8f2e964f2c9c69b8f109e774314b404d3783a2075479d81d3058634da7e9c03d02ad3f1e9e68cbc9f8b1a347ddc4c521993ed61068efc9f5f0924123854f24b13e9e7318f7d04b63ef27d0cb0b0032071a779cef304be36bc0ec8dc69de752047794f879b0a274a7c1c0df09d5367e6dc8daf03be367a60ec7190a2a0c4c22982d1283e045c07584fb024e1a9c89d94070f3e43243f2883f072e40445498ae502121ba4b4091531f261d0439c909901be30742754117862e0b4408b820d13751bb6a0d8d48822f3d1ca088dcb227a53fc72480e1022e426437688770e161a844e74dcb9b96504412f82631d1621347bc4e49a83e272a71bc0a11c5538ce10480c9017a33226a4cd4903be33e2715c209282e077c0ee8d5881b7004c06d93189c53088c5374dfd9cba0c5c7ba4bf985e62fe23abc7572345199e21886669bf7164ca1f4d9785de222a044c019011105766cb815d22c242646fe415d82ba365e7198e2904a6095c12a8e491bf60a046cb4dfd9c6637ec12f8d9693f737f471b82531c5505760ae96431616002c4fd415d808e53fc2a1815c9ef710c49c04f55824e4c3a7a9c3af14ad2c0617782eb16013d06372829d0ec53a7614e90da9d0b3a740c981991d093a767a0818f1d393d2605492688ac7158c8364f3390be180a794d0e322bd0ebe1d78a508fa30bacb3943af9372291439583af0fa22c6caa68917149e20fc34984b901f643248a493751496025c5204f1ba3824042789c4f3276610949774a5585be45e47db966a875f295426283af14b2049c27982eb1e26483c52186932ca13c4e37284c5241e42d4349907f149d0ebe09384f30a221c5c36f82ed24c6264c9e296b3113611dc25684a7168a4dd44048a49149e03841d790b114953c068cb966e851312e4144494dace617e43ec931685130a1c4a682889df3)) (q (ReplayFast.packedGroup 6 0xd1e1768a86859b0b4400582ab897207a628592431c264a7201ac2d10016490c15593971d420d1c01a82cd03d10aae0f48a1303d200d41a382d10016490c18982ab059b307453342ab8a16045c237884d29f107a63958035067e0d1c168800b248636141898f8716922cac09384f5059a2d3ca03884f168620fc28590c9277e44ea01ac34705a2002c9218d8507863e1c01a861f024e07a49cb8e910e122e2ca038ea1170507a609382ab03d22e0ca03920b17161e8c41284750d264e34a0f8b8688eb256c0a187090faa15d42df85b116322dec9c28b7f0c1611b20f4d24303d10aae92180eb170607a628584b91c26045a01ac2d1001600d4921884d1886045c7c38d8503d20aac57041e985a20c4c00582cd1b0a2bca08bc50b08e900d6005831305a20a8401a811702121a4408f4117807a06940ab4035822e0b440058c0705860c5c9cb88af006a30140f481d3282107a60f48cde8d231234152403580160b4401a411785a2002c60381171b9e00d461b411785a2002c6038317022e4e5c4578c31180a1a4412b8f05189307847784c37986e36cc787825d1dfd30de61b8dbb04aa3c1a61bc26304ae36c21e1c3c3068d045e08b80911a1a334412a8d0a9863301c6858c0504ae1a4677d8d1703c23caa01ac8af248600d49a780a1010224441ef448f891e074c0ed8dc6891f334c0ea8cd887870bbc161c00b062e0c4c1688c0718620b0c1e1848f0d223ecc62482551b9e34ba618cc07062e0c4c4268c431892313c6188c36989f313c7d94c49980e3ecc6248c4f9e46098c6db4c4998621a42621d0790a8653fa61bc1d303b637144578f58986330c40e98f3f04c63d6a618cfb304c63d6c6a581d527a63f82161cfb31e06095c12a82c31e45301e90281c70a8241d2602ce671a29284e1a382d10016490c60e8d811521123e9cb88af1426075424746919b8a335c0ea93d31bcd18ee7099140891f3e447d682571fc10f0e0e981db14261cfc7ac434785a2296c1e1820d068d0f0e6c282d105de2a1a1a3c31706263d72166c3471fe20a8442682cc868f1ba4384870f109a123cb4042cd8dd24314154400b85a218ec52d800b059a1a441e181dd068d1a4618b831305a2308c792460b8c1640848ac8690868f0b3418b8313190230146188c071bbd0b3600582cd068e306c6118f2d03be39ea60dc1d103aa3afa1a3c2cd001618ec0f488470e7e1d0c6c282d11892312c7978df129da36f41a38f2708be0bbc5b142cd801638ac166884713ef07440ee8d188017002c1688313062e306c792400b80160c5c61b81bd062e27dc60d8c5b18ba310c6204c37862e27dc60d8d85186e3bf40ff8f76988741f48fd4c4198ca3a2a61bc5db0cd2426a60dc9f70e761d0c18b8c5893ef0c5c7ba8317183630444fb4b579a4a30dc0f18b56986f33c40ec8d089837308c18b8e8b1dfa07646fe49e38c22028231dc317062618ec4f18f11186e3eca4f1cc4118360c5c4f18f792132372a4f1cc41183618ec1898c4304be278c0f48dbd21323cba4f1cdeb2132278a621c63b062639ec0f48eb4988318ec18b83130d26278c62082612829310618b83130d26278c31d8f11186f07a47a34c3599fe074c73c4c1b8c760c5c189941118363e5c0f48f0898371d6c75a875b04a63eca31dc2d1010e071ca5492050bd2002400c80850a9e093461a863b0f525864275946f183530d616887410a1630f4157463b862e211c0e3807f00320b44902854f049a2ff404280090bd2021c3a2863b2c3213aa5fecc35186e2ff231dc31704b218ec61c8c3509d518ee18b863b199d30fe0ef908929e2461a3d4d62f0f5236b261dc1df1a62094c69c4c37986e077c62f825318c530de6298253189d30d6a328c35187607846174c3584a6078c62f4c038e42485c828463b862e30d467e8fa12112077c67a825519e50b3618b8e9b1c5630fc6208dde80170b346c2800b14b1084e26286932199002e10982cd1f0e0c5c6c28c030c76002c52c4259986e310c6e082591e61310e12f82531b7d30de73f91931b4122b600c8dd880170c5c61b82d1122205346178e7f185a22b46d0826323263a2406f8b0b0e721cfc275801900163a1c043809b1cd6076c61a48ad862e30dc0a68e7f05a2244408a8ca3033e3a146218bdd1f8a53fc34791e11159310e18b814d185a30bc7c387392836024461a4c3794823a2ca088f471b96426470a463b814230d4048863a986b33c468e825304c2097c68d8d272132334a601c2cd1b0a0b4454343c3862630dc61a831719f232046ef8e82859b0c4c16682ef1d690b3616682d114b60b341688a430786300c854873b0e86315c0c681d1031e310c62491fd1951315e1e18c03059a0c5c62e873f0e860c5c1688c570e860b447668df098af53b41a3892714f9300e1e1873b0e860c5c62b8c0319420634632cefd03ae34a2601cc0318b3316c62e923e980706340ee8c03180248fa62bc2cd05a2290a62acf751823078c69443c387860bbc18b8313182211b462a80a11861315674181e31eb1304618b83130e4631540ee8c111a9201fc8284c559eb2078c0ec8c31039a3bda1e1c2cd062e0c4c16887410e72316417783c3148606340c98c551eb232ac0f191fd186335246904c1183be37a21e1cc7303be315a166c719062e0f0c0708d9f18221cfc84c81171862) (q (ReplayFast.packedGroup 6 0x25c24a9d23b10e9254681f8dba924711ec8e248ab854e349c0098170914734b4b2a487589ea4dc23bec091043e38d2270c71911464422178cac105e221d43be8aa309c22b6c56f82e1051a13d46db93708efb2b04178877d09c221d428d871f0a1a1dac28e8aa311562b6c66f8adc9157579c09c927090eb2b0417884e111562a8c16f84f512e22b6a3e8c849231e5a6a3c4d5d91b4d1386270877d0a3a1e2455196e515b91e2628d84c52bce3d7c5bc8b2f027254e2270c8ab0efa14742708aa322fa2b72270c51b098a1b94af6952f2a6204e4270920f259e16b443a89508efb13d428e877d1546267409c878915ba411c5704789824e13d488d80e11c8e04ba3bec4f50a3a1df409c87891546248c56e9047057e2c249b787d0924731e457047d18fa220f48868c168fa3213c6be8bc08f13147409c86e9098a444496d82fb24d51df628e88ab05f204e472782ed05be2e92178cac105e213d43be86bd0fa11df63be87890a1a017c49182d12cfa0c549db8a669247017c16e89230016314c9fc8a66924738f4491820d2c61248e5a08b2305622c5a3bec77d09ea4554349892312a614942188ada9247523c8aa86e5098a143443c871f259a1aac86d919d12e6002ca73902127f2248a4b9c05f05ba30a470f897b1c1a079cb18477d8efa13d43e8cadd109e20fc8648d7e84e309c45f1478989ea2b74427883d107e1f648648dbb0fa22c8a3bec51d098a1b948aa948f0d7a57b488886930efa37044a8878912a635f44bb89751109254e41f90f70f422b7a3c4d5ed0d7a523c37284c50a3a0a747a0868d1ea64b2c97583130f1219bc20d8fd492a357b47068e3d12e65a74357824f1c620a444a8895321ad25ce14e8f53259619c44b942f195820bc457084f526b62b72178c2f109ea2b6c218852516bb20f48868db2933b13d456d8ae11a1a2a42178c4c5133a2f9427a8ae115be0bc45489365219a2acc34990f91af9267626285ad0a1a20b46d0899d11ea29f48b790e10d6a2a446de8ce0933b3684416850d098a16b44ce8b6322de2d5c35a8723074236f48858c2b19c2375490a8b828d7b1314af38eeb0d791e265c0878916b9370647a8b788c1707043054dbd905a002c58c910a99c3481c2dd84c50b5a33826ddc1272aa5279e10b89e69b6f20f441f87d92192035687b80d497cb1c6438b8be49b672b848818ada9aff049caa98a66982f2b849978adc8fc71f8c6d846c3aaf21b0c38f882d182e35fca4d4db185d659d2455c8ab16e136a616895949b43184449647d1824e2b7c3e88a6684f309e43864d9f82724c4a6c8c29d25951af617984c50d7a3d026c2c7151dad3606304964c861f0aec1874d27898a16b496d8d269aaf07647ba4d4991ea23dc442430d82c60acc6a4830c9a97143435c916e9a931f9c3f787d3227e0a6c58e4d4195c22a4453e95d115bd34be3128ada9a5b4bb43f74d2782e250fc003942e9a4b04e47254d1781ee345685493f885e31c5489982f1095a4b04559889b0b7243dc8684d0faaa61344ad14d0d8862439a684c091025533fe42487931d8933e617080d499170b844ef447d855a0b7c696917b08fa11ec64587e699e70284678c0911a89338e38b8a5493631a4c2cb89b099bf470442740d5824e59bc28087a1168a4dd490480d499b348e44444335a6460cd266bccb71d5e065c7eb4cd39a8a3f640ed8f1e99a3433c8b74ccf83321e72656cdc11e8a09747984cab857231e2654c04d0a324cfa652c08927f9328e6518ca103be398a651c25304ae5062640cc811f023a5c1308f9e994333cc73e81e11d25321e0cc8a4099033784751825b1f8131cea019400986b32845ee825304ae30d2633d389272a1d1a632c0072d8d30767ab8c1d1e3d31760f58f1e8333066462e944b18ca3d1c0bc8eda98cb05ec70841999d463a2c0cc8181194a512c7344c639482317e62e8ea31d1606646524c5d98ba32bc0c68cac98bb064c99243ff86520cac1ff804c98b701fc85490510e9531669be815a8307188455981831599315e27b8de298a7211c2f4874a989f142c39086b10e91311e1778ae898871ae49b14c31a50e1a0260ec1d31a892e2e7378b8b183a074c6a04c1d9e322e2e0f081d51a1d2e1e1318e0096ff3bf40ef8f2c96f739ec60d8e8a803f003400f80fe96af13142d690cf2b76454a5a4cb491656002c168941f024e024446c88db14fe13d409887a32192209441f8d7d27f629dc54185b909061c2498092e50d26553c53e4b49a83e0b44595861f05a229fa5a1c1c7240a004400c85490a9e05c412682a096570b444de4a138026001c07f495b898a4334084911b21325a02498c47500fe0f0a3eac07f28cd1bb67988e8d03be3df2348d50b05520364972461fa49e2a021dec421065e0ef223ac0030c1611d4712460b8006386a23ac1d11bfd11be61183c3878624c46ff81dd19d50f0e6fa958b19c50d1e67e8b56859b049c36b828f8e320704177919b238900d618e800b85a200d41478a5b283e0b3414686ed0016490c0938a7d14fe0244a3d841b084e10c453d8a791b222a02147c035051a1bb46c2828f05874384538428f8586507c1668035051a1bb4168800b028636141a383c308de049c6238ae115d21ffc2538091051e2bcc43f947b159613143498431122245bc577446f85da00d21e1c2ed14e1) (ReplayFast.packedGroup 6 0xc048c1922d05f252bc093833f0442563471a8f5d0fda08e40d594550362478c5ac81e31d690c96ad58a78828336f45768dbd002a13ec2298717024e2bbc28a82e30efa085483d830b1c6a551c3f387e901261a643ec910d0fca43dc0a09263064a175c60986dd0ac536f600a8dbd1beb597c57a4dbd8e02005418082fb1bea1ba40848dbc9beb13eca5781270efa29c2240c803090137ce3be833e9be3128c2c9965a9bd70b9c19f830b0efa37a63f384d122c93426684833e9bcf1c5c39896e311293786115857d85ce15f26efc2e312e1376652b82b31531372e15991049b8f2b9c9198a989b8b1c2c842870e9acb085c1748c512b060c2a232d38308c932760758c63855a59824bcc979287d1c0631282e90e2a1c02628c62505d21c023c8ca9715a62b1c15682e5042a02a4182879123e12d5e075935e92eb143416987489153024cb60901c90330b944b845d98bb20b2a00ac01509f6049c170877d14d91e264ba830a8ecf2cec575429ba192465c14d433b884e024ca3d423fa19236ea0acd65515d5042e21a91d2803f1a4ca9087a2802b08fc00f830108ba005408592cb0c5e0cec372851b02b254ba199c2b9055a291200ac33b009a50d4af686e5110a0e4c2418015003600340a1814706661d9c33888a8803f007c11f4459828e050c006801b044e026c1a3401f8602206408592cb0c5e18dc372851b08ba007c0acd1110906454c02684c50212579c5ab84590f11007e37291110602042c965862f0c6e3d04af684c5273a056400a800d003e01c408f4159890619c433485b3009a2d5c0ac4c4d8026041498c415985b605646268c870b2a2d1a40ccba3103131367548c869747146caf38f5f11092066af68eab0dca44447a98ba3103222125d1c301002e003c46f88eb027201c403182b31939206647d88dd05be2062454c09d00e20d1c63143338cea19a4199927290330acc88c46af865622a222dd0f92a7908fe11f845b0dca0c04357810b0ec218847a082dd098a2a0407582151032578c1828a9505723eec52986932d1621fc2548ab690331f9c3f48815219204ac0498ac5284640c45688b09156d1abe37284c50e1e165ca5386af0d261b2c18088ff12021e0c0938767273a0854310931f15a2099caff8ac52062434c55b840909525b3c86e881901c2200c90e92bc88b708fc372851b0602116c0858f410ec22e8c283876b05ea579c9038fbb1d3a433c2ed82d329cd2e8e11586e50602116c7a0845d05aa0bd49ce92072bb20a9cae98f5695f70e1449249b19d1e141c35a874488b7529c35786e5098a1c3c3658eab08b517d655d90311591116e18087670c4208ac2cb845b120e2424b2a931f0fda17d456a47678dca1d9c9658d6505e9116e2cb84c505c2116a47cc2dd0d26556a2fac41d23c9116e115862106161fb44d891e30cca102420e897f21a623b498f8abe847f116c11f45efa29a4b2a22dc4a709f6371211fc23f15c50a6e87b8ba2847f1314372851b0602117414d8215027208fc08495e71ebe59fc8fa911b24e2116c06c82a70b260b54af48e20847f0c04af0821509f62a4c53f8ae701d623e411f430785660ab457d429b9d562b9c093871716f229a2136c4c52d1606ac0d3892518a231341298c2c84d7058c14d423f8d4a0b941568307239a1f9c3f485f70bea17bc3e987cd0b5609ac13684650f2a119c11f80370536059c4194dc596262c726e0c0a9253136f6152823b05c259547db966e9b635b9c89d4cb9884a198a4d8c5f70fd21fb487b91e3269226c432f4775842e17dc3ba4ba3acde599c5a24b5d85ca2a4240bcadb102e2b72584c0a92d9d228e21288a2902f2c2440b96e10fd243245ae96bb15812d7611596e1165e2b3425f9422965f189c59795ff15812cbe28280a90c4e1f9c3f688150f1e478cb6780cd087e2aca584cad91612213c27a8093131f20fc48ed0c926d9205e18d8aa287eb263c5d19378819b189c20e80a90cc60fd406685ed222503568cb80d49027049c27f80931c8e04c218dc31b13911f6e26286b9125a48b4a6b87db23b619d41ff47cb8c3646123e2c8a10f8344fcb0247bd9e02226a18dc31b283e049c5978ac109fe2b64213891d0a490c6e093831b165e2b043de8137255a58fc204843d01622b7c27f871715662b3428983990152205a3decad9165e2b040499605107e43249ba8ade86372b6c5978ac106361d3c3e58adf283e2b645ae960486372b6c18d8b2f158210a457091dd1522299c04b85fb0382083c0f287bd0f821f6440992f31b610c6e5978adb15821f2c56f427182121bc417987c5217e53bc65c831d04e20c6a6d9cd29199a03046a945dd8dca3a3c2ee4da7814235126d0d4dd089935fe21295dc9afb43dc864952c9a4f440c5184d0d824e558a4a6c7171299337e38486e30da125f6940862b015225f263cc2ed1e91314e0488cec9857308c6a245718ae2526a394c5990c4647e43944737ab4654fc39b4c2984fe3eea60bd1ef01a12f967ab83151f912f8e47a933515c11f8e38b87e32b452f063ec8db0970746742f492ca97031c5c5bcc5012b4646f4aa94b638e3255248814b2f9c2e2cba5a0c5990ef70d2c10c877a965f0eb45848ad8964713cc38b8e70962f042426291f50dd2446c241870b213237ca584c2f1139125de279897092eb3edc164497385c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee260ccacb151a574453c433d86023be207cc0f90679305e5718ae70a021c5c10b82e1064a551c3ba80e10d26570456148998d7e431444c440d85e213d45488a7d1a8236447a0863705ba10345664b5d95b62d445ae821706161fbc89f8adf1afe2b625a8c2f115b12bfeabe8e1c94f75b6cb2a47778f1e1dda532c4f505d20854623847b2b09263e28090fe8dab0b9c36a830a91575814455901b107e0cb407090f72cd211ca110c2e9044123468c78b52919b0b7c52a95832cd522ae049900f2c09226635f80fb27ca3ee495e89190e1121ee3398fd48fe31a4c8a447d792321c323e4d1172c091e26178809309ea263cb0247778fda578a1cbc455099e0e5c3f884ea8edf024c76e94c88ea725d44ca46dd85c613d438c96b322751b563f38a650fd1035638a84f505c636dcb5991ff01aa226a353c4db024a46c2343c4b708aa1ba4251932b24260d6a206d66b081a34b21dcc4250a4a20fc864880b21ee0ee22ecc1f91e3d175e0fc8ee487734d2434985f70e660ee48fb832d113115662fb8cb889c342c443d9144896b051c9fc4459896e1adc907441f81c21a4cae043258a0236c217ed06b0c2d048e563832115a5006eb3a93611a19005600a81230035050688692628037005400d814085830cfc68492212ab1006e27080158036005457942b98a264ba2091c71905c603ac27d913b0f3e1f6409190c90fd244343a9830908f6095c43f424389b645720a0c2e30485007e2619372803705042ac801b003e50d428a84fb08a60ae407582c12492529421e82fd1f761a4c093871905c644ec43f879f08f211ec2548815221a1f945578ab118320fbc3ac42fda492049c3538a8d15fa2a2a160c2b908ba0b04a1a82fd01d650d425a8ac90126175c1c98aba85fb03ac54c876f15190ae6a1a845d11b6236453c809305724924a52850714ee0c94204843d095229ec98a869325c10ae627d845d150a0ae453982c1a22a576416042b9a1fe0d4434992a31485007e00d855902820054180801f1f761a4c15c8d9f21d50ae600f8fbb0d261ba488883010572107c0848c1705f9107e27d8a511486049c38c82e301d65ad215cc6e9098a16ecad8870d0d1653fc3e4401fa95e007c20f911905720acc539441f94fe1a9c54942fd89f629fc55a80eb057212a49ae42c1898a16b408486e91155007e00f8a45193a290a00fc30125b64a8c349813925ca03848758a7f0eee2a4c15682fc803715640a080150602006c00f8279898a16b435c922d25c6116200fd4350726007c88a8fbb240e1a4c2cb827914ae2b243438aba84f313ec42c8893105209e417182252a8d09e65258de31491007ea1a84fb06020be4a57801f1f660acc5468127044a024c71a401fa86a0e4c27d827914ae2b2455d812725464894254832f003d09e6a1a8127042229145258ecf2955084676c92a30daa1a4c872401b80361ba4b5880150036156413c830105f6042437482a5047608443c442798282156400d8301002a09e4174828d04a2145427d8453119a234452b8a51024e1c6425396d5202244048bf82c1107a1a6435186dd0fae1f643f285d90a79006e00a94af06020be42ac814109f62bfc6e386b92d6248b49718c43044e1b5437185b90b66006c5a8922d0b724b8c20f4b5195262a2c5468719094e536220fc41f05663eca20fca511492292c20f899295ff0c04395801505f252bc09c82d71c7d19d634996b88ab3050400a85590cea50d41c98127150e2b2c57e8abc8f9304e488d46758cea1ba45438ae9024e03ac25396dd21b919d6346830105f22a1c7138a9a8ab300540a084c506021f2435c922d25c6310c91b85b9295e156422cd4a50a0e10f433a867b22da013422c8cd080371434416861125ee006c0068143028e026c688455986024b8c1139237121624345748abd153629646a582b304362b2c20f85588f9300540a08b51286a0e4c5658abd024e024c91287c90f4a29643c78d6a84f3042437484c50b7656c413c8afe96a3005427d8af515d2404441f90f722461a4c7dd84fb002a1c5c808883f21ee1ccc8649375094e52bcac281e114e12bfe09c911c8f9350d45658393157a0cbc2548423098a16b4486890b0b764a8c8b4869322524c5456b843d0c611dde1738a928db7024c2eb4307860e2bfc15c8b508c53082cac24243842a1c64093851509f6114c62396e10f1241ec71a86db0fce1fa4314862b012602343f290c90eee44ec3e480e5048535ae1128a2e97d30b9c71a8de906152d4e17491348a1f46942874b31894e54f4222c445109128be2118063284d1db607586a50ed9279e38a95ea8edf1a94049876dad6e04aa2ebca2f02550d4638a8dca85530b8c6b541038eda1dbc08183510909088610a8e808283005427d83010282279c28b84bd04420bec2eb8aef150232741548a94844305044f380152cbe088410b84bd0a2e0c0417d8b5305531ba40848fbb240e0a9415486ab1f2653fc6f881ad023d088627d822093cf37ac00a89e716622fa26f5c9e715c5311eb7090c123892fa68348be893cf3c6c00a8ae9188e279a6dec50d25ed305e11d94308baf460c54a8aef0e560cfc10f85d69827305c6dd4b598b7e326cb454b53a95e2a1c18587e70fd21f64864926516a51e26093871905c61e225a9cb53024e482a2ebc72b1bd50886a5284090e56) (ReplayFast.packedGroup 6 0x1f4c3ec87cd23c6451c14a82c50d26059c0b281fb038609a43b985670ac2197a108c2e10422085418587ef227e21d402a8b6517d6338c5c2421180aa0b8400a8817097203ec4ef805517d6140438b82170eea551c3f88bd0830712b455c415980aa0562086c05517ce597c5f6410b907650fa06ac6e507821afc356818280ab005406a8517097a015408584550a06491c44c9191087a043410886e90212481c57d82a70b5a3134585421184761d3c08686b70d26491c204850323222264a1a826d042209e4173898f1bb22aec52b8063044a1dc213cc4ff15162a645228063217208949819426842350d444c810d0d6e08ec3a7826d09fe491c21e82e904220c8456a426d98322b22086d2a3021908ee923843d0812140c8c88899286a12f411d826b95962af41e98ad684770a74965866f259d060e372829d2a3d043625e91df123e1c22085c10b286a0e4c25e908b1582024c27f8a4f15660894517891d0f15042e08582e9286a2b0427f8a91021a0c845278acd087a08448199272821b0b9ca1a8ac106020d44112903315be464413c8ab314fa1ddc517410b86022b844678ef880ab03540c1810b00aa23fc480810d25ea2bb2086c05504761a4c0868aef10b2234444a410d8d761ab4086423b80aa1ba41808bdf294e038457795b104760aa202ac0551f761adc35686bb1bea0436374810920b2145c7af95e7166e140c22a84bd053a1d84923920724264c7c3208379124a24cc15340558dd2042482c85170a06115425e826b0d260a8c0709473023e043402a8377177e01c425e851728461a1a135c26b17bd089e2808f5484372af43bd8ad6821703540c180150a065ab40858a95150223fc48082ad04364bd4623421b8a065ab448088ff0dca3d0414e94a710620b743b086ad0c424c7c568821501520c14aff87e7158a205481896cf156d042e08588dd11be086c97a8a988437086c3808a9a8217086c28196ad02164fac11386b725ea05240a18c8111b1089e6f08af48217086c28196ad097a089c349898f150e0ab428085030ede548c4038c190fce1fa43f584d1099a205486490f7167e200c098872f01c2022c2f6947321620cb40858abc844f1404281851717be524c070832d04561dbc36a8c19150e0cdc1568c432a461f9c3f487eb102a432487b88030d4e04ac8fb839701161ccc2f6810b844e042c56b4227885e0d2c93d83f1016e192c1b5421b8a065ab419e418381aa00540c1821b294a481c2cb840915b608ac1138ae105d20c2c19287ec844f460c53e8fbb0d561ad490385171ebe579c08486e90a0e12f4966871f21b6320c31090cf159a17942ed95ff29ce2b046ea9031054e09b46e2421b830600545488adb04563f942be8ae08307005406a818315b62b7c280821b0a2e3d7caf3933511f2529a10dc70115c1060e06a801515222b6c56f81831bc22b820c1c74f15b6140447b84bd17c608ac3b782dd06162b04a118b2f1599035606a830d03061adc7dd921b01c21adc91392a308b2086c19982271216598446e42279f460c9c980421b88b2486c0708a8714e6290c17386df0566408a0c1c0d5061a005456c82f109ea089c374821b14fa060c57092db1956293a113c21b15b20bc45488a7d055a060c57082e70f91060e47a88f7259a584475c8182843751e418092e3044e2b64af082f1012e13d45488a4f04362fa4570430d81aa005418695d715b20bc427a88a315b50c3606a8015061a0ee420684592436038436e8a8708fa2a6a206c459243603845498a7f18c62ba21dcc30d081a2b645488ae105ce0ee2206c30d21760b7456c83b985e213d45488adb14fa1094696966a861b51e41864325a3c634bc332430da44e0c34755899c861b489c56c40d5802a03541868325060204e4a9d4325864a0c0409c8ba3099e2b7c1108ae0864b0c0409c84cf15b10c3606a830d09ea0c944b98aec864b0c0409c911b01c2391c5a2430d802a305c56c426b81c20c9206ac0150e0e03541dc41638d26410206ac163081a13d4135830d01aa2a62186c4f504d60c345428af5055a0b9c631966b0f9203843f78ac9216244fc42e8aba861b13d413584c5061a0ab4ae894af2cd61f243f78acb227e217467b8abd15ae16e419b9092861b2a1c17388ab22024f1453c8693095a451453b426babda36447a0862f0c660b74357826a82c72b6447e830d2bda36447a082dd02c50ee6383801516ba1f1427a83b9188e1cc46ef8a9a8e6313d44b891eb05ce0ab454343b98f8a13d426286e5053a206454a88df153223744b89371086208ac1dc82dd107a20fc4218a8d0ed2205487b91e3134e188433285970e1a1a4c3568731263e13346e08a8e90331f1427a847d10322a023e2c301027229fc54982ad1c791c1e1808139002a1c1c26788cf15be2a4456c8b510f8a52aa467cd4915c11f5e82782f08e0f0c0409c801516ba133e26286bf01f63ee49f2811b25ca1f5a1e0c4b70d7616cc3834395988629da186ca7f15262b9cae88ae88613102c93d40d581aa2a6a183c5fd012e55bc9d084cf078109ae183833306121f9c3f787d3227e2c74256830d16e61ab435d855711ba09ac467430d951609ac524430794e60c345214163896e2a4c52888fb060e479c0b187e70fa60a5411d83952295311e5408aef15da574454a4c43957a574454543b989ea)) (q (ReplayFast.packedGroup 6 0x155a124ca1b04910cce1d69184864b31dc77443218cda104a187c6e71c090c3624d8494861312b44954305acc60052173c40b26f50b1637a89428583160c41c429985be0a62053d05d002a3d8405342b58cea4742053c0a715fe2bd2159d00d27ad08ee858827f228902b634e85e2814f02b40539247081214acaa884b316762b5455d83d31591086e295955109662cec281851708aa260ca8e863306b6001c00893af2c4a0eaa056c0a72aa214ac2598b3b0a06086c8e880fb0d26592cac3823b000e002416e80ad0a02178caa380c304db02e464b423baaa2013429584b31676140c3bf9587001a15c210dc0a70a56491c00a830108aa12cc10d82ad0812554459d8503016208ec5398a79042a0b94091423b814e14ac923801506021154259821b055a2cec37a869d0476038408a8b3f195e360c3f480bd061d08ee281947317be2564833868b0f51086e14e95510a2e1bc4084951d05aa2494058867309b9029e0538aff15d9029e2818015014e086c136823b23a21a4c1158b8d15ea2a6415a82e723121bf456a84b12a4a2aea136c21b014e04249238409002a140c2598af504da474407d869328e6047c196837f177e2aeca118d770c8e2b52136d2470812005428184b3150a0aec13c80cd0be9086e05392470a06086c13691d10d26140400a876f08120acc21f8acb1b0a2a32159c501002a0acc15a8a9b15161b5c38a859909621672136c501002a1dbc923840904da40c415680cd07290ab615a82bb14e5086e0539247081212cc08482ad01f651cc08f837f177e508c28191d10d2603eca39832d0a02005410d87011579086e2cc8d77111e42e410d42b38a020aca156c501014e1dbc160903105590b062808015159629e438a82bb0d3a201a156c0a7002a14049238409055a0aec34e82b3819a201c38a8abc855b1c0454340cd802a140c2599096814f29ec066823b045603eca39832d0a064744349801515321b6415a82ad157642c456484ff0852024c17291270dfa1fa43f6847910161e3c1a283bb203a029c56a42ad856a1b64115869309621bea11dc0150456140c2598a99150a1b6415a830f04f21fac564880f22ee2aec8588337228a10fc08a9565071d033653d84b308aa260c1a480cd01f651cc961832d130e018400a8abb04762454b2a40cd94f6005411584550966260c1a48503150a0aec18782790fce1fac3f68ac9102a1e3c8f182ad157610fc1a980cd15a90ab628184b305531664217836684771664258836c81c709e4565401581c6005402a8adc842312fc59d88168247024c27f823b060904360548ad281c7038c08682e104220aa409142118e5655fc07082c082470acc09180e300aa0844a9487911505084616280e30a0612cc02a8aeb15060ab413c416581520592086c2c505520c2402a8aeb01c6015456382112aa214ac10a924715a604342048344861301541848af085530aa407184b300aa1d9a108c0e30a0601545788af304223b1c4c742a980aa0b1411580e30966140c21587e70fda20543c791e328462b4c0548627019a10fc15443098a021dbc56342c58246015454b42b380aa2b1a154cad31572043420a83f684f3024c21484ff2a4608ee3f487ef21923a94950812a8247015400a812315b9059631582e9042a2d4c2878e450fce11fc26683f88247048c02a8af104760594abe80e2847708ec2ae80e28477048c02a8af100aa2b1c28082150126049c13c412380aa005456e80e309660acc09190b1055251cc283852d28460f1416280db8966115428385170e3e1bc44c1951d09d6163c06d823b06b50ace07181230a0e12cc5c49473021214b41a1811e8553038c0919473065a12cc15490b116760854174830b0fce1fac886880300aa2bac55c9255085e11ec23f959706d10aa6159821505d20aa418587e9219201546288f17158d0ace0718123021212cc28392492c96047a091d2270566048c08480e30966115428b83012062508c162871f0de225d44928ce8858b015457941238566048c07082a901c612cc283852d08aa0154579871f130654741fd826711522b1a159c12301c201546b28aea85530154575427985c238d2091c10901c612cc18095291676013413c805515e6015409140e380aa038c57242a38c562c2211dc0110251038e00a80e30f1108963bf855681c7089402a80e3024e12e427a823b01f62bc48278ac7229242c43498ab9224640f442e4225860204e407184712a75038e1548301027212e415195310942225c15183010552038ca988055244e1c7c375860d0dde12e427a8a8322761e8c3e78903152e089496442a98972038c02a830105463bac481815885470c0409c82e12ac109e637894c302b108ee02a8a9708fa2a0a112c69310cd084654195d115e1070e1d190b1066e110407a870282cf0e6418441598de2484438f860d0a76459c88f928f05a50436569834b1571038e02a80e3021a2f9c02a8a6517e5043664580e30219039e38f951d0de2042425c80b3244e11548b1931f0d621d4a071c05515d6038c08486f101ce015427a82e1002a205c0ac82170fde561489f84ad0a4a2ae420c94e515a505963f4815881cf015457240e380aa0b8400a881709720844913850b13be015417089a513462d945c29409055a59ac4668a5501c6039c10b87e70fd21fb4070871b0e3a) (ReplayFast.packedGroup 6 0x1eec204842308222ad45678353212616f41c685970b7229440308ae5029a0af410e81a0815b02440568ae714fe03e44d3815f05b2178c75782611f5502b65738a7f015a2b921e9cd4507823792091c2bf00db0ab4134812300d90f1604b85fb1ab10bf62fe83328247507c09182fc872b38646a742fd85b233ca091d49d026e12fc28292a921ea55142978409072a0f1417e8122878b0e5409b84bf16764aa45b08b6716d20bbc0ac4395826e43d4954831b09f603ac1e283d3058a2bc455d86d707290f4e0759347104612a455c43c5826e12fc87a8b3b25522bb407584fb268e03342548bc6824738a45b58b5b02462d7a17ec7152b4622448f187372b32188c569859915610b7e59e846085b7094c68d42a3902a0a8a108c0d927f901b61568269002a084417e806d294a102453a8aa3012213ec075812b0f3e1e8c3d28815104a1e3c40891e305b62a9c11180d105be028454f8d290bf60ef42078239153a57e455042df887e10d454e8aa109520d2c311846306c64b1216dc015249250d454e86db153d01b617e801505b629d45558aa30a021c549a386a505be03ac23d84a91112224c54e910d10521d442338621065a0f1455386231542423cafc9037086601b47e9823924ea186c5a343c5a86a33ca17ec01505fa238c1d342fd802a0b6c55587150122369c00a8aab0a06115428b9435134e2a9c2fc8b79024a0bf47ec421184d20ab425f8015155202441e2821105a6369a108c015042240c4a118aa7153a2a841118122878b00545548a75015a2aaa0f4c4c50d6e07a47e28c80878322b49fe42e58016437a156ca8715d20f04172949d063603aca0f82ad05b21a347d58de51f12095c1298fdd272e3aba172c3c1078a0c6ca0f86cd283e0b9416c8fdc878b52741e0c01515590ee617782ff1f910eae0cc8f528567115415943a7a43e4bd21cbc1eb1b150dd677281ef03ce07c41a1cd8b1e3e0b269438fda84d30d0c1348a68851b313c5004269802a09a4a0f8a7511ce2ab447192f5154613ec075828d22763eec3cf8693221a248c43f4269a83e005453a8aad15521b5c093871905de471444d889d113e43248cb85ab101e206c16491f3154609a45538375153a00549129031153d09a6a0f92492a5209a21cac59913310dd625891770b32095c37c434394d229bc00a8a5f026e52744f98a5b14e2279c5334305802a527452f42e58d4a1a845fb42df8d4a216215fc01515490aee00a8a74855b04dc6709354814f2a4c0538ae885532a648708a848533527418d428d802a2a2455690e114e909a654e82a3154105ae2a38b3282b314048cc414b826e392a071c6f302d50156349869b23a2205a00ac269002a3d8402a40a7a1c229fa02ac055014e0c0409c801501c6029c1708301027211c456c84fb024e1df453440e385c20c0454982f5217901560a580a715d229fc0538127002a501c56c84550972260c1a482bb0de2146c47e88fb02120a34180813900aa0b8410a830b0fce1fa43f587d9219243dc9128ac30a1233e4573815915c6038c9b782a91569038e57184550602294411b80e30b361a4c711929d0b160dd20a5c015014e0a645498a7f0ffe052c56c429995262b9c14c8a7e852b0a6c44d427989ea36ea135c0a10a123732134c2e1088a0d0a112c72709b2369425c80fb0449071638e81c50595052e25c850b0295099e8a49066843713ec27f8ac08423110c76541b987f61902091c4150e510336255869b08c9029e05380cd024e13ec1708df281cf10745a040cd819a029a071c2bf23d2201206dcd8107bd033600a84fb0d36379a053c055014e084405388131581029e00a8f6101c6029c91384b30a06005409380cd24922a04543822b206229e427f827901260ab4abd8e34819b140c053922701c612cc22a80150602048c3248a8711b2236c53b871f0a5a033415689832a3a039c06d858f0c820e84225412381c6029c9138301150e236446d81231501038e00a952701c5052e18287e70fd61f4c407814a8247086cadc40e3802a0aec05384b30a061154091952304f21f9c3f587d3102a203c0dc903101c61c7c0a5852d2a4a2a342048abf130654741a48621267506e609184b30a06005415d8279019a548c3f387d30fd6203c40a80a708aa2abc55e814b151614b4a11898301b61024558834925a1052e00a82bb05be233480c80e1251a4a5a091c50302465494053812320624924913850306022b445628aef09fe024c1cc84110e3e4db43d28811077e17b4169874a8247005415d80a7244e12cc28180550602048ca94942312022b1455b8aef11fe13fc049871f0b824db407389950f3e1e8c8648a95273e1a4c3e987cf101e1fa416f829504d2167caf181610296294c10481b88247029c259850305ca099c2968409024609ac10dc71f0435048e172812284cf112c7654123809a005415d80a7244e12cc281830104ce0bd4170852d081208540918acb11da564a172c0a70966115459d82e515de1c7c4c180db2b6e5472172c0a709662cec9138267952a0c041728aef273e0bd405893df04ce35ea066c42f01990b161628bae87270ffc1d343798ab627721bbc1e119dd0db6015894886d70edc4ab436784ee537a1add43507250d462b0856c868b0c6c50540f9897203e21a1c84f0029015637a8054867b18cc3178637009a))) (q (q (ReplayFast.packedGroup 6 0x2846a280a503ae025478f94ad0aee0ce47ee8ac11c96117c08a8de4814b05f40dc851d013e00fc33c8451070e0dec2268409041217b44f789e9014a188433187c110e1029630d8fdb03da101cb1384d709ca029430c41eda0b60a7c78f409f9eae10940be809f007a00fc2bd8f570df2056c0f68fda8827056c0f6c1a50a75027e7ab84251d5e3d5c0be803f0372147404f8d4503da0d741c48fd70ac21a1a0f6c17d007e027c6a28f570c5e19ac7ed80b91b1607b41dacc0d1e3d05f665b817d1faa0da605080c51a8905f665b817d007e02842c48d4482fb32dc7ab817d0687030c6a2417d9eae00fc0dc84250cea32da01fcfd90142351401f8fd5076a18340be8369035e06e4216834320be3f3a1b4c0a11fb2351401f8fd5076a3abc0f189e882fb02846a28647007f18340508d451fb206e428e817d0dce3f5c2ad803f1d5e06bc01e92d51f9e00cc1db88b713ae0da41ae836b0d421ff40ed88571c823c7c2bf90651fba1d1c7728a230b0a104c2f985a10d2a20ca1b4c07100a60c8e772813b83123eaa01fc1b90a3a18340be86e71fae02846a28fd903c600fc1ae859b06fe1a847e7403f8a3a1b9c7eb840908a219243398fdb0dd6160c2e781e30276156c0309687265a4ed4b1187ab0f6612b47e78863106e4fd401f86d30c02168c4208fdd10061a541b483230a7905f60508d45196e199465b85f51fae05f4278c19f1f5505f630681b90a3a309c7ed85f51fae160c7ec855b09e20d740be8cb70142351435d885110a6215c3da87f70f020dac7e785810096057c0ad81a31dca3eac027813d00520a446f282751f1113c630680a11a8a3f640dc851d09e211422fac17d196e18340508d451fb206e40d8867b213a17d4772837d1f9e0edc0c389d682fb02846a28cb70c1a3f640dc817d09e217d20bec60d014235147ec835d0bfe05f47e7470183de362a315c66f0c5518367ab860d084b10947ea460d8c1a32dc0508d451fb23d5c0f081b90a3a27a405c83b70b36362c7e78451089224649f7460d8142183237fc3971d5a10362068f568dfb079c772409f9eae00e4926809f1e3e01ec1cb46fb961e4fca37cc66b255d1bce2ca8fda8ddf02f49fc905b1b1519d67ab851d017a362c33a8fdb03da42a478f46eb832a3eaa373c67b0712114236ec03928a11b662138bb68dab14fc0b846bb8c965082358c1eb03ce362c77281a51d59199605b8d8a8bff32dc2ff8eaf03c632dc1ae81b90a3a19947ea837d1fae335c05b8d8b184e3f6c325932c8ccb031465b465f86ba166c2b2836b03c21ff40638665017221847ea80771b16197c78f46a78af63902350c36b0ffa21842b281b90a3a19941bc80751fb6309c6c543438686076c7208f1f0a82425434ec0bb1b150d0e1b587fd10c21594332963700ee01d41a1468786a206443d98837017250946c58fdb0ceb19ac9de429f98da31c40fd8ee503fe06a483894471f920a7c2c9466580662fc4198465f8712252c7eb83791fb5191e2f28cb68b1306e428e80b71b16309c82d8e4b1fb63c7c6d585888c77064c7d5417d9d5e32dc1db81e3128e335c0be8ee5016e42746c5463386be0cc20c6ceaf02a206347d5462f9a8a3d5c0dc851d018e11447ea462d834a50aa315c58703662cd2306cd450bff030c7ab44f18c9232dc0dc851d018a3f5433d86731fb613c41f5844889e3173c7eb85830ab632dc0dc85ff1f9e419c7578cd703c623cc9da87ab0f6613c441a88370c5a368c2d145ff8b9e160c2ad8027076e0d8caf9896f0fea1ff4419883510c2215c31685ff0b4a168436b84f3033e1a549bf4187830e3eaa2fac51d08a217960628fd48b3f15e4952459d83ea3f6a1f6c3ed1451166e1da83b71faa162e1bf8fce8b1307fc7e4457d9fb6252c6c5456d83f2362a2aec29302d1155e10c8aa68a8f16ac62b453b83e23b92297d4b114220bb44fc452b9dca08147ed44dd85c20bac4fc447d85c211f2266d6291fad108680f8bb908422f2a17dc1ed1e3d06e60dc84dd1382272c26682fa8a1f02a455044dd9c9604dc4e54425818e0304064842489a3080478f44cdaaa2271c05886fe894327144e1832f139112561008d8a88ff28941978a1688f3075c6a24465a85a3b920dcc4790372119223ec2ef142111964e089cd2cbe274a0dcc47908ca1c7c23e84bf0a0e4a4c3a58c6d08fe54744c1858f037111fe699858888fb349423cce4908cb11944e54467932e271a17dc9d305c60bea0dcc5db0371119630d84151fb1118e55d832f15bd111627e8d7088872a7c2fb8aaa85f70bec7e4442b95960b8c54f44259b1620046a24415882a27bc50f85fd14711056209833f0bf6288a209c5f92651103e7d58eaf2d26064ca168cb6881b07b47ed43f98bf217f45ea43f7800622f21f8c27d04f656421e9c01509fe14045cc438da89a2a7a196d15f14b90c1e8af82ed0f790b361a5871518f10a568af82ed05290af600a8093153d0ab60ee8d7884d32d2416c41579fa6055c023811a843b150cb784123841258c2056cbe51c95029e1588faa80db02b4091806d04d2087405395d714fe0c6c04880eb07a6002c58b40a780da029a10ec06d055a09a41668ae4815b09a4156806d015a048a0d0c4b9248618ea056ca7f15ce024428087150eda0c6c25c80ad158617f4ab783070ede35f4446832d15c6) (ReplayFast.packedGroup 6 0xf6c7ea8fcf2c5219442af8f0d005901ce01980b500e61a9c65b81a327b635140628fd50cf208ca039c0b51fb600fc757807301da3f5c0c78ee50322362c82d8f1f03ae35141ea83db006e3f547e787fd0ca20d7c42b8f0a8323063c29540378ac20eb41ea83db1faa3f3c01b8632831f3f6c0768fd70b063abc2b08073016a00cc01f83ad031e3c7c0eb8d4507aa0f6c7ea8fcf0ca200dc1af83310ffa215c10085a51b16064466b418f909602d20bec0b7196d03b605a803301da5a8c01980b501da3b947ed905b02f903b67ed909d1b16029642584d080e73abc05a803f075a02947eb856100e63c7c0c78ee502fe03b46a2833527464bc2076c3ad07aa0f6c0768fd4831f02d409d8cb7006606a43758a40827700fc1d6836d0f621e1c3fe8335005a04ea039c0a500e602d209dcfcf07b63512039ceaf1fae158401f83ad2152073c6a28073006202643c287ad0dd6401a05acfdb006600fc7ec813b016a063c78f81db03b23514757804328ea53cc0d7940d1c823f5c82f853f053e50fc191429f9fb23f6c7eb864b0e8e3f74b51805300e205cc903901724562c1a0c7c18f1c8241942a08ee5212a05f20c7cfd91d5e078c4a78d44816b04ec7ed8fd9006600fc1d68cb7031e02d478f81db1a8a51d47eb855b053e13c40c6429fa0be068cb5040b58066419405a418f9fb204ec75781d91e3e078c615418d996e0a7c7e7413b9fb63f64019818d1fae063c19c8cb706ea3b940d7813b14810dd601e81af18da31c483280531e3e08046c5907100e250f408484c30b250ce60c78fdb007e0eb41bc885f20c200b47e783391dca08140f696a2867300cc0d1905e831f3f6c01f83ad06f221843c3885f0f5a00cc757836d196e063c78f82011b160cd46a281912d410cd6018908c832306a402893d1086653020c7c03f075a0de442f87ad1d5e0db465b864b0b9e063c772817f2d0e08141608d44831f3abc1b68cb7006600fc1d681a9215a07346a286eb2769063601980a50aea06347208cb6831b00cc7ed818d036241947728187148102967ed8033031a00cc7ed80a5196e3bb47728c0d02f902967578fdb006602940c6cf1f2d46034e84e8494814b029405acee5040a07b2052c033035618ec52040339eae00cc06980b5014a06342bd803d250e063a0c6c6b11e3d00ce05a8d171d5e3d5c19a8fd7032200cc7ea80b5007e0eb40c640d3816a02947ab8fdb01a6345c01e857b0825034e0198fdb01a60dd43418fd51eae19544f740d380663f5405a8f57007e0eb475780d31fae06440c6c0c71a8a0f6c076ccdd1f9d034e7ab80d31b1603b425240d39eae3f6c29d80d3014905f61028d8a806700cc0528f57031a05f20ced1ab1b15063e0ad8d8b034a12920c6c0b5006615ec052803d08263d5a019c0b5007e0f5407b8d45079e3f3c01980a51eae0eb40c687b10f0e02e404c8d8b00ee0ed2069c1ad2c8902d67ab837f1faa0ce47ab80b5014a063c1bd837f0d0a3d5c7ec8fd70cb202d40528fdb033a3b0c069853a858325546c540d39fb63f5401f81a5133e034a0cecfd91fb60dfc1bd86851eae3f5c32c80a5016a00fc0ce853b00a23f6c01e83ad034a01c41ae82c086ff3d5c05a80a506fe05f67ed862d02fa3b921bfcfd9007e029405a837b06fe35141c38f570a7600f402981a500e10e1e0528f570cbe162a1bfc3ad06fe3d5c0c7c62d031d0dfe7eb8f571fb614ec01e8fd91eae014c0d2807106ba0b044a78ec285830b040cd8faa86f702d41bad45d01490d461c4862a8673031c6a240b59d5e3d5c19a80b50d0a3f647ea865b03be27ba19acf5701da0dd20cecfdb1faa00fc069cd8b2b520fb205acfd91eae3abc0ef803f075a02d46a2803101a63b940768fd70cb206441a893b50f62173c2ea87871fb605e678f809900e61912069c0311eae077c2b380a5007e0eb40bc89370f66218c0f380d281db366405240d3817258e42be8f1e816b3f647ab8eaf03be159c052803f075a31ac63783d11f9e00dc05a8fd70cb2064449b83350f5e1ecc22e879910c620dc29b86050c06168c39584f90ba2174c37a869b2a2e3f7444488930d9a1f944148251235e034c07640b59d5e00dc7ec8f5703be159c05a8ee502f224dc3d988632c723f6c0bec17d12961c0205ac053035a1b72052c0a5196e3d5c0dc803f07aa0d0a052ccb71eae0d0c7ec80a51eae02d47618cb7033a06e20f6d4a91b15067601f83d10de63f3c2b28cb7007e0eb40f68fd7033a0a7eb14802d2b361aea0f6d457034e14ea05acf57196e02d40dcc0c91fa902d67ec80a5196e3d5c01f83ad07a23f3c2b280b51fae19640ce96291ea200b205acf571fb202d47ed9457034e063e772859502fb079c78f40b587a23f3c2b283ad2c72217c83081f1005a3b947eb81a728ad029665b8f57007e02941a18f571d5e063c1d683d507b63f547e783610dde251a052ccb71eae0d0c01f83ad1eae3f64757856703be32dc015818f126e1ecc43180a51faa196c30185cd0baa481478f40a5807e0eb47ab8fd91d5e159c0ef8cb70056063c49b87b310c658e47ed80a51b1607ac2ca8f1e814b3d5c94380b5013f1bf478f403f807e05f404f86a7007e02846a28eaf014a3f540dc81d71e3e416c34e41b9814a3f540dc842713d1029604f803f0cf23abc30d817d03721474228837f1f9e)) (q (ReplayFast.packedGroup 6 0x63c7ed419d81320c620c6cf571b1616747ab8d8b02fe00042ed859103e607ac31f818d1f9106567ab8001031f416c17d418d9e3e0bcc1f4418787aa0282076c0ed014105fe0bf818d0002416c0c38f1e831b05fc7728f570002079c82d8f1e83033f541b48cb682ff3b946c58001108e176203ac1a300e902662ed85910c7e0bcc09a405d813201720b4c5db2149054e29f85490c3904a65d58015146d03765dd8bc3179e102c5ec40d3915a04a205ccf151b6a117c78e409f81ba091a02ecfd119660d8c7e5405b9766108202bc05b00ae017202dc05b198901766b780bb1e99016e68f80c11a7d015e06380b91b0d00e60c081851f4900ae57c90210141009e303921080231ee46724001813e000400890651eae009c0d28cb702d2004404f800120ca3d5c7ed81f52baa362a013c09f000231ec04f801100023f6c013899f1b15009e83281f51ead0046000919d002200047ab8fdb03ea07b2008ceaf0022000401385951a8a027c0d48cb7250e1992013c09f03563f5c0bb80011fb23f6c2e7864b00ba00aa008c09f000231ec0008eaf1fb2009c7ed85cf00ae016c7eb864b0072004202ec03900a5016e04f8fd9031a2904029c1e31a8900466a28093276900067ec8c7118da027c008864900a600047ab86591fae069c02d400180a600443248f1f1fb231c4636809f034601740008fda80bb068c3248c7118da192c02d8fd680a700443248f1f004e00547ec809f1d5e07640298f570cb619643278a5f1faa3f5c7ed831902fe362c84082f32d49014e0088fd9013e014c0d581a91fae32dc32586571fb63f540c78d45016e0672029cf1f1fb23abc0ec80531481015e757805d013d014e029840f1fb5014e78f8fd90022027c32580d31fad004604f801100a6068c0d28f57196e05fc6c580570685014e7ec8f1f1d5e0764535809f1fb23c7c2ea80111d5e07640158f57081a014c0a9839680a706b433781b9196d00ae0bb8027035232dc01583ad226100460088f1f013e1bfc7ab40018b2205c402d8fd70002014a0c8c0b71a8900060ed8d4500023192008c09f1fb23c7c008819480a729046388c6d1f56016c7eb819f196e50f4029943e80b715d402d94628023175482f9327032200447e78fd7196e3514af9856503b60edc3fc41959e3e3abc7ec81d9013e0174520419383fe2f9202ecfab032606547eb943b196d016e2c6943900ba016a029c03d00a6475c03841918346390429f943e80234d3c82980110da906360d5943902f3001c2b4409f9dca06347ab8179031a027c7ab418d9a4a3b940c38f1f041206349438fdb040602b20c6cd8b040a46747ed40398ab6165405083811fb60eb402280390319061e0c38ee4831f00040504187841207dc056417f98ba3d5a0bec07f269d05e60f781f10592362a0b4c5950685054e9f780b082a33904a2e857f0e11053e25b84c10f3504ee26c90768233112433e405b80b6170a089c42f176902d61cf93ca814f45a4b61409981323f341b28cb081330d7c1b08cb480eb41c4a66853f02b501ce2f487648097046408984a2807f1ab485940378a3606dc707923d20e500ce5be83e88063010c02583e68057159c58688f2804f00cc039802700561a9c65b866d00ea3b944238f1f041207dc0568234805701cc019840f1d5e009c0398033007e0eb40158cb7006e3c7c04c8d450062075c19a87850f5a401c0a885611f9e3f5c0da8383209900de4238026805700cc030802b1dca00dc78f81f9031e362a01bc02720b642a4053402b9d5e00ac0308073004e00cc01f85911dde0e7c05a93cb02e206ac7eb8fab10963c7c09d81d71a8a00dc3fe87b102a615ac12f82531fba379484c8f88816b009c039803f07aa453c053cd4502fa362a013c0a7007e00cc0398fd9004e3f5c00080b5196e06bc0a7905f07c5053e0d78673046502d601f803300e63f640138fd7000235142f280b51dca01cc0a78d8b03f2467478f414fa35601ca05ac03f006601cc7ec80271fae00046a280a703463ab433240a7804e3f5c03980331d5e029c66b817f08c9029e01f803300e63f640138fd70002351401881e3075a5a1c3d88787066a05e2000c5951e3e000465b8099a85a3b940fc82c080030004757804300ea3b942ca8f1f03f24bfc6c5407583463ab46c580bf10f608ca000c5951e3e17541d681d900ea32dca168ee502fe50b477285850b2a3c7c0ec85d50ab607e46c5805127a20ff47ea86570c06216c42f87b50f5a215449b814f0b460004053816880eb156c1d6836d0f621ecc3fe8863005a180c7e7865707a23f52013c073006600fc3388587016a3b940c8802700ea17140c3809880eb009c019840f00e5009e01f803300e602d477281911a8a161c3388fd900ea3abc2ba81b10b8a0a7c78f8027013332dc1a8838307c5009e01f83ad004e08043c28098853f179c62c409980ee076c04c420186ba41841b580c51f9e0df47ea4075807e00cc03980b51dca06446a285870ce23f641d681e300625a1c3d88787066a026478f807520aa362c1fe88bf1faa0f8c0628edf196d06462ca8f1f0ada165478f818f9c9636ac0fb8fc8816b01cc2c380330ce200fc6368c71035651240b8805d00b6170c2a08e570c821bc41cf93cb1be213142e440739fb602d40398ee5040a362c82d96a281db160c65b83ad07aa) (q (ReplayFast.packedGroup 6 0x27320f8d6af04fe1c243858389256907be0668197033b437c4e84197826e03f20c3c35b019905ae38b96bc82cb1f843d38dba81fb059400a8aad033a03340cb80cf01fa0e9c35b816a81fb03f40b2819d036e00540ca818701d629d20c3c0150db62a7207ec0cd02ca065c0ce8015019e460c07e922d05f2061c0508a5f214202441c68d46836f00540678a9e833b059428e819d00d906b628b86e9240e3eec084932b07120e148248f931d9a0a046008bff04a62fea0cec165032e492400a80cd019e460c91682f9030e028452f85bf01222c0c11c8d20832f059400a8197155903f635f81ad01f9065e0b2851d00da03340b28197033a033c1e981b7002a2aac3b78aa6833b033c0db83d3002a2a2400a835b0326108c067819d071a3a94450915e81fb1afc07e41b7802a2a7a07ec4bd019e140c07e85730e1106b6923949306fa1c220cbc0cd097a1ba4387870b04e609fc084953302ff0a9c0d6897882cb274c0b280cd02fe40ec86f416582ca03340bf80e7032e06dc38c89bd2b9e26fa0dbcfbb036e1a4c35b82e9139a08ac1858193032a151c3f441b7a94a145c9038fbb0dd204241be8389070a1cfc8248ecd18fa32141db8c14832f03340bf872b01ce033c8c1852f01420cfc04a82f91a9905fe4e9816501ce03344e889c1139a10a411581750bee22440bf91e32562481a0b2c1651381063698890a10e11059607380cd019e059421e9247031a28c41ad8a1708fe108c7f593112572428493c92a31d763fd465e819713c106360b280e7019a10f41ad9247019a12f406789c30942108c1718feb1fbe0d0493c953305f104d640688d681df09b464940e7819e2712066c0e7293a04d40db809301ce04dc18d80cf014207bc70c80cd26d227ca066c0e7019e04dc0f78e19026a02840c680cd0e2e06dc25f831b01de1cac2fe812703e238e43e541f18126114c9128ce70f3e0cbc15c8bbc83df033c09a80e7036e04dc0c6872b06ba4ab44f9861b05f906de06680cf158d04d606689ce81db4ab455e40cd819e039c05080cd0636063434d8137283e04d404980ed13e60d743214135814204dc6cb8c531671033606780e7235213b418d818d019a028434d8137283e03b40f7813513e5033634d8a25019a42e40708889294244348af89fc831b039c0db8137019e06320dbc0e7283e033c51180a1067e025409b941f036e4ab450a839483df033c51f80a113ea1a6c076c0cf012a03b20dbc61b082a35620c6c0a118a60cfa073c0e71552039c0b0c015139d039e0738161155903a62cc84b1012613fc19786db241a315c1de83bb01d203941a6834f0d3e1a5c2f8839a82c3039c16b81610319069608a964a82c3489c0b0419194ea20ac0ca4161897e05848d1418d85ae039c0678a5f014212fc9498409234640ec10d80910322069410d838d1d4a353c450834124f24a14a99818c834b492421c81ee832310ac0d281f082c31474036903a81db17f46ae8d5929ea429a073c01513a603b40739227036d039e07686d70a06033c07381f509fa0ad416a40ed802a274c076872b067e087c72840ed819e039c0ca94b301d9039e00a89c4816702cc59940cf83f2005470b84bf28462a840fc80150a0a385c25f8b3b284614b4204819103fa039c8188193019e238c02682f52669033e47186e5009a12fc7dd8109266a143c2ab82dd0c4e5b3c40f87930f86033c103806102c2357a073c1f9002a039c70b8aa883fb07e400a84bf1676385c553419183f2005425f94231c2e2a8470b850501ce07e400a9031097e2ceca11852d081207f4554819311c62ab4311871903220e9c0ca84fb095208040c38a890dbe1d6444d90c91b76297a100c0151f7651e4349887f14e90646556819315560b540c88a891f761ba4084955e83fb005455341f981ce12fca118e17139e27040b281f91d560b4a0fcc5051c2e12fc07389cf16762734a1189c102ca08ac452804d13a20b54b568195294e4cd427c869318fd05964e3816513a5039e0fc8015097e2cec70b8aa72062064ca1180e7154107e625f94231676385c8188193139a039c4e341f581da2aaa0f9c6d712f907be5508aa3154e13dc0f741f197364a145cb40ef89f203ba0f7c3990c460fd20f6c5f90bfa2b120f5c719059506e613e945d0e1906de00a89d32a4e26f20d3c0911825069611f889a833b140cb564195954600544e44193953a00544e14191859a2a8202ac6f500a9063e0938b80831b2ab40c3c2ed1511060600a89cc82ff0054444910d295626fa0bac5f7088905a611a96f2826b0b7c85c40ef89fa2b02076c01513a102d606080c7191102960628cc2813313e4a8b407580ea344c05f8cc080eb02dc0628d6c80673494000ccb7000205fc0c680330cda19e411686771fb63f547eb80991482029482d80751e3e3abc0eb80ed1a89029605f8d8a8133063400080330cee3f5c2788cb680670634119818d041205fc65b80010066416c78f80991fb6064c72540998002176c8a7813502d202647ea91dd0de2031407786170ec6351414e807b2522534a019cd8b02fe000401980a51fb500ce6c5817f196e00042ed859102d219040198f1f030e060405a81fd2cee05d20c3c001030e06420c6c18d1fb606540c7418d831a3d5c65b80010cd606e20c7ccb71b1602f47ab418d9eae05fc000818d033a) (ReplayFast.packedGroup 6 0x1a4c933859721b61b442a7864108720fec3fd84a3006e046c030935701da0dc455b80eb14ed03b653c8ac501d7086412c4037820a494c0888ee3006d03a607380cf097a02cc04980cd241e09fc8d481372c7e5abc26c957708960284965831107fa3582073c093019a033c28b80e70a0e1c7c0058dc31dce14c43ab8487280a5bca073c2d9019a04dc25f8535004e527418d80b3019e186c05080e90872386407380eb26d627ca075c3c5012e0ccc67385fd065e2f22073c0b3019e298c5628093019a46a426c80cf004e0284059861b026e039c18882330ec61d9495a919d035e230a074c0cf019a0284059861b026e12fc29a844b06ba27cc0748a21158e03ac67540e9819a04dc05980cf097e14d4225835d13e6009c050861b01d2025c6ac80eb8bfa17ec57640e98166033c56280cd026e02cc06784bf0a6a112c1ae89f3004e46a426c809301ce0c443b192b525ca0e2413f8e5881cf024405093e0819b024c06680e91e820bd406680cf0126009c05980e701d212f414e86e51362529477595e71f760aec3558c8308960af40d640e9897e009c28b80e70a0e024c066829d019e02cc94980e9056600545548aa7057a03ac55084390b82064c2cc8d5481d7009c00a80cd155203ac067809301660a740738507097e4a4c07480ed15120ac415e80fd0a2e0acc204930524ce08f469540ed88aa12fc94984090a0e005428b951d130618841a483fb0b1e112c3208373209651cc09280e1153e13fc097879f102a460455040eb804e033415d40e9802a2aa415e819081cf0b54066c0e7019a024c38f8507019e03aa073c4bf0166009c00a8093019e0334b2c85dd294e1b2c3498aa7153e0af4221842901ce42dc0c98ed30329039e47188e7154e1b94b4585af148e44a42f782290c7208dc058850f1ae503360668027002a2aa2066c6f50166009c00a80cf01ce205c5538a9f09fe489c06640e7804e13ec0598015019e2a9c54f88e511c210a4073872b0a0e0cfc6dd87a30f4a200c412881101d24de40c9839901d9039e00a8a9f09f603363b781f48167033409980cd053202cc06680cf08ba298c09b8e5313e50336013801514be02ce066941f01660b62066c2d3016702cc066813701cd033609a80b3004e033418d845305a2024c080809709fe55440938af102662b4c55c87170bfa102c76841358166009c06682d10202024c06781330636114c04b84ff2aa212fc09b82710a6a38640508409026a17f434d8ed315622a2c289839903820bac7c6413588c6339a066c0b305a203340494133826e4ab2059c0cf004e0b5c049871f249202cc0809249012e13fcaa8801515420e3440e929f1b75040608080932aa2009c0678abf026e09c40508a8d016211ac054820d05d6330c1888cc6819b033c923905d0966140c1f880a1062e0c4c066410182021cac16b410181fa033c1688ac881fb06dc01340edaa4a2a82013c02701da507c16c40ed804e0b4a073c09320ae596492e84d90cde4b2a039d19d00e50336066876500e61d74393861d068d0336335919d068d032e34d93a4804f009c06691a3090e024c38f85170a0e1d5ca02848d0a660b4406780a101961cac0b4833e81971cac19f80930e3e141ca82867301961d12066c0cf019a12f4049802724ba5964372905709b21d8433785dd0c4241747b484ed01ce27444e685f701da12847f640ed8bee497420485971cb60e242df89c713720e64114866110d221ac40a880b27720efc05b8c9e819b0334013905d01ce27244e889cf139a48c44e18e5b08cd0336013905d01ce024c0679551255a27244e889cf138e270c25084ab08c20b9c4108827102a172c0b380b72ae5009e04980cf019a141c38f802701d7596496686b921561d12013c0cd0e560cfc06780a105a2039c04989c1139e3b2c04a821f244e0654255913708122294453871f0a0e554492489c709424c5434987450cd6009a059c4b30d8a02ca066d03b06020b5a065c27d068d024e075819701fa417418d80cb02020cbc1ae80930199032e0cb89f3020203ac06780cb033a03b430d833307f217ec5fa41018196033c56540eb93a6032e07580cb020205d2065c0cb02ea06740678ac9158a186c0508a6308d617e46ac40eb83de032c0ba8187033a13fc55b876f1575032e0ba80cb01d6040607e819720ba0c6c1978093030e033682e80cd019e063471640eb819a065c58f80cb030e2ac41cc819d030e2aec07e905d0636114c0ba84ff0a2a27cc0b58134819705d40ce80cd01fa033c0f7819720ba0c6c0658b1f159229e455f86a501d61e5415188208197033c06680fd014212f42d6817503de065c82e831b0952114c10d925d08122c7c0c38515033a2b2455f8a6308d643a438a834b024e2a3436f82ed0202121441787dd0f461e3444e81eb02661d640df80e107de046c97292e700c206e4241856f19fa032a080c0fd019a033c82e821b24ba102425e810124da0484070827f00c204cc38487a30b2e12020f7c187019e2aba0cec0fd05ca03320bac187019a03f40cb925d20ba102418d819d01ce07bc4e190f10d26315c412888f02ea27320cec0cd032e061c06789c5033a1c5458f89c3138e43a424e89be830f065c0c380cd24ba12f428e81f100d9061e06681ef0e2a039c0cb925d1cb610240c381751112220c4e34187830e))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc09ac1c7118504c65aa81cf078502ce4e980b315e504b6a0b8e2b182237f2094c0270206048c2dd945d2896333c1d7412389061c2413f92e48207131495a945f023503b60768313062e2c9a07ec0e7108e38ac62a941681db03b4188820d0ebd03b617781230639039e62089f71d35033e68c81e31cf500be0068027005e2ba4017802715c600bc01389cb004e2d8c5344077941a2e7c4458ba680ab3eec90386e904fe09cc0bf92bc805f00bc0068a6f00aa00bc576802f14de2d8c4e84055947e493c5fa404b8dae0bbc14784cb221d00be02a804b005e13cc03b80e702524fec41e910d01d901de02a804b005e01dc38a84f314d62bac06790d9019607b203bc0eb00ed03b6997812881d70c4c7dd8273194d015601780550096039e7dd869304e656bc8928ca7111211ec16e8140819b129c07340779852446a02ac04b0e2a314402580550e2a13cc03b84af019e436406585b50bf2298a03bc9cf019a29b202ac04b10da283c0cb93511741012e025802f001a28ec02a8b3700ee2f8202ac00d0096049c5a680eb17e5012e017800d0096005402a8b371e3628c2073c19d1f75015638b8015147a12bc2da8acb21b21a4c34d87111461012e017800d00962cdc26280550636064459b831b13ea01de109907e80ab00bc374800d14222e94385869320fd012e38b84f3001a0b5c02a84af0b6a039c59c80cb122d00be006802f009601dc54a915f114244fc00a83010a4e04a444c9011145501de017800d00960b8c4bb404b802a28ec00a84f3296225c2017c04b005e01dc0768a9522be228489f889920220c6a076c899063603b40818a5c81db129c38b84f30dbe0bb40964077801a2bbc44c831b032229c2017c00d155a09445448aa7138213cc8af889b21ee35c41768127232e07ac2ea88a1227e432479483070e2e14449e28993026204bc8088477083201dc017963510121e5c1ce404b809603f4076410399b2576a07eca950e2e03f425785b5026a12bc59080cb031d03f6594924f140503b65ba84af0e2e063c58d869301f9012e006804b09e603b4081915f1136432443784f3169636ec51b4103969a28ec0598bf281db1c5c27980ed05da1b7c8af889b114243dc89f95db020612bc096c4312481040e43a89f081db1c5c02a84af0b6a04d40748b3880ab28f40668b4e809713cc006804b025221bc5d6404b801a012c8af88a1227e10c42798521267212bc5d08197141d012e5d88a11095e16d45cd8127095e1c5c0c78b1b0fae142402a403789961324732400d804e0b5c01b800d11320c6c02586af11f62212025c0270d7a45543498a69139613ec093802715ce2b8c0768a92801b0b5c01b88990636455413e827f094e012c00686af110a2e0c372911125b64554349948f098a1d3457c8317062601cc0db964680970b5c01b915511320c6c349804b21de2742039d12514dd012e16b8037291e455413f827d11320c6c253812d0d261b94081804b2c8e01cc3b18af9027e1c4c1a3818f14dd04b618b92ab0465012e16b803722aa09f444c831b04fe1af457b948f0dca146c08196470f0601cc18e813f002e00741948457001e026c02583471c1e321a081c2dd0626046c03084ef02d229bc576820f0862069a006c00d001e221203cc4a708a60bac093871709e6144458e9125107a20fc420818d0d461f640b590c921ee14e437082cb00f204b439981031e6506de09f8346835b1314386819d8d2644920cbc027174e13cc25c80fb0ede21d45cb883f26a645220c8d0ed2bb5063e279845a831b0bac0938717107a20fc3ec90f72cde071489187330482158a0c3c313062211d20bad0ef063505a6808829b107d059e0138aa482232c4caa641019752005451a40fd93f22dc416780fb097245245b74093a44a45245c94037806e29bc04989ba81d34364065c6930d3603a2049ca6d004e29a42578717059e436458d80fd14c500de01b8af1012600dc4e84093806e024c06584af09ea36ec864883f10ba148455d842708362b244328ad48197024c01b924f15d9024e01b802715cd00de04989cf0196024c38b81270a02040454b80372aa50406138958f16fa0c5c31b80b1021a07041068d68819b140406640cb8196024c9278aea8197009c049818f17cd024e04981110e2e040409980cb02ce4b944df81c1041a0bacb3682b7137208b45888efc82cf13cc38b831321b2033c349869b0bfa0c6c25c914900e64e9c4fe413381c203ec879831a82231c5c0498133022104d62798f7b2bb504ce27990d9019e1a4c34d85fd0bf20c6c3888a1e8223024c080c0271395024e059809281fb1a4c074c7110635024e07480cb004e024c54940ed85d62532074c0b301d103ae28080ea81d3009c07480ed0fc62b8a076c0271525032e1798eb7028a09c4929958f16fa09cc1378245062e136419e91d106361a6c75e860f0142032a075c391109d03a613882f3028a3adc122826f04e62fe438b8501062e563c9298b7d0b221364112805506363af42f687352aaa032a073c5f9019f569caa640b3812202ca066c875107e432487b8d0e8167480caa640938a021c5c6dd803797821e7a013c093019a039c25e80270016431a013c0cd0126039c37284bd0166009c067851701d20a747a0925325960c4c188905d20ae4974a53870f0d96086c18d84d50812) (ReplayFast.packedGroup 6 0x36ec52d409986362d5c0c78099259a188418d84a709ea523c7558597150210c410c9581163902660cc818f09ea06b417f831b094e2c7443b883d0d2644348a981a50dc6069c36787090e56003406e8319269a02620d6c199031e0c6c25384f501c2069617f8b1d107a44340d281a7950e457c53941a5898a003435c922d246a044418c934d0dc609220ccc18f0636129c27a91dd163a20f488694791502440c543418f86362d5c0c7419794ba23bc547418f831e2a140c7831b094e13d458e883f21ee20f488687a10d260b148aa8a8722be3eec539418f89ea0c6c2538b1d107e43240c781919b7629ba0c7c18f0636129c27a8b1d107e432413c831b163629b20c7c4f50636129c58e883f21ee063c9539154831f0c6c25384f5163a20fc864818f032206566dd8a70832300341dc418f89ea0c6c2538b1d107e43dcb3840f3a69629aa06ec9070d720412031c0630d7251e449696b125c603cc371824f01b906361548af482ff09846c740db96ae2a0a049c4410a120cdc8a280930d5a036a0bdc0fb0d7e4f947dc9067020d05ce0378032820b05240a1810482df00841938fa301fd05ae27a842d19fe21720b4c1031c95059e71e8e31052238320a0c64b1ecd03760a0857b01b903de9fc8c5b01ed00d699e822d006905966aa8d3d0dee35720aece991f55056625c81a481a701f406940938656024a03bc1e100ed0506006891a827f0034a5c40dd801a475202dc05b01b904ce0068268825f156c35d412ba44e0aaa01fc6e3007d04a60068910824700341264111801a0a1a083c00d0515041600682848207003416c4101801a0b4a076c00d05a903ae1ed859e81d3003473040e5801a3b32065c00d281902ce0068c70814f08246514099801a21ca049c0f90385023624c8b6c80ef39dc1bb4005800a0a0a031c2d10fb50156128815c805f3d5c725802f046500de2df80a6805f00cc7d58be503520a4c772401b9c960036013800d1396003400a800505a2059a006c005001a00bc9138eab006e0b4400a84dd00aa12bc00d8b1d2b0a21248c796630416279200dc01b000a003400a82d109de588445d86c280ab00544f88a2d094e13bc3144037801a00544dd8005244e006c01782d10de20424a6186c32c4200347558161095e1f4458e402f801a08540029227005e003400a807706161fbc89f901114624e4c516402f800a0b44006801500aa14bc00d92e3244e48b4031813f061608240cc89e113b248cc4ea401b800a489c006801500ee006c51584a709de00bcac2401b80ee006c0029227001a43f400680150fce1fbc3ec913f202228b44f584af006e2c7200dc0051d56489c0068077002a00bc00d830a80ef0b8400640638fce1fbc886913f202228c48af89fe805f0054105821713dd006e3f387ef221a44fc8088d2714550036002800d05a22702006c127000a489c27a82d114be1f5c4a89010800b009c031800502020014013800d00c62fbc38c8a3514de00bc17781c12d961f7c3f091970f7e1e9c44d8091041a07942f6801b1b7604ac5e984ed09f6038418d96c904762fac5e286d703e61d645ed86212b3e10dc81791ed2b51018e0068063000a2bd2031c00503ea0014537806300962bc2031c00514de226418d84ef13a21c64046400580c6009c006800515d1018e01380050132018c03b8a331ce6283203bc099000a018c0138015174e1b5c09382ef238a01dc0ac889b097203ec34990c901250266002802714d2018c002802715ca272c01381270e2a55bc04885e301962b0a031c063004e00144e58027057d023e460801512c5018e017813f00c60014013808f13da0a54592408f800a009c4e58899063613e438a808d82ca5b2a03cd1530e1216cc187405582120152031c0eb19c10016031800d000a03a400a81111479018e04c800d01d22844093800517621c5c03184b901f6413c86c87f11735018e5d88b1b17490016074800d000a005403188991461018e00a806329622cc2031c015166e0334518400581d202640068a11024e00145d28fb9209e2e6a002c00d013203a40178a11000a2ddc4b5896d01661924093833b094e148c89280e50d3201e2002c12712d625b427985110dd22cdc5d28453094e0cec0d685970b7616e45828b8f10ba10b4031883d107e2104a3d816b2192200c046808f025e2c8c118836f01ca174c1a7800481d3088404c80ed001a03a404c80ed09e6003408189f90a5e264c9e2842d084e129c5038a0904760d12081cb37019a0d12076c09901da21b455440ed8132009c09c84cf032a129c8088523107a0384886911b22be2a22074ca0f08fa49f204cc0b3001a026453887171376049c8278a6301da03a453640ed937603ac09f829514b90266059802f001a29c438b84f3020629b425781330236048c196889b114243dc89f95af0132148434980cb06362cb425c91b3202e4aec0838383020a417c5208289049e152c0b9879d062203b2091c717026611c486a831b098602645308893227e10b499c4103898a33840918103027e16ec1888a4101db0bbc076410399c204a2059c0b305ad03b67d9832502f63ad2059c00d01da02cc0818317005e131407585ad027e147c26285ad062e009c1d7816f199d04fe13e827b0e124314a2e92bc820703b4017800d0166040c09185bb0b725174b1d91fb0262)) (q (ReplayFast.packedGroup 6 0x23540f38faf1e21042e4dd801514be004c52e89b714dd03ee07d89bb002a297c5348107837201ca07dc00d01ef26ec00a8e4b026e297a07ac0f5060a26ea07ac31b14be00544f540998412026405640e39726005450e40dd802a2862068ca47002a26e2066cf6f1eee3ffc32e8ffa817b02f47b18f6b0c9a3db205ec0bd0cae19447b840bd82823d92056cddd0caa196c7fe40998ca619747fb4061826224c44238b5480ab04cc0258055000611d46ff8e4d045a037202ac04b18460f0c1168b4280970c442378186806b05fc6ca401380260154030804b005e489c09584b9006a002c97d80fb015a0c7201ac04b005e12e4009805500c200d404c90d4815b06a40df4099805e04ac913831f189e08b4a7f912f0c3d00d6009804b005e04ac2858061006a0c5407b40358026012c017812b244e042428e805500c2575c8ee8145006a038c07c861f02e6313c913850b052e00cc36093dd02b240843a5404b802647744e980610096004c8ee8099139e575c18d9011031a273204cc061038201541168fb5295246744238c230cfe03f4a2e80bc80c326ec00991dd14e2004c01795d709ea4774a35910f14d9015600991dd019a015403089cf021202b404c935b13a5026628e84ed09de0c6c22a812b097203dc1048113032a2782030c109015a015406680132bae1314a3c92071f760c6c2d485970d26404443b8849108603843c991e3023e018404c89cd044610c433380d103c63aba04cd479013102b64dd8055805e12e400992270a16068408480cd015a0b7402a8a5b01ee082406ac3152c610156017850b08aa147402a831501ee065452040ad819a0c64104802f0972004c913850b0342042422a91dd0a3a02b40ca9436819b004c066800d0016055c4dd8b2b0016380c0a689b8819b004c01795d709ea002c00691dd236a12e407a92fb019a0b7418880d50331033608480cc81f70b7418880fd1846380cb1881d11c3d03760a6943681ab003428585a7026603f405081791846510cace914528221ce439f8c1b189609aa066c10b037d004e03989d100260c6c395818f019a273c34d801302e9033600980cd0635004e0098191038a03544e784af09721fcc07d810701ba067408840d58322042425c80fb020e047c06a86c728b5041e0098191038a03ec4e793f1020d06463958073002606420e1c1db1df906560008c711bf65a4a06ec27701b903ce7018e5d03c633b2009c1c501e62cdc37484b7211642cca05810926ca06544dc80130132338418a8c5f239e0a9a079c72b166e03cc03981c2838b1cac03941c389e626ec4e689d30bf218941078d711122478c2188662837f042434882a08373489c017402391b2236c01141b78a125c02089c2ef015903be36c81131786108c5e740bdaa6e03bc05e80c3199906b61d8872c834f195c7a741a58b6257320cbccdf0e1d063641e910d031906562628109194e3eec9b28012832326f49d689ce831b440c4e94183804e0c7a0b5c2eb1525058e017806c824f32fc65d845f193103e672189ac81ab041c06a811081bb09d4133847281ab09d4b6f407381ba01cc06a954d107e4324235937481ab049c01f8073209e2b1a01fc073005e115425b80db216e0a747a086e52596494c31080f91592241c4848a99150a523c57b868d01aa00fc86d931f15da25ec56a961514ae5a2c1848aba81f3036c0398717024e00bc85b829d25963d0416e92530dca12dc22a9155291e1a4c86d87a112f622243ec8815059606fc07c86af25d60354888867111da23c41f988e881f31e84449913f05ba089c43a939e802742645858013023d036e06d80dd824e01cc8278ac881b7049c01784b700e6413c56580db01ba2a34870889914f103769b290cd13b62aba06dc127209e254c5624093a1c22bba03ccdf704aa37e2039c07909ea01cc578884f107e43240c84073805e03e403c84b91212241c28e80db15da03742d6818d012643348458abb0d26295c256816b00e5036e03c924f14dd01e601784b90a1213d427080db095e12b455c88eb11d2058c41f88750a4a2adc204841b0b5a2ac401f8d8100f2474c349955682c7432487b8b45083e1e8207cc0f9005e03ec8588abb085a5b6453740f9805e03ec28484b9216247443498fb901b6245c0c140d581aa4552079c2f31e81037685b829d1b22494c07c9155291e57b4a7486710755036e89281630a4500be18d80db0636129c0c7802f09ea2c74420880f01ba06540d281ad001a11ac0508d3d034e109c43e8d5301c203cc21d80b1032e333415b8a4d045a262c24f41ad801a36a43088a9b05fe1d1c99e8693125e2962079c46b0142069c18d95031f9e0cbc5308a8b041a03cc694822d1491069e5318a8d041a03cc694822d149506560d284f50636129c58e883f031e47748648194834b472c06ec31b00c6129c27a8b1d107e43240d2402f805e0c6c06dc4a709ea2c7441f85ab01b647cc86480dc81b70c6c03180da81e70adc69e402f801a063c07991dd0636129c27a8b1d107e43240d38dbb0a3a297410c802e834f13d46dd8a6a834b13d46dd8a6c833329b48878a7081e70c6c25384f5163a20fc864883d221a36ec079406386362d5c18d84a709ea2c74031883e813313149b286e91f760424845811f12f20a9c585801380263622031d0c9031e026403184f501bb) (q (ReplayFast.packedGroup 6 0x4cc01f402380c6008c026800d020602241268b0b0d1e1d142858ca518e9018e02680da8047013401f80230142042c1a340238bd2021c0328073007e013403694a9233a025c047831700c6009c0e39205010a040c3a084eb0922589c6d080231849023e24d8499054a023a04bce9f2c5d023e026803f28d2125a039c087004e52a48ce94dd1b42008c75d406580c6013401f831102061d0439c806d00e60194611803f00cf32840338dac80cb00fc188806d010e3a7c5fe80651a6d01ce0438c2d185e34da036c06d1d3e01cc04781e305b63472047cf3704a63d0a039c1dd187501b661f825880cf09544894065985a30e45fd4063809a040c031850b0bd21d12031c2af001a30f40e3405f97ba029c37682ad1a76096c67a404d8c36002c01f8b490e7e017c640861b0016017c39f803f098e2d24006804c80bf003445796ab27110136a7f8c74805f30d46394023805e008c208841b179d00be20e842908622f2a011cbd9084e2f3200ece1f1c06075c676401b803a006c47140218cf2018a00ec0151149006e00d801d007e2d240a381430292320439f802104120c4439280231d2e3c240ec8f9c8047051c0a1875a8043007400d803f1692050c0a48c810e7e051c27494111ba6094c60d941c803b040c00dc4b5007d005e60e803e80230c54008400f914e00bc02f850b064e5c04349922700ca13d4036801310f20134033801b001e008400e8017121a237c48080230dae0ac4b41937f11d61024440406580ce00bc02f850b00da21e4a0f89ab0dae5aa401f404d80ca017c0398739009a00bc285811280e700bc02f850b064e5c02032c0650aa200740e54065801e007402f882d013a00fc0398065183901ce007801d00be20b404e802f0256018a02fc05f00e6028c4b4407380be019c04b808f095e01cc00a87c7224901ce033805f012e023c257807312be0b3c459409781aa025a051c0151191025e039805f005e006c9d4808f012e005446288c91e2622e204bc05f001e0074039809d0a8a154430a896912be259494d88b280bf01cc02f803f0aa2151430e80a301e626a446089890bfa025c6ac40f3805e0c9c0138d6701f501ce007801d013603ca02fc00f0042007400b94b50aa2151403980f501e6187445c84f300ce12bc01f805f0812148441f87c7279d03ce017804d064e0cac2a8854501e503d6017801b1caa028a079c5090209036e01f810f062e03ca033c01b120901962a2806501f100be07a802f00ce15442a28617108a24a406d40f580ce0356026843d12fd019e08888e7002a00bc46480d5025a04940338b1b1581019e06a801500ce04c4092813f095e0ffc2048521107e43dca95406780ce013431b802f0036188406a8015024a04fc2aa85450d920c9c09888cb1fde318417481ac80cf049406a84af002a04b407a862100ce22e446282170df61562033c01500cd03d600a802f1192049409f80d5002a003c010801d002e52fc25783ff08121d5429040d5825a006c4c6802f136615442a2803f0c3a17f406a80f4827f00bc27784f3133504b61d6812d02620494088802f0036005417889690d36259a098c02f0036003c010801d002e2324463869b297d04b600d8111005e15542a286c901da3f72092c111011d03e633c83fe81eb006c01785550a8a1b2480140db8aaa006c2a2802f0d92400c06ac939001a3f62033c02f1191017e1938dd6805f00bc0078551003a026c06d80f8805f229c2a8854501ea00fc43c84d323ba017c90286af005e1864051850702d6019c4d0820f01a9044e28c876a81b7072c026832b0652036a087c12d007d036e4bf8e4301b6101a085c3171185036e335867300cf00fc007854501ee0d1c006815e8037520c033806d0036131402685510a9a1514013954503062c7c86f861d1cb603ec0a885c5256a120a00dc067003601b4193810f1f460c6c01f80672906013428c8f5f001e15540108545049605bc0af80db25ca046c241944b022600bc0b1810b0e8221e2089c00f0042007400b81672979043e033816881eb00544734067a906003c2a88021003a151400b946701ea019c081948f0d5e450c07d946d01ed03d607a8137007e520c005810f19e22302087c3271f46043a085c8c1127a024466a406781ea04dca41811300ce042a089c32727ca044647e810f805e229a085c5450aa2187401f800f02be03ec18b812c81eb03d409c4105ab8e0f8421b861681f7154400e81cb00c503d6a41804d0a323d7c1958551065200742a68545002e009c07a80ab12fe101c81a843d0a5218fc4a286e51c0e043c24180fb1d56185408285c5039603da082c021027d03ee14e8ca9024a229c00a893512be258457e895c81ef2e2c01f40f5809a0c9c19596c481b70abc46d406d91ce00544534067809a03e421b897e80c7019c01fc0f514d226ec00a8a5f00da00fc01784b708aa018c19380db0d6e142c07b800d246a24b43098243020a1264835915881ef26ec00a8a5f005e01b401f80db03d2296a01fc02f08b200fa031c06d1376005452f80f700c63e8c01f40f794d203d601380f680db042c07d89bb00da03d407d89bb002a297c14e925314b903d653689bb01f6042c52d87ff01ea29a2085c0fb1376005452f802f002629b452e8a5b0562042c1618a5b14ba005452f805f05ba08f4146966d1f02) (ReplayFast.packedGroup 6 0x2c006801b004e0474228810e80ab040c02086e3001a1ba480480f100c601bc035804d0e1206cc640404d8dca1264249800d0036009c38286b70e82033c39f80ff01ae412c03c867f08a20152020c1032d16131438582c725b603c4006801b1f461d04067873f0e7230f402693fd01ca010407a80d7022e40a4005811da85201e48024117a77604548e183a1089e0f7a026c4c50e161cfc00687412d160b1c7d192db004e045c035804d1c1656d407f800301de03640574117ad16131438582c70e7e1d0496d80271c1656d4087c0ef1f8d042e24c8493001a006c0cb810b01aa0ea2086c10d0cb6069a086cfd10cb23d32084c6d520a5024e0db8c3c80db01b404981d5186d04160069701042103b601a8102813f0474084809e8127024c656406580ca0962057c063004e04e44fd4067801a0f02030ce2b00c208240f081d31fb23cb403180732006019c02389af015d019e0f08fd9001a0824039900300c6074c796815f0a8658347ce82571f7d0186715820901da3514006806300e63574030815f0a86583469a82571a7901860318047135e0182032c06703ba077c69c825300c9024e049826304aa3ce2049cdc904ae36fa03ac8b10126078c03a409399f635440ec8d1280ab024c02a40f1898a0692057cf9d04ba37ba03ace7503b633ea016c8530fee0254016404da6ae1c3a025c3b31812303c1d88c0a802731b40069242800f03c40508847000e0c5c09b803f00021a9c7534007800e00fc048803f000e02bc013804d002603c400581170626000c031804b003604ac2bd8075020a28848e489b7140902be098803e80eb4ffc03992a2809b024404a8a1c80970284423800d002d001e42380f1014200fc092812d000e19b42ed861d00163072003c0f1011200fc0508847183a211c0508d190142211c026812d01e20c5c18a822d024a043c025861d02b6001c00480750bbe087433b86a70cf204449ff80af06ce059400494cd2c1e043466581ff198d02be0029247000101d60a981710cee1a9c33c93ff268645a413b8631054202bc099807503f6350a03ac075191d04ce6818d051a0e32340cf8b008263211c0508c1c825b00fc001884701e202840968315183904b609292af108e028468c8d5b03fe3532026c84701e2028401f804d0255043e92b810f0aa61872095c0a1108e039c01f41258af6211c050803f01ce00fc2bd884701e20284026c3170099045e04a8091144503c6423803f014203c467641138aee4f8c9839091043904462bd804702b5041e0118c232c9d00860108016809b013468c40b9810e17a469b409d813a00fc03193f8813b211c05c809d184600fc116890f00c6008a05cc03f00c64eda055c303014101e62a08078814b06242ae4099968e00fa041c50501a501de04c8cbd00ee029202cc0b9087a020c05580590c624252069c4bf0a5902e6043843d233a100a052c0b91929026604c80a4816b1014201848b268901de05a8e33197901ce08180772dda00240068dcf00c64e5c39f884d038e01ca03bc1070bda034c0068dcf00c64e5c2bf884d00ed041eb768009136a034c0068dcf272e018c08881e1020d0446a088062820f34d412a8cda81db34640ea8d58816b38cc05a40d381a6036e39f810281a75bb400481c7001a373c60240c98e8a11b42858ca48183320403140bd9582109c2088bd68173030405d8c90813302fc04c40a59992032405240b78e7e03b2056c42708522b8a031c063001a027653a8015137902667198cc9016e348a04bc0331c823d5a049c0bd0132196405640798a920e8406d40619a6a336c12e8d5c80ab273403c8a8100c2041c02a407980c201540098093152901860c08aa680ab2734571803f0122009c6a28e170141012e025857f28b600d4a0f80008097012c2bd815b0012073c82f8047022e00d418d803f038202e2025c747006b0034005802b006a00fc9ff8e09121e358a01ac00b007e0c745a4800d00c2012c05088ad01a6308c39d873f0e860f2c0888c1f006a3e4ca0d402b80f200ac02a803f1692027464040798056002c01f8b49001a01e43458097227a00d204bc0790d16153c2a5802b00aa0c44005800d004e004c0df895b0392025c2e38e5915c901e60158055001600fc5a4800d049a53fc00c80350e7e04d202ac00d1c12002c01f8b49115a01540208035161601e2088c00d0e761cfc1ed8489055e4a749fe4055846600347048dc3001600fc4f1805513c622b40bc87d50622002c01f816d07ed00ae005800d02ad003e007802a821f003c9fb410b801e4562046c00f01190416007857081f7003c6de40f9801e1aca07ac00f061903ce00792be81b7003c7c240d5801e2c62067c00f219d029e007888681472614ad981d9019d027639f80da812f230c01f4035806a025c12f8b86812f38ec1328df880f3025cb168078812f364c6ca82531b1d00d601a8d9a811f402464040539aba18f46a740118622004401f404d88f23aba011ceaf00a63f62001c023001a301c044803f0006013203bc08f012e095403b8dae812f3124685408f891e07540ed82551a3501ce602808f04aa01ca036c06d012e3df412e8fbc812f01b413182551f35023e79b8d3103a63c12026c089009a3972044c00b020501ce2478db880db37b46e882571bb501966508f3703ba34c2011c02300c7)))) (q (q (ReplayFast.packedGroup 6 0x68c0334013a40a01b2002c013000a009c00983cf005e0014026879b0b7a00dc0d180e8809b490c00983d70af20014181805d1c82474400080ca806f1a0c8ce80d6802700dc921804d000a0f3400980b3001702e4005404d800a00dc2c080071c82011e03f8011018a010201bc005001900be000800520be00bc1e7822f013100be017905f000a034401b80b3001a011c1e34037813a0534026402fa0be00140368005108e04ea002c3db07a20c0c06492430b02417c002817d006251d472080cf005e1afc01b92de805f490c386802f02f61e6a067c00101ea0364065d39726150016064817d07b600c4064814f28ea0014061c0d901e90016064905f029e490c06193970d1209dc2348005019e00040d194fb05ee018c02981f700d503261ed804507020072061c3db0186004c01140c387b60f241ec84eb0166490c02280c30702032a010c021019103ee000822e81ef0e3c077406f80de03ba07ac16100022aa2079c21900a903c6000823481df00040c940d180020342073c00101cd03b6057801106c20102074c66d108e019a073c1390055017e06b8847000d000602f800081cb0284006405d908e035a001c00300b90386001810c8043000c01040df8006319a06dc00309990366001815c8073000c01c40578006015a06bc0031839035600180f68133000c04c40cf80065652065c003188903260018e6c802f000c00b40c3800630ca060c0031dc102de0018748815f000c7e740a380063d2a04fc0030e95025e0018de48127000c7a7408f80063e92046c0031d9102260018f4c810f000c76a408580063cf203fc0031a8901e60018fd680eb000c7c440438006362a012c0031f5500060018075007e00047618c230049000603a807900fe000c01f800b00864bfc0008d8b1e3e06bc0bc81090bad01fe0018079180e08246108155012d01e60018075020e00fa03ac847007501ce001803f0c22593a01dc03b007d01b60018ea680d7000c7e4406780065a8a032c0031fb5018e0018f1e8067000c01940618006345a013c003004d017e001814a80b7000c01285951d8501560018f5680a7000c772404d80063aba025c0031fb101260018d14808f000c636404180063f5201dc00327f100d600195a08063000c761402b8006392a011c003020d0076001964e8023000c65b400d8006008a005c00319a5001e01280038006022408040038006001c031800d020600fc305801d0e7e540471e8e5f04c63672003c10101120284003800d0016373c921934f0126046a005c0a1115a002c0038063001a004494893fd010201f425c850925f6048424d95c5190200c40154011807e000c031800d0c164f4c7e1400782020044001800d00c600fc0038d3d006a3404130825f04a6357466d8e2f01b22c2a01ac035000f00fc0018063001a001c6e780cb27a64cc49218543269e22b40508093049a01b2003c0070057000c01f802b062e182a003c00707ba0f6c06d806318ea0414640402b80062dec01d8b7e802300fc02080030116028c0318011016e011c63a81d7022a380a008c08b0082000c07380a3005606a4031800d00220c5c081873f18ea32040df913c805708bc0158102808f000c73d80631e5e09847884035819600d2020c0cb011600d601e803f001a4e2401a403b80062dec60d8d56806b000c0308f75038634a2018c00d0e7e03a4089401b924e049c0618052800700fc423801b010e4674a548101006248140e38c230bd20214001822d01d9000e18b800302524c341f28489132224ec2a48541001a0cdc1be93c902161c3a018c031240a071c2a78019024500c60068c070181006e423800b0206003401a850d0062308c0e3801900362c2c60187448037018c006805f00360192018c087248600c41f3807f298d00d601d8103001a481490c85e9180e4f2401a403b82060284031800d08aa142c90c8c0717fa02e201ac063055e0034064805e805f123497e4027908e3a9a012c0611ead002e081800b006a040200dc019187a420c77a400b898a018c00d800b0e12431408f81b318e9002e080801b00160c5c9558024801700fc00d84c500c6003403981030e7e1ce4005809f223a046ca628065093601ac7d4809a8037009c00d8102804f00bc031800d1f76454c38486e30362023a00dc00d004e1adc3a0873f1426019c00d84e701ae037c84180ff07ce011c01d8b5900824b6c00180491c1602ba024c7410e7e006c27386b700ce003406b908307ce284c07f80470076010496d8b59004e03ba020c0f10dd21c14634401b8e821adc39c80670e7e03c4006801b019e01041d083e7058e0124b4596192929010601787410d6e1ce4033800d0e7e03c400d80cf0d260384013877916b201040d885bb0006013428c83a509d6382c02580e3158203bc58a404d96b2009c223805b11a600fa020cb590e821adc262873900ce1ad439f80f1001a006c06780270e1e124c24c808d09d617ac1d28041088e016c01f95c900e901060138118805f03c4006801b0082124c24c810300aa00bc38286b7019e06f402380ff01ae01e464d804c805f040c02086e3001a1ba480480f10036018c38485bf0b6e03cc06a80fb132a039426d80d70e8a4ff401f88af0bc200ba072c00d0e1216fc00d80410dc603c408185b701f603544ca8c3d01e64a8c02a92b50926) (ReplayFast.packedGroup 5 0x6c05e401381ae4a1c009402b885a108c00040278a1a00ac050802680571434072400d8056022c016800d0072003c022c1af01f500e6015802d0116001a016c0410056022c286873d001e00b4353857b28ba035ca2d88b52546030a016c0fd0cf203c2015c07f0a1a0282014c1af001d009602c80670072024a008c4c301dd003e0318011001e009402680f100a60282012c06301f606ac03880f0802300ac008800d001e00940314011801e018c008802b004b19e433b804c802300ac0078029009a018c339804b004a00440278077015e01e403f8065005a04ba014c063036203ea012c063034603ea007c02900c603ec007802b001a05dc0d180248053018c050800501e100960148024801f003c015c0f100c5003e00780630cf2011a007c06307b600ac00786790cee2502007c61b127e131c007402b81d60d5c1a9837327a200aa00ac045002a289a031c20d00a9014e22080db01dd013e03c80110316014a015c011008202fc021402980e2018c03c801100a6010405f80c506ca013c015804300fe36ac03d806b014a1edc3c080292522025a031c0710cf219cc03c801100a6012c032804f0b0a03ec01f81bb00ee04bc0fd885110ae018c3da8781027a00a4148809700ea09d490c407786ba036c002906680e3014c3388065040a010c0158dab040601aa01cc0390181019e0cd8189011901660478085030a021a028c08901260d7c051404d871e019a01ed25101dd00be0268015138d008e2118019943e005402c40139b66004c05d80c71ae9004e1908d8c800700fc00180130045000e028843d060600bc28192b9003203bc01e80fb0362000a028c03d015610f400980771862035201ec02f09ae10f4028840106b200f2028c051007b00f400c8013087a01c40d981af0d0900660558303005e140c95c84d7002610f41a984bb24fe1aa41c586710031019e00180ee800300040714061800207d202dc001172101660008b94809b0004550404580022e7201bc001154d006694380d48027004c01b8669087a006201bc43d002619a405a8303240219dc02c8016805f10f40694019adae03bc18192472a6a03b2009c43d0606004c87d80ef248e54d40014013815600fc21e8303003200bc0a186a7007a1a0c2ed8635014e004c30e402f805e19b44238016805f10f40174019887a15ec00c802f816a416c03640198af600ba004c5e10396416c0048019072500be33680608027050c06f87210a0e03e405b400b801618241ed8005240a035a005c005000e0f44002805b0d010016002800b008a01f404d400b8026001426f84e309b6002a009c3db0c1219b4902801320be)) (q (ReplayFast.packedGroup 4 0x9e00f80d10452009c02a401f8032039a00ec01d01cd002e005801e804f1924490401b8c92006a011c66d003d007621a8006802b010420b80148007000c00f4015885a0052007c00f01420f5461180fb00520072007c0a11846020c010801f001e03ec02291fb12aa01bc020801d010210b420b866d08060052010c64901e10016002803c80330c0c00f400d801a006200fc181006d00260a380088037000430d4019871603ba009c06901dd00361aa80ee800f00bc05483eb0162010a002c43f01dd00060008005000e00340094005800a42a401d40138002017a006c09f0e460734018400580ba000607d802901e20004003800d0bd20012006c07301420082002c847013d00060068001060603c2000c00d000203bc20b842f085a001c5718611000a40bc00a400d800203bc015800101de105c211842f0046000c06e805a8003000420480f101f6184400285bd13020f8c1c783a323f500060508001012201fa000c00d002603ec0508001012a01fa000c0010836007c50c4013815a00042188018801b492407840078026142c2868027257200342048507014200ac077800701f606bc00d40138a16143401392b9001a102428384d70e7a028401580ef002603ec353801b83620e3a009d2b90812035c45a80130d061aa4a2e85bd0222) (q (ReplayFast.packedGroup 2 0x1340d7806f001e0f8c036802300120052007c00f001b001400e80170016007c07b806f0022004c068800d02e2009200fc20d002e0074005800500a1005e00e8005002e088c0708f74802f012400e801f002e4a1c02b401f800a00740664005804e007c00e8033008214142178004804f009c0da80f3003d) (ReplayFast.packedGroup 1 0xfc0008061000a000c00d80348007039c0018006800b00fc00680210032002c07d8005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31630 : (runProg 6 (evenMask 217) (s31630,get4 s31630 0) p31630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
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
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h23 h29 h30 h64 h72 h76 h78 h79 h86 h87 h92 h93 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R (R Z7848 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u23 Z1164 23),(R Z5133 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2044,(R Z6062 u92 92),Z2044,Z2044⟩,⟨Z2756,(R Z7305 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,(R (R Z5243 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u43 Z2223 43),Z6664,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2890 u128 128),(R Z7425 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z512,(R (R Z4240 u15 15) u79 79),Z512,Z512⟩,⟨Z1625,Z5362,Z1625,Z1625⟩,⟨(R u45 Z2339 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3077 u64 64),(R Z7579 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z994,Z4620,Z994,Z994⟩,⟨Z1877,Z5687,Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z7133 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1216,(R Z5169 u78 78),Z1216,Z1216⟩,⟨Z2061,(R Z6244 u16 16),Z2061,Z2061⟩,⟨Z2787,(R (R Z7334 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3885,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z1407 u92 92),(R (R Z5270 u15 15) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2962,(R Z7451 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4344 u86 86),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5446 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z6974,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3137 109),Z7608,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1015,Z4696,Z1015,Z1015⟩,⟨(R u109 Z1924 109),Z5776,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2649,Z7190,Z2649,Z2649⟩,⟨Z3452,(R (R Z7733 u30 30) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z5193 u15 15) u79 79) u86 86),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2087,(R (R Z6348 u64 64) u128 128),Z2087,Z2087⟩,⟨(R Z2836 u87 87),(R (R Z7363 u16 16) u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4172 u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1437 u12 12),(R (R Z5286 u15 15) u79 79),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u107 Z2276 107),Z6888,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2989,(R (R Z7488 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4456,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,(R Z5496 u86 86),Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R Z7005 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3203,(R Z7647 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R (R Z5063 u15 15) u78 78) u79 79),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1968,Z5804,Z1968,Z1968⟩,⟨Z2675,(R Z7228 u92 92),Z2675,Z2675⟩,⟨Z3533,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1322,(R (R (R Z5213 u15 15) u79 79) u86 86),Z1322,Z1322⟩,⟨Z2176,(R (R Z6534 u30 30) u92 92),Z2176,Z2176⟩,⟨Z2863,Z7399,Z2863,Z2863⟩⟩,⟨⟨Z459,(R (R Z4213 u15 15) u79 79),Z459,Z459⟩,⟨(R u29 (R u23 Z1574 23) 29),(R (R Z5302 u15 15) u79 79),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2323 109),(R Z6919 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3019 43),(R Z7534 u30 30),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z936,Z4568,Z936,Z936⟩,⟨Z1850,Z5639,Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3258 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1111,(R Z5087 u78 78),Z1111,Z1111⟩,⟨Z1991,Z5859,Z1991,Z1991⟩,⟨(R u113 Z2714 113),(R Z7257 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3595,Z7813,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,(R Z5149 u78 78),Z1201,Z1201⟩,⟨Z2049,Z6074,Z2049,Z2049⟩,⟨Z2763,(R Z7312 u16 16),Z2763,Z2763⟩⟩,⟨⟨Z244,Z3873,Z244,Z244⟩,⟨(R Z1357 u92 92),(R (R Z5248 u15 15) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2227 107),Z6713,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),Z7432,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4248 u15 15) u79 79),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5407,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z6959,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z998,Z4632,Z998,Z998⟩,⟨Z1882,Z5705,Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z7142 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3392,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1220 8),(R Z5174 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2065 8),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u23 Z2802 23),(R (R Z7344 u16 16) u30 30),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4126 u78 78),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R Z1411 u92 92),(R (R Z5274 u15 15) u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6808 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2971,(R Z7457 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R Z4356 u86 86),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5451 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2476,(R (R Z6981 u64 64) u128 128),Z2476,Z2476⟩,⟨(R Z3153 u93 93),Z7619,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z1021,Z4704,Z1021,Z1021⟩,⟨(R u109 Z1936 109),Z5781,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2653,Z7194,Z2653,Z2653⟩,⟨Z3458,(R (R Z7739 u30 30) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1302 u93 93),(R (R Z5199 u15 15) u79 79),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2097 u72 72),(R (R Z6446 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,(R (R Z7368 u16 16) u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z372 8),(R Z4184 u78 78),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5290 u15 15) u79 79),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2300 45),Z6895,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2993,(R Z7503 u30 30),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R Z5502 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z7012,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3207 u128 128),(R Z7652 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z5067 u15 15) u78 78) u79 79),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1976,Z5812,Z1976,Z1976⟩,⟨Z2679,Z7236,Z2679,Z2679⟩,⟨Z3561,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3826,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1329 u30 30),(R (R (R Z5217 u15 15) u79 79) u86 86),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2195,(R Z6588 u30 30),Z2195,Z2195⟩,⟨Z2867,(R (R Z7410 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z477,(R (R Z4218 u15 15) u79 79),Z477,Z477⟩,⟨(R u23 Z1581 23),(R (R Z5306 u15 15) u79 79),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2327 109),(R Z6927 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3035 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z960,Z4584,Z960,Z960⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z7095,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,(R (R Z7677 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u23 Z1150 23),(R (R Z5094 u78 78) u86 86),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1995,Z5865,Z1995,Z1995⟩,⟨(R u113 Z2725 113),Z7270,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3615,Z7818,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1206 23),(R Z5156 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u8 Z2053 8),Z6094,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2774,(R Z7321 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z261 8),Z3877,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1362,(R (R Z5252 u15 15) u79 79),Z1362,Z1362⟩,⟨(R u107 Z2232 107),Z6719,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,Z7436,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z593 76),Z4296,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1653,(R Z5433 u86 86),Z1653,Z1653⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6963,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1002,Z4648,Z1002,Z1002⟩,⟨Z1887,Z5761,Z1887,Z1887⟩,⟨(R u113 Z2614 113),(R Z7175 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3397,Z7708,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z5182 u78 78),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u8 Z2069 8),Z6306,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2816,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4144 u78 78),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1417,(R (R Z5278 u15 15) u79 79),Z1417,Z1417⟩,⟨(R u43 Z2250 43),(R Z6849 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2978,Z7464,Z2978,Z2978⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4368 u86 86),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1754,(R Z5476 u86 86),Z1754,Z1754⟩,⟨(R Z2484 u128 128),Z6988,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7633 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1028,Z4720,Z1028,Z1028⟩,⟨Z1955,Z5787,Z1955,Z1955⟩,⟨Z2663,Z7216,Z2663,Z2663⟩,⟨Z3495,(R Z7746 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R (R Z5203 u15 15) u79 79),Z1307,Z1307⟩,⟨(R Z2101 u72 72),(R Z6454 u92 92),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2846,(R Z7379 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4191 u15 15) u79 79),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1558,(R (R Z5294 u15 15) u79 79),Z1558,Z1558⟩,⟨(R u45 Z2311 45),Z6904,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2997,(R Z7512 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z906,Z4490,Z906,Z906⟩,⟨(R u43 Z1804 43),Z5593,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2516 113),Z7023,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3232 u64 64),(R Z7656 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1096,(R (R (R Z5071 u15 15) u78 78) u79 79),Z1096,Z1096⟩,⟨Z1982,Z5829,Z1982,Z1982⟩,⟨(R u49 Z2686 49),Z7244,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3570,(R Z7782 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3831,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1339,(R (R (R Z5221 u15 15) u79 79) u86 86),Z1339,Z1339⟩,⟨Z2204,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2204,Z2204⟩,⟨Z2873,(R Z7414 u30 30),Z2873,Z2873⟩⟩,⟨⟨Z484,(R (R Z4226 u15 15) u79 79),Z484,Z484⟩,⟨(R u23 Z1590 23),(R (R Z5310 u15 15) u79 79),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2331 45),Z6934,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3044 107),Z7567,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4592,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1863,Z5666,Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z7112,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3324,Z7682,Z3324,Z3324⟩⟩,⟨⟨(R u23 Z1155 23),(R (R Z5099 u78 78) u86 86),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2017,Z5869,Z2017,Z2017⟩,⟨Z2737,(R (R Z7292 u64 64) u128 128),Z2737,Z2737⟩,⟨Z3619,Z7833,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5165 u78 78),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨Z2057,(R (R Z6165 u64 64) u128 128),Z2057,Z2057⟩,⟨(R Z2783 u86 86),(R Z7327 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z272,Z3881,Z272,Z272⟩,⟨Z1383,(R (R Z5256 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u107 Z2236 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2952,(R (R Z7444 u30 30) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z609 76),(R Z4322 u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5438 u86 86),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6970 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7601 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1006,Z4684,Z1006,Z1006⟩,⟨(R u45 Z1892 45),Z5766,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2645,(R Z7184 u16 16),Z2645,Z2645⟩,⟨Z3417,(R (R Z7726 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5188 u78 78),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2080,Z6334,Z2080,Z2080⟩,⟨Z2827,(R (R Z7358 u16 16) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z356 8),(R Z4160 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1424,(R (R Z5282 u15 15) u79 79),Z1424,Z1424⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6863,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2985,Z7475,Z2985,Z2985⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),Z4448,(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨Z1771,(R Z5487 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R Z6997 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3191,Z7641,Z3191,Z3191⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z5057 u15 15) u78 78) u79 79),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1964,Z5797,Z1964,Z1964⟩,⟨Z2671,Z7223,Z2671,Z2671⟩,⟨Z3506,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,(R (R Z5207 u15 15) u79 79),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6486,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4202 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z5298 u15 15) u79 79),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2316 109),Z6913,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3009 43),(R Z7526 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z931 u86 86),Z4508,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u107 Z1828 107),Z5615,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R (R Z7033 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3237,Z7663,Z3237,Z3237⟩⟩,⟨⟨Z1102,(R Z5082 u78 78),Z1102,Z1102⟩,⟨Z1987,Z5843,Z1987,Z1987⟩,⟨(R u49 Z2700 49),(R Z7249 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3589,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,(R (R Z5239 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u43 Z2212 43),Z6630,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,Z7421,Z2882,Z2882⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4233 u15 15) u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5324 u86 86),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u45 Z2335 45),Z6938,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3073 u64 64),Z7574,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z990,Z4604,Z990,Z990⟩,⟨Z1869,Z5674,Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R Z7119 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3328,(R (R Z7687 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u23 Z1160 23),(R Z5128 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2022,(R Z6037 u16 16),Z2022,Z2022⟩,⟨Z2749,(R (R Z7297 u16 16) u92 92),Z2749,Z2749⟩,⟨Z3635,(R (R Z7839 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R (R Z7851 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u23 Z1166 23),(R Z5135 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2046,(R Z6064 u92 92),Z2046,Z2046⟩,⟨Z2757,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u92 92),(R (R Z5244 u15 15) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2224 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2891 u128 128),Z7426,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4242 u15 15) u79 79),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1630,Z5378,Z1630,Z1630⟩,⟨(R u109 Z2356 109),(R Z6949 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3078 u64 64),Z7580,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z995,Z4624,Z995,Z995⟩,⟨Z1879,Z5697,Z1879,Z1879⟩,⟨(R u49 Z2576 49),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3359,(R Z7697 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1217 8),(R Z5170 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2062 8),(R Z6248 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2795,(R Z7338 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3886,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1408 u92 92),(R (R Z5271 u15 15) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),Z6781,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4346 u86 86),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5448 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6976,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),Z7610,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1016,Z4697,Z1016,Z1016⟩,⟨(R u109 Z1925 109),Z5777,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,Z7191,Z2650,Z2650⟩,⟨Z3454,(R (R Z7735 u30 30) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1278,(R (R Z5195 u15 15) u79 79),Z1278,Z1278⟩,⟨Z2089,(R Z6412 u92 92),Z2089,Z2089⟩,⟨(R Z2837 u87 87),(R (R Z7365 u16 16) u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4174 u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1477 29),(R (R Z5287 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6889,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2990,Z7489,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4460,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z5498 u86 86),Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R Z7006 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3204,(R Z7648 u92 92),Z3204,Z3204⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R (R (R Z5064 u15 15) u78 78) u79 79),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1969,Z5807,Z1969,Z1969⟩,⟨Z2676,(R Z7229 u30 30),Z2676,Z2676⟩,⟨Z3543,(R Z7770 u30 30),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3817,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1323,(R (R (R Z5214 u15 15) u79 79) u86 86),Z1323,Z1323⟩,⟨Z2177,(R Z6556 u92 92),Z2177,Z2177⟩,⟨(R Z2864 u64 64),(R Z7401 u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z465,(R (R Z4214 u15 15) u79 79),Z465,Z465⟩,⟨(R u29 Z1576 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2324 109),(R Z6920 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3028 107),(R Z7536 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u23 Z941 23),Z4572,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1853,Z5642,Z1853,Z1853⟩,⟨(R u49 Z2527 49),(R Z7073 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3260 u128 128),Z7673,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1114,(R (R Z5089 u78 78) u86 86),Z1114,Z1114⟩,⟨Z1992,Z5860,Z1992,Z1992⟩,⟨(R u113 Z2718 113),(R Z7263 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3596,(R (R Z7814 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1203 23),(R Z5151 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2050,Z6078,Z2050,Z2050⟩,⟨Z2768,(R Z7316 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R Z1359 u92 92),(R (R Z5249 u15 15) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6715 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4250 u15 15) u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5412,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),Z6960,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7589 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z999,Z4636,Z999,Z999⟩,⟨Z1884,Z5706,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3393,Z7705,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1221 8),(R Z5179 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2066,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2066,Z2066⟩,⟨(R u23 Z2807 23),(R Z7347 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4128 u78 78),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1412,(R (R Z5275 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u43 Z2245 43),Z6821,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,(R Z7458 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4360 u86 86),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5453 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,(R Z6982 u92 92),Z2479,Z2479⟩,⟨Z3158,Z7628,Z3158,Z3158⟩⟩,⟨⟨Z1022,Z4708,Z1022,Z1022⟩,⟨Z1939,Z5783,Z1939,Z1939⟩,⟨Z2654,Z7200,Z2654,Z2654⟩,⟨Z3488,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R (R Z5200 u15 15) u79 79),Z1304,Z1304⟩,⟨(R Z2098 u72 72),(R (R Z6448 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z376 8),(R Z4188 u78 78),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5291 u15 15) u79 79),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2301 45),Z6898,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2994,Z7504,Z2994,Z2994⟩⟩,⟨⟨Z883,Z4476,Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z5503 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),Z7014,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3208 u128 128),(R Z7653 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5068 u15 15) u78 78) u79 79),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1979,Z5818,Z1979,Z1979⟩,⟨Z2680,(R (R Z7237 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3563,(R Z7776 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3827,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1330 u30 30),(R (R (R Z5218 u15 15) u79 79) u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2201,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2201,Z2201⟩,⟨Z2869,Z7411,Z2869,Z2869⟩⟩,⟨⟨Z478,(R (R Z4220 u15 15) u79 79),Z478,Z478⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z5307 u15 15) u79 79),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2328 109),(R Z6928 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3037 107),Z7546,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z971,Z4585,Z971,Z971⟩,⟨Z1860,Z5650,Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R Z7098 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3317,Z7678,Z3317,Z3317⟩⟩,⟨⟨(R u23 Z1151 23),(R (R Z5096 u78 78) u86 86),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1996,Z5866,Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3616,(R (R Z7822 u64 64) u128 128),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 (R u8 Z1207 8) 23),(R Z5162 u78 78),(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2054,(R (R Z6097 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2777,(R (R Z7322 u16 16) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z262 8),Z3878,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1365,(R (R Z5253 u15 15) u79 79),Z1365,Z1365⟩,⟨(R u107 Z2233 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,Z7440,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z596 76),Z4312,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1654,(R Z5434 u86 86),Z1654,Z1654⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6965,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3105,(R Z7597 u30 30),Z3105,Z3105⟩⟩,⟨⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1888,Z5763,Z1888,Z1888⟩,⟨(R u113 Z2616 113),(R Z7177 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3399,Z7709,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5184 u78 78),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2076,(R Z6316 u30 30),Z2076,Z2076⟩,⟨Z2818,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4152 u78 78),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1418,(R (R Z5279 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u107 Z2269 107),(R Z6850 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2979,Z7466,Z2979,Z2979⟩⟩,⟨⟨(R Z696 u30 30),Z4424,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1755,(R Z5478 u86 86),Z1755,Z1755⟩,⟨(R Z2485 u128 128),Z6990,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7634 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1031,Z4724,Z1031,Z1031⟩,⟨Z1956,Z5789,Z1956,Z1956⟩,⟨Z2665,(R Z7217 u92 92),Z2665,Z2665⟩,⟨Z3496,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,(R (R Z5204 u15 15) u79 79),Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6456 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4192 u15 15) u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5295 u15 15) u79 79),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2312 45),Z6905,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2998,(R Z7513 u30 30),Z2998,Z2998⟩⟩,⟨⟨Z907,Z4492,Z907,Z907⟩,⟨(R u107 Z1815 107),Z5597,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3234 u64 64),(R Z7657 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1098,(R (R (R Z5072 u15 15) u78 78) u79 79),Z1098,Z1098⟩,⟨Z1984,Z5830,Z1984,Z1984⟩,⟨(R u49 Z2687 49),Z7246,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3572,(R Z7783 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3848,Z194,Z194⟩,⟨Z1340,(R (R Z5235 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2205,Z6616,Z2205,Z2205⟩,⟨Z2876,Z7415,Z2876,Z2876⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4228 u15 15) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1605,(R (R Z5311 u15 15) u79 79),Z1605,Z1605⟩,⟨(R u45 Z2332 45),Z6935,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3045 107),(R Z7568 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z986,Z4596,Z986,Z986⟩,⟨Z1864,Z5667,Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z7114,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,Z7683,Z3325,Z3325⟩⟩,⟨⟨(R u23 Z1156 23),(R (R Z5100 u78 78) u86 86),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2018,Z5870,Z2018,Z2018⟩,⟨Z2743,(R Z7294 u16 16),Z2743,Z2743⟩,⟨Z3620,Z7834,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1212,(R Z5166 u78 78),Z1212,Z1212⟩,⟨(R u8 Z2058 8),(R (R Z6168 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2784 u86 86),(R Z7328 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3882,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1385,(R (R Z5257 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u107 Z2237 107),(R Z6766 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2958,(R Z7445 u92 92),Z2958,Z2958⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4324 u86 86),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5439 u86 86),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6971,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7602 u30 30),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1007,Z4688,Z1007,Z1007⟩,⟨(R u45 Z1899 45),Z5767,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2646,(R Z7186 u16 16),Z2646,Z2646⟩,⟨Z3418,Z7728,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R Z5189 u78 78),Z1254,Z1254⟩,⟨Z2081,Z6336,Z2081,Z2081⟩,⟨Z2830,(R (R Z7360 u16 16) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z357 8),(R Z4166 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1426,(R (R Z5283 u15 15) u79 79),Z1426,Z1426⟩,⟨(R u107 Z2273 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2986,(R (R Z7478 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R Z5491 u86 86),Z1774,Z1774⟩,⟨(R u49 Z2496 49),(R Z6999 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3193,(R (R Z7642 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R Z1039 u92 92),(R (R (R (R Z5058 u15 15) u78 78) u79 79) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1965,Z5798,Z1965,Z1965⟩,⟨Z2672,Z7225,Z2672,Z2672⟩,⟨Z3509,(R Z7763 u92 92),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1316,(R (R (R Z5209 u15 15) u79 79) u86 86),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z7393 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4204 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R Z5299 u15 15) u79 79),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2317 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3011 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z932 u86 86),Z4512,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1833,Z5623,Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3248,Z7665,Z3248,Z3248⟩⟩,⟨⟨Z1105,(R Z5083 u78 78),Z1105,Z1105⟩,⟨Z1988,Z5845,Z1988,Z1988⟩,⟨(R u113 Z2708 113),(R Z7253 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3591,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R (R Z5240 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u43 Z2213 43),Z6638,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,(R (R Z7422 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4234 u15 15) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5347,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2336 45),Z6940,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3074 u64 64),Z7576,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z991,Z4608,Z991,Z991⟩,⟨Z1870,Z5679,Z1870,Z1870⟩,⟨(R u113 Z2555 113),Z7120,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3337,(R Z7689 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u23 Z1161 23),(R Z5129 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2028,Z6042,Z2028,Z2028⟩,⟨Z2750,(R (R Z7298 u16 16) u30 30),Z2750,Z2750⟩,⟨Z3637,(R (R Z7841 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1167 23),(R Z5137 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,Z6070,Z2047,Z2047⟩,⟨Z2760,(R Z7307 u16 16),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1355 u92 92),(R (R Z5245 u15 15) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2225 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u128 128),Z7429,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4244 u15 15) u79 79),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5381,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2357 109),Z6951,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,Z7584,Z3080,Z3080⟩⟩,⟨⟨Z996,Z4626,Z996,Z996⟩,⟨Z1880,Z5699,Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R Z7137 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3375,(R Z7699 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u8 Z1218 8),(R Z5171 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2063,(R Z6270 u16 16),Z2063,Z2063⟩,⟨(R u23 Z2796 23),(R Z7339 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z4122 u15 15) u78 78) u79 79),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1409 u92 92),(R (R Z5272 u15 15) u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,(R (R Z6792 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2965,(R Z7453 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z618,(R Z4348 u86 86),Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5449 u86 86),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6978,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3143 109),(R (R Z7611 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1018,Z4699,Z1018,Z1018⟩,⟨(R u109 Z1930 109),Z5778,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R Z7192 u92 92),Z2651,Z2651⟩,⟨Z3455,(R (R Z7736 u30 30) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1284,(R (R Z5196 u15 15) u79 79),Z1284,Z1284⟩,⟨Z2092,(R Z6416 u30 30),Z2092,Z2092⟩,⟨(R Z2838 u87 87),(R (R Z7366 u16 16) u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4176 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R u29 Z1487 29) u30 30),(R (R Z5288 u15 15) u79 79),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6892 u30 30),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2991,(R Z7492 u30 30),Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4464,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5499 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3205 u128 128),(R Z7650 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R (R (R Z5065 u15 15) u78 78) u79 79),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1970,Z5809,Z1970,Z1970⟩,⟨Z2677,Z7230,Z2677,Z2677⟩,⟨Z3553,(R Z7773 u30 30),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3818,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,(R (R (R Z5215 u15 15) u79 79) u86 86),Z1327,Z1327⟩,⟨Z2178,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2178,Z2178⟩,⟨(R Z2865 u64 64),Z7403,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z466,(R (R Z4215 u15 15) u79 79),Z466,Z466⟩,⟨(R u23 Z1577 23),(R (R Z5304 u15 15) u79 79),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2325 109),(R (R Z6923 u16 16) u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u23 Z953 23),Z4576,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1856,Z5644,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z7086 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3261 u128 128),Z7674,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z1119 u30 30),(R (R Z5090 u78 78) u86 86),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1993,Z5862,Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R (R Z7816 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),(R Z5152 u78 78),(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2051,Z6085,Z2051,Z2051⟩,⟨Z2771,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z249 8),Z3875,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1360,(R (R Z5250 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u107 Z2229 107),Z6717,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z7434 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4252 u15 15) u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5413,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),(R Z6961 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3102 u92 92),(R Z7593 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1000,Z4640,Z1000,Z1000⟩,⟨Z1885,Z5707,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3394,Z7706,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1245,(R Z5180 u78 78),Z1245,Z1245⟩,⟨(R u8 Z2067 8),Z6302,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2808,(R Z7349 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z4140 u78 78),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1414,(R (R Z5276 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u43 Z2247 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,(R Z7459 u30 30),Z2975,Z2975⟩⟩,⟨⟨(R Z693 u16 16),(R Z4364 u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R Z5473 u86 86),Z1731,Z1731⟩,⟨(R Z2482 u128 128),(R Z6983 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3179 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1025,Z4712,Z1025,Z1025⟩,⟨Z1943,Z5785,Z1943,Z1943⟩,⟨Z2659,(R (R Z7201 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3491,(R Z7744 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1305 u93 93),(R (R Z5201 u15 15) u79 79),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2099 u72 72),Z6450,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2843,(R Z7373 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4189 u15 15) u79 79),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5292 u15 15) u79 79),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2995,Z7507,Z2995,Z2995⟩⟩,⟨⟨Z894,Z4480,Z894,Z894⟩,⟨(R u43 Z1792 43),(R Z5505 u86 86),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2513 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3210 u128 128),(R Z7654 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R Z5069 u15 15) u78 78) u79 79),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1980,Z5819,Z1980,Z1980⟩,⟨Z2681,(R Z7238 u92 92),Z2681,Z2681⟩,⟨Z3564,(R Z7777 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3829,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1333 u30 30),(R (R (R Z5219 u15 15) u79 79) u86 86),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2202,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2202,Z2202⟩,⟨Z2870,Z7412,Z2870,Z2870⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4222 u15 15) u79 79),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1585 29),(R (R Z5308 u15 15) u79 79),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2329,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2329,Z2329⟩,⟨(R u107 Z3041 107),Z7553,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4587,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1861,Z5663,Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z7101,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3321,Z7679,Z3321,Z3321⟩⟩,⟨⟨(R u23 Z1152 23),(R (R Z5097 u78 78) u86 86),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2006,Z5867,Z2006,Z2006⟩,⟨Z2734,Z7288,Z2734,Z2734⟩,⟨Z3617,(R (R Z7829 u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5163 u78 78),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2055,(R (R Z6098 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2781,(R (R Z7323 u16 16) u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),Z3879,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1381,(R (R Z5254 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u107 Z2234 107),Z6736,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,Z7442,Z2947,Z2947⟩⟩,⟨⟨(R u76 Z602 76),(R Z4318 u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1659,(R Z5435 u86 86),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6967,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 Z3108 45),(R Z7598 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1004,Z4676,Z1004,Z1004⟩,⟨Z1889,Z5764,Z1889,Z1889⟩,⟨(R u113 Z2617 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3412,Z7710,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5185 u78 78),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2077,Z6318,Z2077,Z2077⟩,⟨Z2819,(R (R Z7354 u16 16) u92 92),Z2819,Z2819⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4156 u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1420,(R (R Z5280 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u107 Z2270 107),(R Z6851 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2983,(R (R Z7467 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4432,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1756,(R Z5480 u86 86),Z1756,Z1756⟩,⟨(R Z2486 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3183 u30 30),Z7635,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1034,Z4728,Z1034,Z1034⟩,⟨Z1959,Z5791,Z1959,Z1959⟩,⟨Z2668,(R Z7218 u30 30),Z2668,Z2668⟩,⟨Z3498,(R Z7748 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1310,(R (R Z5205 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6462,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4194 u15 15) u79 79) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5296 u15 15) u79 79),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),(R Z6908 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,(R (R Z7522 u30 30) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z924,Z4496,Z924,Z924⟩,⟨(R u107 Z1818 107),Z5611,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R Z7658 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1099,(R Z5076 u78 78),Z1099,Z1099⟩,⟨Z1985,Z5834,Z1985,Z1985⟩,⟨(R u49 Z2688 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3574,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3849,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R (R Z5237 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2206,(R (R Z6626 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2878,Z7417,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4230 u15 15) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z5312 u15 15) u79 79),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2333 45),(R Z6936 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3052,(R Z7569 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R Z988 u87 87),Z4598,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,Z5669,Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3326,(R (R Z7684 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u23 Z1158 23),(R (R Z5101 u78 78) u86 86),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2020,Z5871,Z2020,Z2020⟩,⟨Z2745,(R Z7295 u16 16),Z2745,Z2745⟩,⟨Z3632,(R (R Z7836 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1213 8),(R Z5167 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2059 8),(R (R Z6232 u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2785 u86 86),(R Z7330 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3883,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1397,(R (R Z5268 u15 15) u79 79),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2959,(R Z7448 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4336 u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5440 u86 86),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2435,(R Z6972 u92 92),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7603 u30 30),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1008,Z4690,Z1008,Z1008⟩,⟨Z1913,Z5769,Z1913,Z1913⟩,⟨Z2647,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3420,(R (R Z7729 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R Z5191 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨Z2834,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u8 Z359 8),(R Z4168 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1428,(R (R Z5284 u15 15) u79 79),Z1428,Z1428⟩,⟨(R u107 Z2274 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2987,Z7484,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4452,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R Z5494 u86 86),Z1775,Z1775⟩,⟨(R u49 Z2505 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3201,(R (R Z7643 u30 30) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z5060 u15 15) u78 78) u79 79),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1966,Z5799,Z1966,Z1966⟩,⟨Z2673,(R (R Z7226 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3527,(R Z7764 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1317,(R (R (R Z5210 u15 15) u79 79) u86 86),Z1317,Z1317⟩,⟨Z2155,(R (R Z6492 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2859,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4206 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,(R (R Z5300 u15 15) u79 79),Z1572,Z1572⟩,⟨(R u109 Z2320 109),(R Z6917 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3016 43),(R Z7531 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z933,Z4556,Z933,Z933⟩,⟨Z1837,Z5632,Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3250,(R (R Z7666 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨Z1107,(R Z5084 u78 78),Z1107,Z1107⟩,⟨Z1989,Z5857,Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R Z7255 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3593,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1351,(R (R Z5241 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u43 Z2214 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2887 u128 128),Z7423,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z505,(R (R Z4236 u15 15) u79 79),Z505,Z505⟩,⟨(R (R Z1623 u79 79) u87 87),Z5353,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u45 Z2337 45),Z6942,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z992,Z4612,Z992,Z992⟩,⟨Z1875,Z5681,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,(R Z7693 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u23 Z1162 23),(R Z5130 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2032,Z6044,Z2032,Z2032⟩,⟨Z2754,(R Z7301 u16 16),Z2754,Z2754⟩,⟨Z3639,Z7843,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3660,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1173 23),(R Z5148 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2048,Z6072,Z2048,Z2048⟩,⟨Z2762,(R (R Z7311 u16 16) u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),(R (R Z5246 u15 15) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2226 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),Z7430,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4246 u15 15) u79 79),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5404,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2358 109),Z6954,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u128 128),Z7586,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z997,Z4628,Z997,Z997⟩,⟨Z1881,Z5701,Z1881,Z1881⟩,⟨(R u113 Z2602 113),(R Z7139 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3378,(R Z7702 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1219,(R Z5173 u78 78),Z1219,Z1219⟩,⟨(R u8 Z2064 8),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u23 Z2797 23),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z300,(R (R (R Z4124 u15 15) u78 78) u79 79),Z300,Z300⟩,⟨(R Z1410 u92 92),(R (R Z5273 u15 15) u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),Z6807,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2970,(R Z7455 u30 30),Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4352 u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5450 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6980,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3145 109),(R (R Z7617 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1019,Z4700,Z1019,Z1019⟩,⟨(R u109 Z1931 109),Z5780,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,(R Z7193 u30 30),Z2652,Z2652⟩,⟨Z3456,(R (R Z7738 u30 30) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1301 u93 93),(R (R Z5198 u15 15) u79 79),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2096,Z6428,Z2096,Z2096⟩,⟨(R Z2839 u87 87),(R (R Z7367 u16 16) u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4180 u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z5289 u15 15) u79 79),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2299 45),Z6893,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2992,(R Z7502 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R Z5500 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z7009,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z5066 u15 15) u78 78) u79 79),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1975,Z5811,Z1975,Z1975⟩,⟨Z2678,Z7234,Z2678,Z2678⟩,⟨Z3560,(R Z7774 u30 30),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3823,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1328 u30 30),(R (R (R Z5216 u15 15) u79 79) u86 86),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2180,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2180,Z2180⟩,⟨(R Z2866 u64 64),Z7406,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4216 u15 15) u79 79),Z476,Z476⟩,⟨Z1579,(R (R Z5305 u15 15) u79 79),Z1579,Z1579⟩,⟨(R u109 Z2326 109),(R Z6925 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3033 107),Z7543,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u23 Z954 23),Z4580,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1858,Z5647,Z1858,Z1858⟩,⟨(R u49 Z2529 49),Z7091,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3262 u128 128),Z7675,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u23 Z1149 23),(R (R Z5093 u78 78) u86 86),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1994,Z5863,Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z7268,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3614,(R (R Z7817 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1205 23),(R Z5154 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2052,Z6086,Z2052,Z2052⟩,⟨Z2772,(R Z7320 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z258 8),Z3876,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1361,(R (R Z5251 u15 15) u79 79),Z1361,Z1361⟩,⟨(R u107 Z2230 107),Z6718,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R Z7435 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z592 76),Z4284,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5431 u86 86),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),(R Z6962 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7595 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1001,Z4644,Z1001,Z1001⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z7173 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3395,Z7707,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5181 u78 78),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2068 8),Z6304,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2815,(R Z7351 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4142 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1415,(R (R Z5277 u15 15) u79 79),Z1415,Z1415⟩,⟨(R u43 Z2248 43),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2976,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4366 u86 86),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1742,(R Z5475 u86 86),Z1742,Z1742⟩,⟨Z2483,Z6984,Z2483,Z2483⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1027,Z4716,Z1027,Z1027⟩,⟨Z1947,Z5786,Z1947,Z1947⟩,⟨Z2662,Z7215,Z2662,Z2662⟩,⟨Z3493,(R Z7745 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1306 u93 93),(R (R Z5202 u15 15) u79 79),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2100 u72 72),Z6452,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2844,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4190 u15 15) u79 79),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1492 29),(R (R Z5293 u15 15) u79 79),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2310 45),Z6902,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2996,(R (R Z7511 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z905,Z4484,Z905,Z905⟩,⟨(R u43 Z1793 43),(R Z5507 u86 86),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2515 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,(R Z7655 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5070 u15 15) u78 78) u79 79),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1981,Z5828,Z1981,Z1981⟩,⟨(R u49 Z2682 49),Z7240,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3566,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3830,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1338,(R (R (R Z5220 u15 15) u79 79) u86 86),Z1338,Z1338⟩,⟨Z2203,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2203,Z2203⟩,⟨Z2872,(R Z7413 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4224 u15 15) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z5309 u15 15) u79 79),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2330 45),Z6933,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3042 107),Z7561,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z984 u87 87),Z4589,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1862,Z5664,Z1862,Z1862⟩,⟨(R u113 Z2549 113),(R Z7109 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3322,(R (R Z7681 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u23 Z1154 23),(R (R Z5098 u78 78) u86 86),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2012,Z5868,Z2012,Z2012⟩,⟨Z2736,(R (R Z7289 u64 64) u128 128),Z2736,Z2736⟩,⟨Z3618,(R (R Z7832 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1210 23),(R Z5164 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u8 Z2056 8),Z6148,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2782 u86 86),(R Z7325 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1382,(R (R Z5255 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u107 Z2235 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2949,(R (R Z7443 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z604 76),(R Z4320 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1665,(R Z5437 u86 86),Z1665,Z1665⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6969,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7599 u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1005,Z4680,Z1005,Z1005⟩,⟨Z1890,Z5765,Z1890,Z1890⟩,⟨Z2628,(R (R Z7179 u16 16) u30 30),Z2628,Z2628⟩,⟨Z3415,(R (R Z7711 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5187 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2078,Z6320,Z2078,Z2078⟩,⟨Z2821,(R (R Z7356 u16 16) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z354 8),(R Z4157 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1422,(R (R Z5281 u15 15) u79 79),Z1422,Z1422⟩,⟨(R u107 Z2271 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2984,Z7468,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z822 76),Z4440,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1768,(R Z5485 u86 86),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z6993 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7639,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z1036 u92 92),Z4732,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1962,Z5792,Z1962,Z1962⟩,⟨Z2669,Z7219,Z2669,Z2669⟩,⟨Z3505,(R Z7755 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1311,(R (R Z5206 u15 15) u79 79),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6464,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7388 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4196 u15 15) u79 79) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R Z5297 u15 15) u79 79),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2315 109),Z6909,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),(R Z7523 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z930 u86 86),Z4506,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u107 Z1819 107),Z5614,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),Z7032,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1101,(R Z5080 u78 78),Z1101,Z1101⟩,⟨Z1986,Z5838,Z1986,Z1986⟩,⟨(R u49 Z2693 49),(R (R Z7248 u30 30) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3581,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R (R Z5238 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u43 Z2210 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2879,Z7419,Z2879,Z2879⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4232 u15 15) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5314 u86 86),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 Z2334 45),(R Z6937 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,Z7570,Z3067,Z3067⟩⟩,⟨⟨Z989,Z4600,Z989,Z989⟩,⟨Z1867,Z5671,Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z7118 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3327,(R (R Z7686 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u23 Z1159 23),(R Z5124 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2021,Z5872,Z2021,Z2021⟩,⟨Z2748,(R Z7296 u16 16),Z2748,Z2748⟩,⟨Z3633,Z7837,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1215 8),(R Z5168 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2060,(R Z6236 u16 16),Z2060,Z2060⟩,⟨(R Z2786 u86 86),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3884,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1403,(R (R Z5269 u15 15) u79 79),Z1403,Z1403⟩,⟨(R u107 Z2239 107),(R Z6775 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2960,(R Z7449 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4340 u86 86),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5442 u86 86),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2456 u64 64),(R Z6973 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3134 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1009,Z4692,Z1009,Z1009⟩,⟨(R u109 Z1918 109),Z5774,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2648,Z7189,Z2648,Z2648⟩,⟨Z3451,(R (R Z7732 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1258,(R Z5192 u78 78),Z1258,Z1258⟩,⟨Z2086,(R (R Z6346 u64 64) u128 128),Z2086,Z2086⟩,⟨(R Z2835 u87 87),(R (R Z7362 u16 16) u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4170 u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1431,(R (R Z5285 u15 15) u79 79),Z1431,Z1431⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6883 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2988,(R (R Z7485 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4454,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,(R Z5495 u86 86),Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R Z7003 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3202,(R Z7644 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z1042,(R (R (R Z5061 u15 15) u78 78) u79 79),Z1042,Z1042⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨Z2674,Z7227,Z2674,Z2674⟩,⟨Z3531,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨Z1321,(R (R (R Z5212 u15 15) u79 79) u86 86),Z1321,Z1321⟩,⟨Z2175,Z6520,Z2175,Z2175⟩,⟨(R Z2862 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4208 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1573 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2321 109),(R Z6918 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3018 43),(R Z7533 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z934 u86 86),Z4560,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1849,Z5636,Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R Z7055 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3252,Z7667,Z3252,Z3252⟩⟩,⟨⟨Z1108,(R Z5085 u78 78),Z1108,Z1108⟩,⟨Z1990,Z5858,Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3594,(R (R Z7807 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1352,(R (R Z5242 u15 15) u79 79),Z1352,Z1352⟩,⟨(R u43 Z2222 43),Z6658,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),(R Z7424 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4238 u15 15) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5358,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2338 45),Z6944,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3076,(R Z7578 u92 92),Z3076,Z3076⟩⟩,⟨⟨Z993,Z4616,Z993,Z993⟩,⟨Z1876,Z5686,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R Z7129 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,(R Z7695 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u23 Z1163 23),(R Z5132 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2043,Z6058,Z2043,Z2043⟩,⟨Z2755,(R Z7303 u16 16),Z2755,Z2755⟩,⟨Z3641,(R (R Z7847 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31630 ok31630)
