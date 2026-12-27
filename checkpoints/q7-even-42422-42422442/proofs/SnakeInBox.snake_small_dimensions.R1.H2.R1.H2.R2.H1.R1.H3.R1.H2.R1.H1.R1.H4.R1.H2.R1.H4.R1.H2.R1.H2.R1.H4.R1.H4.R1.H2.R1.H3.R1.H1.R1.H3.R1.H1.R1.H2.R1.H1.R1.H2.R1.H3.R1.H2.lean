import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s25889 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008913531800387648) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 9371873829932193398836) (lf 123705863905425) (lf 123705863905425)) (node (lf 1843405) (lf 747687705076613156) (lf 1843405) (lf 1843405)) (lf 14093884496544365527102)) (node (node (lf 84122371432583) (lf 9371657641756916432920) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 9371900858127027437632) (lf 15772000427) (lf 15772000427)) (lf 15101272265) (lf 3227943)) (node (node (lf 10671480971) (lf 864793387331960860) (lf 10671480971) (lf 10671480971)) (node (lf 106115288604825) (lf 14966882372) (lf 106115288604825) (lf 106115288604825)) (lf 1990885) (lf 3539297)) (node (node (lf 10268893331) (lf 9371954882630858309662) (lf 10268893331) (lf 10268893331)) (node (lf 117111747289221) (lf 1098966279404814348) (lf 117111747289221) (lf 117111747289221)) (lf 68727329415221) (lf 1597468))) (node (node (node (lf 1597587) (lf 6641512492847125954576) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 102762089264516544363790356) (lf 101166210678822) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162371)) (node (node (lf 1006739467) (lf 7084387477402337886232) (lf 1006739467) (lf 1006739467)) (node (lf 104465014505614) (lf 14161117196) (lf 104465014505614) (lf 104465014505614)) (lf 1810635) (lf 3424565)) (node (node (lf 9731956877) (lf 1008922871206674460) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998013082) (lf 76974940848136) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047258149) (lf 3244399)) (node (node (lf 119307817394325) (lf 9371783751342576058408) (lf 119307817394325) (lf 119307817394325)) (node (lf 12101532535098123534404) (lf 747675610448707598) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 134705544077493) (lf 1409059))) (node (node (node (lf 10000375941) (lf 837764098355052560) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368224616482) (lf 123159530176596) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 778263) (lf 852016) (lf 778263) (lf 778263)) (lf 3260687)) (node (node (lf 15944059559941) (lf 9371954879332323426328) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816485367955) (lf 1826976) (lf 102816485367955) (lf 102816485367955)) (lf 8389402717) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 1008900885134966814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 90169080578056) (lf 140200686117023) (lf 140200686117023)) (lf 15503777959) (lf 3416479)) (node (node (lf 3959676955) (lf 16912842876) (lf 3959676955) (lf 3959676955)) (node (lf 99740291179273090748661770) (lf 855774099891798052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 206716105719896) (lf 12482723875))) (node (node (node (lf 11208351879) (lf 9371864802941729341456) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 9298113878533520130106) (lf 57727112224777) (lf 57727112224777)) (node (lf 2023575) (lf 1507438) (lf 2023575) (lf 2023575)) (lf 3440925)) (node (node (lf 7527046280383705464964) (lf 837768490630152220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025331) (lf 14966669354) (lf 134702591025331) (lf 134702591025331)) (lf 778271) (lf 3391829)) (node (node (lf 99516071190661) (lf 7084387480700872769566) (lf 99516071190661) (lf 99516071190661)) (node (lf 565315) (lf 107761266884616) (lf 565315) (lf 565315)) (lf 69826438324303) (lf 9664225296)) (node (node (lf 88521357615255) (lf 123157382692916) (lf 88521357615255) (lf 88521357615255)) (node (lf 990904631520952460) (lf 12349341804) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114816699) (lf 15033720928)))) (node (node (node (node (lf 1106053) (lf 1135017065582231619) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 9372080995515052818484) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1843345) (lf 97867541135396) (lf 1843345) (lf 1843345)) (lf 1148555360443547838)) (node (node (lf 84122371432581) (lf 837764098891923480) (lf 84122371432581) (lf 84122371432581)) (node (lf 15771984011) (lf 9371873840927309676616) (lf 15771984011) (lf 15771984011)) (lf 761931) (lf 3244331)) (node (node (lf 13892837519) (lf 1144016568389681180) (lf 13892837519) (lf 13892837519)) (node (lf 105565532782744) (lf 1728620) (lf 105565532782744) (lf 105565532782744)) (lf 1990887) (lf 3309923)) (node (node (lf 10671546503) (lf 7822230227550390878248) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172895966150788) (lf 101164465389580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564565) (lf 138551552344092))) (node (node (node (lf 1409359877) (lf 711647907975233552) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 116561655005256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8117540287063797563540) (lf 11140972582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3318163)) (node (node (lf 9597722763) (lf 7379562404179991855128) (lf 9597722763) (lf 9597722763)) (node (lf 12752044174) (lf 122607895691278) (lf 12752044174) (lf 12752044174)) (lf 2056415) (lf 3162431)) (node (node (lf 88520417976457) (lf 1144052852273938460) (lf 88520417976457) (lf 88520417976457)) (node (lf 35738356244511) (lf 6124958618387998687240) (lf 35738356244511) (lf 35738356244511)) (lf 7852564549) (lf 3252619)) (node (node (lf 119309428007049) (lf 9371810772940340330536) (lf 119309428007049) (lf 119309428007049)) (node (lf 12101532535098123517960) (lf 9530310670) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1103514964915290292) (lf 139649520787582))) (node (node (node (lf 13221666949) (lf 9371756716550672252944) (lf 13221666949) (lf 13221666949)) (node (lf 15503532199) (lf 139653010145376) (lf 15503532199) (lf 15503532199)) (node (lf 103367511432038938879508502) (lf 104460584468528) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3178773)) (node (node (lf 81000833945388945089052676) (lf 10603446300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089970077883973778) (lf 1004393987374891044) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 6241820701) (lf 3408201)) (node (node (lf 15944596496389) (lf 7379508364282998194206) (lf 15944596496389) (lf 15944596496389)) (node (lf 17114325151) (lf 91268592222216) (lf 17114325151) (lf 17114325151)) (lf 7047028777) (lf 3359103)) (node (node (lf 12550627475) (lf 1008908582655885370) (lf 12550627475) (lf 12550627475)) (node (lf 1679437) (lf 91270203375654) (lf 1679437) (lf 1679437)) (lf 8389615731) (lf 12885426211))) (node (node (node (lf 7305658333200028598407) (lf 10200776728) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 9372080998813587701818) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973385289) (lf 13154222148) (lf 5973385289) (lf 5973385289)) (lf 3359007)) (node (node (lf 1171471) (lf 1008905279020367900) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1826864) (lf 101716973625493) (lf 101716973625493)) (lf 1826975) (lf 3359063)) (node (node (lf 810731505810817156) (lf 9371783745845017919518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1663171) (lf 134149546344456) (lf 1663171) (lf 1663171)) (lf 7852679219) (lf 1135014318145765392)) (node (node (lf 105014166282383) (lf 7822257255745224917044) (lf 105014166282383) (lf 105014166282383)) (node (lf 12322920488879339946054) (lf 13154648132) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2072701) (lf 16912769148)))) (node (node (node (node (lf 1597573) (lf 1135019269370642508) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 113262180548666) (lf 303139) (lf 303139)) (node (lf 679955) (lf 11006738468) (lf 679955) (lf 679955)) (lf 2089185)) (node (node (lf 110511187435657) (lf 105563317338136) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119165653132) (lf 9372081009808703979598) (lf 95119165653132) (lf 95119165653132)) (lf 1007699) (lf 3211569)) (node (node (lf 26939175854093) (lf 1008911876090232860) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957909018) (lf 16376291444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1925283) (lf 3309929)) (node (node (lf 1261056275853262868) (lf 116559507521576) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15503794375) (lf 9396092940) (lf 15503794375) (lf 15503794375)) (lf 68727329300533) (lf 10603749406))) (node (node (node (lf 2483134469) (lf 1143993478645252112) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 116561923440716) (lf 99517145063557) (lf 99517145063557)) (node (lf 729171) (lf 12349423658) (lf 729171) (lf 729171)) (lf 3211529)) (node (node (lf 10403045515) (lf 8265006119719660945432) (lf 10403045515) (lf 10403045515)) (node (lf 167129056083984) (lf 950349691261059092) (lf 167129056083984) (lf 167129056083984)) (lf 1728667) (lf 3309887)) (node (node (lf 720655664502898824) (lf 7379454321087469649950) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1432179870104240158) (lf 87970057420808) (lf 1432179870104240158) (lf 1432179870104240158)) (lf 16443547813) (lf 3449251)) (node (node (lf 7969822186296669536392) (lf 1144013272942362676) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14564270217) (lf 90169885884436) (lf 14564270217) (lf 14564270217)) (lf 974951) (lf 12080144436))) (node (node (node (lf 1006706695) (lf 112159850332176) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 7822284280641524072506) (lf 26940786663461) (lf 26940786663461)) (node (lf 2023641) (lf 7248609328) (lf 2023641) (lf 2023641)) (lf 3293463)) (node (node (lf 9887797112474236461060) (lf 927828389891653660) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 29140480991253) (lf 14966620196) (lf 29140480991253) (lf 29140480991253)) (lf 15101305045) (lf 3293515)) (node (node (lf 29139004465157) (lf 102265185058846) (lf 29139004465157) (lf 29139004465157)) (node (lf 175926223028272) (lf 9127198728) (lf 175926223028272) (lf 175926223028272)) (lf 7315742763) (lf 3473791)) (node (node (lf 1279072873654468628) (lf 1144030865128407124) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12249124504285601153092) (lf 11409817642) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8523833451) (lf 13423370312))) (node (node (node (lf 13745036271621) (lf 1143997876691763224) (lf 13745036271621) (lf 13745036271621)) (node (lf 92919873962120) (lf 9371846814931498893376) (lf 92919873962120) (lf 92919873962120)) (node (lf 794713) (lf 901228) (lf 794713) (lf 794713)) (lf 3490079)) (node (node (lf 43432789794823) (lf 12885426204) (lf 43432789794823) (lf 43432789794823)) (node (lf 828761849185206420) (lf 1728696) (lf 828761849185206420) (lf 828761849185206420)) (lf 1585320401457348696) (lf 3490139)) (node (node (lf 954862087250813060) (lf 8265006123018195828766) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 42336097181701) (lf 74774039298056) (lf 42336097181701) (lf 42336097181701)) (lf 16577880243) (lf 918841536568459288)) (node (node (lf 8191210140627843072142) (lf 7379562419573154644020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 999912930287337614) (lf 16375873652) (lf 999912930287337614) (lf 999912930287337614)) (lf 1711436586065756252) (lf 17046986878)))) (node (node (node (node (lf 1204363) (lf 1144030866671910996) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 139650460008506) (lf 1351843) (lf 1351843)) (node (lf 1728659) (lf 11140464678) (lf 1728659) (lf 1728659)) (lf 2072769)) (node (node (lf 7379454313395251101828) (lf 116558433779736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819194023) (lf 14161084424) (lf 12819194023) (lf 12819194023)) (lf 1007643) (lf 3162419)) (node (node (lf 1225005488064806924) (lf 954875276826345500) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 138001260109995) (lf 134154579509356) (lf 138001260109995) (lf 138001260109995)) (lf 1876069) (lf 3244397)) (node (node (lf 101715631349911) (lf 7084387486198430908456) (lf 101715631349911) (lf 101715631349911)) (node (lf 8486430125394151096454) (lf 738678309348737038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 134706483601589) (lf 864783498371137576))) (node (node (node (lf 9463472261) (lf 9297870661063897497616) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 116562057658446) (lf 125905692565637) (lf 125905692565637)) (node (lf 680007) (lf 11409408042) (lf 680007) (lf 680007)) (lf 3195149)) (node (node (lf 7453250302387237781643) (lf 9371864807339775852568) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878454323) (lf 14966587440) (lf 63225878454323) (lf 63225878454323)) (lf 9224371956932425629850) (lf 3408193)) (node (node (lf 10134659219) (lf 810742501530304542) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 87970057879560) (lf 12953575611) (lf 12953575611)) (lf 7449944167) (lf 3187075)) (node (node (lf 2080612379) (lf 13691617356) (lf 2080612379) (lf 2080612379)) (node (lf 7181279307) (lf 1098979474081218580) (lf 7181279307) (lf 7181279307)) (lf 139654554599654) (lf 954870335466537012))) (node (node (node (lf 10134560903) (lf 138548129792016) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128487) (lf 9298077849736501100602) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728663) (lf 12752191550) (lf 1728663) (lf 1728663)) (lf 3473689)) (node (node (lf 112711552868493) (lf 11274616860) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387137825643986964) (lf 14161330214) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16980353229) (lf 3408207)) (node (node (lf 83418980840616371454885892) (lf 116558836432926) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953575585) (lf 74774038839304) (lf 12953575585) (lf 12953575585)) (lf 1639378441399517284) (lf 107212047613968)) (node (node (lf 10551960965571011592206) (lf 109963242962996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758980237) (lf 11946688562) (lf 13758980237) (lf 13758980237)) (lf 16980599019) (lf 14228414548))) (node (node (node (lf 40134926082057) (lf 6862900447727854010392) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966965346338) (lf 8265069192104676802624) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 729113) (lf 3227941)) (node (node (lf 87420906365063) (lf 14227767324) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098979476296204436) (lf 14161477742) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 876645) (lf 3440993)) (node (node (lf 1677910023) (lf 9298077834343338311710) (lf 1677910023) (lf 1677910023)) (node (lf 117111747322053) (lf 101165808320524) (lf 117111747322053) (lf 117111747322053)) (lf 8389566579) (lf 107212987154460)) (node (node (lf 123705863954585) (lf 9298023803242437673012) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893181585) (lf 10738319464) (lf 13893181585) (lf 13893181585)) (lf 139105000128732) (lf 900825489529700416))))) (node (node (node (node (node (lf 90119) (lf 1135012670153392192) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 8265096207105371308084) (lf 123708011454617) (lf 123708011454617)) (node (lf 1679505) (lf 101166076002340) (lf 1679505) (lf 1679505)) (lf 14093884494345342271550)) (node (node (lf 92918464454791) (lf 92369177608216) (lf 92918464454791) (lf 92918464454791)) (node (lf 102815948431499) (lf 9371954901322555981888) (lf 102815948431499) (lf 102815948431499)) (lf 15101272217) (lf 3326247)) (node (node (lf 13892706443) (lf 954865381221548060) (lf 13892706443) (lf 13892706443)) (node (lf 105565532881064) (lf 1728616) (lf 105565532881064) (lf 105565532881064)) (lf 1876163) (lf 3162467)) (node (node (lf 10671562903) (lf 9372080983420424912926) (lf 10671562903) (lf 10671562903)) (node (lf 7822338331541218279556) (lf 747674507178983436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389566565) (lf 116559171977244))) (node (node (node (lf 7158066364012550996100) (lf 83572547584016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 123158187999296) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 102762974726248130400632852) (lf 107763280150566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227907)) (node (node (lf 2885787659) (lf 8264979098121896673304) (lf 2885787659) (lf 2885787659)) (node (lf 12752076966) (lf 14966423564) (lf 12752076966) (lf 12752076966)) (lf 2056413) (lf 3359035)) (node (node (lf 88520417992841) (lf 1144030862041055260) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126002723126591642) (lf 7010393326728413020168) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7852630117) (lf 3285391)) (node (node (lf 101715094446217) (lf 7527136365566029725736) (lf 101715094446217) (lf 101715094446217)) (node (lf 12101460469257547055112) (lf 9529851918) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1135041812513980628) (lf 1409091))) (node (node (node (lf 11074117765) (lf 1144008873016803344) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 138552693194836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 974919) (lf 884784) (lf 974919) (lf 974919)) (lf 3293455)) (node (node (lf 42333143965709) (lf 9372080980121890029592) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213615283) (lf 14966587496) (lf 133603213615283) (lf 133603213615283)) (lf 6510321693) (lf 3178821)) (node (node (lf 1220629) (lf 1144008873956327454) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 738665112659066888) (lf 12819325087) (lf 12819325087)) (lf 135255433986214) (lf 3441021)) (node (node (lf 10671579283) (lf 17047060606) (lf 10671579283) (lf 10671579283)) (node (lf 13893214411) (lf 90170691780644) (lf 13893214411) (lf 13893214411)) (lf 206715971502168) (lf 12483584058))) (node (node (node (lf 13355835527) (lf 9298167898639304491024) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 9371900854828492554298) (lf 57727649128457) (lf 57727649128457)) (node (lf 9076798002143725928598) (lf 16376070260) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3473693)) (node (node (lf 918828891648401546) (lf 864790088797028380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 99517816152213) (lf 14966784048) (lf 99517816152213) (lf 99517816152213)) (lf 1843423) (lf 3424597)) (node (node (lf 117108257235077) (lf 7822257243650597011486) (lf 117108257235077) (lf 117108257235077)) (node (lf 614467) (lf 9127657480) (lf 614467) (lf 614467)) (lf 69826438291535) (lf 13087408144)) (node (node (lf 88521357615247) (lf 138550545711156) (lf 88521357615247) (lf 88521357615247)) (node (lf 1695823) (lf 12349341806) (lf 1695823) (lf 1695823)) (lf 16846315707) (lf 15033172035)))) (node (node (node (node (lf 1138821) (lf 1144024269602144328) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 105565599039546) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1008919579920498832) (lf 12349374500) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 2089213)) (node (node (lf 92918464454789) (lf 1144008873553674264) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 9372081006510169096264) (lf 95119232770189) (lf 95119232770189)) (lf 1007709) (lf 3309867)) (node (node (lf 7600770206283894702214) (lf 918839882200645660) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 864792845361676440) (lf 1826924) (lf 864792845361676440) (lf 864792845361676440)) (lf 1892547) (lf 3342691)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 9395634188) (lf 1630279) (lf 1630279)) (lf 7852564533) (lf 139651063988252))) (node (node (node (lf 2483101701) (lf 810727101253779472) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (node (lf 9003002018649834406036) (lf 882796793409601574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326211)) (node (node (lf 10403029131) (lf 7527136356769936703512) (lf 10403029131) (lf 10403029131)) (node (lf 35737416572945) (lf 14161133582) (lf 35737416572945) (lf 35737416572945)) (lf 1826971) (lf 3211583)) (node (node (lf 9731940489) (lf 92369580261406) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 78074452492296) (lf 69823350956091) (lf 69823350956091)) (lf 7852564517) (lf 3375481)) (node (node (lf 6789122479188201341064) (lf 8265069178910537269288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13490512069) (lf 9530343438) (lf 13490512069) (lf 13490512069)) (lf 1135041811574325428) (lf 139651064365182))) (node (node (node (lf 13221798021) (lf 102264245534736) (lf 13221798021) (lf 13221798021)) (node (lf 15503515783) (lf 139654889193596) (lf 15503515783) (lf 15503515783)) (node (lf 1777875) (lf 107759119401008) (lf 1777875) (lf 1777875)) (lf 3227925)) (node (node (lf 9887797105876965343236) (lf 837756396002066460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061900174174208146) (lf 122606552743972) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 8389369933) (lf 3424585)) (node (node (lf 29139004497941) (lf 7822230222052832739358) (lf 29139004497941) (lf 29139004497941)) (node (lf 1144019871287689374) (lf 747672311913824264) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 13282128667113555558440) (lf 3383707)) (node (node (lf 12550627467) (lf 1144016571477246010) (lf 12550627467) (lf 12550627467)) (node (lf 42336231399437) (lf 91270203408422) (lf 42336231399437) (lf 42336231399437)) (lf 8389615723) (lf 12886237248))) (node (node (node (lf 1122313) (lf 864774695634042904) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 7527172407557188288576) (lf 101716168319113) (lf 101716168319113)) (node (lf 729173) (lf 13154238532) (lf 729173) (lf 729173)) (lf 3408159)) (node (node (lf 17043571204107) (lf 1135006070465789980) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702591025317) (lf 122608297689136) (lf 134702591025317) (lf 134702591025317)) (lf 1843297) (lf 3424599)) (node (node (lf 954846693886673028) (lf 7527136360068471586846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1613893) (lf 7231979435594699227144) (lf 1613893) (lf 1613893)) (lf 16577896691) (lf 107213927677976)) (node (node (lf 8191075032088930599054) (lf 8264979113515059462196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12322848423038629232654) (lf 1310824) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 68727732084845) (lf 16912449603)))) (node (node (node (node (lf 1138823) (lf 1144026468625399884) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 116560715481146) (lf 319523) (lf 319523)) (node (lf 1745107) (lf 134151425392676) (lf 1745107) (lf 1745107)) (lf 2089153)) (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611226252) (lf 9371954912317672259668) (lf 11611226252) (lf 11611226252)) (lf 679963) (lf 3244337)) (node (node (lf 26939175854089) (lf 1135012667535654940) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751532957843482) (lf 122608298033214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1990851) (lf 3342697)) (node (node (lf 1261056275853262856) (lf 123156577386536) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13490512007) (lf 9396125708) (lf 13490512007) (lf 13490512007)) (lf 68727329169461) (lf 13087522846))) (node (node (node (lf 4630618117) (lf 774706006990241808) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 123158993305676) (lf 125906229469349) (lf 125906229469349)) (node (lf 729159) (lf 107763548586026) (lf 729159) (lf 729159)) (lf 3227913)) (node (node (lf 11476787339) (lf 9298023787849274884120) (lf 11476787339) (lf 11476787339)) (node (lf 167130062790672) (lf 14161182740) (lf 167130062790672) (lf 167130062790672)) (lf 2056395) (lf 3326271)) (node (node (lf 1543675923) (lf 8264898036627138740254) (lf 1543675923) (lf 1543675923)) (node (lf 1432213955031851066) (lf 101165808287752) (lf 1432213955031851066) (lf 1432213955031851066)) (lf 15369543845) (lf 3473785)) (node (node (lf 7969822190145161576584) (lf 12483657786) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 972888033719779464) (lf 747678908983590932) (lf 972888033719779464) (lf 972888033719779464)) (lf 8523800691) (lf 13087703092))) (node (node (node (lf 2617319431) (lf 113259361976336) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 8265006138411358617658) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777815) (lf 7382827056) (lf 1777815) (lf 1777815)) (lf 3375385)) (node (node (lf 95117487743115) (lf 954849988058529820) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987412517) (lf 122606553202724) (lf 64324987412517) (lf 64324987412517)) (lf 16980386013) (lf 3391821)) (node (node (lf 46731190509573) (lf 105563719991326) (lf 46731190509573) (lf 46731190509573)) (node (lf 175926223028272) (lf 855758700152225800) (lf 175926223028272) (lf 175926223028272)) (lf 7449960491) (lf 3506559)) (node (node (lf 1279072873654468620) (lf 1144037462198173792) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12249052438445024641036) (lf 12349341744) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8523833403) (lf 13691805772))) (node (node (node (lf 22541666230281) (lf 6198817661073102192664) (lf 22541666230281) (lf 22541666230281)) (node (lf 101166412513416) (lf 8265060184905422045248) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510288921) (lf 882809987549134910) (lf 6510288921) (lf 6510288921)) (lf 3522847)) (node (node (lf 9961376916589078724614) (lf 13422362652) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098979476296319140) (lf 1827000) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 193520556818524) (lf 3318163)) (node (node (lf 1237015) (lf 9371810767442782191646) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 720654015100207116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846315699) (lf 954870333587488792)) (node (node (lf 8191210140077751713934) (lf 7527136372163099492404) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214409) (lf 107762877825092) (lf 13893214409) (lf 13893214409)) (lf 1711436586065690716) (lf 17046683715)))) (node (node (node (node (lf 1335435) (lf 1135030264486920288) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 109964048269376) (lf 1368227) (lf 1368227)) (node (lf 1744981) (lf 882796790993518630) (lf 1744981) (lf 1744981)) (lf 16980385985)) (node (node (lf 7379454317793767399558) (lf 123155503644696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11476983951) (lf 14966390792) (lf 11476983951) (lf 11476983951)) (lf 104576584825608356753915930) (lf 3227955)) (node (node (lf 1225005488064806920) (lf 1144026463994478620) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 855786745484361882) (lf 720652915320127496) (lf 855786745484361882) (lf 855786745484361882)) (lf 7315726437) (lf 3309933)) (node (node (lf 101715094462601) (lf 7600896320263237877800) (lf 101715094462601) (lf 101715094462601)) (node (lf 1646665) (lf 87970460073998) (lf 1646665) (lf 1646665)) (lf 139104664461525) (lf 918841537642201128))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 123159127523406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 974931) (lf 1507376) (lf 974931) (lf 974931)) (lf 3244301)) (node (node (lf 1155085) (lf 9371873814539030609944) (lf 1155085) (lf 1155085)) (node (lf 11289668610479358230546) (lf 14966784160) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1810525) (lf 3440961)) (node (node (lf 10403094675) (lf 11544018974) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405471) (lf 6125057697579801018376) (lf 106115691405471) (lf 106115691405471)) (lf 7047274535) (lf 3219847)) (node (node (lf 1946378259) (lf 13825835086) (lf 1946378259) (lf 1946378259)) (node (lf 5167996939) (lf 134150351650836) (lf 5167996939) (lf 5167996939)) (lf 1693418338862825560) (lf 1008913530995081268))) (node (node (node (lf 11208302727) (lf 139647641436176) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241161) (lf 8265069188806141919290) (lf 57727112241161) (lf 57727112241161)) (node (lf 1826967) (lf 13154844740) (lf 1826967) (lf 1826967)) (lf 3490073)) (node (node (lf 112711552835717) (lf 927833887449874460) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461588500) (lf 14966636582) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 794719) (lf 3440975)) (node (node (lf 99516071190675) (lf 123155906297886) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526433) (lf 74774173057032) (lf 12953526433) (lf 12953526433)) (lf 1639370194860933196) (lf 878288798419763216)) (node (node (lf 10551960982613777399830) (lf 112162266251316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14832738501) (lf 1507488) (lf 14832738501) (lf 14832738501)) (lf 16980598971) (lf 14227767363))) (node (node (node (lf 79790579942186610048679940) (lf 7084261376612771282968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342130965958639626) (lf 9371873836529263165504) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 15101272277) (lf 3326245)) (node (node (lf 9731956871) (lf 15033171996) (lf 9731956871) (lf 9731956871)) (node (lf 106115288703145) (lf 14966833214) (lf 106115288703145) (lf 106115288703145)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 2080563219) (lf 9371873817837565493278) (lf 2080563219) (lf 2080563219)) (node (lf 125908377215173) (lf 10738565132) (lf 125908377215173) (lf 125908377215173)) (lf 7852679253) (lf 286748)) (node (node (lf 106113677910161) (lf 9371810779537410097204) (lf 106113677910161) (lf 106113677910161)) (node (lf 1843407) (lf 747687701318516772) (lf 1843407) (lf 1843407)) (lf 2089087) (lf 918839888039215168))))) (node (node (node (node (node (lf 548875) (lf 918844288233209928) (lf 548875) (lf 548875)) (node (lf 864779649745617040) (lf 9371900851529957670964) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1843401) (lf 11006246948) (lf 1843401) (lf 1843401)) (lf 17114816759)) (node (node (lf 92919001325703) (lf 8264898033328603856920) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550758539) (lf 9372081002112122585152) (lf 12550758539) (lf 12550758539)) (lf 14564270233) (lf 3162411)) (node (node (lf 10671480967) (lf 1008908577555300380) (lf 10671480967) (lf 10671480967)) (node (lf 105565532881048) (lf 1826920) (lf 105565532881048) (lf 105565532881048)) (lf 1876131) (lf 3195235)) (node (node (lf 10268893319) (lf 11544100904) (lf 10268893319) (lf 10268893319)) (node (lf 8412634141899923931268) (lf 91268860657676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389566549) (lf 116561319460892))) (node (node (node (lf 1089541) (lf 7379382255796850196496) (lf 1089541) (lf 1089541)) (node (lf 10773348927599102173218) (lf 138551351017536) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 134704470204565) (lf 11140923430) (lf 134704470204565) (lf 134704470204565)) (lf 3252619)) (node (node (lf 5033271307) (lf 9297996766251510611992) (lf 5033271307) (lf 5033271307)) (node (lf 11409866894) (lf 122606285078542) (lf 11409866894) (lf 11409866894)) (lf 1810587) (lf 3391803)) (node (node (lf 9731956873) (lf 1135030259721961500) (lf 9731956873) (lf 9731956873)) (node (lf 9224227823600260169882) (lf 630578721601978376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7315693637) (lf 3342703)) (node (node (lf 101715631349897) (lf 7822284270745919422504) (lf 101715631349897) (lf 101715631349897)) (node (lf 99135754527523827993837576) (lf 12349194254) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1135041812513980596) (lf 1597612))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 139652204838996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 581655) (lf 901168) (lf 581655) (lf 581655)) (lf 3522833)) (node (node (lf 42333143932933) (lf 756691601501437980) (lf 42333143932933) (lf 42333143932933)) (node (lf 837768498751226002) (lf 14966587502) (lf 837768498751226002) (lf 837768498751226002)) (lf 6241820749) (lf 3227973)) (node (node (lf 15944596496403) (lf 98966650126366) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325179) (lf 747672308155727880) (lf 17114325179) (lf 17114325179)) (lf 7047274569) (lf 3506557)) (node (node (lf 10671579275) (lf 900822191598796858) (lf 10671579275) (lf 10671579275)) (node (lf 15772262603) (lf 90170691797028) (lf 15772262603) (lf 15772262603)) (lf 2056315) (lf 12482797626))) (node (node (node (lf 11208417415) (lf 9372080975723843518480) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 9298167921729048674362) (lf 101716168335525) (lf 101716168335525)) (node (lf 1777753) (lf 12751536190) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 918828891447050372) (lf 927840484519739420) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 679984) (lf 134702322573477) (lf 134702322573477)) (lf 1827023) (lf 3490133)) (node (node (lf 117110136316053) (lf 8264979101420431556638) (lf 117110136316053) (lf 117110136316053)) (node (lf 1614019) (lf 9127690248) (lf 1614019) (lf 1614019)) (lf 1648386740300103782) (lf 878307490117713936)) (node (node (lf 105014166282395) (lf 139650057355316) (lf 105014166282395) (lf 105014166282395)) (node (lf 61028197556295) (lf 134152767930484) (lf 61028197556295) (lf 61028197556295)) (lf 16846250171) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 954875284275494988) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 109963645616186) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 696403) (lf 101166076461092) (lf 696403) (lf 696403)) (lf 17114833121)) (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119165653132) (lf 9371873843126332932172) (lf 95119165653132) (lf 95119165653132)) (lf 761883) (lf 3326251)) (node (node (lf 1187857) (lf 927847081589604380) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1728622) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 3178857)) (node (node (lf 1261021641035644936) (lf 105564391079976) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5302198343) (lf 76972793659404) (lf 5302198343) (lf 5302198343)) (lf 7852433461) (lf 10603487262))) (node (node (node (lf 4630585349) (lf 9663905808) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 138551887888456) (lf 95119098552453) (lf 95119098552453)) (node (lf 9002984002601856041108) (lf 91266713714726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3350935)) (node (node (lf 11476770955) (lf 7600923333064909127704) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474381381648) (lf 14966439950) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 1728715) (lf 3244351)) (node (node (lf 10805715085) (lf 6862945487022662680606) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956063) (lf 639585920856735752) (lf 69823350956063) (lf 69823350956063)) (lf 6778560549) (lf 3408249)) (node (node (lf 7969714099905612644488) (lf 9371873823335123632168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490512009) (lf 10738630676) (lf 13490512009) (lf 13490512009)) (lf 2023543) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 105562780467216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 7379562422871689527354) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1827033) (lf 107759387836464) (lf 1827033) (lf 1827033)) (lf 3293461)) (node (node (lf 9887797112474236461066) (lf 864777994168942620) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376418857106) (lf 122607895871524) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6241755165) (lf 3457353)) (node (node (lf 46731190542357) (lf 9297969747952281223198) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 93467615510536) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3408255)) (node (node (lf 1279038238836817932) (lf 1008916279237279816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 59928551710733) (lf 91270203424806) (lf 59928551710733) (lf 59928551710733)) (lf 8389615675) (lf 12885450816))) (node (node (node (lf 40133315338247) (lf 927825091356753944) (lf 40133315338247) (lf 40133315338247)) (node (lf 828755251310133384) (lf 7822320312737077985344) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973385241) (lf 884840) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 43431850270727) (lf 1144013269854748700) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702591025301) (lf 14966128688) (lf 134702591025301) (lf 134702591025301)) (lf 1585320401457348696) (lf 3359067)) (node (node (lf 954862087250813074) (lf 7600923336363444011038) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 46734412161093) (lf 855758703373565960) (lf 46734412161093) (lf 46734412161093)) (lf 16846332147) (lf 13087473688)) (node (node (lf 8191210140627843104918) (lf 9297996781644673400884) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12322920488879339945998) (lf 1310828) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 14020088513050675347548) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 1008922877850550356) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 123157785346106) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 93469628776486) (lf 1728707) (lf 1728707)) (lf 17114603713)) (node (node (lf 6198790635083801870468) (lf 112160387203096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119165653132) (lf 9372081013107238862932) (lf 95119165653132) (lf 95119165653132)) (lf 1007691) (lf 3309873)) (node (node (lf 26939175837705) (lf 1144019866924613660) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104749883086422042) (lf 1098994320709419076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990819) (lf 3178861)) (node (node (lf 1261056275853246472) (lf 138549740404776) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13893165191) (lf 9396142092) (lf 13893165191) (lf 13893165191)) (lf 139104664576213) (lf 1008913529518686238))) (node (node (node (lf 4630683653) (lf 86871082516496) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 138552156323916) (lf 99517413499013) (lf 99517413499013)) (node (lf 974937) (lf 11409358890) (lf 974937) (lf 974937)) (lf 3293449)) (node (node (lf 11476885643) (lf 9371810764144247308312) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 122606553661476) (lf 1466419) (lf 1466419)) (lf 1663131) (lf 3350935)) (node (node (lf 3422724115) (lf 9297915704756752678942) (lf 3422724115) (lf 3422724115)) (node (lf 1432213955031851038) (lf 10738532360) (lf 1432213955031851038) (lf 1432213955031851038)) (lf 134155788124324) (lf 3506553)) (node (node (lf 7969822190145161560200) (lf 12886310976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663051) (lf 97866467393556) (lf 1663051) (lf 1663051)) (lf 17114783987) (lf 837768497676632116))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241189) (lf 8265042167208377647162) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728711) (lf 12349489202) (lf 1728711) (lf 1728711)) (lf 3408153)) (node (node (lf 112711552835723) (lf 1008893184392282140) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 122606686961702) (lf 64324987412501) (lf 64324987412501)) (lf 14832804045) (lf 3457357)) (node (node (lf 46732801187861) (lf 109961766567966) (lf 46732801187861) (lf 46732801187861)) (node (lf 21475369008) (lf 882780298319101960) (lf 21475369008) (lf 21475369008)) (lf 137454725709994) (lf 1597475)) (node (node (lf 1279072873654419468) (lf 102266661453876) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12249124504285601153036) (lf 1310768) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17114833147) (lf 13826023502))) (node (node (node (lf 40133852274697) (lf 6641539518842936737816) (lf 40133852274697) (lf 40133852274697)) (node (lf 101166412497032) (lf 9298077853035035983936) (lf 101166412497032) (lf 101166412497032)) (node (lf 729161) (lf 104460987465790) (lf 729161) (lf 729161)) (lf 3178789)) (node (node (lf 87420906365067) (lf 13690830876) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098979476296319124) (lf 14161477736) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 193520556818520) (lf 3375457)) (node (node (lf 1677910035) (lf 9298059819944828796958) (lf 1677910035) (lf 1677910035)) (node (lf 97926681115941660810297348) (lf 78074720927756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9224480056519836713138) (lf 1135014318682636312)) (node (node (lf 88521357598865) (lf 7822284277342989189172) (lf 88521357598865) (lf 88521357598865)) (node (lf 1695949) (lf 107762877841476) (lf 1695949) (lf 1695949)) (lf 1711436585663037532) (lf 17047249022)))) (node (node (node (node (lf 1597579) (lf 1144037463741677664) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 112163071557696) (lf 1400995) (lf 1400995)) (node (lf 64327135043605) (lf 91266444820518) (lf 64327135043605) (lf 64327135043605)) (lf 1843393)) (node (node (lf 7379454317793767399556) (lf 138548666662936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819193999) (lf 1004407179635572744) (lf 12819193999) (lf 12819193999)) (lf 1827037) (lf 3309875)) (node (node (lf 79724190736521) (lf 1008919572671741980) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004372998078634) (lf 6124949611188743929864) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7852597349) (lf 3342701)) (node (node (lf 88520954912905) (lf 7822257249148155150376) (lf 88520954912905) (lf 88520954912905)) (node (lf 57729259986953) (lf 10738581518) (lf 57729259986953) (lf 57729259986953)) (lf 139104664461493) (lf 954855485616971816))) (node (node (node (lf 11074084997) (lf 7084306408210998558736) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 138552290541646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 679959) (lf 12348882992) (lf 679959) (lf 679959)) (lf 3293453)) (node (node (lf 15944059559947) (lf 8265096191712208519192) (lf 15944059559947) (lf 15944059559947)) (node (lf 11289920815357093109794) (lf 1310803) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 6510321749) (lf 3506497)) (node (node (lf 12013707411) (lf 900814494077878302) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117051) (lf 738665108900970504) (lf 140200686117051) (lf 140200686117051)) (lf 7449927719) (lf 3375485)) (node (node (lf 1946378251) (lf 14228488276) (lf 1946378251) (lf 1946378251)) (node (lf 7181295691) (lf 747687708834709540) (lf 7181295691) (lf 7181295691)) (lf 206716105818216) (lf 1135014320561684532))) (node (node (node (lf 13355786375) (lf 7084387473004291375120) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 9298086856935755857978) (lf 26940786647049) (lf 26940786647049)) (node (lf 2023623) (lf 1507432) (lf 2023623) (lf 2023623)) (lf 3375389)) (node (node (lf 774698310208405636) (lf 1409052) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973740197) (lf 122606687420454) (lf 101716973740197) (lf 101716973740197)) (lf 778319) (lf 3457359)) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115624272032) (lf 12349145096) (lf 106115624272032) (lf 106115624272032)) (lf 1639378441399517260) (lf 9663963152)) (node (node (lf 10551960982613777399822) (lf 113261777895476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758931085) (lf 107764488863812) (lf 13758931085) (lf 13758931085)) (lf 17114816755) (lf 14228676692))) (node (node (node (lf 79791760605864921497911300) (lf 7379409281792660979736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 8265096213702441074752) (lf 12550774955) (lf 12550774955)) (lf 14564368585) (lf 3162407)) (node (node (lf 10671497359) (lf 16912449564) (lf 10671497359) (lf 10671497359)) (node (lf 106115288703129) (lf 13154017348) (lf 106115288703129) (lf 106115288703129)) (lf 1892581) (lf 3490145)) (node (node (lf 2080563207) (lf 9298113863140357341214) (lf 2080563207) (lf 2080563207)) (node (lf 117111478853765) (lf 855771899526365196) (lf 117111478853765) (lf 117111478853765)) (lf 7852679221) (lf 1335324)) (node (node (lf 123705863954577) (lf 9371846808334429126708) (lf 123705863954577) (lf 123705863954577)) (node (lf 1695889) (lf 828753601907441700) (lf 1695889) (lf 1695889)) (lf 14093884496544902529118) (lf 927847087293972544))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135017065582231587) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 9298167918430513791028) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646737) (lf 90166933192740) (lf 1646737) (lf 1646737)) (lf 17114816703)) (node (node (lf 110511187370119) (lf 11543969816) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772115115) (lf 9371864833728054919240) (lf 15772115115) (lf 15772115115)) (lf 1008925627771322520) (lf 3195179)) (node (node (lf 13892706439) (lf 1135009369000722460) (lf 13892706439) (lf 13892706439)) (node (lf 101716906541208) (lf 884819) (lf 101716906541208) (lf 101716906541208)) (lf 1925351) (lf 3228003)) (node (node (lf 10671546515) (lf 7084360464600666636328) (lf 10671546515) (lf 10671546515)) (node (lf 8412670170696942895236) (lf 747674510937079820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389566517) (lf 123158389325852))) (node (node (node (lf 872488965) (lf 9371630615761105649680) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 139650862661696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9003002018649834406084) (lf 11140956198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293443)) (node (node (lf 2885804043) (lf 9371783742546483036184) (lf 2885804043) (lf 2885804043)) (node (lf 12752076942) (lf 116010825924622) (lf 12752076942) (lf 12752076942)) (lf 1827019) (lf 3506491)) (node (node (lf 10805715087) (lf 1144037459110920220) (lf 10805715087) (lf 10805715087)) (node (lf 1564735) (lf 720654014831771656) (lf 1564735) (lf 1564735)) (lf 7315693605) (lf 3482023)) (node (node (lf 119309428072601) (lf 8265006128515753967656) (lf 119309428072601) (lf 119309428072601)) (node (lf 12101532535098123534344) (lf 107761669537806) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1135041812513849524) (lf 112163273670732))) (node (node (node (lf 11074183301) (lf 9297969740255699828752) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 138553498501216) (lf 11342766215) (lf 11342766215)) (node (lf 974871) (lf 882809985133166640) (lf 974871) (lf 974871)) (lf 3391763)) (node (node (lf 9887580933094851559428) (lf 810734797835190300) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376486105250) (lf 134151156957267) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 8389369941) (lf 3342661)) (node (node (lf 46731190509587) (lf 6862999530218191224862) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200551866527) (lf 828753600028393480) (lf 140200551866527) (lf 140200551866527)) (lf 7047258185) (lf 3539325)) (node (node (lf 12550660251) (lf 954865387127341114) (lf 12550660251) (lf 12550660251)) (node (lf 8634004080183119200394) (lf 11141382182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523849851) (lf 13087752250))) (node (node (node (lf 13356032135) (lf 711652306021744664) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 9371954898024021098554) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510288981) (lf 13154189380) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 918828891648401540) (lf 954862082686615580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 1728560) (lf 134702322573461) (lf 134702322573461)) (lf 2089183) (lf 3539285)) (node (node (lf 117110136283269) (lf 9297996769550045495326) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630403) (lf 9127706632) (lf 1630403) (lf 1630403)) (lf 1648378493627318350) (lf 1008913528579162128)) (node (node (lf 88521357582479) (lf 7084387492795500675124) (lf 88521357582479) (lf 88521357582479)) (node (lf 61028197556239) (lf 12751994942) (lf 61028197556239) (lf 61028197556239)) (lf 9372081034555501134010) (lf 16912449571)))) (node (node (node (node (lf 1335429) (lf 1008918479804039244) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 112162668904506) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 680003) (lf 11006705700) (lf 680003) (lf 680003)) (lf 17114833089)) (node (node (lf 92919001391241) (lf 102264782405656) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611226276) (lf 9372081008709192351820) (lf 11611226276) (lf 11611226276)) (lf 680011) (lf 3178801)) (node (node (lf 9346855575561) (lf 954868679756480540) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638576115755) (lf 1826926) (lf 34638576115755) (lf 34638576115755)) (lf 1925315) (lf 3211625)) (node (node (lf 10330573011789929414664) (lf 112161460944936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6912794631) (lf 12349177868) (lf 6912794631) (lf 6912794631)) (lf 68727329300565) (lf 10940039198))) (node (node (node (lf 1409392645) (lf 837748699420655632) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (node (lf 9003002017000365523092) (lf 1098969576328986662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178761)) (node (node (lf 13624254603) (lf 7822284261949826400280) (lf 13624254603) (lf 13624254603)) (node (lf 167130062790696) (lf 1098994317085540366) (lf 167130062790696) (lf 167130062790696)) (lf 2056403) (lf 3277119)) (node (node (lf 10805715081) (lf 7084306415907579953182) (lf 10805715081) (lf 10805715081)) (node (lf 69823216705567) (lf 747685508200841224) (lf 69823216705567) (lf 69823216705567)) (lf 16443547845) (lf 3424633)) (node (node (lf 7969822190145161576596) (lf 12081004596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13490495625) (lf 1098966279941685268) (lf 13490495625) (lf 13490495625)) (lf 1040503) (lf 12080930868))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 7527136375461634375738) (lf 1384489) (lf 1384489)) (node (lf 1777863) (lf 107759522054192) (lf 1777863) (lf 1777863)) (lf 3326229)) (node (node (lf 9887797112474035109892) (lf 918821190502694940) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 14161313828) (lf 1482805) (lf 1482805)) (lf 8389369885) (lf 3490121)) (node (node (lf 46732801155093) (lf 9371756724247253647390) (lf 46732801155093) (lf 46732801155093)) (node (lf 21475369022) (lf 101164196954120) (lf 21475369022) (lf 21475369022)) (lf 7315742795) (lf 3441023)) (node (node (lf 10478164980977407000588) (lf 1144024268058640456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928551661581) (lf 101166479573034) (lf 59928551661581) (lf 59928551661581)) (lf 8523833459) (lf 13087801408))) (node (node (node (lf 40133852209159) (lf 1134990677302804504) (lf 40133852209159) (lf 40133852209159)) (node (lf 101166412513444) (lf 8265042170506912530496) (lf 101166412513444) (lf 101166412513444)) (node (lf 6510288969) (lf 901224) (lf 6510288969) (lf 6510288969)) (lf 3473695)) (node (node (lf 43432789811215) (lf 12482723868) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322458773) (lf 14161428530) (lf 134702322458773) (lf 134702322458773)) (lf 1585320401457348696) (lf 3391835)) (node (node (lf 954862087049461892) (lf 7822284265248361283614) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55530505183301) (lf 882780300735184904) (lf 55530505183301) (lf 55530505183301)) (lf 16443662515) (lf 878307490654584856)) (node (node (lf 8191210140627843104910) (lf 9371783757939645825076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12322920488879339913230) (lf 1310830) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1711436586065756268) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 1135023667417153620) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 138550948364346) (lf 417827) (lf 417827)) (node (lf 1990867) (lf 101166210220070) (lf 1990867) (lf 1990867)) (lf 2072801)) (node (node (lf 7379382255801213173892) (lf 113259898847256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611177100) (lf 9127485448) (lf 11611177100) (lf 11611177100)) (lf 614427) (lf 3326257)) (node (node (lf 1224988445433233416) (lf 1144024264971190300) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 102816351084699) (lf 14966161512) (lf 102816351084699) (lf 102816351084699)) (lf 8929278100447367282850) (lf 3195245)) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (node (lf 15503777927) (lf 855760901994168332) (lf 15503777927) (lf 15503777927)) (lf 139104664576181) (lf 13087604776))) (node (node (node (lf 4630814725) (lf 7084261372214724771856) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 139651667968076) (lf 125906229502117) (lf 125906229502117)) (node (lf 729111) (lf 11409391658) (lf 729111) (lf 729111)) (lf 3178765)) (node (node (lf 13624500363) (lf 9371846792941266337816) (lf 13624500363) (lf 13624500363)) (node (lf 32439150206995) (lf 122606687879206) (lf 32439150206995) (lf 32439150206995)) (lf 2056347) (lf 3375425)) (node (node (lf 82814444134824463330082835) (lf 9371702681051725103134) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1432213954964701214) (lf 855771899257929736) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 1892455) (lf 3539321)) (node (node (lf 1269787) (lf 13423181896) (lf 1269787) (lf 1269787)) (node (lf 5302231115) (lf 12349243412) (lf 5302231115) (lf 5302231115)) (lf 17114783975) (lf 918841538447507508))) (node (node (node (lf 9597689991) (lf 123154966773776) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 8265060181606887161914) (lf 26940786663433) (lf 26940786663433)) (node (lf 2023635) (lf 134152364916786) (lf 2023635) (lf 2023635)) (lf 3424537)) (node (node (lf 95117487743109) (lf 1144001175226662940) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 116010826121254) (lf 64324987297813) (lf 64324987297813)) (lf 16980353237) (lf 3359055)) (node (node (lf 83418980840614172431630340) (lf 112160789856286) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953575609) (lf 74773770403848) (lf 12953575609) (lf 12953575609)) (lf 68726792478797) (lf 112163272884259)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 13758980293) (lf 104464342564912) (lf 13758980293) (lf 13758980293)) (lf 16980599027) (lf 14227767331))) (node (node (node (lf 40134926016521) (lf 86871619387416) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 9371864829330008408128) (lf 1400875) (lf 1400875)) (lf 5973286937) (lf 3195173)) (node (node (lf 9731956875) (lf 13825064988) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 14966784104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843361) (lf 3408225)) (node (node (lf 2080579607) (lf 9371846796239801221150) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115943859833552900) (lf 87970325856268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2007157) (lf 1144021517937393688)) (node (node (lf 106113677910169) (lf 8265006135112823734324) (lf 106113677910169) (lf 106113677910169)) (node (lf 1695945) (lf 10738303080) (lf 1695945) (lf 1695945)) (lf 16980599029) (lf 1008913531397734458)))) (node (node (node (node (lf 1335443) (lf 1144052856904466556) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 113262583201856) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632900) (lf 12349390886) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139654889996480)) (node (node (lf 1138699) (lf 139648178307096) (lf 1138699) (lf 1138699)) (node (lf 12819161231) (lf 122604674187272) (lf 12819161231) (lf 12819161231)) (lf 1810643) (lf 3391797)) (node (node (lf 88520417992845) (lf 1144027563506122780) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126004372998078618) (lf 630578717843881992) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7047258181) (lf 3162479)) (node (node (lf 101715631349909) (lf 9297996775047603634216) (lf 101715631349909) (lf 101715631349909)) (node (lf 57729259970569) (lf 855771899660582926) (lf 57729259970569) (lf 57729259970569)) (lf 139104664330421) (lf 1134999473396146216))) (node (node (node (lf 13221568645) (lf 11543904272) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 139651802185806) (lf 1368103) (lf 1368103)) (node (lf 778311) (lf 13153894448) (lf 778311) (lf 778311)) (lf 3244303)) (node (node (lf 42333143932939) (lf 9298113859841822457880) (lf 42333143932939) (lf 42333143932939)) (node (lf 11289920812058490978322) (lf 1728672) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 6510321741) (lf 3522881)) (node (node (lf 12013756563) (lf 918828892587393054) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 828752500516749320) (lf 12953575583) (lf 12953575583)) (lf 16577781927) (lf 3391869)) (node (node (lf 3959660571) (lf 15033794656) (lf 3959660571) (lf 3959660571)) (node (lf 5302214667) (lf 11007164452) (lf 5302214667) (lf 5302214667)) (lf 206716105818200) (lf 1144021519816441908))) (node (node (node (lf 10134610055) (lf 9371846788543219826704) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 8265096210403906191418) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630359) (lf 1507436) (lf 1630359) (lf 1630359)) (lf 3391773)) (node (node (lf 918813498284261508) (lf 12080021532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 14161362986) (lf 101716973740181) (lf 101716973740181)) (lf 1040479) (lf 3539279)) (node (node (lf 117110136283283) (lf 139648580960286) (lf 117110136283283) (lf 117110136283283)) (node (lf 1597507) (lf 101164197412872) (lf 1597507) (lf 1597507)) (lf 1639378441399468108) (lf 10939924496)) (node (node (lf 10551960982613777367054) (lf 116560312827956) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14832738445) (lf 12349341800) (lf 14832738445) (lf 14832738445)) (lf 17114816747) (lf 15033172003))) (node (node (node (lf 79791760605869319544422404) (lf 9297870665461944008728) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 9298113881832055013440) (lf 11611234443) (lf 11611234443)) (lf 14564368537) (lf 3211559)) (node (node (lf 13892722831) (lf 17046683676) (lf 13892722831) (lf 13892722831)) (node (lf 101716973658265) (lf 14161576004) (lf 101716973658265) (lf 101716973658265)) (lf 1925349) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 9371900839435329765406) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377247941) (lf 87970326364172) (lf 125908377247941) (lf 125908377247941)) (lf 68727329415253) (lf 548892)) (node (node (lf 106113677861009) (lf 9371864822732938641460) (lf 106113677861009) (lf 106113677861009)) (node (lf 1679561) (lf 91270471270436) (lf 1679561) (lf 1679561)) (lf 14093884496544902398014) (lf 1008911880586788928))))))
set_option maxRecDepth 524288 in
private def p25889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26dc7048309110e382c5e98407041d382e27482ab04c620fc68c80fd02e607ca704c4e91a3a07d441f8e0785560d52702c343127535666ac84f09c0713642fc4e018b9a16bc6f84dff829a0742694c4e11a5137f62098da49bf7348c6fcc5bf1bb3376439f4d27865205dc1a78d271a9537de6a686b89beb133c0a58d371be735bc0c84df1865e0c7626f831c9bbb11e46ee4def9b8216fa6a8c4df1aa137b62e38de69b9710340a68dca9bd737a417a85990b42145a6f4c16702be008a6f3c5871b7537960df8d369bc7135c2fc4de18186073a6efc4b507c1369e26d84c10b8e369a6eec1911a2216fa6edc1550992163469a4dd98e821cb26a2c5871a89375e33286ff0e8937562e68dd38b0e17c26d0cda10b750c7618e81da9ba311fc0d74dcf8946129418f4dcd881a372e2c284229acf133c23c85851acd37262d7832b1aa135b66b681da9a4b34941a84dc7828607426e2c47f1b0d370e0748d7c995b02446564dc199521cb26dfc0890102008a6dec5af1a7536ee26d8471098234ca352c7410d4936e639685be9b6f0e34374c74b0dd211226dac5b50b6e145a6accd5906a510ae23f842a8d7f1b0435f4db38ea21b7639386dc9b6305342c286e09907320c24b81d29b5f01d40c94dad829a06426d5c2fd035536a62c385be9b3b104c2cf8d9c89e311c426184f09b4f17fc6ab84f0991713a41a38c8a9b4b05942154da398fa008a6d0c443074d34de0a581d09a3f074468f8d369b3f13a46cf44ef88de13ba6cfc33b1915367626b842a9b37130c2764d6981fa083a334c6b70d7a1d2c37f86690dfa35a40ed4d078826341a6ccc4ed02ee1c040ed86738d8219ca6cbc4c308e613b40c88d958df2364e39886569a5334a40ed4d259a4a1d226c8c4e90686322a6c7c4e91b1b0d0c68e4d639ac619a22efc5df0bba145a2bac4170bba15d26c5c4db09dd362627385e1068e18226c3c41309aa10aa6c2c4130855360e1bc84269b0302ec0e94d7f83a635f605d81309af7104c2134d798dfe1bf26bbc13d058935d66ad84f09ae706fc0e84d7183a235be69686549a4306e40bb8d2103b532466488190813b05dc6a5409b8136002404e4d6d8cd21d2c6b5c6b706a135a621b84f09acf053469ac40d1a6935962e685f09ac3137c6b04d638e961bd269bc4df1a6d358627886f50e9634de33487491a6d34e62678d389abf071407a81ea8dc311b420686e09abb32146adc34f1ab31bf437f86bc9aaf1bd46aac74b0e91354e14385169a730cb469c4d4583a235143324d518bfe1d243a58d4f8d6e0d3a6a6c7410e7d352e27083290382076a6a4c7430dc6108a6a3c6e51a8b1bfc3a285f09a87030c6a0c075163534fe2f88ca119091b8e39886e29a7b103423384231956321269dc4df0b8e348c2ff873f0e821d32370c42303221b843a086549a73137c2e38d230e7e1d04335874d1a6f076c22385fe9a6b108c37187310cc20742699c5f109e23286650873e9a6312642f84d2f8aee17c2338c6ff0ce134b63a0865e9a571bf437f87349a530d3c693c6691a4b1d2c35b4d238b8e17c2690c1d10cd2347e3a5865c9a3b060c6454227806e089a68dc4d506f210a268cc4790325345e2a0853f08c5345602080e49a270a0428b4d118e6a343e37f865a9a1b14bc21285aa81cf1a4415840e381c6002c0734d09843e3422685c52f0b49342609e82e71995341e268842a86ef0d841e783769a0b1a1433a4d03843e0b842b782c89a0319f433a4cff86c210741ba4cfd8652251263dc21f18f533ee2a6855899f311f42314cb1809232c267bc1cb0392008a67ac339063518e639d86388c4318840034241842614f41204cf38d1e0aba678c1c9063d33be1b08529083a0dda676c47d085533ae32486998e721a62674c69b0e521a22673c54d0a72156427d87150e721c0a1c4c3650711019e03384628e3b18e439d86908c5b18b438e467d8e7219f2672c219009614cc11e46818e2a156a312c6250d011c2e27d862d0e15338e1578ce18cfa1ce43474cdf8d1e0ac266ec56f0b49336e2a8827899b319fc343c73b0d0d0aee09a82ba8c6f1a1431b4cd786ca012c299838499ab0d940258533070d334e10982408c9b055c314c6290c991a1639c868499a3013c1264ccf8e3618f6379863c999b18ec362c7290d89332e2b782ca9993086402585330475331e38c86798e5219e2383c6250e0e13ea662c6850e721c52121c21500aa090a661c74b0cd12dc62b782e50b512dbe5b78b71079e2c92659c053196502de05b84b8998316bc2e08cbf86a61cbc39886ba997b1ccc65dc7270d992d0e12c8251168532e619185e58bca178c28b4cb7991a07cc65ac1c5004532ce29d824499630d94212852f071132be24281b0995b12140d94cab8dee32a63a086e0994f1b8c3988660994b130c0e784ef1947197c650c7410ded327e1db83d2993b0bfc0b281b09937111c22085fe993309f41534c978bb6325613e83209927176c2fc4c918cd21d2c3294c8f89c207042e981dd063b17fc33886ff0ea506d60df8310835706d422981aa86370c7425b831a991b061c0e181f29917071c0f64c8988ba114404983b2990f06b40d7808f0605321626d8467097a13c2641c4bf07a5320625f8c7f89b613b623984ec98fb02ac05784b898f704f41644c798422089a63bc04101bd) (q (ReplayFast.packedGroup 6 0x9e21b9c36106e50dd61b08374844b08441124229842208a21f5c4dd07d5108e2068422883f103420f44f389b613ca2ffc4df0bfd076627081d883bf13840ef460189be18022fec4df0bf90fbe26e83ee87d313741f443ed89ba0fb2111c2110445126e37f849a8ccb1bfc33246cf8dfe1b3a311c7290c45192e394864a8c671ca431946518e76194233bc73b0ced1bc639d87168dab1c9c36a44498e621122377c7310e5d1a8639886a08c571d0431541378e8204da369c7410da51a7e3a0869e8c8f1d2c32346a38e961a8a35ac6b50e491bb635a87128d8f1ad436343c18de60f020bfc6f302fd190e37986428c6b1bcc31a46af8e461aba27dc73909f5188639c86208dd71ce438f46a98e721aa227dc70309f51b4638484fa8ca31c1427d449b8de2126a323c6ed093518ae377849a88931bac22443c18da20f020bfc65102fd04de3238136800f18ac00346238c46001a720c5af1be3174c0e08df0848b084c12241db89c2076a6c1c47d09aa360a71fc18303d9180e26f86029aef087c6bb4cef806a33ba5b8c53116e1332e10f8cca847b086411e438786ca0e1a0a0c419028108ee10c823a849b086c126442f882610ba214c413085110b6209842c878f0da41e3438386ca0e0a1c2c36507090e661b3839887e313941f8460989ce1822165c21f05950b3610f82cc8593087c16442c5843e0b12163c21f058d07c627481f083d713a40f541ed89d207b20f7c4e903dd15d62da8574991b13a46464e3d830206b271dc103004507ce27481f29c73076424b83ea9c6f11cc276c4db03263654276473f8982171c2d7873e874b15241d24e018d4a19aa6cdc1af036605746df4d5f89d2357a32cc5930cb1352626786fc9a67133c6b94d1d8b26347232cc40d099e19624e5c6d70e891bf60dc81d08d9b171c26785f08cb7136c69946598be205546a4465789b613b437e86f90dfe1cc439a86571a55109e26d8d9a874b104c03c84791396111c22181930cb2196c39386ff0d9a1cd41d285c306d615dc2134dcb81ea03e40114d9d88f2133c6e54d2b88f201e42a48d2a9a3b133c7114d118306322a39fc4710e7d274e2e68dba939f35c40c649cd82ee38024e5c41308f215244e485c1088a1ccc39a87270dfe1b3432d83a5031a0dac0a18428939311e403c8549032634442e049c789c607e468e49c58b5e171c26785870e7d22262d785c7099e210e23585850e7f16fc39687410e7e17c2420c4e102ee076a3d5c4c9029a35ca372c6fd0dfe1af41aa45d9828636122ebc5d90bae145a365c4a5096e17e232fc7310d9511966ca818c883b26d437289850f56182c232841d0902121423e865f13a6136c2618e3711162744278814d0d831c046b986678d82199a32fc8891392271c0a68c850df21cc432b818d00e6101c420441d883a38fc32f8e3908f6372444589cf13a201e4264814d031a35bc6b9465f9c7e11944e58889138a27242d780790a9211ec2e089c70e6a053437f865b03191076232848308fe273426d84c3108638dc4e789d109e2152437b86fd0df21d0437f87310cbe1cd43658d730b82170c20e89b188860e823d5c9b50dca1eac30586171c7a26cc26184db09e2372437b888b0e82197c6b98de5028605344d88d9d13a1273671d89cc9c7338e44e64e3f9086136c23884f11c6e1bf437c888b139e1bfc39880790a921cd432b8d2b9c52064a421cd2b13891eae4da86e50f56182c4c28617108638f64e489d39b92274a421c4db08e213c437e86ff0d7a0d541558407108638dc42047ab8c16261437289b50f5638f44e789c51b93137c6e44e3d936a1b944c286171c7738e44e44dc98ba6372271cc9d30a9211d42d785d3065634562e0872b0e931d2c26f87490bfd1eae30587ab139e27144a1c4711c6d1eae26d846f1a5638dc3d587a909e21bf437f86bd069e0d5419482ab128634544214e37898635d626d832b1ae91a6e394869a9a5711bc26d89cb09e215242d78d2b0b8138d626185d31c6706fc1978d619ac210dc21a831c9a2b100c0fa818309d203f40f581c3038a36fc0d68d15026138c60fa818309d2129407e81ea9c5f11c42e9832f1ac10ea62a4807706da0ea26d2c47f1b49108620684209c5b38341aa4e2b829613242c686e09adb13846b64e29888e1702372c6170dc937862668de09a6b132469a4e2786da0e82712c15503a1388e0aa8d348dcb1b944df4627800e1bcc3134e21898606e46ccc4e11b3136962cf8da49c3f05dc0c8442b8826135c21546e58dca26d270ec32d069d386e20389b68dcb182c372898509c213c437e86ff0e6a11c44e185af065a17046ac8549055626dc203883e9c3301cc0c94e17907e030c4dc4e158dee384e3a0865f03a524f60a180bb039d1b9630b893c8daf1bfc37246458d8219120cac74b0dad06360ca84370319363627181f91b19384624c848b03a1383e16a81d09c1b06446c986ba9c17103423581550b1a13242114d838826360a68dc4131a3538262a4847500ee0e341d34e0589b6356c278493d8c1624f26acc4db1ab133b620984d70b3e33b26d6c46d1b59369620984d71b4924f64e1898509be16bc4da8e051c12250423884f10dfa1bfc35e87350b82152449e8355130a0aac20388329c13071c4c285af09be26fc23884f10dfa1be437f87310d7a1cd432b85c10a92) (ReplayFast.packedGroup 6 0xbec45f89de891f140416343d1898211cc26d8e37032200a41ce806f073e1ba4247841107a60f442ab86d10c522e6a7b9c54b0dda19ea7b8c2fb117e0c044464f6f83f63d32724c36d097a327c3698e489edb174c79a4f69838e07ba7a7c45308be0eca6dcc2fb11bd351e2908c791a02091245fcf4f0602351c45e8f69117e163425e814f1b7122fe18088bf10d13dae5ec8bad05a22efa7b4c8bf11f1380670083109ecf070c0c381ec8e3f164c38f4e4b897a392a7b2ced506e5366e0e18d9a9ec716fc6ec85f49e9f22fc6a388fa9e8705dc77b4f3184fa0a4a77ac0c11de922fe7a1830105f60d6c7a78f310c1e169c45f8bf09e630c046a38899117a16340aa8f308e23152c03e86358c6a1c427b0c6f7084d37ce0a584c31be637927afc03901bd3cc644d8f271e61351e1ad8d469ebb15dc6ee4e7988d639e27adc46b1bb53cf60a78f3c9eb309f418d4f5783920b227aac17712893d3e0a58bac9c8f06247234f1781fa07ba6a3cf4f1a8e0c0478b88990b1a13240aa846b0c2a3c9c74b4f4f9e2e0c044344f179e9e3c5c6a34f5382ee232278bc6150c3623e40a78f171ea316bc47f4f179e2e23f27a7cd4702963d0c5d64f4d867e3d2e07e81f09e930cfc0f84db789ba36da6f7c5851bdd3d1e37785c09e8b030c26681d29a8f0bec4ef861b0c2a0c0417d88df111a278c6a389e49bdf37bc20f4f4386020bec0b64f418b0e274a79fc4c11e253cf626386e09e7716bc5254f138b0e3c4a45ec471117932460bb8c9110813ce62458d8a917b11ac23c88bc9e6f12f42114f1f9e3e2fc279acf031b153cce2d7885a9e6312f474b4f2f8b5e3c5a796c36d0841272e4e58d229e5716bc5224f299d8216fa793c5af113d3c962d78a489e4711e43778d930b82111c0c84f2181de2c9a78fcbd905a62efa78ec33919293c6e13e828c9e3309f41914f1788d616142638e96917f16342c388be9e2b16144f14f139bf23752788c6870d212e6e0ac80bf0c4d2dce0df84cf03a52c9e5b98b27022a2e6a787c4710e4d3c3626184711d851bf626186fc9dcf130c77384f09ddf3bbc4de4f0b8c5a156a662c5510a46156c662827a9e1306fc0e94f078d0a09ea777ceef1e0b18744da4f038e921bd2655ccab1c1505c6039818c82db05c4006816c9e03030c3934eff829a1ce277ec5850b7d3bee2648ee719093bbe4da86191ddd3be62c285f09ddf3bbc46e4ef782961ce277ac0c3017a0dcc363c6c7000d037602180dc9de702cc0114ef182120fc2777c9bf1382221c776cc850dee32a46ce4eeb9946109a774c14d0992109c773c6f71a5a1bf2772c36909713b8e2c28dba9dc311840f94edf8b5e16fa76ec24704d93b6e2f0831e9d3b03bc74e83ec9db303bc0ec4ed79a9a131c2f84ed58d8e19ea769c1b903b53b461cc84629d9f03bc72d4ecd883e37066e085ba9d971734323474f88921d3a764c65d1986065474fce9f03b1384e70986d89d8f14242d24ec588d6161469a4ec39946362a760c7351d7f35e46c54ebd8ada169275dc6ef0b7d3ae62f086089d6f1bdc717cd2d1a9a38ba4d8c6ef0cbe26c275ac3b70c8d3ace22884610359188631087149d6311840d74e4d897a119c1b68e4c9c97392c2114eaf83e63ab6080810500453aae74785f88d0313ec3404ea98a9e191a6d0c0770a9236826b1cd631b153a9e04781aa9d4b06dc0f94ea38c12079425c4ea18a660e2237dc6dd0df53a7e22283ea9d3b125c0ec4e9b80b609ba74ccd2d039d39ee0618e7a9d2f37bc2114e958ae631ea6d9c3e91b6617f2733cd931ccd3a4e2238e369d23197c1d14e6588ee15dc217836b1cca0e8a747c4b307c13a3627b820e9d1703a40f94e898daa198a743c057012d3a1600a81688cdf1b743374e83829e1b82740c5d7097139fe0c88e7d888e16fa73dc4cd1a5a1b4c0e7849707a539e6705858d1bdd39de24a85fc9ceb0a141904e738e9a35346904e7188f227126a3c5c7099e16146a38d9c9cdf171c2d785fc9cdb0c6425c4e6b838e07ca734c5090b45399e33686db1399399622281929cc711141d14e618ba6397e2d785fe8bb315dc2ec4e5386da394a72ec5af1b4d396e1c683ea8e1f19443874e59807e0e0a72bc34903e539560bb81b903b1394e25e85851ca33214655841e9c9f130c6c581b90dea330c0ec4e4d8842392e6548e498dee362a723c187004539162d78e438b8e17fa71cc4b507e138be70885f08b5714bc1c245a78b5614042d34e2988da16142638db988461b8465484471b71388e1db83ea9b5b125c1f54d9b830e05026cbc42f1a7f335c17c4d3d8c4e1b4269bcd930dde11e47148dac9a43133c6b249b1936216ea67dc1931b261be427a4cdb99861bd427a4cd19a5a1c5a65bc3d1092a17ca659c049070932960a18d86993b00ec01f8428991f01742314b43828610b24e6c4dd1c711d2e23f8d9a8e831324711473b898234fa39cc4db1b2d1cc62708d208cd3136c334472f84363342394c4e9196d1c9e26d8ca48e4b07044e64723838238ba1d4c46907511c7e25e8d3c8e2f133c69b4713865e323a277c4db09dd089e296822689e3136c27847098a3633ea1bbc52506ed1c1612b8b428577085c15d470384b632ca37fc21519b51bce23f8c9c83bb13840ee44f589b613d215fc217057d0af610b82bc84f7085413d4279842a))) (q (q (ReplayFast.packedGroup 6 0x289c1978a0a845334141144ac980b60932562c55104f52ae62a98f06953b2a741318b12956f15342ad4aa589c613a410444a7894e2a94564825f15b92a9612c825115a5129e5658aed04aa2b52156cab7055a02ec2538aa5051a08ac25484ab1e3a3a5457d4ab7894e0d6456049a18cfa2682552ccd3094e0ab457d829d05320d6455c8aa5156e2b1408880551189334e66984e912563c0c6698e329e07129c25484ab1e3a334c4c54e9589d2262c4958e3389ce0cbc4cb4cd3855a08ac05d8296962f087c1238e950a26008a587c24904dd2ab62378a6c894f0ab405d84a7052d24be274892f126f0cb41958950925f139c2748a190652257a496c4ab0952139c2748f190695129e25584a9125a129c16e8f18894f24b4115823504320ab405d84ab095224dc19182e305822b0425584a709c6116c274844d0412082c49781b1024602e43cb8022926f09f4496492f89c6116c274844d0412082c04081b0925b08ac49684e709d20d2c57d492d89ce13a449684e709d224dc497832f135124de27384e906520cac49b4aa38d360afa4d5c4cf0b9a38ca4cfc0531335236e053827a855b0ab458744e58cfa334a156c2cf11b62ba455189ab055a139458b82af069a138c2748a9b15e62b040d2820c89cb0b3c05689ab162e0b3c01582230cea19f427284e90562044c556810b0536013c4cf42ad855a0a3a679c55304f52c5e08682b095ef148429c8f7304492b8629c854a953f043406f49ad84122b024d5c6930cf208942908527162d268602a899a925b2664496832d1341267e4cd8ada933b0154122499b8a7a091246dcad1055b0ab41458aa2918b14f467042ad855a2a8a41dc1b90986073a156cae9158208ac156812d10750ab6156822b09c6231446d899d1326070419781dd19861bd44cd8712933b139c4cb48db8456139c4cb822b09c6264c11584ab0952236c19383211315236e46d844703be330c37a899b886a13d246dc8db1336267c26085c71e0613ca4cdc4e5133612a424e85f90b3e267423884bd19b624ce24c8f3491b712ac254849d089a0c8c17182e50bf236144ca8da708ce2642462c22b09d224aa156cae1158208ac25584a909d22a7c09482ad19e63c7457b88db118a13a42718933037e130c70a84f291b7139427384e301de26b44d58e3511b533ce5608ccd89c613a41054af789ca13a449680ef13350ab627184e9055a082a54fcac115c22bdc1a680a7055a044c54f855104f61a1467942ad869a029c156855116152bde27184e9025a082a571c6ed0d050ab678882ac959b2bdc571825f15990dce12f8261169d03260198373199a03227c8c5271f22331e663855a9f2300c463c4f8f875e335a788cf1104f53e3602a8f8c8e3b0ac438e80ca9f1b14ec670c2b119c2091278bc33f1e2d336e0778cdb03b93c5e0fd8f169f1707fc1ae43798ade0b2208ec039023a0de2740c4d91d0102c609d80b10045339e23784f4968b146c6734b3d88fe02240b181ac9677130c6ad8d8a81cb0a2c02180e48713135c26c83888f5b1eb412f825904c62cea3d6c7ad04c209545a247ad8f5a2cf27c2c53105d616a27bfc00d01bd3d3e17c8e95827a0b32749c7c30f8e36d273dc25504b23012731c19d0129385e70b88dc9be719143804db983ee07b26b1c557060d2fee0888d6303b11ec676085c08f5b096c5fd47259dd637920eac4731be5007e00f80211b6907360e6848d03a901c618082fb111a01c46dc43d1897e362a038c2fb07a201c442246c7808a0de605480de80e318747bf84270dee1b4c69684c306b61c942ab82fb128a0de44ed80c31f0a106c26184270dee1be43d687b106f2276c03881430e02191437786c7094a135c4f18e6313b201d474a8e3701d205cc0f54e63884e1be46c986ef08e611f421685770b7e274c22389d50326367c0358f4e80e3030c69680711cf50de621386f91b26197c37784c308e613541bc86c702863e0c0c6844700ea16fc4ec85771b050de6239836b06f2276403a8e631c6d1b1e2398429085e11f42bb89d90b7e01d474940719b263e0c0e78f23031a05d40bc81bd0a3e01c403a86c699071bdc3698d2d0986320a7c4c29b04e13e1e05680de9f0b0dac64146c78d8e0dd2387c70f0a953d56023842e8da3011c025842887a30f44392855705f61ecc3d7894506821b421e8c61d1efe11cc392855708360bec3d687b10f661ebc4a288df13ca07ec21385af0dea1bdc37c8d550da61bbc6c985bf0b8215dc28e8f6f08a605cc39c81431b0e10b46c289db09ae278c2e38da70af217f4193853917360f441be89d88e4b0d5c30e8f7f08e2075c18082fb111a3d5430c861313c6279426087251b16275437a8cc311be06e40ec80e9193226ba2a2c54507a13e0e23c81909f0311ec2688f790ade31ec7bd4f779af63ddc6c24f7f85f627827bec4d5085d3dee2d2852f08513de66c28d7b027a3dde02481689eeb128c25283209ee309f414746d183f61b427a6c2490a853af62eb8ebc8da31b445cd4e958186045a68dc47d1a351b4619f80fd1e9a07bc3688453094a372e020804508512e6e7b38b9a996b0c8474a831a9737372c45fcf6703e207bc0c48cb48da33d9c7a680fd031207bc09881c50116008a314c0f701f6008a2abc5570c3222fc17d89e28aaf155c7b888bf05f638a40a688de8aaf) (ReplayFast.packedGroup 6 0x16742cb85169d9b07041948cbf086e34a265fc32903820d3c694902b0d751d462358ecc8dbb32fc2df467181de0edc196902d0ea21d4c36e867107d611140ef4df7865235946fb834ea05b0cb4722466f81de0edc26584e103820ca42e681dd0cde19ac21e862a8ce711d426580ef204e1b6c339902b8dde39f2814c36b0741409e1db8ecea04b11ec6834449873a1122502c5871409408e23d8dcb1ff9399e2d78fae8dbf01d4077838d1cce3462339c6d90dbe35343398dd309320762337c4e1076e03bc33781d9087218ac3355021828615dc683501f86d640762bb8b4a93cf279c72089faa0370cb452450198652285280bc59b1b0940562658fb4a02739045414a67a026294c1968a66a0270ca41978a82a023141428a85a4a01f010c7ef4ec789fa3b1a806c5030a261692805cd170499402628585130b723e92502c58514093a5e2358e96a00f35543014ea180963a82802c2e9008f011c11e500384560be27a7cf4f05e50b2e09e82caa003335c5a54fff8ad6169427e85b89ffb11ec68385ab127d3fee1d78c9d07093fe61c98cf89fef086410e828c9feb28541978a489fe708ac1464ff184560a5a6e6c46b1b9927262d78177139137760bb8ddc9fdf091c1384fed89fe14342d24feb90b60cbc4254fe980ae02527f3c1771db13f962b78fbc9fc711443044ecb89c23b2a7e0c5871f81038605680e09fc3161c7944fdf8a6208f27eec577056a0bd27edc39507e13f660748c989cc716bc7314fd7871a19ba7eac27d05453f4e2d789c89d373a6c13a4fd188e212fc2c68e509f9f28b403a88589f9b283403a884a9f9732846b24fc988720faa7e3c5850b0e277a7e2c235052d3a6e74d80969f870bec1ae4fc188e2362c37c86ef1b2639fa7dfc05b013139461b68e509f7b14c42d24d979b0a11f46cb4fbb84320bc26cace1f1b2a31fa7dccc9d03593ede6ec85bc9cc705dc6f849698652286249bc9371cc625a27dac34f1a521ae424c8d4d1ba53ece2e2860899830cb43a48437198119be1db80ef03b219bc1f54fb189ee2f6a6a7c32d1a9e3eb66618d551f593ebe1968d29093235426b6c4f717d91d262d7832d06a635b435b84990e913eb61968e5f09322102692c32b1a4a39227d5c4f717a93ea66618d5503ba126472f4fa788f2170253fc5af144d27d653f85870b0a27d253fc9f90b1a29fa7d2c367082a118a7d1c4e70826135c2ea8c7c9f43034c06b80229c7b11fc0ae8e3c82830b040a04f9f88a21184643414183020502758c4511d613e76566824c9f3706140344f99872601a2731c3291cc53e5e1a28eb89f2b12140d681af01260c0a7c9c9930556215a554caa9154e118a7c6c40d098a18aa3c1c7830f0a008a7b9c7810efa008a7b4c1651e6916f62de84350b853cf62d784cb0b0e34ea765c1c11d953cd617f8ea68f270be4178856f05991e3e3c7879300453cb60c2808703593c6604982ff03553c461a18f689df70cac77d4f078b5e0cb469d4f038b6a0b2277dc5af098a161469d4cd38b0e334a76ec32b11fd137e26f8d550dd2124472f4e95898a3cb2731c32b12bd2bde12f8af69ca709647c645938b263cf270cc4791c3136e62378e528e77164c39d4adb85f62b6a566c21b1599104601d8e62826f104409b43c186c60f0269cc1b91a7110962978424844f060c6dc40e5815a0392108c211044d0dde01983769a0b060c682493f88f624fa724c5d30656397a719c2b5062a385613b82929b63133c6d84dfb88d619626b0c1551df534762e3832d1ac134160fb8d9e99f3104c67c4ce1998613842e68d4b038210f43234cd38b5e37ea32ccd1d0932196260ec1c703d5301e1db8e5a980330043dc85850f7930062c68587102d2d5e193835c969711ec2688d7a8f5b0d94289850308fe10a46bd81650b491c16074806b0261094e3d682530e0a300412e8b4a96270cbc2ff8afb888e076a579c5db09712bb61b2836915d713641f042538f5a2d5c603825318392ba625e8e1519092b6e11582749017204c405836d10312b4611582f2958709f414782e5063524fe26884288beb030c49f4425884a0e1a2f7c5ef091617d255ac1b91ac1127624584991b3103de24e80f713692a960418edc8e0726342a48a1a80ab0154670421384261c0a497c05b012904a6094820a89571a1413cc55304f112761a684e709c6127430f44a784be261224ecaf315820d3425384ab09521274497831f05c217e2497c92f15f5129e07b84ab0952139c27184e9093a082417f834b0bf20bac17083230532129c4c24a9d88ea3922156c4ab0952325207bcae901ee0ab454d8263160903de07b8ae8935b09fc01140f781ee2bcc1ab89ac81ef2a741568b0504b226b457982fd055a093c255845b15a22b6c10c823505ba0ba402d8141049a03dc13f8acc81ef016c1268095159a03dc1534a9d855a26b4579822106b62ad412f8ac2935b2b044d68aed09ce13a454e834b15d52a7657989ad15da0ab427384e9154a06941a58a9c959b142c1258022935b138c2748acd13592b5602d805705492b3656a84a9095609f419184e308b613a42268acd05c606bc0d8820b02520a4a566cacd05592b5625584a904fa0c8c27384e305c22b5430f4aed895612a41938c95125d2b76140828e95ab12a424e85f895a706fc6b3492f925e139c2748acb92a6)) (q (ReplayFast.packedGroup 6 0x2fe200867108020dfc05f9049146d21864308a870cde2a324cdc6251335201e2638d6486ff201c4f1880706fe184481b89d50382278426086692079241e0a18ee68ea7356c482437f8bc2201c05f87530aee276c7e387b30f5e0dfa3a9c611100e1d4c4f048078c22201c4838dd7148d241e4038a091be215dc194861114ca02fc52c858d14c2241c77381430296361c23f88a49be328244038ecd142d342e74886f89413201c05f8a090aee16346854dd79c0a23f2685c5e1146a1fa43f68a4306ff3e5c26a84510b6a16dc6bd837f0a2e32de1e282870aa92a462df87351af2339a504cf970b5a282423885bf0e6a35e427a4a09900e184452349ed891a362a403c6110b0e0eec7668327100e281c4f68a14940f16b44758a1493db3ecc6dd48e58b8a36ea403c0bf0c22161c766880711ca11d47cb85ad0b7e1cac3968735032a35346bc89050912100c1fa88571d9e28ea244c4950912374a482c4c11b15239605f86110b0e3b3440383ff11c923ae26086de91cb1d4c5154847869a0c145ed4807941e28cc3a9c47109823b2236fc4711e5119c605f8a348cdf05dc36f43bb8b0e0d3c35d86ef07723ed42468d28877310dc73e4151952234a205fc3b9017e19c40a889ed14120ca42d785d31be2397c21b87531af20eec1e88a06877719c405f815113da0ca41dc8a090ba6397c3a68d2d038210244238f4511d505461dc834d0c3e0ee405f867102a2102420283fb196e2394415866f11c10ee605f89e30c2202fc265880711d211c46c586f50dee330c3518d4d120a070419485cd19c2352c6b2831106260ee41dd817b0af233a615f8ce904f5241605f88070ce22382403c4cb09c206e455e89050b9a342c2388d8b0dea1bdc6968d4d100e074a685c611017e2782482c671017e2752403c4cb0c8e0f342f94673888e3d1a05fc673069a187c48286730ce2054405f88071252372448340bf87f602fc8249032920b19cc1a684090c3d201e2c390491d9a2422339c6710c22201c339892508e212fc6c587010d7e40f448346738996161c7098ecd064e24142388d8b0ce636ea403c6110ce2201c5238e0513bb0ca450b48ed8852342c6c248078c2219c426685871c260c9c80c84711b16379c339c6f90b8a1bbc2c585be8ce319cc40384cb13ba19c46eb84cb1d7519c67ca89dd0ce6201c0a8840507f632dc476882b0ce2239265bc4cb09c206e47cf85af065a171c816831d0e9a10f46968cb70c560f340e94f9f837221244fe880914013e564ee8673100e132c2048dd71d7706e44f08d1d13c9375e47484711b161bd46aa902d11d927764ee867311bd32de3698d4d196e407c2f749dd8ce6201c26581b90c2227842388d8b0dea1bdc0ca8d2d03a6030c4ee84071089277642289af13b2375c1fe89dc9baf301c0748345193132de2658cb696ff375c0e946739d760d34339872189d6187a339cebb100e132c2c38f070e42249c204840510620fec48b8673123d1c864038e131d76132c2c38f0702a206e480d8409080a2dfc42d85870996030c0e986610cc634b433386a10dde1b5435c87470b7a0d546e98539055612542e583d30aca0dac390893f0cf2050c10882da96ff132c1e48b7f0186216a5bfc4d109c6104c0e98b7f0cce408c020874701be374c2e28c7c9d77201c2c384cb1d7611c4764cd8b0df21bbc81785be9d77201c2c384cb069a384c193861111f606e46fa8f971136114423085ad1d7619743308cc30dde16fc21b89bf1fb2076275dc1d303a2030c0a18c8710ad399e07783b71d92074a709c587202a2a441a74df5837205dc23c8df495231aec21b902a900f278c40384bf08e2362c37b8d2d069a23f40dc8e051dce074c19681430296030c525889d10b23e7c7cb480793c6054452388fd0c2202fe26681b9081210141fd80bf08ea201c1968865152220260618e13204d201e0dc847b069e34a435c86bb088e34b437785bf2042074205fc809100e2a2c05f84371ccd162e2d6860882a3162c0a885a713be32fe2c38bf08b170544521457d828606b2262c3270c1105462d381510b0a2fc20a8c15113c611ac2c68cbf0e82241a0a8c4c508e212fc6c586f50df2355437781510afa40b44ef85870b7e40bc522457d9486054626284bf08e2362c37b8ca909d60d3481f8dcd1b72050c820861f02a227647ca84611f2d054625f84711b161c0435f86f90dde40ea037c06f1a7902fe26681b90b5e0cb475d8e67069e35442be858b02f605f435b86b90d7617446aa8d2d0dde180c0e881d30b8214e40a880bea087184447f40bf817e34f23a0c46b0b1a1d026b8cd711f051316262904313bd41262d7832d0b8e3542821d043098a161c75d8a41208f184452250439486131681f84c513c2161430888df1a722792262d03f098a11ac32c8cd311fe184447d503fa07e410a822c27d1ee9410e4f1846b11fa1d060dc8740a083169c1a6904114860c147e38be4a083169c1a6830517ca40fe2c68f14a07b0ca41a7503b869a11c427585870b7e0d3c30f85ad1d730c9c75c5039948628e442a866f142540de19489d4a06b0a6c1485033947e216c50c866f149540c61b690308dbb0cb436e500385fe400a818c46b098a107a7fcc1851ff11b762d78749086e1b72070c28b01c140be2d68f969d770cb42d78faf069e10dc75d86ba8b3b) (ReplayFast.packedGroup 6 0x87418d4d6f8c160dfa6b3c59f1bc535260748d7e9a87135c2cf8c9286ff00a41bf8a249a6b173476b437f880610240148a2306fe00a450e840708e2130451085851ca2286a683c2a71333018412647059c7a008a2e1c1430df90dfe2e189990052288c382802908e2241437a86f70df2330c69686ef1122341c04789d7099e06e42c381d307720dfa683c40713ae161c4c686711435170e0148a2308e2241437c865f0dde1c14014889108fe3da40b2898d080e286c2a485c30b8215dc221902908592fee6b78e1e8e0b1024382802914451c16382802914492a267d0828c8e0b266423889050dee34b40dc86f91b261bd466184c10e0929b62bb842c8e0b36043824999805223c2454c8a91dd229b2382c1b902ee064c38281d89143266432b88a094b33bac5b949898a922622527cdd50a923eda503c58513a527b62608d98922f13046ca452f82ee293c7208a76817f015c01140298a5e00a405f89171382247e1158f70916f04440e9452f8052265445b852f0052247c6608549080a28b248fc0290556216420488b6922f00a429789079b92285a45ccf391cbd22de29788618bf6217e1a6861e828307240a047378a721c2a297c52f00521844525464d86122f4a297c52f0a9f00a4523452f8052292c238854f026614ba2a7c0290a5e285c2a7864d1f2d19be4838eb08c9b16b427887010d7e1be43778471005202fc2e089071d623acc17f89950a9228b40488e0710b1153e23880290a9e04cc47e454f805211c429784f10df21bbc44e8a1702ee3bfc71087390bc2290c19381430c1211442d685bf0aee361442f89c08a5f00a447e413386522cea014c34d005204cc2fd861e894f131c2c28d64826700a42538a49094e14bc01480bf0a9e06e4099814302ca16667628a40826702fc16780290a5e129c2a7813303721664520902f0c9a0bfc430464d8b0a11ac2678def0b7e3d8c39687371a5a1afc0e98355079e3e4c2018a328b3302fc16780290a5e129c2a781330fca1f8423f8599017e1684326415182a20d3a326cf97068a3ac46da82e1050e0c6a2cccd8510be26fa099c18b203228540dc85cd0b32352409984cf03a600bc3378df70d3a1614326454f894e00a447d44c58aee0ee2253c52f00520d3430f854f08e224147738143098a02fc38086bf0df21bbc1aa84a71f2e16b475885bf0b820bfc2c289910556152442a84071451129e0a18471017e11fc7cb85ad1d6216fc2e082ff0aee3614216885f1992129c5df4809826a20222a7c0bf08e2241437b8ca90982153c0a181651b9a23e22a7c54f098a11c448286f90dde3e5c2d685bf0b0a23e2430ceb11f2d153e2628471120a1c0435f86f90dde153a42fc3452089153e23f834f064e3e5c2d685bf0aee217a262c0bf059e153c01488611426161423889050dee353426085f10b8a1c0435f834f140e1312430c0bf059e153c4778ee7028613040dc8471120a1bdc69681d30e021afc37c86ef1a9a00a41a7832710c215dc5038fb30be1218623f8d871b0a283c25180c30c12212c2d68eb3011e1704048898b0a922832297c029017e14bc0dc8861113629240bb84791a4e359c4f68d29142a29040a183271f2e11444df90451eb22f6c1708d8490c314bc05f82cf08e22414773854f0df21c040a186ef0d7e2184447889f069e0c9c7cb84510b5a16fc2bb858511323614822888690c3133c0dc8471120a1bdc69681d30e021afc37c8d930dea330c05f82cf0a9e05dc710835503b234645fd832701d201ac52c884b054e09f441f452f805223ec434852f11fe11c448286f91b26387c0a18471120a1be43778f97068a11442d685bf0aee161447c885f9b0a411446e452f8a5e21a22a7c471120a1bdc6a686f50d46330c26081c10a9d19be0dc85cd0b32352409984cf207a37dc35b85790d460afc1884133826604d46eb452f9a4e23ba014d04900510aee2358efc80530aec014866f080214ba337c8ef0b0a131c6fb452f817e19bc014885f03820ca447c848309a2059449f8d850a5e3fec0d681731a51217e15d802911dd20c62658a3080530aec01485851062184450c4831899e37da014c2bb0812100433780bf07f600a481c8a308b33199c3a3865d0d46330c26781b90a9f0ca42e68d6519c2352c18981dd062217cc2bc854f02f6029c6744029899e120c0c582cf09a2059449f8d850a5e15dc2cc8ffb1c7a0b346fb80288577410c20080bf0cde0aec2358585037234d40a18483037210241fd8405106206bc0b98611146e216c51f8fd7145d20c620482ff0c22216c4cb82ab1f550aee20090470cde02fc167818b061a05942688483127e36142978ffb035638f4681802997b22cd45d682bb026a00a4404c64d0d3919be82484010c2219bc45c840907f61014430466f8c2219bc44f88ff02ee36c4522466f8c2202fc20483fb080a202442f8831123e19bc48b485f88f2134423d81d713da050c683893f1ffa408c2d08ffb0012002c085885f1a86216a42fc85f1e422a22404c4cb10e2209c45d88b7037220221becdcb01bd01361be8c9d1b961b440264ceb82ae33ac15f4dd79c02352a1e9c3b71d120f4a4f6ce1f1ade352224ec471065a16bc0bb8fad093a1bd44f6831c951b11c44824a87898e373252cc1b91413074c1bfcdc303b102fe1bf834d017e187a338c5490b79)))) (q (q (ReplayFast.packedGroup 6 0x4666f981189a5f34bc8124f2d8b5e2792794cca31a653c860d981af00ae00ec0584efd830607dc7a44eeb88fe058c7dc4ee58ade0b1a76bc1831edd3b0e26580c31d862dca023c2ef008d3b460d280949d9f37a481246e79c1605543738667039937f623f8dfc809b11f40264ec988e213d21f6c1951aaa0fb2760c4790b7d36c62678d2d1a9a34cc6d88d649d7f197439e8d331a4236c60a18db09d7711fc26a8f7b1b0d32866428ca11a413a7e1758fde9d3b02840654e959806303412c8bfc9d23345c7684e8986720c124c3c1951986261a73bc4bf09e5110e26e84bf1d6904ee09d816887cb10e41f2862a87db0fbc1f684431ced39fe0c181f903e139d62388f3e9c83130c6c54731829a1cc26b7c1c1065207726b1c1071add25a66b18304926f25a449b4e2b88ce3cda20fc467083d389e2348e949c3f12147964da188ea3682700c4791cfd34762608d1c962f04f458b49b188ea26c26f8c4c11f962412589c1c11aaa330c2e98b129bc70cb452241df89e6077c37a460399863554300860309322bea6e1c24904e537061b4836507c136b62e385f29b47106420b82c89adf0f0c7ed491788e6245a0efc195198603bc0ef81dd088a36b23a7c4710e9d35261fb8a1e93ef0bfc4fb40e180860382685c4c11ba933ee20a8ee499db06741394cafa00e1bd2655c4c11a45273607789cc9507087c7dd4a7b810e32ba539c5cd14df13044828a6b994217ca533cfc7148616344f1441f897a107a529c2471f352946155898493ef024c65749f181de06546618499092a3a7a1c0c3810851272603a8cfa9353346c6c181431eb9269e22e8068934b03bc74e844507dd046e03a811a934712fc6c586f5198606541db898781de3a7a41dcd0b09dd15f62618ec3107510966e0842283b3100c0ec437f88b206146d1431d847e0a920ecc1d906fe0c7430b8a2283b30c7450e84250afa076418e8fd1144122a66558c84914315242e0457d863a2874238831d097e362c37b86f91a5a1bbc6b788f106fe0c7453f808b08fe11c42be85c38aee16fa212c31d09d610944eb457d89ae170c6c24425863a288c21284c303b211d46c586f90cbe1bbc1cd808b06fe369418e8a21143a39340a18f35131a15242be84430b81076620381d88fff33dc73a80228a5f0534211408b8806022a1d3c1771c55022e1bf86170115076618e8a1a81170c744488425063a0e9c6b7808b1152288c23c8425063a109c37b8ca91442053474a8a1c811711e40bb81b9063a0dfc0ec88010ffe29cc5418e4114a6350c4fb814b1c3e324445083270106022c67b8c97136907660bb831d1dee275c1bf84d70b3e324c1bf859f037205dc21386f51986076407486f91b261bdc69684d708f20c7429786fd028610bc1b5898700d6064a4c3c4270dee1b4c261831d026202ec1fe8c9f141638d453d48a1899a06e43298655198634b40ec8dc3039d0e9e0bb8425063a35bc454839b074e133445089a30cae261c4d249a3934e3f4c54149878cae10940bb831d06fe3bdc6a18986914305dc450901314a5228645086571c6a26a2454c31d134627c4212831d080e22a24d1c37f063a10946b789a3139227c62038a6e9393109c37c86ef06fe135c23c8177063a3bdc39c8143139211f46768d8513f6279e2bb8ede9393350c4f849a388f205dc52889a313ce299c0a1814d19da2722533c17703721ce45338c90934b26940a68e4c87970f2c7c64a5188f205dc0a58ef71c3e29cc5298655099a34b46f24a099b0a10bc23e8cd693932a047208a50934729c47208a4c90830e04217457d9436389c5104425863a23c21d3ca7714d6268c4e488aa863b109418e8841074e0dfc6b78617011e06e45048d29069e05cc22386bd1af213c47648a4908fe15f468a4a0983720cb480d89e5098613c477387410dea1bdc0a18a45198634b423f8a089a2b3544249cdf1069d109618e8e89074d0c761bf86171ade2104700837f084a0c746f1889a863b388418e8a48884b0cb44b4901b113e05dc77f8ef7148a350c4f242258a4e08921cec04908490c760bb847509c216bc1968fad063a1cac329849309320e742e049098cd20d4245cc4d9192521061bf861711f60dfc3058eba8e9f1cac45c8734873b346472f839d0e9d124635a8682874f12441bf8617074e264a248c49109e21c0435f83a706fe182c70e89968b5710a42d58d8481cf1944073449191b20e9e70084750a9212440dc866d06fe185c6b7901b092206e4700854908ea130c27886f50dee1be46618d2d0dde197c2e08447088607646a483a68cdb19b41a7449186fe38046b786171d2223ec2a48475092223fa339cebf0d7919b669486730d7512462d784910b82122c76044918b5e3452224c329065a242218ec17708ea13842d78fad065a0c743958653108212442e08d19089219b26a4c06b1a913806700861706fd05060ad81409d932904762c74113c138062038e009d773a4447f8eb19c260d3a748c32d11fd384e2388e129d130bfc5ed4a09835a05cc5044e7d890a058c0264e019c0228aa728cdc71b09384e35b86bd117335546bc88b89c0335bc4798a2f065a38126fbc34f0b5e35446f8c6b91a5a38426f7c72311fd378e0dc84c31bad25a619689689baf19a41a74dcd837234a26d8c5772049366611a828c9b2b095c4cf4d81843e) (q (ReplayFast.packedGroup 6 0x1e1c3ca80c309d213d42528aed0f5a168c40d88150b0a2e023bccdc1090a004400e87d5076e0e8426e8021002e11c41e886f71a5a40b43bc84e9205e13d425281b71f1a1e0c57587ac89eb13d41a0c341044d40be2e985cd0f16183c3c44f4b939e0e840fb90910ef241843ca4dc18792273c2054aeb939e0d9423f84d70852050c5768aeb0eb52bb61d084e90306183c8044aeba1221de43ca80c31e1d273e30e83a0903f20642c2881e897b128c3044481867e0e861d087cf0902273c84581bf09e2130c37b8d2d03a2050c57587dd080e12f2575c365085210b426b857713a61fb24e7c7e50c22273a240c485090211f43f280110042007400b8f7309e21bdc696876d0f561f724e7c4051b922072407c2ab0dc91b560fa81830da9202e1db880e897b12f40df84f1140e1bdc69681d30ec602ec061836506d21fb457587d28eab133c69986670e8e359236ac3491e95198e0fa8f4a8a8b138c84b44f5830640221d0c7cf0faa0e843e8908b0812184420084f51b92204a27ac4010ec613340df83651e8a19743318d550daa3924817880b127e050c27a87770c2e420a27ac075139d0e863e887cf0faa1f9423784f5211606fc2ff87f508de0f4425f86f50dee34b40df81d30df2364c32f8d4d0da60e341b2835f0eaa182c3f685cd13a6379c50385790b0618042f985770f661f7421e843b079e41941d085450ed917fe1e886f51aaa174c19585ff08762f4227ac7d30fca11bc84581bf098613d437b8d2d03a602ec57646218c42156a576caed0fda281c6e084d50fb942761a480fd054d426e26a87aca133161415d8dd91a41425e0c1909589064022849c4eb04110b4e1698c62a12307040df8778a11f0cfc113508d9e2e215231bc5cd099e2dcc69985f3005e028c0658637158933a62e985cd103d1e3e0088021003a005c3c7460188861bd454643118dea355435181bf06560c4418986010bfe028c2a985b319d1422e0088021003a005c7b950898bb633ea843c209005134d615d85851a6a1cb2842c47f085133ee27481c719f541262389048a10713443d6506588fe419281ccd2d2071046608c8d8a9d17074c08b81b71d152fee5fd81cca103135c6bd4eb7884e052c75b4e7387ba037a58dc1111635391672285851ce537460b28dd0a0ff130c83ec5d320f7397c6ab84f2a0f30c9c72e50779a5a2dca83ac4751389123e247823ca0e7087410d80fd067e0a82838c1fd202941be30b89c0a0db0cb44e14fc7829613247e3506b82961bf2834c277062941868308e76a0cf030c73b8ca3039941960b2842c9b23060c0fa8d90a0c7060c07e81ea906710144db470f8b1215ec38745f58bea20ca748c0671d2141866518f449e8f15bc7a34d539aa60a9a63bc0a918ed417e610825f182d3bf623f84e903063bf477590091d591cc62648730a0bb1334733505783723242121c53b04852b8e29c854b20ae1c32121c54b15c6090a82dc30d059933fe23f8d7a806b00d467f419b80b2066c04a505983160c2282bc67d042541561cd8096a0a708040ec4e29829a38a276accc90859352e73283b899370cb4301466b8e9a19ac2e98c9b1a950dd629683751daa08427aac04b1ea94146107820b030639aa6b5c32d162635aa6aec3271ab910860a6842081170824045504f83f64052826cf0d0f5532be6578426a09701440bc818ea0931614725504381fa2e6c6e58c9d0261322e64583470bc21184304504183f60d7281fccd7052d3f06267814b1f8139b618b8e6ca07b188c35683328a5f1324297503b86d60e8a81cc1b91e8940ce264814d039d40be26680c3193d39967328143031940b60df8f44a05737a46c2502989ae12e268ec1b91a39409e6618ed2a047060c1a18e6aa04302340d84f7b86360c840e483788dcb1b942784807830607d46af8f7b1b7d126e2e6840d0b0a126c3a288069ccf06e40618e66a03f023c0d8501581fa3c42809c1c113d93aae26c8eaaa00f0f743634d69830635a2023c531008d3fee0e385e1068e0c827c9c53d0aa63e4a7edc3490212182425984b707e2117c0f94fd7898e16146de4fd39b4631ec2b984b89f973ab414e8f6688cb11946c54fc78b1a3a5a7ddc27504e608c412387fe9ab7356c2134fb5821e063a055c0ab01bd252e7da894a9f73087c10e8324929b00a441a494b929625327dac5870b1a25f25bbcb77021e2cc2064c39f0191252e2c2894a875b0eb402e839886ff06041bf4d29865a06e42e38d51088e34a27d6c1c503d50b4e60582d318a938962648e249f3f069c0cc84629f2b023411882749e430d6c5ea41b58b9a06d26bac1c71ae939762388e5c8ce719cc1a84ee18aee1b326bac343192d35a60fc84831cfe3c840f64c5788e235d2609c5af1aa130267708608907711bc1c6883a97a30f4422186f4976b07b46b481f291b7154446d430f97ce0c3c5e84bb18d321a32168c3391eb1004e0098bb118260b54604401380262ed41698bba80270b5c1688c568017004c005809482af04d40ab468d8ad20afa341c6830d1a3e4e122800304f536be23b8dae9ef704947b1c1c303d50f4e26690251696050c1b583d303993d267fd81aa9e8f0b9c63d4f3f8c3a278279cc33906b9246625e84bf0986246279bc21d04320a3a3d8c4710f6123ae2c388ea9b5711c4727409183fe02446d54df39cee) (ReplayFast.packedGroup 6 0x34b42ff81d3148a077c0f3c60b1485077e2e686010a5e0e0c0258296839f17ac37b8d2d0dea1a8c0df8d7316e63d1401780bd039e154418a8157026a2ec432441cf8ab61c5438c86850c9609ec0ab831482d7379c4ef40c1899203040a981ce812f05ac3f6908b0faa025c0b581df03ce13c437c86ef08e2168c17384471b521ecc0dc84f10f9e34743fa84eb03ae00a410586f51986089c1b283451f2e114420387d108061f4c6dc87dd0f4a1e6c83242e7a116079c04b87d50b4605ac0ef87cf1dce050c68e84eb03ae06e427886f519863b64173820b03b60c9c6d580e9044e1be437784710a16005c3fa8f9708a211842d68da90f660aa412682ed85fe407a173c1d900521d92113c1d721260764014876f1fce1d920f3c16b0fda422c0f382270eda38a43ee4227812e422c267816b03be079c11381b906ca24fc5a581430aee074433086ef1b2638043b6422783ae421c40041e78fca1f5404b816b2116077c82987630fda133c73384010fa5077e04b908b02d61f5430e82270c26079c0ef87ed037207fc176900d0f6613c437b8d2d06ca22a46f385c71c220b9c40c42eda01a137440d881d0f76133c2e38dfb0b0e20546918ac721361cf4405864683cf05ac11382fd0c2618743f287f50fda077c72e81ff16ad077e845861d0fca130c04b85a303ae1f5400e801702161d8c0ef832703cd0b9e23f8b42844f025c2d1816b211618743b687e502ee06e427a83271b5603a40f3c2a704fa1e920b5c16b0c321f3a0b5c617012e182c3f284710fea16bc196816b091a24ca0b5c0970c161f940b587a50b46025c3ea87f5065a11c466d81e7093a1d8c3b687d31e62369420380bb0fba2a743e841e788061d8a0b5c7e506ca05ac3df878b11523b9c40c81430296135c214847f0eed05ae1968eb0812f089c3e380970f1e071c26982e702d6079a173c4430f1d079e3b687ed0fea11e41b280110042007400b8f731c521da480e87dc82d71e3c274818302d6425404bc0970fc905ae3c7816b012e0d1c4e387e482d71e3c0c1809709d2089c28785030fee120c7d28e930a89025e3c78773012e34142d140978b46025c17382ed0eae1dd41ad8011004205ac2bb82f509d6121c19d84e90f061784804831903ce0a9a3c1c1c7069a3c74777477585da1e1a3abc33b038e144c01087750bb61d5a3bac2ed18021db43c187b90f0a3f0440b42ed8eea0cec0e382ed0f491dae6bd82ef08510bb61b2827d1eea0c6c3b582ed051d1dae1b280110a26008480682c902d20c94251842e85db0b8c172842e812f0cec1b28d9f08a6025c3ba878905da10b46bd8dcf05be0d7204bc33b209e0b9c0088017012e142c281876b06ba155c126879704a60b747ac823a8ed725a479c42e78b46071c78b82e70aee0d940088021003a005c3b5847d0f291dae17386190fba16143f642e78b460cec1b287870eea11f43c482e70ed641146bd879b9eb241143c0cf4708510b9e19d81c705ce3c5c23e879b05db0d94010878108520bb41ae47819b9e340c1ae42e788fa0cec0e384e906ca004400e81fb0f360b9c68d842901be373c17282970f490b9e0a182e7063e178480481730e721e023cdc47d06ca0044010801d002e1e566c1842d02863dcc3b190670fa51e261b28011004205a4806842c8f0f1db43ee878388e21e043bcc14d1c951dce3b9878e8cc7060c33147738ee6168a3bac4d721111dce2218721038e0d0c64b87a48887110c3d24771868e071c7cb846117691da62d78df90d991d9e12682a889a7138c1b4841509a62bca3adc7010c8a045a3abc2c9063d168e11387c689eb38844f687888903334437b44438bc233ec1a390448743130c6ff435f828615dc3aa422789ea089c1d087d521160d7c30c84430eea130c0df847106ca281c4e98a8d0ee615dc37b8d2d090207443b881431ef9110e21384030886130c37b8d2d1bca0d9440887b713a6281c5b98d330aee203405d8143085a11f440286570f363fc43d3444389861bdc69681bf03a61bd40df85a30886184c67445a386ca14be57e83cf160d12066a68d2d098606fc2e68b7317a217cc1e78afc86bf1d8c845822707420d7c2d1852f0eee1dcc50384808a5f130c2388d8b0dee32a4696836506d214bc30c87ed1b3a3b0c5b9880d01760f82297c4c308e2362c37b8d2d037e14bc26c860f1026206406190328a5f130c2388d8b0dee32a42978613103d168e26184711b161bdc69683650c321fb44e98ec31a6615dc0a1842f09aa184c40944818c1e1dd21afc2270eda1f542d7908b098611c46c586f51aaa174c2fe85630ac21bdc65484810fda36743ee84c308e2362c37b8d4d1a5a0d941af89d31d8634cc2c185790aee17cc0a1855b085e1c5426a875709f514be238852f13a6205a240c6190741089e84584f50742184c24083a11dae089a27ac9cf0fc9089e4e787e509ea0e8411387810902183c3e987ed2136281c3ee448189861e3c39187f4844f0e8400885130042140c0fb8481044e129430c87ad0b46422c3ac816f1802274c5d7881702aa1ef23acc2fd06b913d64e787d509ea07043ac847113461d8a3acc78720ba1d9a27acdc1090a273c1d087d50ef21d643ad8767037e13a4576847109ea1da425285cd0f5a2f4420688548ef33d2c6e08485002200741e480df139e0e8428985030ef2))) (q (q (ReplayFast.packedGroup 6 0x133c11d8569033e069c47682888ad30d340b58305047514be6df81ac86ef05ac1bb45298b0e374c3a287431a1e1bbc700437588f623b2144c8d303f236ec490422388fe23b20b5c32703aa17542ee84b70b8a128c144822302d6211c71f88c90b0e36ec6fd875512b625640a1848311d905ae2ea834d03aa17741938223096e1714251861102d6106c297830504122ed4229818711da05a42c3803b06e905ae294858702d605543aa416b82d62902297c5d503aa1774251841b08fe23b40cf819d0b0e0dd65ae8c631a1a3ef462d8c0b18ba0e7c13083748a5323ec39d88f8895f05cc77b42238bc20c9c14489510bc207544778223111e133c25785770c223adc50a44af869a07541118305093f161c63142238bc212dc2e2818303da07e411142898512075215cc4cf0b8a128c6968d4d03a217642f842898bc20ca42e286110447379c50a41d583aa1754111895d0baa17844ee4223844617540ea82b903720a2444e8e050baa291c3a085d514860ddc24185dd0baa128c476819f0475105682e8a3c86ef181c5f342b98baa2572144c14b0a5d08ee3038c5883cf08bc14741d5869208ec111834d0512079c18285d5096e07547d88a4683ab0d3427581d51769079e2f085dd058e17540f387eb0fce315415c8c6118be2d1462e41e783f217542ee8a47037e128c0d3819f08e2376c47681e6851317842ea8a16847717842ea8a17096e088c2ea823b03aa181c0f641d582e6060c0ea889c847712dc2ea834d148e181c0f6818304530c147d842238baa23f2076c08f04e9033e57d8e4281970d0c7574069814218f406580cf01da051c313405583d2049c1054031961208ec02a80bb052e0b3c0188069044619dc348867b0c5a08a456f8157059e149c4c28413161a2c0c555854d0a522bdc7c88aff07360f2472c8f8882af04441584069959e0156584823b00aa127c16784af15e20b7417585f915662c445868aef160615a410b854d0a4600bc209853900d216143ce870b0c9e2afc0ab835b20b101a63cf8b4480ab08c411d822915be087420a841900aa02cc011805708261d8c1bb4055846208cc11d822915be087420b84150832115422b845900aa2bc4132854300d2145c144802280ab099c1358af9154e2bd456b853902220152312c5250a510dde5848a9915662c3457f8115004e14941e785290e321c6c36286330c7a0ddc06580d10006053403d423b84760964581423b84762b62294c54d079e156a11dc23b0c4a2b3a11dc24f04762b242948a988a570bac578423b847614a61318b0284772a6427e824f04522b7c10e8415083200f402d89ad047500c6018802f156108a6559852901460b3c0178aef15e20b741708b0d159e2c44679852b045114a6294803101460b3c5868cf30d1219e4111862584be2c0a29bc4f70c3d14a60518625159e2c342a98cf30d121a2c57880a304ee085405d82eb04ca2acc588802f026a14a457f8293199114a62b483610a52189c38385370e5d18965678af115b2028c13b8b0d19e61a243128d9515322afc01e826b034a1d5c1524765807a09ac76847639d420ffc66a475782463fa2334c41308321164225816f036101f6028811300f902fe01c8415083202a405f464b8922159a324ccd7008e35ea302c7e31a7918063778d931a5517fe2a9899f19b209ea2f5c1c71db510fe6ab8e6e87cb10fc1f245a388ee2722246c037091915d6233877888db02145294375806e0dd2210c46d084104860909006806b14a401a40298bd200a22a2c3611de914be23c8c90884b11ac21244df8b5e137a296c4751141143e23c8da88a1709bc0d282708a07030c2658d2d1a9a3d140e68499028634ba269c1c109822422246c52d1eca08421c0c4d507010ef61de8b47182e098c61043bd877a095c12c8b5e877b2d3c12d8c3c86a30ef41a88e94877b417c5fe435184a2095461e41e791f2077e26181bf03be134c42a81e712b20b9e194866909e20d4437a86f7198634b445b8d6e83cf130c24681df09a6215444c83bd088628e20efc1bf0986109c37a86f7198634b404e8d7303a637944ac814505ce291428181df03cd140e21384c30dee34b46f281bf03a635cc0a282e7148a0ef47a28a3907ea28c2269c899037e130c269895909eb0ca46eb44d392861b5452241df937a130442a80fd0fb21f740ef8a21067e07ec76b8f6f191a22640b981891f4204c40358e3683bf215426081df091b315c52241df81fa0d2424684b703be07ba246c9bd11f20d243318899084e1bdc6a684c30b9a35942bb8d2d1bca277c0df81d301761bd435180fd0fb21f7471985750c120a9c2db82810a2e08dc14b4487869204247ed860518110ef626181bf09e61bdc3808d2d0d7e074c1de811106a90ef626181bf09e61bdc69681d31a9a0ef43058a431a4217347a08583039e17ca1dec42709861bdc6968de51ae605141738a45005e1c0435f8d4d0dea065423981bf0fae1f6c3058a430b9a34842c1857906aa0ef442a840314620edc7e48bd0877b109c37c8d930dde1bd40ca84c309ba02f408a8d19087a111422381790c8e0fbc7d38007077a1cda221c183069204247ed81f30623117471c42e78ba60c420efc12d080610241fe8407148228e447c8a31097e077c51081fb12b21c8c113c6131489077e0df8a2908de28c425f8d8b0dee) (ReplayFast.packedGroup 6 0x201603a883a8fb704545e943f39a9a34b42e68d330be21e540df83f306291f5e30987d68d1b1a3418a47d789d622f411386191132291421386f90dde1bdc6a686f51aaa206426187db0fae290c79589d31cde17cc2e085790a9a2012421c9591c6a291240cc5d30b9a2a5240ac35b17cd0fce13b8814864b077c510422791f2284c1f9822710320c9240fc2ff0462210a340c80913690c962758a31064a05044ac8d8f1b220d0c82889bd0212025c1a1886b1b023ab2192ca31103e13ac2d38959038e363c6c8834320a2215407481010212025c3408f97064a1cbc4e043258b6a17847dc879b04fa3f541928cb713323c0c28b800d045e14d4739829090d7036c7e24843811a09b240fc959103b35d44de481b9aea26d2340ca4514861f6c3eb89df14722a3437a83ed0ac6158437b8d4d0b8e130c65585f30b021a0240cc1b9098613c437b8d2d03a602ec79889bc844f0fcc1138a30902b34b4328c1d301760a4a113c2270ca2290c2e38e5d1bce0c9c4ef8141137a09f47ea82a7102a3cc448f806101aa3e72328c3390ca226f240bcd631c760a9a40ac0db1b31201629c86808fef0c9c3fb81d090030a04149465191723d6413e8b71051d0fce5188801100a0fcc50984eb14861944406c1c7068620345da481381b23cc2406c4611b12187a328ca2109d60824014895887e7284c44c8a431026071c1f98a450bc23c744de43f390261f741f9880d13790fce40981c71e2e21540eb834d132217ec23989050df2364c37786f51aaa1f5c3ed8e6f1cba3cac70c8d2b06620ee42e08a2907e61aac2bc85830a7228e42b08650902725640bb847311f2393c0748339102332644de480d867636040e382d104fa08ac160828d01b6035472380ca90170f7414b480984fa3fea402c8f9113220045218fc113bd200651888f91132284c400860b1489200621386f90dde136464985770b5e3b023fbc1b717691f8e71982f48fab08ac0498274847706fc0da84cf1a4234cc5b98e0f04751f4e0178135826a33aa324c6490ed7335c3b545b99d22345c2dc46498da219247ef8a088a0b141480886d68683087410f8cf4829f0d040a7886a88cb11cc23247d18ad616e23dfc1ff06023a9a388c0530a761c423dec5db06451eee7fa895a8f730ff404b47b78f6e096412b8b248f6f2c741318b868f6b1ed45d0826316511ed612c825716591e9e58f8b8304b62e320b7c4132051002600a800902dd1e9675688be833b042404b403b833a00ec0b4479f829611e45fd479d89fa39a23cdc5b71f2d1e5e0d781810f251e560a18fdc8f1f01d4498478b80323dfa3c4c50104791e1e26b8c928f0b0b3c17e8071013502260ff808903551e0e0c28a7a8ef3176c3ff4777987a097460646818a461a023bac523079a1a02269c92b11b2264c4c584cf0372173454686f50dee330c3518d2d1a9a2dcc2f98775131a0ca42698ce11ade0c4c08883cd0c6d1dd64d58613132d107e37c86ef0dee32a4237841f073e16ea3b9c5cb1d5217ca3adc75b19091dbe2678d70864b1784192476d898e171c2d788428ec70bfc17a46c189861b04642473b89ae405a397c34308c239ac2d68451038e121c04b85e11f7234144da8a8d08e21be438086ef0d7e36a44d781411d5a05841aa8a510e4b0bfc81044f5838213d238dc4cf1c5d1b5e5a58cb3204917ae6538e26868f0d1c2f545218a42098463c46918b42361233cc6d11b960a5a333c1bf099e2dfc690462788f63dda187c30f17b1176610d821d054513be21b9026813b184c04e43a180123a121bacfb71a410d060aa814b115d05ae7de9000813b13bc0b58341013a0dd44eb84cf0bba17542518dd51bf61d143328d330286088c510437589de05ac1a081bf099e02742e285d906ea0e840e886670e8e37521bac5d909de05ac1a0809d0bba175425184cf1baa37ec3a286651bca34cc457814306e9176604e89d68743052c6f388b0868302741a085e114150d061a085e113a90d060b584ef099e17742ea85e1096e171425183a10bb20d0430a89650b0e06e42f887450cca1b5c7058a5f1b8e088a2ecc3a1099e17842e285870be21d143a18d0f0dde17640a58e008bb3185445145699e8223ea277c4ef11f6185404e88f0829f053c48744ef91be05ac1d0c58711c905ae2ea88fd096e0e840b583410ad105ae2ea84ef0baa25741d0816b1e1a17742ea84a303721bf471281430446290a277c5690c2a291a1d0c09d09de176430a816b074217542f0860789863d846968de5142d17662ea889c8ad30274277c5d514490e862ea8a4683ab130c39241cf898613ba0b5c5d513c502762ea816b13c60e8425b81d5013a181c71f81f502d6062c2e28569039e21122b4c1d5013a12dc3038e3f03f205ac4f043a1896e07542438097013a060c3038e3f03f2128c0b585e10bba17542e287b511c227ac2678a8d0dee35342f8858513d2088c1bbc16302ba3aba0e7c4c111be36ec2788471140e160c0e78a6e83ab02740b5861106ee25142ea85c5037227846dd84f114ce075437b437782d6237a04ec6110bc205ac1a684b713aa278446f888d084e06fc37a86f7198634b404e83a1128a277c1a48bb508a60ae2144ccfd206e251a11dc135005e202434641d588fe0ae20b5c37702d607542ea85dd0b8a128c1dd8587069e1ae46a68dd3098e)) (q (ReplayFast.packedGroup 6 0x1316268847b08020fec04b810d10423c441a18f6701c617647568c9d110e385c6a0883287a713dc01483d31b1a18444af43d389ee253c0148401080a0fec3088a370a06030c3968655152a22044bd897707a613146d74a958c2210040868824929f13dc014810d09a211ec1a684010c2228dc0618a95129e14a44404a959e220c14080837d16f11b263b486c90caa399252ec0ef07ea29724f3cdc912cd1f567fc8cf68b0313446fe85770d9a1d1c35f85810ed20d5423a82ab1276255449582ff0fa922be2b78222912f31f41be484987f6212451b8a1910b6031451f484989a228646d8835f0e5a1b2432a885b145e01d46a58dae818b030c06240fb9eb209f416080fb054d20964e1882186860fec04b84d108f63d6413e821f058232640808ead06fa1b4414642e19046171c2d78d51064e0fec4438f59112e22540618fb105c20f4a3b0c529109108a61a68228882b10544ae46db865a37dc1a78dcd02861aec21b90250dde279a329c8350b02216a2dcc5b91c91189e1af88928c4320844139075104914a62c385290296126438d876f0e5a0ee22dccd551d7d164607e8a3920850c7e2f08345063d031606286668b03133c0dc832d1a72171c2bb90250286347a297c1f50306357c3a5847f02ca37f429782e11b3514be0c181f51abe14ba2b1c47f0826071c0c181411eb209f44b480cb208a0b0c73e85b905450e0608083811d59029605283cd0c4115860c181f5190d11de228846109262ed220ac415146910d613e881887df2b44701821f0bad0ae615c885487db15dc65242b9a0c2089a0dec27d115d06ee18d8f570641064619587c2818b15dc1e9406f89a2071c274884510a2213c42988230eba1d840a58477076e0e3421a8327032203a472d82b90db21b6c2b085631a5a1c6c6c98717039a16442c0818d037a06ec062806e832313447358c8d02e6189c0c885770e36195215cc5c707de0fb436c8653057206442238db2952734b46a68d311e89073e26a87c70f86060c2618d851b0605740b18a0d1d5e073c651849294db39dc54490670dee0dac0a18d4d1dc210b22f8ce7720ce418454486f7028612641b58d4d14da17c2544c0c3190639da53ec5771b0d125e0ae81631d590ae62098497076a0ae425c4493894a06dc7284435892635441a78447086a383253dc1f520c5181e30389e286bf346c1af8d8294df227c529ca1903aa279251cc21b043a0a821c0cde9070128a61138a408c53025c3144a058e7a280e26e8eb4895f12bc498480783ea03f44038d7d15d127a66b089d481f703ec3148fa1046a3c6a2f5c0c30bd50da61b48ef1012d277e50883f71419274615589928bd717ac0e6470b8ac2158c38549cf84fa250a4e5c0d91d5527260618a32935b0a9c154827f162d24ce047826d126526666ba89c2932308ac78d4989838e0d0c64a49698212408a4a3c94712bd190e32180f284db086c10c826c8847272c2114947928e3ba444f4947a0361cc44604931838e0d0c5da48b183f23442176c45108c20bb2457cd071fa91c960b087249133323416441f1869207c47b380970f4907c61a48fdb021211840f848438692182240ec3d907be12e240cc28f201e0a4a408c4d312691c7e0aa871e8fbb208c43b82e7111d1f6612485de8d4f18dc18a4205840a1844353861704091a9e3d886a71086290a353c2050c2e22643538a43148a0d0c73887d90fba277c4de827d1eb20b044a346a790321ec2294c4cf029614a2102c2050d4e1334408881d0c3d1a9e10284cd0ee20c92102c4cd040a28844ac8de31132388452042058d4e22c43058959099a081452146a79162215426688af14fa25bc3538991190122c62668209099a07644ac4843948a34a44ac4819942637245224811899a0c96509832514811ec62668a20840b075c1028028899b23e42668811108634144ac44cd8c32206451888b1037224c44b488191462204442188b1099a07fc20386131452290c7958f390aae23ac4c487b092d3206451888b1133225a4421499990aa39dc4c8d0390ded25a6408896585fa24f619c8f8a916f3e1c14741b3830a06ca421ca130c3222c440888430c2607dc40c8a31116e3b5c42a408982c2022245bc0c31cee22dc37b9077152922c630e8a409087284c30e884311622902421c61d0c26210c54948118c3a204245ec6111529204647c86191132290c45e8811038e423440c861312ca28c449e8a031ce22a4a49ec93d13bd259640888bd067626f416882c104fa36043ee894799323ab44a1c235051d24f60a590669023226452088bd0672256423981771c9e03a4408473982861ce2499c22b154a2a22498d06110a922f645e8619148522f647c8a131482206451888bd1d8621543098843113207ec2e681bf09b628c426584270dee34b46a68b730be60f3455e862a9033187440c4909896612d478e48e585ea24f4149481987921a9c52047d7867e0d72353c22711f10fce7b38ead03e1089e11383f306490b9e0df84c305cd0fce11387d71032130c30788e505fa242435389bd09e21bdc1f98a42921335e427848e589e2299c37b8d4d1a42290a40cc2270fae210c0fb88b7098613c437a86f70d46274430c8819152a36ec50282fd07e522de26185d30c32290c83e8dbb064e1d6453348b19c6a2562450ce3305ed1f5e3eb8325044d) (ReplayFast.packedGroup 6 0x215c1a484430d76182c037875f06aa027430485ad0b6a0dec0df8a3b148e27842678d350b9a19342c38f1314821cf43aa84311406050c75d8a3286f716b40378a5b13d6299473c85870ec2297c39686d91b5210cc23a8a551912024c1ff837b14ae1694711811316d11aee1a4860b0d751da60378a148d770274304806f0b5a16d452386bb0dde1ae46a6806f099e0aec3b08dd513c11d862678d4d1a5a01bc4f58a5f1ba6161c7088a9302863aec52b475f869a0c0c4e88c3a8e9315dc36e471380de1c4a00fc00d0b6a088c75d84a101be1554148822f003d1c4e389873180de2922389c809137d12462a98053048b14f412284910ac91c1659e87048dc313c437b8d2d098635cc0a18d4d00de0d3425389d30dc20c92371c08d0e511b862bb8dc48dbb13546fe46db8456142a364c19f19d919362678dd48a8b361c66b42d5910e19342a282d50986315c447464d8a8a0b540378dc911451516037834d0a8a082432681d910ed1936037834d0a8a082441186c90db6093c155864c8db7247c44146c980de19461a68209108d151616a85fb00de0d3421dcd750c3d0b5616a843b0a8a075c037834d041207643ee443b85aa10ec27886f71a5a130c0dc827d0ca110ee16a843b00de182c460443b80de0d340eb82090052227216ac2d50c16227a170c43b0b621dcc3ba862a85ab0b8444f82d50d92151443b84f10dee34b437a86a3059e2274447909d037e17344e98a071a662dcc13b83150af21f4a364c2d50a8a21dc1a4847100de0d3410785d903e22274411888f1d86274c50381df112a15dc0b384d510811516037889a85ab01bc1a68847060a21dc04e820f113611c426184f10dee1be43808d2d0dde1afc1a7832701fa32346048609058a06dc2d68c5503a216fc16a888c85c301bc1a688770ee2227a0cec79b0379063673f819d1ad103ae26486da80df185c2a2818d065a34a4037834d01d6414c37040eb8a8a063469485af00de290c42c84c901d6285c1708d6b0e2634b40888f0881d715140c68d2900de290c42c906f0fce1b244f187eb01d62164155891f132903ae19681b90e921b74660835302f605f42bd85890d6e1ae46aa86031f5234b472f853901d603042e88d3c8dc30814398889c831b1b844ae85450dc206346c68906831b1b844ae86e1031a41c44838544831b1b842a28907031a1b8c370891f20dd1c262f286ff84920a8a0c6c6e100de081444e88590fce0634373c2ab13291b8e37086c913c51b8637085450dc601bc44489588dc715140378d8d0dc5108e235858508451b8e4448dc914251b862a2806f111208122a2c6110a8a102442d45458c22292c2a284f700511b6e0a686da8a8b18442a246db8dc2111c74b454594961b8c36d858512be100451b80c30cce363450c418d829a13242358e2d06aa111c0ba81790d721aec74b8d2d1952364c69b8589039a10840c6839f0a891b8e36d8a4b1c52227a36dc61100de2912364c61700de1b243a086db1a52290a36dc06f0d921d0482346c98d921b9c03785af1cf2102442a46c98c2e01bc36d86e3059e169c36481f917e11b8e2c6875e8d9301bc38484c91c163d6c37184990e86374c36446db8c2e01bc10281550b1a0b3c0b6834d0db51b9e30b806f0dce16bc73c82051b920b3c2d3876103f21bfc65f8a608ec316bc73c89588dff01bc2d78e791b1a0812373c4010dfe185c167806f0b4e1b9c0aa858d17762fc40cf8c628dcf0b3c373806f1462030c3b089631296199c4be476180de0b3c2d381f917e21d7e2c388bc8dcf1d7c2648e0b1eb61b9c371849901861d0c51b8dd3116225e23afc06f1b1a1c26308897e8dff1004167806f069a05b410281550b1a1b9c0618a370c1a1b6e2d3830517711b2630889828cd7198c425406f8c2e01ba329c0451ce5159e29e856686d3146c55b436786ce0da2044c2fd0111148601585208c430b947f24421899210822dcc4cd121d09b61368fba8b0307dc77e450385fe3e52262cd810ffd105612d8ae286ff116c1bf42e1865e19aa062c21d1f9501be20484150812031427b84d100de060c775847b0802101430885ab02ca2164427885b20ea2112037c409018a216403780c50c22212c2dc8849104d01be03780c508122162037c0c500de0b8220ac4f7018a2532170c4090c22194a037cd8d018a13dc20083fb012e10142048c8b00de209417084790ebe1da478881050aee0404767406f88f61884037876084532c9c5bb811316350316062810d09a211ec200840504521dac83783d389a211ec14b828f015a0df2114c4f7018a08a45f68beb17de1c242a685390e2a1bac2b283d30db6279a1e9c0c509ee2fac5f7853917da153423d84010e121c543758565108e101428283fb012e13440c18eeb0b56050c1f983271bed08a6062840107f6105427b80c51b1a0c341a6830517c22f7c5f189c10e121c5434286ff04fa2f3a062c22909ee0d3430880c5069624dc5f340c589ee101420080c52106043426881831dd63ff40b2815d0a0a2f5475681eb173a02ac1d2c11116f503161148401080a0fec30880c50b7204342688a0f111e3f34506850308f21b22062c10d109228dc45d80c5114d08a61e982291b1a16041148d8d09ee0f4c202802912aa41d44a2422989ee101423d802909a208a4262887712aa0e9449d891f1255))))) (q (q (q (ReplayFast.packedGroup 6 0xd343f787f3149600a46f38da90b0e082c2e585c90b6217bc2de810d0a36039a00fc15109e21c0435f86f90dde1bdc6548d2d098611c403482d5069e0c9c00f8edf128a15dc70589c512b2257423f8493192e24ea00fc01f00d2182c4af401f82a213c438086bf00d20d3c19380810df21bbc37b8d2d098611c416a834d12be3e5c22885ad0b6a16fc2bb894b09260c7c1648c7b0b5a006449c88eb1381006600c846108a2027413e8c99076a007a040c08102a213c437c86ef0dee32a423880691c0a0cb44a28edf1c1627142bb89590f0e2572040c17b0102182c4f28741148a270c26b837a810305441a6817b00de01a427886f519861b941c581d91c0a0c9c773814306060b5430f8f970f36114417b812301021d9a1c5c34d0416073c01486e685ef06c40b984611d723b4a0e7c34d041625320bdc17b069a073c20e815109e21c0435f8069069e0c9c1a683030df21bbc37b8d2d098611c416a806f0c3e3e5c3cd8bdb08a211842d685b50b7e15dc4a58493063e0b2463d80150362093409182a8839f01a40a884f10e021afc1a78327033a257a0bdc34d060601a4037820b17b505460e782f7065a06e42d7806f1aa20d3c7d78d1502a2122c2e885cf0d6e1ae421b817b02fa326c7d48d2d0cda074c28e8539005e02843ef860486f710d464941cf86f60e2c0e7806f05ee1cc4523806f00d20e8c0dc82d50776285419483eb069d0eee0378f9708c20f843cd834507750fae35b86b90d4634b46a6823a87c3023c17686f30286166211dc4a704750e2e0e7806905aa01bc39882f707460f84037901907150f86037834d068a3e5c22884610b5a291c4f08587080e28ac23a8da90e5a1c6c4df8143076a32621ddc1bd137d0ed60938c8687470d34105802910c50e2e4f083bb148d073e0e7837b80de0dde3058a4885ef01bc034895a839f01bc034834d021a082c065c54f12b501a616a806905ee0ddc1bd8da5039e032c2618c5714263574335437b839e032c2618c57142e41e4335437786ee0dea0e7c1cf0196130c62b83a307160bfc6d284f10dee32a43e387c3142626cc11583b50aee400c7a781430a02142483383ef141d0ed611582ff1c56050c137900304922b742ce43a3839e0dde27880cb0df21bbc37b8d2d0986315c23885af030601bc1a689d50f8e1f0c7028e791dbe0c9c192857708fe135c1bb41cf89e2032c37b8d4d0986315c037834d142e171c6558e5d1df215dc193832508fe073c5368a0e8717203c06584c318ae262a065c34d038e25a48118343012e04141bd8d750bb63ee406581410ef20c8414d881f0839032e1bd84f10df21bbc2388343038e176c7dc8d750b5e26bc73c8edf019626f21bdc06f10c10bde03482f700de372450a42f78bf601bc1a6843b137d0a4603789be83bf2d440878ba2819715dc1bd406985aa0bdc0ef860b03be0d2422186d5019613c437b8d2d0dea0654261818300de0d34034884b10b2214c0df8a070dc217344e9832510a215dc23f8a03092610e40a9c1f301d2388a034c0cb03be0e2c1a4844309e21bdc69684c300d206fc784880f20c202ec0a989c10fd2265411582ff0886025c1a48183052209bc13a824705361b8a0a9c4f10dee34b42618f09017635cc0a181bf0dea1a8c37085cd13a626e44c7857704560bfc450406989e21c0432286f90cbe1bdc6a68ca91a5a1bd40ca84c308e2060c0eb806f069a28443e087c5142e203c4c583a3064a16145438ef91526050c0a98499092a27dc0e98a0d1cb6044403486730d620cda1d1c18302ca1bcc4fb806b141a3a2c1c680c30746283a1c5c3490daa13c437b8d4d071621144258d0b10b10e2e04e84f10dee32a4037834d076a382c192847f07150ed623889e313aa1b8476189da871713c437c86ef0dee34b426184710c1216b42df8da90aee285c0df8d7320c2050c6c38a3483bf032c4e1838b03be0ed442d8a7b036e1fd43f88806876b13c437b8ca90716077c70589e51a5a130c50c8f09101e02ec7f8899683bf077c531438b870213c438086bf0dee34b4261847f09ae0d5470283270cc6216c50c81bf1ae63c248308143022a28dc21483f51a360dac51f883b145d0dde24983771b090e06037885e8197032c3058d911f2e20244e0872f107d032e4cc80ca86f725a404b902308fe135c24b8d8481970d0c6c8837b0196216a1bdc21f1eb21ea2065c37b0196270c27886f71a9a130c4c485c514963be452240cb838e060c4b480970282032c811810501d20d0c274847f07021c9451b80c31be6158c528437b9b220e2c3f8837b10b50e2e52589e50e3e29121bdd02301d225a404b84f10dee353437a8195030613a4209847f092e0dec7ff8463147e292c4f2838b09120faa1bdcd87085a28dc1b58a8885ef1c4c39882d50daa01bc42b860b00de26fc16a837b08660bda1d1c47f0de61354035903b08510bde03787690c9a291c2678443147613740df83490daa0d341aa82f707920edc2d2849b06490bde11582ff00de291c2e684cf037e10c4519873d0e8a1d0c35181950cca1b3c37783ff03a634cc51580bb022204540a18475071a38cc72d83a305ee0ed41b5857707c216fc251858a8c9b381c4c945a5830605944fb840a88670b541bd86b91a5a35343b481bf1e8a10c60378a471466133c2538d650e9229021bdc6d500de) (q (ReplayFast.packedGroup 6 0x32c5db820f069235dc08680fd01ce316462a8ba5007605a410b8b5d004a01040248051171e316c050836101e618fc32086230d5e0adc19b40a5810201bc3b48dc914910206040806900de250400c818b00de0d343b8408180de278400c814b0702062c037834d1e4a3f1c10284d712b6062c498845302e6061c7ae8f7680d3029430580190316020403484f10dee34b43d58205014a135c23c8b3b064e349c6e4830d00de0d34537895f033a1b2c0af40a5810201a40758019098613c437b8d2d1ae605240a2818b0f56081438086bf06aa06fc0e986f91b261bbc6a6847916760c9c37a84db1a4e0c34037834d070205440bd820912ba1e343c885cd13a617cc16a85831f4e029405d806b022a098c41a8811026208ac81a828882a3176423c85770b4208ec2de85bf07721fb42d68d190c1201ac13185df132a092414440eb8032130c27886f71a5a35cc0a1818b0f56081423c8b3b03aa37241868a5313c605442bb89d280d302046e4806f06ee01a2073c18703862ed2034c019031602040378a4715a608142678069039e0d3407583750aee039c0a18d731e461982075c081039e00640c5806f148e2b4c102852913c201a41a485cd099e1f843f281bf069a03ac0b98441087a2ed425a84b70386182422e81790aee039c23b81670cba07c47568647041e0fc42018a3b076e28ca0bccd211bb20ee2075c081039e00640c5806f148e2b4c102852913c201a41a487e10fca11e407585770b4234843a287430e8e343c37786bf1a3216fc1aa806b04c616b44c986090fb20a22052c193087a05e43b980a50c550b562bc8d4d05c217ca144c22b04e1073e6e48730833b00640c585770b3e15d41024081833a182c040419d8102006423c818b00de0d340ce84f10df21bbc0e78a171c52356c1028327047605ec104802912a105ee00c8d5b064e13c437b8d2d0986062c037834d02f611dc304423b8aee16fc6dd85ad1f65073e27886f90dde00640c5806f069a1dc413e8f97068a178422885ad1d8215dc19081cf040a3ba4714895c839f13c437b8d2d0986124a0cec34d142a1dc4034417b8032062c037834d094612dc0afc1331769054600c818b00de0d34073828881d700640c58e29040a0d24037834d01ce050c0b3815f0ede3ab40db82a703e609fc72340e78692039c5da845308c212f46c240e7894a12dc7f18d848103006423c818b00de0d341c08081098613c437a86f70df2355465486ef01d628643e087c50b5e127476f8fa712a215dc07689d50d9605441028eff029a10840b98465073e039c5da4151803213c437c86ef08f23b7c2bb86f51aaa062c037834d09ae04cc5da83271cbe17146b341338032114c0b987391b0903b627886f71a5a130c00c818b00de0d3477b8e05029605cc3fb40eb89e21be437786f719521bd46aa84c3003211e40c5806f1aea032c6a182051dfe3ba40a680eb128e34dc21084470f1a1e440ce8465073e325c073c3271ab232bc72f82630a72174438740cb80de00640c58650810300640378a49142a35d46a7895a80d30d3410480ca8033039c305801902a213c437b8d2d0102353437a86a300d20ca411d89c080d30c7c00cc1cf05aa006407680e70c1605440408471026605440e7847100d224ac4ae8b3b064e0b9c2a4840712a902060bd82d5039e006404080ed85fe08ac07640818102262c0e780e70102054427887010d7e0d3c193860b142e0b9c2a482ed880e2832173c0e7010200640a884f10df21bbc23882d500de0d342e085bd0b5a15dc2c28609064a128c6fe41cf81ce0544034806f05da0bdc173860b039d0bde17b815109e21bdc69684c305da3c2405d801900d23fc449d42f782a20bb4238813302a201a4495880f10690bb6034806f069a082c176802901ce02043058a1685db01a4040895082f702044d940e780d202040a884f10e021afc49b834e810301bc16a8069003205ec17f8151069a0dec773814301ce3e5c176808081cf01bc16a80690032039c0bd82f720da0dee0bd806f05aa01a400c82f712750bb6176820a85ef0bfc0a0834d04fa2f6c10587b912650676365857705ed05ee0bd80e7033a0cb44e1860b02a205ec278819d01ce0cb44e187010d7e1be4377847100d201bc1aa838b1f2e16b42e08407130a15244db419d863e05ee0738327003201bc1a6819d02f6187a18fc06912750bde76f895e82f72b0c00f40e79c0a0542040c1510cde0b5200fc6cb192d006600c801f02a201a4702860b126d007e0a884f10dea006437b8d4d1a5a1a8c034801f13aa0a2411d89e2803f00640a884f1003e1be4377847100d23814193893713ba02742c58da8803f00640a884f10e021afc034834f126e0a24305815109e21bdc6a6806912a2342c4ae401982a213c438086bf003e387400c8151003e3b9c0a184f101021be4377847105aa182c3fa87f113ca38143a083271bc611fc215873b0aee16541dc8e4f01d20aa41248d528033054427886f71a5a130c00f8ee70286020437c86ef08e20b541a680e713ca3e5c1a284510b5a16fc2bb8a6709260c7c7818019135d039e0408151003e3b9c0a184f10dee34b4261824f0df21bbc23882d5069a381419380e71f2e11442d685bf1b5215dc5338493063e3c0c00c89c081cf054427887010d7e0d5437b86f90dde3534238806900de) (ReplayFast.packedGroup 6 0x173472f874d1a5a1a946a681b48ba311c4263c9d30aba1e540b4449b84c63c8208bc11700d62b6a0c7c473022e03a464687930286063c39381731d4905a60df8b730b9a05a418a4329899e126a15bc4c1098d09a612b8328847709a415b4027804e08ea03ec26300f9172e28d8ae08b93006476e4495899a12521acc26706b117162ec88168b7b096c38845b98f6e1e9a146c109012e3ab2020c23505f2010414641b58b8e06fc0da8d2306260ad42bb827711c916c62298d848b4b198c1938a4d14e229fc7b645999c6a285a221c8a5088641fc437454f8a9e288a2c9c8d7003225ca2c8c84d20c2287225ac4c10e4624ea03ac0750969157e233855e8b1725c400c88d48b030cbc4ad456b894a377a2b1ca85003224a22afc14d0abb3ca4482454f803223ea2a5c4671559144e260865a881f1294229859086c70d8c207849a8a0b23c44268a211d86059423f8d87143913e6488802911a9022e0eb808a89bb15dc2c286dd0999131e5358a8c897b2a344e980750df212d632f8d931cc9129e70589d6893b1634741449b8b9a06fc32341c18382240224cc9371595125e2638830892b25bc00c88d28927217400c882e891720dc00c88288913006442640ed890613440b2869101d90e9e0dc896081e703cc1d3447797ae2df408a8b3688932ccc3ed8b7888872294197887e888335341d3443b865e23ba21ccf670f4910de00c88f2886b006446f4433803223d2218c02908470064464441d803220b21f9c01911fd0fae30b83b487c3006446e43bb803221a21dac01911f90ec610285b8874f131c77c43a382ee11cc727438b80b6402a1c2c03d04790e060c38f62858b0034162403180622b9a1bdc56b1f790c861908c3a863f0c7c6028b5104c231021aac55d09f2157a0efc35503bd09162a6824486ef11844d340dd815a0a2c06e431986322f5202cc059191d0dd63628cee86c3128c747410f830607ca064c0a1021e03220efc1df17150c960bb859286330c945ce42cd863215cc16640e781ce09d21acc03d125d03462f48558819b033400080d0806300c4550435586aa2c840888b2a86ab044c08a8b74869f09645a4420d83d2083219bc6851f250ca66718d94864b044c59a432198ba098c5ae42b780b600e409582b6863f0c7c5a08263181d0c7e12f825d16c50bde29c853d18490b9e1cd838480fb0e7c03e42e18a7a192c4cf42db825a2fb216cc4850302402a092c05702490b562a88f0b0d05090633e824080fb00b428f807d0c6a2b8215bc19b01320ec480542918a76152c3768682824b049404c40c98a360f3c064423b8142043c06342218736102a10bc67d19bd07e64788edd11dd07660ec887d00ee21ca0ecc0730f1d073e2248901065e2452079c5851f6d03b649f847b09a23d22073c0391d35020600c898c80773bac07640258076020401289af137e37d4837402581ce3cfc01240e78076020401280f301ce073c7318a14839f0ce413e8f59056a052c0bb879f1f0602ec32a828d0d3e088416c40e79bea039c1d384cc81cf039c30d81ce81cf062c07341cf9cc6285a079c9e5007602040128a491bea186c52540e784fa0ce418d861b1f01009601d808100320094511801913ae062c00c814b0e822884268847b08f2398c53f8ddd20ae282c2bb83271ef23d62040c0e7137e020407984cd01ce3b1401d40f38102039c01d80f30387070c7fa81d883873fd40e1419d83b2070a079c0810076039c0ce81cf0bb60ce413e834101e6144c0dd41d986ae20520e7ca490372278419c827d1eea0c6c0e48143148e133c2e38d44839311fc0e440f38bb6135c23f80f2839322bc6c241c397b60d6462c419d81ce226a040c08101cf185c073418d8826225a0bdc0191435039e01d861d01ce04ca0bcc54906e9039e01281b9003201bc82980690b0e2714366843708ea213439e8a1b19863b646a4403b80761864073803a81d7378450e403b81d6187401d89e082d302ec70a403b807603ac30e815f8a52291a0a8c14d0bd5052619d9040826700644eb40eb807600644eb8019004a39c4512403b8076186407540f384fa0ce47ac8c97055a06ec28085710b2a22e46c2908102c61f5465940ed867e0fca075c03b01cf185c04040cb8032282a052c1c91a0500ee01d89bf00760064782403b807602044ad889b211e12940e187e10b0213345248a4713c2133c0aa842281030064511403b8c3a01bc01d808080d30064512403b8306120c2719009007602941938068814b07e40c18e7f0bb20fcc0c68303011a08b4138829b051d00ee012848309c6060c8048401081207e400c84d11dd610141e98ffd0a0a0884324822f02860fcc36b83270aee029401d89f8814b006416d86a10e861b3451240818032254a037c019112101a600c89f5004a289401dc4cf1b790096513801980de00640c5834d004a075c1048177037201a404084c309e21bdc37c870103b234b46c986bf03a634641aa8115107d009601d80250196182c052806901ce37244e140e780d226ca065c0a50702020400c8069031627044d98e2913a608142bb817a814b00640c5806f069a24c40b980a501023bfc0ce820509ae04ca052c019069a062c037880c810301a41484025804a00ec0768069135d00ee034893a804b01bc4f08019029602942fd834d0102062c0378305108e))) (q (q (ReplayFast.packedGroup 6 0x60c6af81bf0076130c3a583030ac2023c0a1870501f204c405d8d8b1d321bda0b0c06f030607d40798b3d08fe00ec0b281611c6216aa0b0c1f502ca36947b4847f0032135484d8d870a5e15dc3fc879902f2200a079c407080601bc36a80f300760064510806f08e20c3401d84c30032198c2d28a7f143a0c9c7e88f6d13f503ce01d80190f9601bc36a840308e201bc0fa830d0076130c00c8a7f0f7203cc0a1816117360c9c2d28a1d1eda393454040f380de00ec53d801903ea3cd4510801914fe130c36f85770d96006451280190b9a1c0c079414b940e2892099c1bf0032275c07582b8823722dc14b403b8c26186401d806f0266341408d8a18807718640df806f026607dc0c184c309e21bdc69681d102860d9c84784a5007603ac26682231dd61454071403b86ce13c437c86ef08e204cc0378f2d0b7e423c25281f703061ebc01d8a66826701bc0fb82fd0fad046e50b8ded13a9045e4f28f411495038e19f843880df038c08b806f09d600640fd4117803201bc44840e3831201be3098619026601bc21386f91b260cfc08b811b01c6052c1b3885902e227044c4827d1b0226540f3870881c7046c07189e2823704cc7e0811701c610f44f2813301c6063c0e3830d067e109c380864503ae130c00c8e5d06621aa434789af131209f425185e3196a0a9c47680e908fa276432b82af0235063e21386f71952367426641178266038c3038133022e063c099847301c60cd41e580e313aa05142e384270dee353469686f51aaa1a8c23984c3037e3b0c5b98d21017a36b42918e6f0a9a156c38a86850d322b14346418f831e10f603780e310890f2e2ae89d4866b3f0421386f71a9a11cc26189ef1dda3b0c2ae8d21099a27fc0a1857709aa0d7c21783f513fa0dac4028a00831f04cc03781d5109504ce071818f013a04cc0e38f1d110d063e30c889f031e37b444e415589e2110437b4133911e18640c78f41113903ae0aa86c080df03ac275801900de04cc0fdc1d5095e282a037c0eb00dd04ce071813301d7038c19a81fb0c324054075433587fa025c0c7840f099a101c20181551126393444a418f81c622320c4c0e30265045e0ea8fc1142d03ae78b81b7084e1bdc69684c301d6379438b8a1681d71ecc4ea89e3081e157c26640e3831e038c6ba818f01c6202419a40e381c6006450580eb0c16038c08b818f0032289421386f71a9a1bd43518473037e173452c855d1a4202ec0a185771fe20c243f140eb81c6006419a811706ce0f2c07582050b3e135c3658a2701c6130c275801920fa06243e58327020a04045da8de90b6103ae21386f7195234b40df80190aea053421090330aee0dac05d884d1d5603aa1e5c367031e0cd400c80e3022e03f41e582050b3e135c3658a270313063c07184c309d6006483e87cb064e2ed41538453031209fc81543cb884e1bdc6548d2d037e136c00c8575084240cc2bb836b144e272c2e983cb14390cd60718720831f006407189b4822f01bc071c0e3087a186419a889d123e0bec19f86192082216421387010c8a11cc1158a17037e063c51a80c31e02045c0a180e9191a1e4a0c7c2fb067e18648208859084e1c0432286f91b2608ac7f883ff01763f3c0c7443d8c320cd407185d906760da419f843d068209f416882c10bdd10f623984c310b216bc27986f90dde16fc2bb8995098613cc37c8d930dea136c32b81711c3228b450b814d087a0fdc0df85d3099a191c51e8d83076e28d21b4d07306d11766071889c86d30d9c19f81fb0c350cee3098a4a866b038c30c89c081c70cd419d891f066a0cec17d81c71e2e184c4e18a8d0df21bbc37b8d4d0dea3554238824f061a075c26180191cba39bc19886ab0d661aa4378868f055e0da40718e1717110da63d087a30b5e171c1e483f51376160c2f683690b75160e2c185790e150cee19a833b0bb117ce16e828e86770b44160827d067636042f7c2a7139e0a322ecc3350c26221c4e1830d084e1bd46aa85af0b8e17f42388da70df21bbc0eb8019130a18042e085bf0a3a15e419887a30f4226dc35983f70e1626ea19ac61306ce17bc19a8a19151a1bdc6548d9d099a0cfc00c85c70be60bec6dd85d90aee189c4d945f3951a1be437784731dbe2a3437a8d551cde397437c85830af2075c3e087c50662262c35986010e16277a19ac473059e075c26184db037e173428984270abe29642ae86f50dee1be426681450d4634b46a68d93081e17cc291857901463c840ce83351e8a02f408a8193087a1dcc2ad87150d0a1a6456282bf06290cd621386f90dde11cc00c8f330566170434786970d520cd423985cd0a2615e426184270dee35342f9852309b61bd41b18d551cde1d742a687368147130c2e684270dee35342f98d2d0dea1a8c239855d0286144c2bb8a59037e136c00c85eb05ea0ad418a80a30c6e2b141e6868506521a3c1598ae48bdf181444740e79fe217bc073462784560bcc17c813d02ce0a344d6460586ce0b3c0df860500e211c47938a8d140e1be426686ef0b82103c4119061110622542a48626881f07ec19f8f6f081e3c5a30dc43901ae3f12302ca8d0dea1bdc3518d2d0ba2221a2f7c22b051e3fc405683ff1ebe2b6a2f5c473098606fc2e68ec31be2109c2ae8a590aee1bd437b8143017a0bd43518d4d056a17cc6628314836b) (ReplayFast.packedGroup 6 0x52c0608ded0c2628620a5c1ff08e2390437c86ef0dea330c26e83b9028f3b4c1938758826b055407cc0eb011211fc23881351c6a03e419d413581e625740758089023311fc081c47101f1022607981030112259c083c5990c2629a2044c089020613c437a8fc102aa041c060c0c10c2627ba083c1551c42041c3098fea820f184c07580f3098613ac083865709a626cc06c8ff0820f28640bb85af13522832044c0f3020621e430980888207040c0bc81370207041c21386f71a9a34b437a86a3198607540df8471079217344e98a590aba15e401781450206046472a410381d611c4083855d0286274c2bb84c306be07541e480f309d6040c15a89550cae134c03882f51289041e07981070886184c461410788e20f24075841b1c823d044e9855d0dee15e4696810716e5046631b8315057e1a7431e8e9c820f00bc2e686f71a9a34b437a86a3037e18dc09a8314820706fc27886f71a5a353437a86a30b9a1a9a07ccdf107da1572077c9d5111e120421340eb8c32001a060cb1313a902f614b8293046e344a04fc60f02f6227a044c17b114d001e26680071ac21334003871f026d001e30984cd000e041c4f2406f84fa06ea003c6130112133423384c302960bf405e8d8b0dee34b404f81b901820d0419c806f02821fac52587e70fda3cec08c89950a06033c0758a2d0afa051c0038a3d01f2040c01140078dea065466189a5130e03bc76c83bf0eb605f420f80070b1215ec3854119829602f403782fd0112133423384c31b16027c37c865f0672050408c816107ee28b20b0c7ed08ce130c6c586f90cbe1bbc1d48da1138228d42bb827d0082171208cc1b9147a268c7048a3507fe28b2081c28502060a9a075c0bb02c1033e0a0809304e609d413682490466179204fc13700df184c0a580bd0112133423384c31b161bdc69680cf0372030437a8cc306720504186801900de270c3f787f304fa41240a3828f1faa0a9c115823500c203a47ce8e4f03ba027c0be903c80df01bc26640cf899a119c2618d8b0dee03cc08c895e817b02f44ea80eb017b02f450b80bd019e05e671a833a817b033c0a582fd099a022405e861308ce130c6c586f70232286205ec4670986362c37b8d2d037203046a686f5032a1a8c661840d09b632842ae85cd06c63b0c7658b730aee163c2bf8143028e1dcc05e82f5056a0c5410a827b0d121a2c3118707078205f41c789cc819f04dc0a58179099a119c2618d8b0dea03cc35186f71a5a0bf4067417981e624ea0a5c14b099a3214233808902f2227426684670112321437c86ef02f2184c79382ba82f738d444741798df2364c37b8d2d0dea330c0dc814d02ee39547da90328297133409b81790bf6052a0bcc4cd08ce130c6c586f701e632a46ce806f110105c61038f38819f131c4a84089899a033c6b08619099a0224083861313c9041e64286f70232278a067c4cd011222a407989448113184c266808910b6321437b81190c322162044c0890c26259426681070c320b3c1868171019e292a0b8c4cd020e321437b861902323ba444e41078c261864266846701e6130c4b28d8b0dee32a408388811b3a260a083c4cd0c3201bc09b40f9820e03e20b0c9911381052e079895f10ee183c0a6904912b9020e19c82f505f20b0411884c5010609b209bc0f312b9033e64286f91b261bdc6548d2d0dea330c0dc846700321fbc3f9889f029a38840bb85751caa40cc210904b066615fc01980a10d5a1a6c09b86228113184c044815502c202242668155019e212a08ccd4d0986161469140cf8c32046464286f51aaa330c0dc814b05fa07fc1ae8327019e28620a5cc850dee32a477185c71b3a229a044c619011203ae07584cc811318643098171029613340448e3502fe1614432408985fa06fc266808903fe0d741938c851c6a1bd466181db02e632b45038a8b08062a3c1c1817882e318640a584cd0c2605c20a5c6190c261334079814b02f61334079895d01e60bf40ff835d064e39144af417f9c6a328443240eb81d63c5465089e282f7281c41c414b81e6281c0a54137857a04da0bcc36d17b905c671a904d140e230a0b0c9e90999055607989508297413443f41198b3229a2079c0f30c160462079c06901e600ec00c8680823300ec00c8119144d04ce00c84a6823300ec00c8119103601a208cc5fb01e503e61ca846c81e713ac01d861e80df171c0aa406d898617c2034c0190076282c034803b07fe03e2034c06d007601bc08c80f308fe01a430584f10dee34b40df84c3003207440a181331e822892034c06f01e6006401d84c309e21bdc69686f90dde11c40368a7f13ae3d046b980690286170c2154133837e00644fc906113a629f44f940f380da03cc01d8132823300ec079848880db01b401d80f300de3694238841b003204642bb850500d1046601d89d300d101b6036803b01f3006407981bf0b2101b601d80190792089c036860b029501b601d80190a960f2411383f500760064079884d02f629fc51380190076130c6c589b50df2197c37a8d55081a06fc037818b03ae136c2e986470bfa287c1f38e091b6e2634115829701763c3c08c875b028e0abc036817f0d2903ce2038471007600641fe840301e6086c10e87f90ff61ff41e886f5032a301c07482a481e701bc0fa816107fa025c079847f08e2)) (q (ReplayFast.packedGroup 6 0x920a9c52900e1052e04f806f0c3201d204fc8fb00de027c03888ef1e82186447e409f805e2362034c02f00d20bec17e888280d301bc01781530296057c180815900d2027c43b415f80de00bc0a9814b1326262c034892b1c6a183c4cb41598c1e00920a9c02f00de056403a815302c2057c038416180ea264a0acc06f005e2364038815591de15a447e41538296054c03a889a82a701d41808992829721a40a2c30111b100be30c802e826f13ac012402f8c3a00ba071c32f119100be01781370c2600941ad806f142a05141b38f210fc2038c11a8147977e097c5f54145833a3fd42c08980826f00bc47d4135894a054a017c06f00ea23f40378075026a184c17e82cf098204dc3bf877b10d223fc23c80730cae3d44232890511e6050c37a86f70df20fdc6aa86d30dde364c47b8e6f05763b7c0c98583099a15dc0ba83ff0c9e11f421688f502b20dac0178c9e826f01d441641358c2601d447e8075026a3d4473a88de826b01d4477406f8c3201ba08cc2e9141101be30e806e822f005416440838b5e143a037c61304fa01bc47d8339063617cc012406f822e001c03780830231025e21f84f080df020c19c827d00de025c1474117867209f418d85f3022e04660378306822f184c17e88fd019f130446f84711ea23f82052ca8d11f9025e23f80968147096459740978146025a037c55705f60c04037847b09a20d5c06785db0149033e03783570aae0c0417d80ce80df186403780710c2603ee47d88fd1bda23fa037c06f05f603063098024814b029406040cf9f023d62037c30100e201bc07d833d020e0c04067807081f701bc1808071020e01bc07d830100e2033c2f080a584fa3c74052831a81f701bc180807101f6041e079887708e603cc2618d8b0df21bbc43b8ef7088e143c4ae40fb80de0c04038835b1e8632fc44e40cf88e2390437b86f91a5a1bbc835889d1e4e36a2060cf7919e23dda037c3390aae135c17d8c930bb6165403740a399ca011c7ef8429001a0de46e7409788fe339467f842d1b9e058c3c48c7a81233dd467f8ce5051d01e603a833900f201d403580eb01e613ac1ae820704fa204c18d8f710c423dd41168a09027632d203cc075067201d403580eb01e613ac1ae820704fa0ff404b881904fa0c6c7ba8d81012232d41d0813d00f1024613e8f75085e33947b8407999ee3e847aa8f1a80d7028c03582fd01d601d4309833900f203040b28a8308fe419417c82f506ca033c048407982ca11fc03c80c18aee1cfc4e140a380d603ac03a8089867241145618dfc80f30be404482f480d701ac443807900ea020e13e85f305a101e603580fb110d01ae261808318fe1be403c80c105f611cc309806b130a1bbc0398f3309361702035c4c318fe1bdc69680c100d60e8c07480a2810701d40dc89ed07460c9c7ec407989d603ec1d180e901e606e44f6832706ba081c3dc807501d6041c48b81430106261403c8e1a8107360415482a70492091c14282871bd60b0c16082cd0a2e168404141078986030207dc07509d603cc07cc33906823ce410380ef87fa025c07d40a38372130c05140c188e605dc27640a386b635fa048c2e30a8a10b2044c2e31da901d603a80f312ba022403a81788113285c03ac0750182028c0798f41128901d606085cd037e028c03a80eb01e611c44e98a8d0aba15dc37a86f702861a8c6968b730176022417e906505f2335c04887e30be9022627584710aba2a3437b8d2d16e6136c37a814313a615dc2e682b701e602241e783cd06522af457e835b040e101c69f40c181e62544051c0c11356028c3098116818303ac077847f014601d40798a8d141e1bd437b86f91a5a1bbc06086fd028603e4036884a81f3161c2758407141a19c43df84d281df03bc051c1b900ea028c07c89ab020e0464830861310b504664d58613146d041e17e80eb02ca11fc0ff80910f2e1d6466b832720ca15dc08340f98146046454686f5198603e40dc9061109503e617e80eb03fe37440b981468147184c1678075003203e44d580a31e4211c454689d30af228dc44f855d1d861bd437b814505661a8c69689c30d262a8c0b440a381f226ac051888b151a1bd437b86a31a5a174207cc88f01f238847f589b301e6130c275813705f604d426941379c420c9c1ae80f3098613ac09681351fe2134a09ac65705d9046603a8a0e820f34846f884ef0e7903be0aa81b901dd0226079895680eb184c03a8089142d01d604480751bda286203ac08900ea2752044c613011201d471a811681130554079895d01120464075408980ea022407584d501e60d7c7a08949097a21d203ac13700ea041c03a813702f101d609b80eb00ea059426a847f08520dac68d8dfd0aee03cc4ba84f10df226c44e08549026a24d209bc07501d6059468d84d51bfa15dc23f842901e602244e984f10df2197c37784eb136628346d084d3026b08ac4054075811201d409a8179114a05dc52e8daa826b04dc03ac089026a01d407cc4f10df2364c27580f3021a081c4478e2102ee0c9c07c407581d613541af8e350c2613c44e986f9113e01d4517413581e602244a884eb01e6043410380eb06be04d417d878503b22cd209ac0f30c2617ac440847109e21bd437b84b50d4634b426340f99c323f0c269408981f2285c09a80f90112212c2388e410dea) (ReplayFast.packedGroup 6 0x7ee405802e83ef40fc01741e78db600ba0eec289005d007e00f802e837b06f401741db932200ba0ecc3d3005d05660ac802e81df03bc01741d19fe600ba0e5c9cf005d071e4c4802e8387200401741b59ee200ba0d9c86b005d06be798802e833b247c0174149829200ba0c9cac3005d0646496802e831f32640174189846a00ba0bfc28b005d036e06d802e82fb0a04017417b84fe00ba06ac0d5005d05e6115802e82eb0a5c0174173845e00ba0b8c239005d05a611b802e81a7034c01740d781ae00ba06cc0d9005d0046008802e82b7060c17f8725035e01b40ad828d02c33eb401140bd8cfa0cda008c0110179057e008843882b300441f74155802216720a9c0111c8d031600880c4829700441bf414980223e820a2c0111d0104d60088cf6820f004475e4105802222fa07fc0110bad03ee0088de881f300446da40eb8022177a073c0110bc9038e00887288183004465c40b18022145a011c0110045029613e802e813725ac00c88ce8103020446c4091853604c2041cd9b051901d603a80070f9501e610e821f064e0c6c0c8407580321df2039cff7005d01ae147802e80d3004410e8ef28043342416585730bf100460088007800e00ba00ecb59073e313200bc293005d00460088021003a005c3e780191ee5013614a802e8077026c098402f91ba00ec026802511ba01a400c802e80d326fc026c8dd003226d401d89af009a27046f686131385013600c8619136900ee01d89bf11ba03cc00c89b51276186400c89b500d6270201dc3e11e0900be30a89b4800f186430e8073148e001c30e8069007601cc026861306d21eec017807502aa285203ac0730c261874524406981c601a2026c04d00e700ec003836900e61864034809080e71864034807500e6184c23888ff0b5e369c04180a5119501ce03985c70076001c0ff8759064e130483d407380d2184c30c807511fd01a601d802f0c3a02c407c404d8c3a23ea01dc04d018200ea026c03b000e18640178075127a01a444e804d13c501a601780070c3200ec03a893d01e6184c03c806908e203cc4e2895e807700ec30e88e90c26187430c80fa8077001c30c861300760d9c20788fd099a1db447f403b8c321874309803b000e1864309802f127a23f447f807311bd038e003802f0291033e0e582830f7902c6003802f1279029607188fe810723fc21d8082813703fc314408989862ad2041c8691192404c4774069805e251403c89e2809b3d0c083400b88fe33943688fdf19fd001e30c861d011201340a2800b123e0224034804d0c26020c3098089004a0224003802f01e605c2044c04d11f9001e309804d0112001c19c800b1e6e00bc1ae847f0826242413e8f59055a3dd40e48c7b0f5a3f4c0cb81630ae233dc231824700c60a82041c083012301d447e4089829623f2041c0251249001e02688fd000e291a026c61d009901b604281b2809b0134036808300ea184c048800b005e026c79b80a5011200bc19380b11136050c5698755099a15dc31340b18b9a06fc11582f105f20ad42bb8d210cce1cf405d86a320d23fca04dc04d010601d450a4091809a020c03a806d005e184c3dd8a15011305545244083810601b602686130296184c026802502a6002c79b8613009a03ac079820700da0ce43d98fd51932242413e8f59055a091c7ba81c902c602c47e9406d81d611fc044806d01e637b42788de712be28dc37a89f107ea28fa044cded10b50136044804d001600bc11580e6811323ec04480a50982026c04840a5805e07dc3eb409b91de038c83e40918c2623fa044c04d0107247c0054073951a1be443486ef0105013647d8613019d010617c813d05e500ee47d81591191002e30e804d0316002c0af8207008200ec4c9404d8016057c026820311050136005815f008201340fb803b11090136005815f13260244103404191b2002e30e80a5008200ec5238041005e029401d815f03ee013444d8e29099a215c0398b5d0136002c50a835f1ebe27245c7404d814a010401d833f005e057c0fb89891932128c082889b1c5213340268c3b011201cc5ae408984fa0c34017834d05661a3c61884ab18c1013604d875708220132020c0a502be081c0488613005e0104012895b148e28545248ff502a90106052815f040e0244309802f067209f40128141011206f41538fd50f3a01040b0409180ea03ac19c827d1eb23dd404480911e8e0722052c61d11f6057c0528207067e184c01788ff11fa20b443484c100e611cc7a88a8d0cae119437a86f911e6050c0ca86ef1b260fdc76f82bb0a1e064c47b8577099a237c0b9844507fe23d409a8d96814b057c0fb88c90c26029447d833904fa184c47e8fd5037a0a9c06781411286058656680a91e61056647f8159098223f20afc02f17b5056639188ee82ab133c0da40a591de23ec05286f5162623fa0a9c02f1e7101c61e183f080df12fc83e402f80de00bc17d80710c32056430c861d02a900be30e8619005d027e162848e805f184c037809f005e054c1b4806f013e0566309814a82a701d40e1895a829701d4012414580ea291a04fc02f028a0da404f861311fa23ec46484c11bdd05161838145005e101c04f88fb11be23f447985870982293a04fc06f11dd00be30e802e80d3185409b402f805e01a404f814b13260bec0a98a470c16)))) (q (q (ReplayFast.packedGroup 6 0x1b240cb8d16812b032c4774065872e118c032854280fb39ec6208251181d01562938cc7044901460a080be805731c4015805100aa309c1328c5e80ab02545b28c430142044c5d58bed00fa001c27b805480fb310c04a8b65047e00ac0508115014e2e4a028c09516ca310c0508115172600ac03e8051014f05fc1514051812a2d9462180a102262eac14e8c3717da07a403e8c271b2a19fc343800700a209e4248830d0bf60d2a03ec09516ca310c0508113175601f45f68061000e2c245858c5f1ada083c0cc81a72015028662f809516ca310c028802b0142099410b40a180a201f4003827a812b001c015809504d6317a04ac0a7184e02846218095186e154c015803d024a0e6c1d78c6d18d2147c08040a78056086404a80170142090c02b803d00fa2c24585826706b20b647df40a1812a30dc015803d00a201f45d580a7063a309c1338fbf07360ebc6368c690a3e2b8455c870c812b310c028802b02fe2e4c0638c270a7a317c13580cd1756267408880a10cfe18e404a40cd80fa015c16040c7805605fc5c9803d1886014403e82671f7e0e6c1d78c6d18d2147c57086ed0d2e055c14d8baa812b0144015807d107a006406380cd00660f247c78c6880a3310c028825d16c9014601580510086093c03e819b02fe02520cdcc5f0352093c03e802b00a2010c0cd8c4316122c2c63682590716309a028cc5f005601445d58c431726044415e8b6500fa31b47298c2700b60b063b28bec80a301445b282bd988609761318c6c80a300ac10c80510486310c636807d049e00f47f4818100ae02642428b09161609648058c2680a331b4621801704b20af2015cc11005601445b2817516122c2c63682550581014612e8c42805700ac608807d02ea2fb40288b650072048408e8c69079212341cd8e87034a317a028c2c500a2309a162c02b053601aa028cc431822365468082c880572eac62182c516ca044c608825d00560144165818b00f618c433b82c8859701f40038bed1ada083a164c52118d90b160ba806b015a2eac6218c1100fa31b412f85390ca631a41088b09161619d433e899d0583309c11d8c5e857f0e6c1ce407d858231a415f8b6518da310c638807d1756049c5f642c185b6100c20381f6857f04bc5f640038e3a0ac4001899b0d25085e61382171b290af614d8c26851b05dc24e414b88fe372c0a5422f845e0a3201ac0a700690aee37d8ce6848700e40548242857309ac1c242b78806083a159c1831c7e07cc14d850a855b30ac1e78c2c854f142428080ff1c050a5e00c804d124621c41928592852b3e040ff4293833e068c23b42918b2a166c058428f8aa20402146cb5f06e62cfa145c00711e10a1e1438354844f11c454841c1838206fc1d341c1838223320b1c163044d0a2629283cf0ab60a1e66780cc850b03e4304428383060d2a106c0070a9d02de093820c816b02d405b427f800e0c12077c007068a360407785e1038e1844105409595aa025213ec5f70bcd09ee20e883c81932d445c58c4318822e8c0648c3e8487015c01140e5883a001c42640bf810a008a043c51b0a760b52018c03108260ffc7504031810e00c41748af08063021c2958030806b236c08980510c861a2a018cb1115fe00c41cd8ab3006a1b0c34280e515be086422a844b1612236c55580bf076503961ff80e4806300c4043c24304f600f410c8419002e09f4043817b004509f6003827b157e04bc746427b889611541d9424388aa112c1d983ff0736086420b8413017e04ac0708adf04f6093c0b9826b04ce16a422a845708b2112c5818ae704fa1474554824315ad09f658a8b190a4a09f213dc12b07fe010c0708adf043202fc1cd823d09fa2b9c5648043047a146413d8aaa84fb2abc13dcad916060964121426d85be0b2a125c24b0a85087e21a88e2840710d40ecc00713ad051637f80e6819f13fc0a2402d805a033a0c8c0070321041e03a810682d7087c2b780b08203096414840638c1607e2026c04d020209b400c83eb099609fc031816b0b0a11ac66988e103b23c1c46341d9938e0c9c7eb416b8996006447389030b0e3cf47838327138e1252031c27f04f604341f58101090609b430b840109c6104c26884f700520fec202820302c609f40ec8b4b02d618841bd8ec70ada0a0c0c6818308c60eb41cc80630451080e26882031ff90a0e00c88c711963cf419381fe8503043413e427f8b5e09ec086826d07d6132c08080191df60cac79e8d3b11ce15dc8128b4b02c609f6200840519ae046a13dc26d07d6040400c827b081220aa13dc4cb069a161c79e8f07065610242458d8d0925040630b801911fa09b426583bb009a006423c8cd311bd01e623d84d108021024202876b03b1013602683eb0b8e304a026c27b08f613442fd8019069a1004193832d00f2108c20481f903fe029416082a702020a341be86d1009909ee30b801911fa1db447c426d8032100447a4261804a2452123c4e50e1904de3088136847304d41914237944603cc478423581d61822119c303060a068c138422f8eee08bc1308c028463113422d81ac845f098c3bb422d803223da115c4bf09e9089e0ae80228447006443841eb82a607aa0a2c507078a0512103c2e905ba366a067c51f073e16f205cc17b017100be067802e840719e401741ff9eb200ba08dc11b005d) (q (ReplayFast.packedGroup 6 0xbe070802f1d4214cc025838919ae002c2fb847d0c2e101c0f48abb01ca07a40c68448805f0864299804b0712038401785f901fe14fc13983bd010100be750804b0a660e2466b800b0062038450482190bf212a407f839119f204e40178617080e039463b81e9063100be1c88cf9005e13dc098805f00d100be23e840700ca07a4034400b81c2012c0188ea119ae14cc1c4803b141211f410c800b03621e0c22d8181004600bc00b85f7029500be2fb80b4801700bc66b800b080e0bf2005c0e10432012c29980311d42335c1c48da5001600ec504802f04ca01b4050819907563e7c3e88507002e17dc05a84f707ee101c1e3816f041607840f18f988143005c05081bc80db01b4054811f01bd02861c885b70a8501b60cc8da50016099450482191f3201b4096878a80db008c0a480ab015e0bf42fb816e805f03840258ea119ae14cc1c4803b08fa36940058a090432387c71e81ad0356340c011802f00d205fc06986c702963e8c14180a7020d01a600b8069026100ee7508da5009614cc1c4800b00620864658803b0bf212a405080fe80773a846588da5009614cc1c4800b19ae11f410c80e1016601b41328213024217e40ae847d00da369410985d50bb6005c062829d00760bd414980e481673a8410c80e102c602cc06986c706320392059c1310166005a08dc0a51dc903867c7803f01c2046a068c0d116b507860f081e48123024412841e583c6079407140c7818e0bb20d4c8fd003206a2100c20101c905de11682cc811705dc0c5808b0b460392109c3931f3609fa0fbc485041d066e0b4806a81cf02c4073823882fb05f4035416b84ea08bc04041159192006413d41018032219a070c12b02e90376137824a811b11c4235892080a3023402840d198a60e7c627401d803a314205ec3b3041d021e1658019123901fe5828b01073e2a6a029ca9915fe0e7c5814033822a2dea003c3ff041d000e2ea85f88003000c000840708060c141388cd7025a00ca000c2510002100427b8405041e335c01640018006000400383dd07fe00ce107802d966a2fac1cf8be8800f0004001802b01c200b41cd80d1178e2fac0198bee800b2d440b58c408003000c00083dd07fe083c002800701ba2d32003c0dd186a0e7c619400580060f741ff820f05820b2417b83c9005609dc16a8087006614946334001800600ac070802d073603440008c191852309460a854d05ee172c28d82150e1a1bb434286eb0d2e2b1413c8565055e00142e9832b09f616cc6a8400180023104622851b082900060728113000e15440004007986a00cc61c400180a604046378ba91b2a09142ff80bd04d219fc000862f0d0e01fc13c818b0656001c63240d196a22d245b18b4d0a360a3a016c20f19ae102c16082c907c6153417b82e1169a159c35a8682800700ac0ba800301ca08a401680d1188231147d580338a9a146c029803304250346029811516f62e445ca84f70a3615346ca8033848a19fc2fd86f101a20932016cb6316ce146c29d8033005a07dc1cd824715c100b62a6853b0a360f24016855a806714ec184802d89ca1c52001c10d0806101c66b820f05820b240168b5116422d840cd8033000500b602988c5188200b461f430996c22c843128b6684532d2460c81151709040628d8100810f2d245b18087169904661758118826304c4114409181220a6c114c22901c9095629d82551a8d0c160968304860f03e41264305860a04ac59a430597aa0204181c26317d505860c1816085a3317461d8259183d05ae1cf8c3e80fb01f40b58c2485932d9c635839f18dd0b065a48c23073e3092151c407041d05861c0816084bf097c0bc827e83b702ec0ed42a185a2006446841518c22083205bc3b10546054424b85850b5e02da0a8c2a10592054416042a3852e0af40a88a36816f1d44212836d058a05341514007800e02da15bc007056d070600381c08507001c141421f800e087a119c0070465098600382608137001c04d4301800e162a17ec007199904ce003813280c7001c03142fb800e164a17cc00709f1022e003808a85eb001c24c41f9800e07e20e7c007039d053e003814e85e7001c29b42f1800e2ed2176c00714fd03de00380f68417001c1054209800e0822174c007144d0b8e00387cc85bf001c3e442db800e29da16cc00712190b5e00388ac85a3001c4b642cd800e287a165c00714f10b260038a74858b001c45542c1800e22ca15ec00711690a8e003890a8543001c4894297800e2452148c007061509ee003895284cf001c43d425f800e0c2212ec0070695094e0038a228437086c10c825184a609c40404239858608e2075c0ff01d60936003861e8063104c0188cd4846f2fc45df82d71759024e049820e837b05f414841bb8bc20d1405281bd046e06ea125c351010106f63cd83450379090e0038890847f3d041da423782f201aa112c007046d085e0038a0a831306240ba4095800e0252084c1091fb60c44243420f886e001c50d41e9800e083a0d4c0071449066e5b083cf1641065e5a8834f16c505ae03e8c1904be2ffa0abc397049503060b580c08253001c094414585320aca08bc11704990496003804d052e158a066c343014a05140e34081800e0202065c0071439019e0c28066818f00647a840bf98922d4c1cf8c46814f092415040a18342) (ReplayFast.packedGroup 6 0x2e9c046c54d0251006600c808c82530064144411f80320a1a064c0190191018e00c80628237006417c40278032009a079c01903f103be00c81ce81cf00647a940e5803223e206cc0190515033e00c8926817b07f405e403b80760252010c17302e9000e0108002819b04047b540c383ee11fc0a4400d80ce09ca001c007001a02040018549003207941fa8c4105560a5c16c85af1c1232f4296402f820200ca006c019043e003426c80c300260b4c0fd80750a6a00bc1248232818701d426c8173005e09242f483c9049e00ac000835504d61c546308241183d0086200802080db3a2404a40218aee001c30580191ea2089c106401b82022f6a006c0070042003409f8378801b008400685db1dc90036010800d07ba06bc772400d801a368c0f28021003601b45b88175103a13a40f48ac080db13643c0400d804215bc00d844b089a17dc03685a908fe030c00a800d027e20740f28101021a00ca061c379004101b601085f7089a112c298806b00da04fc18b8cca80db20740ba402180ea0082012c0770a922d8a00dc0750036008615388b9058d006e30684e309b2006c20980250042332c49f813f07ae033c0a5816e804b006c20980251e8e24fa012c4e309b20f741eb8e6d002d006e5b8811b00d5006600c8137004900660128401003601b401283fb0032032c82e82cc816f06d404a40ab81ae0622052c12d02e9025e07780948037045400d806d835a009201dc34303fd006e0128019003601e430b81a91b1a025430882ed21321ec200dc025003600ec8128b4b02ce0a04012403b8aee009420086170352006406580c30cce02541a181928037009410286110c2e06a401d8095014a066c00d806880cb13f42808010803706a40128401001e081400c80b70a92020401d80cd0129003e00d800f153e01ca02fc0a5012900ee2c2840d099e009420083fb003206fc56985cd1a4202ac50282c4804b064406c8203004a06a401d858508d6017c264840d0032019412984e10372321465086f50dee1be404a86ef00da07a407780e507720bb417482cd0dd2171c1f2809680db00ec01281a92092050c06c820300be0534036811681b300ec0128dfb0351017e02f809f010200940d4803b0b0a11a432c814d0406140c0bc82ff02fa05ac5878075010a036404a8667017605d206cc0a50336039a02fc025035200ec2c284690cb2053400c818f190a281c37c80950dde01d406c85bb0406152402f808081b316b42d78f9705d1017e17f81790a06079c0b5805b00be07a403581e1028902e602f81168163106425684b10172008a044c1831cad0096305814d007600940c780f3190a1bdc65481c10282176c05281b5035e066c03a819d0396020404f81e90252036408f80d301be008c0c281cd0d9604cc04482c3054a155456680b0839b106c2bb859705de3e1481881f7036107060c78095014200ec264872300c904ce25084b30bf10096012803b190a1bdc654813282db067404a403b807605360a680b28207081c18f403b831e006401d847f0f61036606c81ae8077130c079801908e213c437a86f70d4634b46a6816d035200ec04a81c11be215742e68dd516e629cc2bb814301760734081842d0406005c0ba8277009614cc18a82e7056a1d8c040809f03a707a40fa41cd8176130c26d8a2907920f3c1e681750c8e3a8457e403b803200ea0b6c01902da025401dc03b0f6105b60328e350c160282081c03b020602520a6c18b031e03cc1048117031e109c37b8d2d01e6130c00c814d012a07040ea81d3017605d40bc81d8829b063c0c580f30412109c37b8d2d007608540a68bad039a076c0b64215831e00ec0c582048427176c00f80a5033a3dea0c8c0190449063e00c8252828f063c04a403397aa00cc59a413d846e04f478f4117813e0202088c0ad153d027e5ea81470087027c021811102fe0642088c09f002e2dec5f58bd505362e7408880a38a9207d204fc21317a9010e5ed82dd049e010c00b80a5013d010e1278bdb05ba2f54021823d09fa085408b821704c6028a08bc50109fa045a10bcbc904ae2ce210acbd5049e2b24109cbc704b22faa0c8c20f03222f5410983031669084e5ed8017157e08ea107c30f06360252105c05b0131043608690548133043404c41fd821a0882085c10d021507a6086820a820304340f440e5820203920fac2a301c9036606c80e483cb100c07241bd87fa0392093c12701c904b609680e4823f047c07241ad88120392097c12f01c904ae09580e481fb03f4072418d83fa039207ac0f501c9034e06980e481af035c072418183ea0392091c12301c90576026824c829715b413e40cf8a22033a04cc39b013105261cd838682730e6c1c14107875e083a080c3f9041d03fe23e820e81c30e4410740df8866032a059c3bb048502be080826681570b5c00c886c81530b6c00c891a814f088c15e40a187e60ba2047c265000102260528322807700ec04484eb049902267cb85b5037500ee27580650c1600646a1803b040501b678c820e80d3101410740658032089408a405f811e0392001c4d9000500ee01d85db05da11c427888a90df21ec437784d7192615dc2dd805f064e02947bd405f85be0b8c17484f10dea17a404486030b9e2d14015403b851613c437a82e91626085a017c0ff0bf1002e017800b04bd))) (q (q (ReplayFast.packedGroup 6 0x142400d80210412185c10484eb04063b1c0d48b4b024a09841d8814f1e5d008607e803b00662262009c2030026182c0244013825e04b400b801304fe0ef46e1808080270a64044827f18b1002606e81a504a1001e1218029015d000e00180250101000e2008021000606a412780db01aa079403a8041000e003418c8013004600247b34013849e0184000400d88620362004c29f0001001e0208007006e008400183d907be006c0f281e9001201ac13a84e90406067c84285a70026368c06082f3008602742da884280130104127808f0042036c03a80d503ca0104003803700060f641ef801b0cd207a40a984e900a206840048cff02c60dec00640098012013a028c4e903621144179809d1d4501060038021006e01d400183d907be036c06a81e5010a008c20c8041009f01e404e824c8083001c01080d501b600dc00183df003601d404280230406013c09e8bdb034642142d34007804200dc101800701b607940808041021a016c00a83a100a209bc0668d03046d0146080804f84d62f6a020c1e50202001c00d802c806f001c00d81e5008200dc080802c806f00840f280410202036c0018179059e001c12783c9021a016c027824d0bf6014402a803717f22f241228bf6806f151c01b405197862f141228bbc806f00dc10882550cf62f345e5862d156d01060bc806b004201d406d81e505fe01040f48051010a07840a280dc80a30bfc0bc827480830bfc0bc82750042035406d800300ea05e4035806305fe06a402880850b9a008c02085771b76046a031c0c502be056c0b08299089e02147cd40038006093c167861700c603b402a82ff0185015600d81e5079204045f980550a9a2fd2031c00302f201ac2f4824f03ca0f240b680c300c60bfc0808bc317820d5414e8299178a1c545cc89a1177903b612782110cf618b42f483c906aa00aa061c00302f205f403a801b161e055429a815880970c34025409584260252060ce6d012902ce060809480a3014404a409b8376025204cc2950129024e64980948123071c04a4063861a018a044c30d01e5007e00f80948107350c04a407d8f36025203bc1af012901a67cb809480b33c4404a4057983a0252023cd890129010e18682c680670d0c04a402f861a0972012c02f03ca0094003402f800e00bc010824f01b60794105807c805f093c017802101b607940bf800704160a92017c02101b6079402b8099000d00860f2802f0066001c010808100ee05d400b8171053601640cb403382ea00cc0178173010205c40f28401000e04040ef820b034a0b42019c02f02e6010c040402f808e0794017803300d2015c0f283f5002e05ec0854069808e07945ce83a517a900be0ba8073008e100400d81e50ad6005c0bd8069007a00bc09b81de80d303140f540478802005c0bd81c300e605d400d836103ca07a40348e03000606cc0aa82eb02f2011c56682d1010101a620081e503d201a41a482f280d3006c0e1807306c20a14179406780ae048c07a8f670045016602b8098809306a43088f41041900fe07c82348037006c01f404597ae2cdc0898b9e807f07d4005803100360292018c00b03f601a40058031008a00fc048403180d2016402480310016006c09c8413043a0dac0de817501760484095825105320414041847f04623acc71e80670045020e1068ec90dee1b4c041808b0165020e04d82a1097e327a034c00b00d5012602480598016006c06981748093012400581b48093012400dc00b03f6006a024c049057e002c02c83dd025604e4173807502d6140413680691fde045a034c0fb1e3e080a02cc00b02e9012e077827a8063002c20081ad003705d403580450221002e299804b0016006c034800a80371004173400b80360164101803100163394299824d011233740418093068e025405ac20d047e0362044c24f011e02240d4401b80b200c429982b900363e3a049c20917b5006e00d81e480f307a427481e1097100c602c800b00f20f5c1ed83dd012614cc0258ce5006208640f28007002e052423a824d0352080c2c384e7013a12e405a80c3026a058c01180950392366c2e681e90a26046a061c085006607a40f181de8127100403cc53300960b9c02c8ce500f2024c041c265049e000203cc05919ca14cc025800b03520b9c03c80831962022624f82028107024c27b81aa80f301e402c8ce50a66012c1738093001606a410180c3049e161c041808f18c632c40d840838306074a03cc05919ca14cc02582e70126002c0d48203049e023c2c381ab19622f92005c0030015017604080d9055630ea02cc0591d4201e402e84d1023213dc076407980ba01e410c80590a66012c1738ea102ca002c0c180ff1f1e06c416e811901061294044824c80f305e408b80590a66012c17381d280bb05e402c810700ba01e4750410780b214cc02582e703e9029e104809e810f03646e486110846349c053407181b2057405040598802016415b8179022d011e02382e51b3501760a0808080b304fc08383db0a66012c0a48dfd0aee05e4200813f03ca0204299804b0a9211d406180f70062026402c805700ba16b42dd87330e6a32ec6bc8e0919ce01c4043413f8802012c29980c303ca04fc0a48006827f05e40b2813f035606c40c181e88283040404f413f9d3e40146c34137853a38fa099c02b16ea) (ReplayFast.packedGroup 5 0x40fa8ce70dea355406c801d00b1001e00384eb0022029c0408175002e05e4009805e800f00140748011076e12fc06c8001017607d40958ce7071a1bd437b81950da60fa464f83d506de0dc42a68015004202bc00380f1003100866aa846f09d6022c17d80211c920c9c0a3402181ce137a00ac1d7076e12fc05d800101b2001407481f519ce1bdc36983d500ea1bd4351846f025601642e480d701a607ac0db801503521b2c2bb80c70dbd004600880e9000b00140fa401181b200040fa8ce70dea355400881150306015c00ece49014100562e68bd106262a5c01a8ae4802300040fa80d919ce1bd437b86d3097e005464f83b707aa0044095838d032a0fa42a6837106de00140c580f100520066000809f0ab21c6431686330d2e01ec1588b30802b000405d8011817204c2002c2bb180d000600280010022025c03840118006001400884eb0002182c041816d1232006404080c71b161be437780a30b81004606c800b841a01340a880a080030294005812f03ea0044280812d024e00140bc8081000216e400a801d01a215340948c4b16aa096c60d4001825e04b40008017053200140bc808100160224015802116462db40468b6a804307d405f8263172e31d40468c72802b05e42dc87b5077a0bac802800b002a065c01382630c760ab46158bb306ea30ba00ac257032d00060088509001604bc0fa8219025a049c00880170a0200042868299007d0046093812f043600140fa80ab09ee04b4008801702ea05ec0bc8081006e06a43058549002a008c566837702ad005607b8015083200840c0802f0a7e15047cf8c5c806f0014097812d02ea05e4040801702f6141c10d806509ee02ac00d81f501ee17a418381570162008c00080370a82040c7cf80a6804b01cc0084021800611d4104815301c60c9c1a480c70b821cac39a8d551af2398451b83d1019d000606482c9058200040998e5304ae2d8a002c005040604bc012804100be00cc01082090c2e06a401d8049013201b40b5847b09a201d40058b4b127e1b447f6813b0165012600181a9092e04943d88243051a09ea01dc20300d614c40b98291093d008601d80910ae60082020c041031a010c06c8dc90141010e101860b016901060128087041100960c0820100260092019c09b0b6a01a2009c203006606a430580030026012c06582e900de094a009c0031b9228dc067822b05f500160098041025a04bc00d81f50056014c01b807f000a069c0cc8d1700020b042dc854904ae2dbc08f4041804a004c10081810066080a017c02f055100de6e18321010100ce7a0858704a63b341804025825a01da009c01300fa)) (q (ReplayFast.packedGroup 4 0xc238800500021cac39a8d551af239dc4828d8b190a02a451881a909761d3c72480b700ee020c0498327012a403a000c009000e15dc2758005001e0004692800d064e007c12640018aee0004155808102f2080c2c3858d1b9206a404984d701c9003e00280a080130024003400d800600141a986bd1c2635e473b80a8801315dc23880b700060004275800501121d4c0d486cb02ea01ac0568a9f0072094414c829b008a07a40878100800f11c400280c70b7d0016000860b0352184400281e9001900160028611008600ca002c00306921844000800f000e001422f84610306061c0238609028204042ee808103e207bc82d820f1e9a0a6c012803903b9001e00183490212184400084b7038a1824228845d0b6a16dc00d8025153e00e405e40058006006c000861102120d240f682f1000e07cc0028009034a0474008817905660742008c05d00010026001834902121844000800f03fa02f422e80e101d61822003c00303fa07da002c19b02d20a6c004400181b2000400280070c1610c40d44007800a0d2400180070002004408e803914720412008c007000201cc0ba803d00ce0412003c1f50022001c0008be880230004018400780020dac0164005800a001c0d680ce800f001406c804d0419001600180df037a05dc003800501d2) (ReplayFast.packedGroup 0 0xd90016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25889 : (runProg 6 (evenMask 217) (s25889,get4 s25889 0) p25889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h28 h30 h60 h64 h78 h87 h88 h91 h94 h104 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have good : Claims4 f s25889 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z821,Z5637,Z821,Z821⟩,⟨(R u120 (R u104 Z2089 104) 120),(R Z7406 u116 116),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z172,Z4936,Z172,Z172⟩,⟨(R u87 Z1072 87),Z5778,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2273 107),Z3501⟩,⟨⟨(R u87 Z340 87),(R Z5138 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1456,(R (R Z6576 u30 30) u94 94),Z1456,Z1456⟩,(R u113 Z2508 113),Z3764⟩,⟨⟨(R u107 Z542 107),Z5306,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1775,(R Z6930 u16 16),Z1775,Z1775⟩,Z2953,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R (R Z5666 u27 27) u91 91),Z883,Z883⟩,⟨Z2177,(R (R Z7526 u28 28) u116 116),Z2177,Z2177⟩,Z3317⟩,⟨⟨(R u1 Z195 1),Z5002,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z6066 u30 30) u94 94),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u109 Z2315 109),Z3566⟩,⟨⟨(R u104 Z383 104),(R Z5178 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1516 u94 94),(R (R Z6722 u30 30) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2526 49),Z3821⟩,⟨⟨Z604,Z5372,Z604,Z604⟩,⟨(R Z1858 u40 40),(R Z7090 u116 116),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2992,(R (R (R Z4321 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4802 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z5693 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u43 Z2221 43),(R (R (R (R Z7655 u30 30) u88 88) u94 94) u116 116),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3386⟩,⟨⟨Z258,Z5050,Z258,Z258⟩,⟨Z1286,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1286,Z1286⟩,(R u45 Z2332 45),Z3620⟩,⟨⟨Z455,(R Z5217 u22 22),Z455,Z455⟩,⟨Z1608,(R (R Z6784 u30 30) u94 94),Z1608,Z1608⟩,(R u113 Z2617 113),Z3875⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1913,(R Z7299 u16 16),Z1913,Z1913⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z4469 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5741,Z1005,Z1005⟩,⟨(R u107 Z2240 107),(R (R (R (R Z7738 u28 28) u30 30) u94 94) u119 119),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3454⟩,⟨⟨Z296,(R Z5116 u78 78),Z296,Z296⟩,⟨Z1337,(R (R Z6416 u30 30) u94 94),Z1337,Z1337⟩,(R u45 (R u43 Z2395 43) 45),Z3708⟩,⟨⟨Z499,Z5258,Z499,Z499⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6849 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2801,(R (R Z4003 u27 27) u91 91)⟩,⟨⟨Z751,(R (R Z5593 u27 27) u91 91),Z751,Z751⟩,⟨(R Z1994 u118 118),(R (R (R Z7358 u16 16) u28 28) u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R u109 Z3147 109),(R (R Z4494 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u78 78),Z5652,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u120 (R u104 Z2095 104) 120),(R (R Z7435 u30 30) u94 94),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,(R Z3263 u119 119)⟩,⟨⟨Z178,(R Z4955 u22 22),Z178,Z178⟩,⟨(R u87 Z1084 87),Z5801,(R u87 Z1084 87),(R u87 Z1084 87)⟩,(R u45 Z2299 45),Z3521⟩,⟨⟨(R u87 Z346 87),(R Z5147 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R Z6586 u30 30) u94 94) u118 118),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u113 Z2512 113),Z3773⟩,⟨⟨(R u107 Z556 107),Z5346,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1782,(R (R Z6972 u28 28) u88 88),Z1782,Z1782⟩,(R u60 Z2960 60),(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4751 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z908 u22 22),(R (R Z5674 u27 27) u91 91),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2203,(R (R (R Z7536 u30 30) u94 94) u119 119),Z2203,Z2203⟩,Z3326⟩,⟨⟨(R u65 Z221 65),Z5012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u119 119),(R Z6132 u28 28),(R (R (R u87 Z1199 87) u88 88) u119 119),(R (R (R u87 Z1199 87) u88 88) u119 119)⟩,(R u109 Z2320 109),Z3606⟩,⟨⟨Z390,(R Z5192 u78 78),Z390,Z390⟩,⟨Z1575,Z6734,Z1575,Z1575⟩,(R u49 Z2530 49),Z3854⟩,⟨⟨Z611,Z5381,Z611,Z611⟩,⟨(R Z1863 u40 40),(R (R (R Z7140 u30 30) u94 94) u116 116),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R Z2996 u124 124),(R Z4366 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z969 87),(R (R Z5701 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u43 Z2225 43),(R (R Z7662 u88 88) u116 116),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3412⟩,⟨⟨Z269,(R (R (R Z5061 u27 27) u78 78) u91 91),Z269,Z269⟩,⟨(R Z1304 u91 91),Z6296,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2336 45),Z3653⟩,⟨⟨Z470,Z5238,Z470,Z470⟩,⟨(R u87 Z1618 87),(R (R Z6797 u30 30) u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u60 Z2648 60),Z3880⟩,⟨⟨(R u109 Z663 109),(R Z5459 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1943,(R (R Z7315 u16 16) u116 116),Z1943,Z1943⟩,(R u45 Z3111 45),(R (R Z4473 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4909 u27 27) u78 78) u91 91),Z139,Z139⟩,⟨Z1023,Z5752,Z1023,Z1023⟩,⟨(R u43 Z2244 43),(R (R (R Z7778 u30 30) u94 94) u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3460⟩,⟨⟨Z300,(R Z5122 u78 78),Z300,Z300⟩,⟨Z1347,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1347,Z1347⟩,(R u109 (R u107 Z2421 107) 109),Z3716⟩,⟨⟨(R Z506 u78 78),Z5267,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6854 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2902 49),Z4044⟩,⟨⟨Z758,Z5602,Z758,Z758⟩,⟨(R Z2017 u40 40),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z3158,(R (R Z4506 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5656 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7457 u30 30) u94 94) u118 118),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z185,(R (R Z4992 u27 27) u91 91),Z185,Z185⟩,⟨(R (R Z1144 u88 88) u118 118),Z5852,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,(R u45 Z2307 45),Z3546⟩,⟨⟨Z356,(R Z5152 u78 78),Z356,Z356⟩,⟨(R Z1489 u30 30),(R (R Z6594 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2517 113),Z3799⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5357 u27 27) u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),(R (R (R Z7004 u30 30) u94 94) u116 116),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2964,(R (R Z4207 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4767 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R (R Z5681 u27 27) u91 91),Z923,Z923⟩,⟨(R u43 Z2210 43),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3352⟩,⟨⟨(R u65 Z231 65),Z5016,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z6174,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,(R u109 Z2324 109),Z3611⟩,⟨⟨(R Z400 u88 88),Z5199,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z6767 u16 16) u88 88),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,(R u113 Z2557 113),Z3861⟩,⟨⟨Z615,(R Z5442 u22 22),Z615,Z615⟩,⟨(R u104 Z1881 104),(R (R Z7193 u30 30) u94 94),(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R u60 (R u43 Z3007 43) 60),(R (R Z4423 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4841 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z5711,Z990,Z990⟩,⟨(R u107 Z2229 107),(R (R (R Z7678 u88 88) u116 116) u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3428⟩,⟨⟨(R Z273 u22 22),(R Z5066 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1315,(R (R Z6316 u30 30) u94 94),Z1315,Z1315⟩,(R u109 Z2356 109),Z3668⟩,⟨⟨Z476,(R (R Z5247 u27 27) u91 91),Z476,Z476⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z6820 u30 30) u88 88) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2688 49),Z3884⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5498 u22 22),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1964 u40 40),(R (R (R Z7323 u16 16) u30 30) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u45 Z3119 45),(R (R Z4480 u27 27) u91 91)⟩⟩,⟨⟨⟨Z152,(R Z4920 u78 78),Z152,Z152⟩,⟨(R (R Z1038 u88 88) u116 116),Z5760,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R (R Z7791 u30 30) u94 94) u118 118) u119 119),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3465⟩,⟨⟨Z318,(R (R (R Z5128 u27 27) u78 78) u91 91),Z318,Z318⟩,⟨(R Z1354 u94 94),(R (R (R Z6534 u28 28) u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R (R Z2458 u16 16) u64 64),Z3739⟩,⟨⟨(R Z511 u78 78),Z5272,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1744,(R (R Z6874 u116 116) u118 118),Z1744,Z1744⟩,(R u113 Z2934 113),Z4092⟩,⟨⟨Z775,Z5608,Z775,Z775⟩,⟨(R Z2048 u119 119),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z2048 u119 119),(R Z2048 u119 119)⟩,(R (R Z3181 u30 30) u64 64),(R (R Z4510 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5662 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z190,(R (R Z4996 u27 27) u91 91),Z190,Z190⟩,⟨(R u87 Z1185 87),(R (R Z5994 u30 30) u94 94),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2311 45),Z3553⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5166 u78 78),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1510,(R Z6694 u118 118),Z1510,Z1510⟩,Z2522,Z3813⟩,⟨⟨Z597,Z5363,Z597,Z597⟩,⟨Z1833,(R Z7053 u16 16),Z1833,Z1833⟩,Z2982,Z4274⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R (R Z5687 u27 27) u91 91),Z928,Z928⟩,⟨(R u43 Z2216 43),(R (R (R Z7602 u30 30) u94 94) u119 119),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3373⟩,⟨⟨Z244,Z5035,Z244,Z244⟩,⟨Z1261,(R (R Z6248 u16 16) u88 88),Z1261,Z1261⟩,(R u109 Z2328 109),Z3615⟩,⟨⟨(R u65 Z434 65),(R Z5209 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1600 87),(R (R Z6774 u16 16) u116 116),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2576 49),Z3866⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 Z1898 45),(R Z7255 u28 28),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z3047 u91 91) u124 124),Z4448⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4847 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z996,Z5730,Z996,Z996⟩,⟨(R u107 Z2234 107),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3436⟩,⟨⟨Z289,(R (R (R Z5076 u27 27) u78 78) u91 91),Z289,Z289⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z6366 u30 30) u94 94),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R u109 Z2363 109),Z3682⟩,⟨⟨Z484,(R (R Z5252 u27 27) u91 91),Z484,Z484⟩,⟨(R u128 Z1661 128),(R (R Z6825 u88 88) u118 118),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R (R Z2756 u22 22) u56 56),(R Z3980 u78 78)⟩,⟨⟨(R Z746 u16 16),(R (R Z5589 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u104 Z1973 104),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u104 Z1973 104),(R u104 Z1973 104)⟩,(R u109 Z3139 109),(R (R Z4490 u27 27) u91 91)⟩⟩,⟨⟨⟨Z161,Z4926,Z161,Z161⟩,⟨(R (R Z1064 u22 22) u23 23),Z5769,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u60 (R u43 Z2252 43) 60),Z3491⟩,⟨⟨Z331,(R (R (R Z5132 u27 27) u78 78) u91 91),Z331,Z331⟩,⟨(R Z1359 u94 94),(R (R Z6558 u28 28) u119 119),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2491 49),Z3760⟩,⟨⟨(R u43 Z521 43),Z5290,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1768,(R (R Z6922 u16 16) u28 28),Z1768,Z1768⟩,(R u60 Z2947 60),(R Z4124 u78 78)⟩,⟨⟨Z810,Z5615,Z810,Z810⟩,⟨(R u104 Z2082 104),(R (R (R Z7389 u16 16) u116 116) u119 119),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R Z3209 u94 94) u118 118),Z4554⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4582,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,Z5638,Z822,Z822⟩,⟨(R u120 (R u104 Z2091 104) 120),(R (R Z7424 u28 28) u88 88),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R Z3236 u64 64)⟩,⟨⟨Z173,(R (R Z4940 u27 27) u91 91),Z173,Z173⟩,⟨Z1076,Z5782,Z1076,Z1076⟩,(R u107 Z2275 107),Z3506⟩,⟨⟨(R u87 Z342 87),(R Z5142 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z6582 u30 30) u94 94) u116 116),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u113 Z2509 113),Z3765⟩,⟨⟨(R u107 Z545 107),Z5312,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1779,(R Z6947 u88 88),Z1779,Z1779⟩,(R u60 Z2957 60),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4739 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z904 u22 22),(R (R Z5667 u27 27) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z2178,(R (R Z7532 u30 30) u94 94),Z2178,Z2178⟩,Z3321⟩,⟨⟨(R u1 Z200 1),Z5007,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u87 Z1196 87) u88 88) u119 119),(R (R Z6068 u30 30) u94 94),(R (R (R u87 Z1196 87) u88 88) u119 119),(R (R (R u87 Z1196 87) u88 88) u119 119)⟩,(R u109 Z2316 109),Z3589⟩,⟨⟨Z384,(R Z5182 u78 78),Z384,Z384⟩,⟨(R Z1517 u94 94),Z6723,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2527 49),Z3823⟩,⟨⟨Z605,Z5374,Z605,Z605⟩,⟨(R Z1859 u40 40),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R Z2993 u124 124),(R (R (R Z4323 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4812 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),(R (R Z5696 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z2222 43),(R (R (R (R Z7656 u30 30) u88 88) u94 94) u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3388⟩,⟨⟨Z262,Z5056,Z262,Z262⟩,⟨Z1287,(R (R Z6276 u16 16) u116 116),Z1287,Z1287⟩,(R u45 Z2333 45),Z3632⟩,⟨⟨Z459,(R Z5221 u22 22),Z459,Z459⟩,⟨(R u87 Z1612 87),(R Z6788 u116 116),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R (R Z2626 u116 116) u119 119),Z3876⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1918 109),(R (R Z7303 u16 16) u118 118),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R Z4470 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4896,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,Z5742,Z1008,Z1008⟩,⟨(R u107 Z2241 107),(R (R (R Z7739 u28 28) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3455⟩,⟨⟨(R Z297 u78 78),(R Z5117 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1341,(R (R Z6456 u28 28) u88 88),Z1341,Z1341⟩,(R u109 (R u107 Z2409 107) 109),Z3710⟩,⟨⟨Z500,Z5262,Z500,Z500⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z6851 u30 30) u94 94) u116 116),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2804,(R (R Z4004 u27 27) u91 91)⟩,⟨⟨Z752,(R (R Z5596 u27 27) u91 91),Z752,Z752⟩,⟨Z1996,(R (R (R Z7359 u16 16) u28 28) u119 119),Z1996,Z1996⟩,(R u109 Z3150 109),(R (R Z4495 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u78 78),(R (R Z5653 u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u104 Z2097 104),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z179,(R Z4965 u22 22),Z179,Z179⟩,⟨Z1127,Z5816,Z1127,Z1127⟩,(R u45 Z2300 45),Z3524⟩,⟨⟨Z348,(R Z5149 u78 78),Z348,Z348⟩,⟨(R Z1465 u124 124),(R (R (R Z6588 u30 30) u94 94) u118 118),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2513 113),Z3774⟩,⟨⟨Z565,(R (R Z5352 u27 27) u91 91),Z565,Z565⟩,⟨Z1784,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1784,Z1784⟩,(R u60 Z2961 60),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4755 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z5675 u27 27) u91 91),Z920,Z920⟩,⟨Z2204,(R Z7547 u116 116),Z2204,Z2204⟩,Z3327⟩,⟨⟨(R u65 Z225 65),Z5013,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1218,(R (R Z6134 u30 30) u94 94),Z1218,Z1218⟩,(R u109 Z2321 109),Z3608⟩,⟨⟨(R u104 Z392 104),(R (R Z5196 u27 27) u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1576,(R (R Z6739 u30 30) u94 94),Z1576,Z1576⟩,(R u49 Z2531 49),Z3858⟩,⟨⟨Z612,Z5398,Z612,Z612⟩,⟨(R u104 Z1864 104),(R (R (R Z7141 u30 30) u94 94) u118 118),(R u104 Z1864 104),(R u104 Z1864 104)⟩,(R Z2998 u124 124),(R Z4368 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4838 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z981 87),(R (R Z5707 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z2226 107),(R (R Z7668 u88 88) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3415⟩,⟨⟨(R Z270 u22 22),(R Z5062 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1305,(R Z6304 u88 88),Z1305,Z1305⟩,(R u45 Z2337 45),Z3654⟩,⟨⟨Z471,Z5241,Z471,Z471⟩,⟨(R Z1621 u91 91),(R Z6801 u116 116),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R Z2651 u56 56),Z3881⟩,⟨⟨(R u109 Z664 109),(R Z5463 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1950,(R (R Z7316 u16 16) u118 118),Z1950,Z1950⟩,(R u45 Z3113 45),(R (R Z4474 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4911 u78 78),Z141,Z141⟩,⟨Z1029,Z5753,Z1029,Z1029⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7779 u30 30) u94 94) u119 119),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3462⟩,⟨⟨Z302,(R Z5125 u78 78),Z302,Z302⟩,⟨Z1348,(R Z6464 u88 88),Z1348,Z1348⟩,Z2435,Z3719⟩,⟨⟨(R Z507 u78 78),Z5269,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1731,Z6856,Z1731,Z1731⟩,(R u113 Z2921 113),(R Z4064 u22 22)⟩,⟨⟨Z772,Z5603,Z772,Z772⟩,⟨(R Z2018 u40 40),(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3163,(R (R Z4507 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4648,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5657 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7459 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z187,(R (R Z4993 u27 27) u91 91),Z187,Z187⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),Z5856,(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R u45 Z2308 45),Z3547⟩,⟨⟨Z359,(R Z5155 u78 78),Z359,Z359⟩,⟨(R Z1490 u30 30),(R Z6612 u116 116),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2518 113),Z3800⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5358 u27 27) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1819 107),(R (R (R Z7005 u30 30) u94 94) u118 118),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2965,(R (R Z4208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4769 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z5682 u27 27) u91 91),Z924,Z924⟩,⟨(R u43 Z2212 43),(R (R Z7598 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3353⟩,⟨⟨(R u65 Z232 65),Z5019,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R Z6198 u30 30) u94 94),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,(R u109 Z2325 109),Z3612⟩,⟨⟨(R u1 Z408 1),Z5203,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z6769 u16 16) u28 28),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,(R u113 Z2558 113),Z3862⟩,⟨⟨Z616,(R (R (R Z5443 u22 22) u27 27) u91 91),Z616,Z616⟩,⟨(R Z1887 u116 116),(R Z7210 u116 116),(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u43 Z3011 43),(R (R Z4424 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4842 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z5712,Z992,Z992⟩,⟨(R u107 Z2230 107),(R (R (R Z7679 u88 88) u116 116) u119 119),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3432⟩,⟨⟨Z276,(R Z5067 u78 78),Z276,Z276⟩,⟨Z1316,(R Z6332 u116 116),Z1316,Z1316⟩,(R u109 Z2358 109),Z3672⟩,⟨⟨Z477,(R (R Z5248 u27 27) u91 91),Z477,Z477⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6821 u88 88),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2694 49),Z3885⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5502 u22 22),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1965 u40 40),(R (R (R Z7333 u16 16) u28 28) u88 88),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u45 Z3121 45),(R (R Z4484 u27 27) u91 91)⟩⟩,⟨⟨⟨Z158,Z4921,Z158,Z158⟩,⟨(R (R Z1040 u88 88) u116 116),Z5763,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u43 Z2249 43),(R Z7798 u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3467⟩,⟨⟨(R Z321 u23 23),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1355 u94 94),(R (R (R Z6536 u28 28) u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3756⟩,⟨⟨Z512,Z5276,Z512,Z512⟩,⟨Z1754,(R Z6885 u16 16),Z1754,Z1754⟩,(R u113 Z2937 113),Z4100⟩,⟨⟨Z776,Z5609,Z776,Z776⟩,⟨(R u104 Z2076 104),(R (R Z7379 u16 16) u118 118),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4511 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4704,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5663 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2155,(R Z7505 u88 88),Z2155,Z2155⟩,(R u128 Z3306 128)⟩,⟨⟨Z192,(R (R Z4997 u27 27) u91 91),Z192,Z192⟩,⟨(R u87 Z1186 87),(R (R Z5996 u30 30) u94 94),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2312 45),Z3557⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5171 u78 78),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1513 u94 94),(R Z6715 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2523 49),Z3816⟩,⟨⟨Z599,Z5366,Z599,Z599⟩,⟨Z1837,(R (R Z7056 u16 16) u88 88),Z1837,Z1837⟩,Z2989,Z4284⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4787 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R Z5688 u27 27) u91 91),Z932,Z932⟩,⟨(R u43 Z2217 43),(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3375⟩,⟨⟨Z247,Z5041,Z247,Z247⟩,⟨(R Z1275 u27 27),(R (R Z6256 u16 16) u28 28),(R Z1275 u27 27),(R Z1275 u27 27)⟩,Z2329,Z3616⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1601,Z6779,Z1601,Z1601⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5447 u22 22) u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u45 Z1899 45),(R (R Z7263 u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R u60 Z3073 60) u64 64),Z4452⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4848 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z999,Z5733,Z999,Z999⟩,⟨(R u107 Z2237 107),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3437⟩,⟨⟨Z292,(R Z5081 u78 78),Z292,Z292⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z6368 u30 30) u94 94),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3683⟩,⟨⟨Z488,(R (R Z5253 u27 27) u91 91),Z488,Z488⟩,⟨(R u128 Z1670 128),(R (R Z6826 u88 88) u119 119),(R u128 Z1670 128),(R u128 Z1670 128)⟩,(R (R Z2757 u22 22) u56 56),Z3984⟩,⟨⟨(R Z747 u16 16),(R (R Z5590 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u104 Z1980 104),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),(R u104 Z1980 104),(R u104 Z1980 104)⟩,(R u109 Z3141 109),(R (R Z4491 u27 27) u91 91)⟩⟩,⟨⟨⟨Z162,Z4927,Z162,Z162⟩,⟨(R (R Z1065 u22 22) u23 23),Z5773,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2269 107),Z3496⟩,⟨⟨(R u87 Z332 87),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1450,(R (R Z6572 u30 30) u94 94),Z1450,Z1450⟩,(R u49 Z2505 49),Z3761⟩,⟨⟨(R u43 Z525 43),Z5297,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1771,(R (R (R Z6923 u16 16) u30 30) u94 94),Z1771,Z1771⟩,(R u60 Z2949 60),(R (R (R Z4141 u27 27) u78 78) u91 91)⟩,⟨⟨Z811,Z5616,Z811,Z811⟩,⟨(R u120 (R u104 Z2083 104) 120),(R Z7399 u88 88),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,Z3211,Z4558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4592,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z824 u78 78),Z5642,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u120 (R u104 Z2092 104) 120),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,(R u128 Z3238 128)⟩,⟨⟨Z175,Z4947,Z175,Z175⟩,⟨(R u87 Z1082 87),Z5788,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2277 107),Z3517⟩,⟨⟨(R u87 Z343 87),(R Z5143 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z6584 u30 30) u94 94) u116 116),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u113 Z2510 113),Z3767⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1780,(R (R Z6950 u30 30) u94 94),Z1780,Z1780⟩,(R u60 Z2958 60),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z35,Z4742,Z35,Z35⟩,⟨(R Z905 u22 22),(R (R Z5670 u27 27) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z2201,(R (R (R Z7534 u30 30) u94 94) u116 116),Z2201,Z2201⟩,Z3322⟩,⟨⟨(R u1 Z201 1),Z5010,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u87 Z1197 87) u88 88) u119 119),(R Z6108 u16 16),(R (R (R u87 Z1197 87) u88 88) u119 119),(R (R (R u87 Z1197 87) u88 88) u119 119)⟩,(R u109 Z2317 109),Z3591⟩,⟨⟨(R u104 Z386 104),(R Z5185 u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1518,(R Z6726 u116 116),Z1518,Z1518⟩,(R u49 Z2528 49),Z3825⟩,⟨⟨Z608,Z5376,Z608,Z608⟩,⟨Z1861,(R (R (R Z7128 u28 28) u30 30) u94 94),Z1861,Z1861⟩,(R Z2994 u124 124),(R (R (R Z4324 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4826 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z960 u27 27),(R (R Z5697 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u43 Z2223 43),(R (R (R (R Z7657 u30 30) u88 88) u94 94) u119 119),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3399⟩,⟨⟨Z265,(R Z5057 u78 78),Z265,Z265⟩,⟨(R Z1301 u91 91),(R (R Z6284 u16 16) u119 119),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u45 Z2334 45),Z3635⟩,⟨⟨Z460,(R (R Z5235 u27 27) u91 91),Z460,Z460⟩,⟨(R u87 Z1613 87),(R Z6794 u88 88),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u60 Z2636 60),Z3878⟩,⟨⟨(R u109 Z659 109),(R Z5455 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1924 109),(R (R Z7304 u16 16) u119 119),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3105,(R (R Z4471 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4903,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z2242,(R (R (R Z7771 u30 30) u94 94) u116 116),Z2242,Z2242⟩,Z3456⟩,⟨⟨(R Z298 u78 78),(R Z5120 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1342,Z1342⟩,(R u109 (R u107 Z2419 107) 109),Z3713⟩,⟨⟨Z501,Z5263,Z501,Z501⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6852 u30 30) u94 94) u118 118),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2809 u23 23) u56 56),Z4012⟩,⟨⟨Z753,(R (R Z5597 u27 27) u91 91),Z753,Z753⟩,⟨Z2008,(R (R Z7360 u16 16) u28 28),Z2008,Z2008⟩,(R u109 Z3151 109),(R (R Z4496 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4628,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z828,(R (R Z5654 u27 27) u91 91),Z828,Z828⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7448 u28 28) u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z3293 128)⟩,⟨⟨Z181,(R (R Z4979 u27 27) u91 91),Z181,Z181⟩,⟨(R (R Z1142 u88 88) u94 94),Z5822,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u45 Z2301 45),Z3525⟩,⟨⟨Z353,(R Z5150 u78 78),Z353,Z353⟩,⟨Z1466,(R (R (R Z6590 u30 30) u94 94) u119 119),Z1466,Z1466⟩,(R u113 Z2515 113),Z3793⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5353 u27 27) u91 91),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),(R (R Z6977 u88 88) u116 116),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2962 60),(R (R Z4205 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4756 u27 27) u78 78) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R (R Z5678 u27 27) u91 91),Z921,Z921⟩,⟨Z2205,(R (R Z7557 u116 116) u118 118),Z2205,Z2205⟩,Z3328⟩,⟨⟨(R u65 Z226 65),Z5014,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z6136 u30 30) u94 94),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u109 Z2322 109),Z3609⟩,⟨⟨(R u104 Z394 104),Z5197,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1582,(R Z6743 u116 116),Z1582,Z1582⟩,(R u49 Z2532 49),Z3859⟩,⟨⟨Z613,Z5402,Z613,Z613⟩,⟨(R u104 Z1870 104),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2999,(R (R Z4421 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,(R (R Z4839 u27 27) u91 91),Z87,Z87⟩,⟨(R Z986 u91 91),Z5708,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z2227 107),(R (R Z7669 u88 88) u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3418⟩,⟨⟨(R Z271 u22 22),(R Z5063 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1306 u91 91),(R Z6312 u28 28),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u45 Z2338 45),Z3656⟩,⟨⟨Z472,Z5245,Z472,Z472⟩,⟨Z1625,(R (R Z6809 u30 30) u94 94),Z1625,Z1625⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5476 u22 22),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1953,(R (R Z7317 u16 16) u119 119),Z1953,Z1953⟩,(R u45 Z3115 45),(R (R Z4475 u27 27) u91 91)⟩⟩,⟨⟨⟨Z148,(R Z4914 u78 78),Z148,Z148⟩,⟨(R Z1036 u88 88),Z5755,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u43 Z2246 43),(R (R (R (R Z7787 u30 30) u94 94) u116 116) u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3463⟩,⟨⟨Z307,(R Z5126 u78 78),Z307,Z307⟩,⟨Z1349,(R (R Z6476 u88 88) u116 116),Z1349,Z1349⟩,(R (R Z2456 u40 40) u64 64),Z3733⟩,⟨⟨(R Z508 u78 78),Z5270,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1742,(R Z6860 u119 119),Z1742,Z1742⟩,(R u113 Z2924 113),(R (R Z4076 u27 27) u91 91)⟩,⟨⟨Z773,Z5606,Z773,Z773⟩,⟨(R Z2020 u40 40),(R (R (R (R Z7366 u16 16) u30 30) u94 94) u118 118),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z3179 u64 64),(R (R Z4508 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5658 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7492 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z188,(R (R Z4994 u27 27) u91 91),Z188,Z188⟩,⟨(R (R Z1146 u94 94) u118 118),Z5862,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u45 Z2309 45),Z3550⟩,⟨⟨Z365,(R Z5156 u78 78),Z365,Z365⟩,⟨(R Z1491 u30 30),Z6646,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2519 113),Z3810⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5361 u27 27) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1828 107),(R (R (R Z7006 u30 30) u94 94) u119 119),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2978,Z4236⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4772 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R (R Z5685 u27 27) u91 91),Z926,Z926⟩,⟨(R u43 Z2213 43),(R (R (R Z7600 u30 30) u94 94) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3357⟩,⟨⟨(R u65 Z237 65),Z5020,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z6236 u16 16),Z1254,Z1254⟩,(R u109 Z2326 109),Z3613⟩,⟨⟨(R u1 Z414 1),Z5206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1597 u23 23) u27 27),(R (R (R Z6770 u16 16) u30 30) u94 94),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,(R (R Z2574 u116 116) u118 118),Z3863⟩,⟨⟨Z617,(R (R (R Z5444 u22 22) u27 27) u91 91),Z617,Z617⟩,⟨Z1890,(R (R Z7239 u30 30) u94 94),Z1890,Z1890⟩,(R u107 Z3037 107),Z4426⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4843 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z993,Z5720,Z993,Z993⟩,⟨(R u107 Z2232 107),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3433⟩,⟨⟨Z283,(R Z5068 u78 78),Z283,Z283⟩,⟨Z1317,(R Z6356 u88 88),Z1317,Z1317⟩,(R u109 Z2360 109),Z3675⟩,⟨⟨Z478,(R (R Z5249 u27 27) u91 91),Z478,Z478⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6822 u88 88),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R (R Z2731 u118 118) u119 119),(R (R Z3926 u27 27) u91 91)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5587 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1967 u40 40),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u109 Z3134 109),(R (R Z4488 u27 27) u91 91)⟩⟩,⟨⟨⟨Z159,Z4924,Z159,Z159⟩,⟨(R (R Z1041 u88 88) u116 116),Z5766,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7809 u116 116) u119 119),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3488⟩,⟨⟨Z328,(R (R (R Z5130 u27 27) u78 78) u91 91),Z328,Z328⟩,⟨(R Z1356 u94 94),(R (R Z6550 u28 28) u116 116),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3758⟩,⟨⟨(R u43 Z516 43),Z5283,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1755,(R (R Z6892 u30 30) u94 94),Z1755,Z1755⟩,Z2942,Z4116⟩,⟨⟨Z808,Z5611,Z808,Z808⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z7380 u16 16) u119 119),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R (R Z3184 u30 30) u64 64),(R (R Z4512 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5664 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2175,(R (R Z7507 u88 88) u116 116),Z2175,Z2175⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z193,(R (R Z5000 u27 27) u91 91),Z193,Z193⟩,⟨(R u87 Z1188 87),Z6000,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u109 Z2313 109),Z3560⟩,⟨⟨Z380,(R Z5173 u78 78),Z380,Z380⟩,⟨(R Z1514 u94 94),Z6717,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u49 Z2524 49),Z3817⟩,⟨⟨Z602,Z5367,Z602,Z602⟩,⟨Z1847,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1847,Z1847⟩,Z2990,Z4291⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z5691 u27 27) u91 91),Z933,Z933⟩,⟨(R u43 Z2218 43),(R (R (R Z7647 u28 28) u88 88) u116 116),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3378⟩,⟨⟨Z249,Z5042,Z249,Z249⟩,⟨(R Z1276 u27 27),(R (R (R Z6257 u16 16) u30 30) u94 94),(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u45 Z2330 45),Z3618⟩,⟨⟨(R u65 Z440 65),(R Z5213 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1602,(R Z6781 u88 88),Z1602,Z1602⟩,(R u49 Z2588 49),Z3873⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u45 Z1904 45),(R Z7293 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4464⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4849,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,Z5736,Z1001,Z1001⟩,⟨(R u107 Z2238 107),(R (R (R (R Z7736 u28 28) u30 30) u94 94) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3451⟩,⟨⟨(R Z294 u78 78),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1335,(R Z6384 u116 116),Z1335,Z1335⟩,(R u45 (R u43 Z2393 43) 45),Z3684⟩,⟨⟨Z489,(R (R Z5256 u27 27) u91 91),Z489,Z489⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z6839 u28 28) u30 30) u94 94),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R (R Z2758 u22 22) u56 56),(R (R Z4001 u27 27) u91 91)⟩,⟨⟨(R Z748 u16 16),(R (R Z5591 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u104 Z1982 104),(R (R Z7355 u16 16) u28 28),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u109 Z3143 109),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨Z164,Z4928,Z164,Z164⟩,⟨(R u87 Z1070 87),Z5774,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2270 107),Z3498⟩,⟨⟨(R u87 Z334 87),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1451,(R (R Z6573 u30 30) u94 94),Z1451,Z1451⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨(R u43 Z530 43),Z5301,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1772,(R Z6924 u16 16),Z1772,Z1772⟩,(R u60 Z2950 60),(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨Z812,Z5624,Z812,Z812⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z7401 u28 28),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R Z3232 u64 64),Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z825 u78 78),Z5645,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u120 (R u104 Z2094 104) 120),(R (R Z7429 u88 88) u116 116),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u128 Z3241 128)⟩,⟨⟨Z176,(R (R (R Z4954 u22 22) u27 27) u91 91),Z176,Z176⟩,⟨(R u87 Z1083 87),Z5795,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R Z2294 u124 124),Z3519⟩,⟨⟨(R u87 Z345 87),(R Z5146 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z6585 u30 30) u94 94) u118 118),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u113 Z2511 113),Z3769⟩,⟨⟨(R u107 Z551 107),Z5342,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1781,(R Z6954 u116 116),Z1781,Z1781⟩,(R u60 Z2959 60),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u22 22),(R (R Z5671 u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z2202,(R (R (R Z7535 u30 30) u94 94) u118 118),Z2202,Z2202⟩,Z3325⟩,⟨⟨(R u1 Z206 1),Z5011,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u119 119),(R Z6130 u28 28),(R (R (R u87 Z1198 87) u88 88) u119 119),(R (R (R u87 Z1198 87) u88 88) u119 119)⟩,(R u109 Z2319 109),Z3595⟩,⟨⟨(R u104 Z388 104),(R Z5186 u78 78),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1572,(R Z6732 u16 16),Z1572,Z1572⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨Z610,Z5377,Z610,Z610⟩,⟨(R Z1862 u40 40),(R (R Z7138 u30 30) u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z2995 u124 124),(R Z4340 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4836,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z968 87),(R (R Z5700 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u43 Z2224 43),(R Z7660 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3403⟩,⟨⟨(R Z268 u22 22),(R Z5060 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1302 u91 91),(R Z6285 u16 16),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u45 Z2335 45),Z3641⟩,⟨⟨Z466,Z5236,Z466,Z466⟩,⟨Z1614,(R Z6796 u28 28),Z1614,Z1614⟩,(R u60 Z2642 60),Z3879⟩,⟨⟨(R u109 Z660 109),(R Z5458 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1939,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1939,Z1939⟩,(R u45 Z3108 45),(R (R Z4472 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4904 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5746,Z1018,Z1018⟩,⟨(R u43 Z2243 43),(R (R (R Z7777 u30 30) u94 94) u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3458⟩,⟨⟨(R Z299 u78 78),(R Z5121 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1343,Z1343⟩,(R u109 (R u107 Z2420 107) 109),Z3715⟩,⟨⟨Z505,Z5266,Z505,Z505⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6853 u30 30) u94 94) u119 119),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R Z2810 u23 23) u56 56),Z4032⟩,⟨⟨Z755,Z5598,Z755,Z755⟩,⟨Z2012,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2012,Z2012⟩,Z3153,(R (R Z4505 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),(R (R Z5655 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7456 u30 30) u94 94) u116 116),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u128 Z3294 128)⟩,⟨⟨Z184,(R (R Z4991 u27 27) u91 91),Z184,Z184⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z5837,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,(R u45 Z2306 45),Z3545⟩,⟨⟨Z354,(R Z5151 u78 78),Z354,Z354⟩,⟨Z1477,(R (R (R Z6592 u30 30) u94 94) u119 119),Z1477,Z1477⟩,(R u113 Z2516 113),Z3794⟩,⟨⟨(R Z587 u16 16),(R (R Z5355 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1804 43),(R (R (R Z6992 u28 28) u30 30) u94 94),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2963,(R (R Z4206 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4757 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5679 u27 27) u91 91),Z922,Z922⟩,⟨Z2206,(R Z7559 u116 116),Z2206,Z2206⟩,Z3351⟩,⟨⟨(R u65 Z227 65),Z5015,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z6162,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,(R u109 Z2323 109),Z3610⟩,⟨⟨(R u104 Z397 104),Z5198,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1588,(R Z6765 u16 16),Z1588,Z1588⟩,(R u113 Z2556 113),Z3860⟩,⟨⟨Z614,(R (R (R Z5431 u22 22) u27 27) u91 91),Z614,Z614⟩,⟨(R u104 Z1876 104),(R Z7186 u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u60 (R u43 Z3005 43) 60),(R (R Z4422 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4840 u27 27) u91 91),Z88,Z88⟩,⟨Z989,Z5709,Z989,Z989⟩,⟨(R u107 Z2228 107),(R (R Z7670 u88 88) u119 119),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3420⟩,⟨⟨(R Z272 u22 22),(R Z5065 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1307,(R (R Z6314 u30 30) u94 94),Z1307,Z1307⟩,(R u45 Z2339 45),Z3658⟩,⟨⟨Z475,Z5246,Z475,Z475⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6819 u28 28) u88 88),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2687 49),Z3883⟩,⟨⟨(R Z693 u16 16),(R Z5480 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1962,(R (R Z7322 u16 16) u28 28),Z1962,Z1962⟩,(R u45 Z3117 45),(R (R Z4476 u27 27) u91 91)⟩⟩,⟨⟨⟨Z150,(R Z4919 u78 78),Z150,Z150⟩,⟨(R (R Z1037 u88 88) u116 116),Z5756,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u43 Z2247 43),(R (R (R (R Z7788 u30 30) u94 94) u116 116) u119 119),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3464⟩,⟨⟨Z309,(R (R (R Z5127 u27 27) u78 78) u91 91),Z309,Z309⟩,⟨Z1353,(R (R Z6498 u30 30) u94 94),Z1353,Z1353⟩,(R (R Z2457 u16 16) u40 40),Z3735⟩,⟨⟨(R Z510 u78 78),Z5271,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1743,(R Z6864 u116 116),Z1743,Z1743⟩,(R u113 Z2928 113),Z4084⟩,⟨⟨Z774,Z5607,Z774,Z774⟩,⟨(R Z2021 u40 40),(R (R (R (R Z7367 u16 16) u30 30) u94 94) u119 119),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4509 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5661 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7502 u28 28) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z189,(R (R Z4995 u27 27) u91 91),Z189,Z189⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R Z5993 u30 30) u94 94),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R u45 Z2310 45),Z3551⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5164 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1509,(R (R Z6676 u116 116) u118 118),Z1509,Z1509⟩,(R u113 Z2521 113),Z3811⟩,⟨⟨Z592,(R (R Z5362 u27 27) u91 91),Z592,Z592⟩,⟨(R u107 Z1830 107),(R Z7011 u116 116),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2979,(R (R Z4268 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R (R Z5686 u27 27) u91 91),Z927,Z927⟩,⟨(R u43 Z2214 43),(R (R (R Z7601 u30 30) u94 94) u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3372⟩,⟨⟨(R u65 Z239 65),Z5028,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z6240 u16 16),Z1260,Z1260⟩,(R u109 Z2327 109),Z3614⟩,⟨⟨Z429,Z5207,Z429,Z429⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z6771 u16 16),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,Z2575,Z3864⟩,⟨⟨Z618,(R (R (R Z5445 u22 22) u27 27) u91 91),Z618,Z618⟩,⟨(R u45 Z1892 45),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3042 107),Z4440⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4844 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z5727,Z995,Z995⟩,⟨(R u107 Z2233 107),(R (R Z7703 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3434⟩,⟨⟨Z285,(R Z5072 u78 78),Z285,Z285⟩,⟨Z1327,(R Z6362 u28 28),Z1327,Z1327⟩,(R u109 Z2361 109),Z3680⟩,⟨⟨Z483,(R (R Z5250 u27 27) u91 91),Z483,Z483⟩,⟨(R u128 Z1658 128),(R (R Z6824 u88 88) u116 116),(R u128 Z1658 128),(R u128 Z1658 128)⟩,Z2742,Z3942⟩,⟨⟨Z724,(R (R Z5588 u27 27) u91 91),Z724,Z724⟩,⟨(R u104 Z1970 104),(R (R Z7335 u16 16) u88 88),(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u109 Z3137 109),(R (R Z4489 u27 27) u91 91)⟩⟩,⟨⟨⟨Z160,(R (R Z4925 u27 27) u91 91),Z160,Z160⟩,⟨Z1042,Z5767,Z1042,Z1042⟩,(R u43 Z2251 43),Z3489⟩,⟨⟨(R u87 Z329 87),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1357,(R (R Z6552 u28 28) u116 116),Z1357,Z1357⟩,(R u128 (R u104 Z2481 104) 128),Z3759⟩,⟨⟨(R u43 Z519 43),Z5284,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1756,(R (R Z6920 u16 16) u88 88),Z1756,Z1756⟩,Z2946,Z4120⟩,⟨⟨Z809,Z5612,Z809,Z809⟩,⟨(R u120 (R u104 Z2081 104) 120),(R (R (R Z7388 u16 16) u116 116) u118 118),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R u128 Z3185 128),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5665 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2176,(R (R (R Z7522 u28 28) u30 30) u94 94),Z2176,Z2176⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z194,(R (R Z5001 u27 27) u91 91),Z194,Z194⟩,⟨(R u87 Z1191 87),(R Z6016 u118 118),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u109 Z2314 109),Z3564⟩,⟨⟨Z381,(R Z5177 u78 78),Z381,Z381⟩,⟨(R Z1515 u94 94),(R Z6719 u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2525 49),Z3818⟩,⟨⟨Z603,Z5371,Z603,Z603⟩,⟨Z1853,(R Z7060 u16 16),Z1853,Z1853⟩,Z2991,Z4307⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R (R Z5692 u27 27) u91 91),Z936,Z936⟩,⟨(R u43 Z2219 43),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3385⟩,⟨⟨Z256,Z5045,Z256,Z256⟩,⟨(R Z1278 u27 27),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u45 Z2331 45),Z3619⟩,⟨⟨(R u65 Z449 65),(R Z5214 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1606 87),(R Z6783 u28 28),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2616 113),Z3874⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u45 Z1905 45),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),Z4468⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,Z5738,Z1002,Z1002⟩,⟨(R u107 Z2239 107),(R (R (R (R Z7737 u28 28) u30 30) u94 94) u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3452⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1336,(R (R Z6414 u30 30) u94 94),Z1336,Z1336⟩,(R u45 (R u43 Z2394 43) 45),Z3688⟩,⟨⟨Z495,(R (R Z5257 u27 27) u91 91),Z495,Z495⟩,⟨Z1678,(R (R Z6843 u28 28) u116 116),Z1678,Z1678⟩,(R (R Z2760 u22 22) u56 56),(R (R Z4002 u27 27) u91 91)⟩,⟨⟨(R Z749 u16 16),(R (R Z5592 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u104 Z1984 104),(R (R (R Z7357 u16 16) u28 28) u116 116),(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R u109 Z3145 109),(R (R Z4493 u27 27) u91 91)⟩⟩,⟨⟨⟨Z165,Z4935,Z165,Z165⟩,⟨(R u87 Z1071 87),Z5777,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2272 107),Z3500⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1453,(R (R Z6574 u30 30) u94 94),Z1453,Z1453⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R Z533 u27 27),Z5302,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1774,(R (R Z6929 u16 16) u119 119),Z1774,Z1774⟩,Z2952,(R (R (R Z4143 u27 27) u78 78) u91 91)⟩,⟨⟨Z820,Z5631,Z820,Z820⟩,⟨(R u120 (R u104 Z2087 104) 120),(R (R Z7402 u30 30) u94 94),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R Z3234 u64 64),Z4570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25889 ok25889)
