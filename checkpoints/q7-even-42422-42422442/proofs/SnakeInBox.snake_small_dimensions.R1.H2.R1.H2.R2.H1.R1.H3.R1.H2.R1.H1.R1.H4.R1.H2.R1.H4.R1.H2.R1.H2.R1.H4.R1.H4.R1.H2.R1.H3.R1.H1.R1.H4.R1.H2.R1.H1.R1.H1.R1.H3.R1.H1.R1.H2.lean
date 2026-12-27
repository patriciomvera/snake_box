import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30045 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 1153052358302613552) (lf 57349)) (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 12482871354) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 828759098391920660) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370119) (lf 878288798419763216) (lf 8707800055974254477374) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 837753098675372056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 123159530176596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 127555295051826) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456905) (lf 107213927415852) (lf 11879456905) (lf 11879456905)) (node (lf 102816619585683) (lf 8265042151815214858270) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 127555697705043) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 7010555471708161441828) (lf 16846332147) (lf 16846332147))) (node (node (lf 1532059) (lf 1008922875703066708) (lf 1532059) (lf 1532059)) (node (lf 103916399583387) (lf 7822239236948668891180) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810587) (lf 1153025967338799112) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 140753864278054) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3391835) (lf 140753864376370) (lf 1335443)) (node (lf 128104447385737) (lf 8855364976076177129488) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 8265042170506912530496) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 97867541135396) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171595) (lf 774708756306296856) (lf 8781695128555888640080) (lf 1171595)) (node (lf 16040419471) (lf 83570937397272) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 140752454844436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 114361826410556) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893637) (lf 864793393975787578) (lf 1677893637) (lf 1677893637)) (node (lf 169328817504276) (lf 131951999451166) (lf 169328817504276) (lf 169328817504276)) (node (lf 974919) (lf 97865662087176) (lf 974919) (lf 974919)) (node (lf 7986798647) (lf 134152767963172) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613777399822) (lf 5829855753602429288464) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532541) (lf 8265096202707324796972) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 12349194254) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 8560136020396645777450) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1613957) (lf 3211625) (lf 134154378739792) (lf 1613957)) (node (lf 15772000427) (lf 7822131139562495524888) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 927851479636213832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 114360350015526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 107212585238552) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 6715371534432717832222) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 14966980688) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 927847081589604387) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841239) (lf 837761897721184296) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002143725928598) (lf 7231862342004387381256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 208915397443676) (lf 8707908128071660404772) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 3020234789) (lf 6862900443329807499280) (lf 3020234789) (lf 3020234789)) (node (lf 106115691405471) (lf 102266795671606) (lf 106115691405471) (lf 106115691405471)) (node (lf 9445746397716005191888) (lf 8560054940210190172174) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522869) (lf 1153019372953288752) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 8560172059089269456956) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 774702703892070424) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769540) (lf 13825065036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 17181261866) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 837761900606865448) (lf 13892706439) (lf 13892706439)) (node (lf 16174686377) (lf 8264961087021922041886) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 1004406082002976804) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347153) (lf 6936723459416915230756) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094446217) (lf 109964249989192) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495894168) (lf 927833887450169384) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272217) (lf 7674638242969750470664) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 855785095410728998) (lf 3293443) (lf 3293443))) (node (node (lf 11342766215) (lf 774698305845559312) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421873) (lf 1008906380142968886) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 91269397528596) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 8560145030894435418160) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 134152768077874) (lf 1106053)) (node (lf 128104447402149) (lf 900799095412162576) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412161093) (lf 8855392020763685584954) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 846777894948012052) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 878307490117713936) (lf 1153049060707205182) (lf 92919001391241)) (node (lf 16040468651) (lf 8855274908481676066840) (lf 16040468651) (lf 16040468651)) (node (lf 12249124504285802504260) (lf 1080987063925211232) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057873069) (lf 17181327410) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936845489248256136) (lf 13087637548) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 837769598262853778) (lf 1008893184392658974) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771093) (lf 1062977062656868435) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 8781442902787499622436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 14228676692) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 8855274919476792344620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 8560081977201117233194) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1044938479991849020) (lf 1409359877)) (node (lf 128105521160329) (lf 8855446040869469945872) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486430125394151096454) (lf 1008911876090331200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 107763145932836) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 878304192119652376) (lf 1153051260938453072) (lf 11476787339)) (node (lf 16040583311) (lf 927825094175735832) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 14966636582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 16376102972) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 954870335869190202) (lf 10268876947) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 6863008542915004121128) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777875) (lf 107761266884616) (lf 1777875) (lf 1777875)) (node (lf 1693419988264484952) (lf 8560136017098110894116) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 999903581552459926) (lf 6862873421732043227152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559227) (lf 1008900882584829996) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 127552879132686) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 8707718980185845383210) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3342701) (lf 134155989352552) (lf 1105927)) (node (lf 8633913990596238000266) (lf 86871619387416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035271) (lf 8855365006862502707272) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 17181229094) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365067) (lf 878307491057238046) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 756691603917439006) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750395921) (lf 15839518828) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 17181573200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 1080971125838446656) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 7600923341861002149928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1153011673687425032) (lf 8120901717) (lf 8120901717)) (node (lf 1711434935858593852) (lf 1099008062457217060) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 774711505958748292) (lf 8264852992934283558928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819325111) (lf 7822320307239519846454) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564909264) (lf 1098975075631497230) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506487) (lf 1044936280431722544) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 8781587031169715273788) (lf 40133852209159)) (node (lf 130303739125925) (lf 8855211858086892765208) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 15033172044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 104465416306736) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 954855490918711336) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766697) (lf 837756397210255390) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353681) (lf 950356289538883622) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314353) (lf 8781397866791225835556) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972861642219094152) (lf 13423370312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 7822347321140702724136) (lf 34638710399019) (lf 34638710399019)) (node (lf 761939) (lf 846777894142705672) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 7010609516003201613862) (lf 3547567) (lf 3547567))) (node (node (lf 15503646887) (lf 6863008529720864587792) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744817) (lf 864793388137316410) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 12349243412) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 7674728336952530599984) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1098981675117281330) (lf 1597573)) (node (lf 101716168335497) (lf 900799098364952592) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111478853765) (lf 1008908579166224442) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1098981673104015380) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6198790635083801870468) (lf 1080953530431176720) (lf 140753864474686) (lf 6198790635083801870468)) (node (lf 12819243151) (lf 8265006119719660945432) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 1004392885984198664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 13960151120) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 900827140072210486) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 113260301500446) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406036) (lf 6124958618387998687240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 6936777502612443775012) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1548437) (lf 15033720928) (lf 1548437) (lf 1548437)) (node (lf 9224227823600260169882) (lf 8855337969871575646252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 1153051256106614792) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 6936777505910978658346) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 140750106329148) (lf 4630683653)) (node (lf 8560118009301034123400) (lf 131951059927056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874309) (lf 8265069192104676802624) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 130852890460196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 107212584878104) (lf 1153051262549065832) (lf 1187979)) (node (lf 1071961176731369614) (lf 954846691940007960) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843434573) (lf 14966718512) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 127556100358206) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 12483584058) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 8264961092519480180776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 130851011411976) (lf 1777815) (lf 1777815)) (node (lf 206716307046488) (lf 1153024869706203172) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 303139) (lf 7822104113566684741648) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 11543707692) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 6272631653468280750094) (lf 1826975) (lf 1826975)) (node (lf 3244331) (lf 8707908131370195288106) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 140753327554668) (lf 9597689991)) (node (lf 59926672416811) (lf 7600815246673852039192) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (node (lf 8855486620552901755048) (lf 103365502009386) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956871) (lf 1008893184392585246) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333661712) (lf 8855193846986918133790) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62127843385361) (lf 2097375) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 17181769832) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1261021641035644936) (lf 12886237248) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719529) (lf 864783495485456424) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 8707610875103090622472) (lf 6510288921) (lf 6510288921)) (node (lf 17248944320) (lf 828759099599880230) (lf 17248944320) (lf 17248944320))) (node (node (lf 1026915284114751620) (lf 7084306408210998558736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 864796144299327646) (lf 1008906378532192310) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925349) (lf 1153024868229808142) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 7010609521500759752752) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 8781695117560772362300) (lf 40134926016521)) (node (lf 11879686309) (lf 7379517368183718068248) (lf 11879686309) (lf 11879686309)) (node (lf 7181279307) (lf 8855392031758801862734) (lf 7181279307) (lf 7181279307)) (node (lf 16846250155) (lf 129754184122416) (lf 16846250155) (lf 16846250155))) (node (node (lf 1225005488064806920) (lf 11275624488) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 106114751733905) (lf 837756400163045406) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 1004399485335765034) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014896) (lf 6936741473815424745508) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878684850651272) (lf 131954482479180) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94905178124558541550665770) (lf 8265096200508301541416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007691) (lf 140749837500424) (lf 1007691) (lf 1007691)) (node (lf 3293455) (lf 1153024869840420902) (lf 3293455) (lf 3293455))) (node (node (lf 26940786663461) (lf 7822257235954015617040) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197695665) (lf 900822185156345914) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315726437) (lf 114359142055956) (lf 7315726437) (lf 7315726437)) (node (lf 3408201) (lf 8781587024572645507120) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1153025970157371442) (lf 1597575)) (node (lf 97318121808009) (lf 1080943082922934288) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276495052932) (lf 12483231802) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927719) (lf 140753864130580) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 9664225296) (lf 1099008064604700740) (lf 7379454317793767399556)) (node (lf 11476983951) (lf 8855337958876459368472) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 1044957718224109576) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1999032) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 8855446048566051340318) (lf 4093943829) (lf 4093943829)) (node (lf 729111) (lf 90169080578056) (lf 729111) (lf 729111)) (node (lf 8121147507) (lf 855785095276511268) (lf 8121147507) (lf 8121147507))) (node (node (lf 120958896783508) (lf 983075) (lf 120958896783508) (lf 120958896783508)) (node (lf 4094124077) (lf 1080958476085723180) (lf 4094124077) (lf 4094124077)) (node (lf 794717) (lf 91268994875406) (lf 794717) (lf 794717)) (node (lf 3522847) (lf 1062950678538584106) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3228003) (lf 1044942878038360132) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 6715326495137909162008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877828) (lf 1008911877701107776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 96768163708966) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11611021445) (lf 1080971123154092056) (lf 140753864851564) (lf 11611021445)) (node (lf 35737416605737) (lf 123155503644696) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523123217) (lf 1827000) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 127556503011396) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691192343) (lf 900825483422752832) (lf 3691192343) (lf 3691192343)) (node (lf 135802505339063) (lf 837761894768394280) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826967) (lf 6272631650169745866760) (lf 1826967) (lf 1826967)) (node (lf 1007675) (lf 8560172045895129923620) (lf 1007675) (lf 1007675))) (node (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 7822257256844736544822) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348696) (lf 8707601871202370748430) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178801) (lf 1153051258388316202) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134610055) (lf 3506545) (lf 8707718990081450033212) (lf 10134610055)) (node (lf 33538393350181) (lf 92369177608216) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668971721) (lf 131954818023496) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 127554758180906) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 10940039198) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 774706002426953758) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 1004399484933111844) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191877809) (lf 17181818990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261056275853262856) (lf 927851487487967304) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864792845495894168) (lf 7822320299542938452008) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272277) (lf 8707628889501600137224) (lf 15101272277) (lf 15101272277)) (node (lf 141303352131776) (lf 8560081975002093977638) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10847144904496058220550) (lf 8855193839290336739344) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441187619047702576) (lf 8265096208204882935862) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 8707908115977032499214) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 8707709976285125509168) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79791760605869319544422404) (lf 3473789) (lf 1099008064067829820) (lf 79791760605869319544422404)) (node (lf 15906250925) (lf 8855256894083166552088) (lf 15906250925) (lf 15906250925)) (node (lf 1053955576127045770) (lf 131955220676686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742797) (lf 12349489202) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456911) (lf 927836092177694764) (lf 11879456911) (lf 11879456911)) (node (lf 8855301943827363070096) (lf 7600923336363444011038) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1745107) (lf 950367285326413872) (lf 1745107) (lf 1745107)) (node (lf 9445818463007429755056) (lf 1098971778572959780) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3959676955) (lf 622659) (lf 3959676955) (lf 3959676955)) (node (lf 138001528627387) (lf 1008898683561574440) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827037) (lf 8560136001704948105224) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 8707908129171172032550) (lf 3440913) (lf 3440913))) (node (node (lf 57727649128487) (lf 102264245534736) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151792) (lf 954865381221695546) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 17181081620) (lf 7315693605) (lf 7315693605)) (node (lf 3391821) (lf 1153049059767681072) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 140753864359984) (lf 90117)) (node (lf 57727649128457) (lf 8855301925681393827856) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 7822347331036307374138) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1098975076034150420) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111943) (lf 878301992559493136) (lf 1153035866567475262) (lf 110512261111943)) (node (lf 11879669927) (lf 7600896311467144855576) (lf 11879669927) (lf 11879669927)) (node (lf 12249052440094493458500) (lf 1080980466855444564) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315693613) (lf 129754318340146) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940553) (lf 11543085091) (lf 14026940553) (lf 14026940553)) (node (lf 133603213631667) (lf 8855337962174994251806) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731908) (lf 127557510299752) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16443662515) (lf 7674638258362913259556) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 1008922877850550356) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393259) (lf 100067101294636) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056415) (lf 1098986070345285640) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 828759099868315690) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3490139) (lf 855787295641944124) (lf 1597587)) (node (lf 101716705222793) (lf 113259361976336) (lf 101716705222793) (lf 101716705222793)) (node (lf 13490512007) (lf 8855337980866691924032) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 12349374500) (lf 15638257831) (lf 15638257831))) (node (node (lf 1269899) (lf 878296495538143256) (lf 1153049061915164752) (lf 1269899)) (node (lf 12819161231) (lf 10201169944) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 14161313828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 127555966140476) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704458261) (lf 900827140340645946) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 10604183582) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 12349145096) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 140749837729828) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777367054) (lf 6198790635077291409424) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 8855392013067104190508) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 103363622961166) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 8707709972986590625834) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 140751448506448) (lf 11074183301)) (node (lf 129205167038635) (lf 8264852997332330070040) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614661) (lf 1008916274136842312) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 127554489745446) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 10939990040) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695672337) (lf 6862945487022662680606) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 15570985064) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 129756331606096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 954868685058244672) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322675) (lf 102265856147496) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 8560027915313891016712) (lf 1777753) (lf 1777753)) (node (lf 208915397443644) (lf 8781695104366632828964) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 88255274378863047984037892) (lf 7084261372214724771856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 864791189114060854) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764496) (lf 8707628892800135020558) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 846777896827060272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 8707746011679214305340) (lf 7305658333200028598407)) (node (lf 11879686315) (lf 7600833261072361553944) (lf 11879686315) (lf 11879686315)) (node (lf 7969930299079227113608) (lf 116556286296140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 97868346441776) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892837519) (lf 900812295390167080) (lf 13892837519) (lf 13892837519)) (node (lf 12953460881) (lf 819742001653530654) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 1044957720103157796) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 7674593222366639472676) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119309428007061) (lf 13422362659) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 1008898681950797864) (lf 105565532782744) (lf 105565532782744)) (node (lf 14564270233) (lf 8560081958509419560968) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 936849888703545382) (lf 3326211) (lf 3326211))) (node (node (lf 100616656707719) (lf 8855211853688846254096) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744829) (lf 123157516910646) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925315) (lf 93468420816916) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 8707718983484380266544) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 140749837844530) (lf 1138821)) (node (lf 101716705222823) (lf 7600959357463881646096) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 954865383637680186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1062950677062189076) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 8781713133058793504830) (lf 110511187435657)) (node (lf 12819243175) (lf 837753101628162072) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 12617973820) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 837769597188259894) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322978) (lf 1080950779504328734) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 140753327775852) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 1098975077107892260) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 102266124582956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 8781695088973470040072) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 8707655929791062081578) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 1062952878501363772) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 1008885489422041104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646665) (lf 1080969471202000960) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 114360215797796) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 864780748853870616) (lf 140753864622160) (lf 13624270987)) (node (lf 855780697633505422) (lf 113259898847256) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 14161362986) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796814) (lf 17181409340) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 1008913531397734458) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 7084369471799921393704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827033) (lf 114358336749576) (lf 1827033) (lf 1827033)) (node (lf 206716307161192) (lf 8707709969688055742500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 999903581552459918) (lf 7379382255796850196496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685107373) (lf 123156845821996) (lf 12685107373) (lf 12685107373)) (node (lf 778271) (lf 129751902421006) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 1153025969620500522) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3162479) (lf 140753059119208) (lf 1006706695)) (node (lf 1417261) (lf 6862945483724127797272) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 113263120072776) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789159081) (lf 96768432144426) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956875) (lf 900827138461597726) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 7600815249972386922526) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418129) (lf 1999059) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363565) (lf 129757942218856) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282224791) (lf 105564055994432) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 7822284270745919422504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 6494001586253917896712) (lf 5973385241) (lf 5973385241)) (node (lf 208914457788476) (lf 1153051257985663012) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1026915284316102818) (lf 711647914015047696) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 105015911309471) (lf 8855337975369133785142) (lf 105015911309471) (lf 105015911309471)) (node (lf 876647) (lf 1044936278150021134) (lf 876647) (lf 876647)) (node (lf 3359035) (lf 1062950678941237296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 1098992670904811580) (lf 13745036271621)) (node (lf 12684992683) (lf 774702706844860440) (lf 12684992683) (lf 12684992683)) (node (lf 8560262142083443753096) (lf 131949449314380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 107763951239216) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 954870334661230632) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833321) (lf 7822257243650597011486) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008921229322158224) (lf 1004399485067329574) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132506789224625) (lf 1153012775078117412) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850667668) (lf 113262784528460) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 33539064487979) (lf 8265069178910537269288) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 855785093397463048) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 7231970444888118886438) (lf 3211529) (lf 3211529))) (node (node (lf 15503515783) (lf 819734305072136208) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 7600923351756606799930) (lf 106115557171377) (lf 106115557171377)) (node (lf 1597603) (lf 103364025614356) (lf 1597603) (lf 1597603)) (node (lf 3293509) (lf 8560172052492199690288) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1153024870645727282) (lf 1138823)) (node (lf 128105521160359) (lf 109960827043856) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276696404162) (lf 123157785346106) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1892455) (lf 1153025968144105492) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 1080971122617221136) (lf 1098992671441682500) (lf 7379382255801213173892)) (node (lf 16040583345) (lf 864774699392434200) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 1004393985495842824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302050988) (lf 15570763880) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12013723795) (lf 107214598144054) (lf 12013723795) (lf 12013723795)) (node (lf 4094058533) (lf 8265096195010743402526) (lf 4094058533) (lf 4094058533)) (node (lf 9003002017000365523092) (lf 6936615357632695353352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706416615636) (lf 1098976176619536420) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1810581) (lf 15033983072) (lf 1810581) (lf 1810581)) (node (lf 1548349) (lf 900814491527741484) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 140753864032264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 8707664936990316838954) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 936853188446388286) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 9664659472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535120437257) (lf 927847084408291392) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 16375906340) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11611021451) (lf 954870333587488792) (lf 1153052362060709992) (lf 11611021451)) (node (lf 1071961176731336846) (lf 116558433779736) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523155985) (lf 14161428530) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 16376119358) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408773) (lf 12482797626) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 819747499211669544) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 16375676936) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 8707718976887310499876) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 8264825971336519286800) (lf 319523) (lf 319523)) (node (lf 35738356244535) (lf 7379535399074901999670) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 828752500919402510) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8781695107665167712298) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 17181868216) (lf 10134560903)) (node (lf 33538124898341) (lf 7822176175558769311768) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 8855446071655795523656) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 104465013653546) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431687) (lf 1008913529518686238) (lf 113809185431687) (lf 113809185431687)) (node (lf 91882494649641645356941328) (lf 756691606870229022) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192721) (lf 1004393987374891044) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 130857722298476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573011789929414664) (lf 12885450816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 105564391079976) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901705) (lf 8781397851398063046664) (lf 8120901705) (lf 8120901705)) (node (lf 17248813248) (lf 6936768496512700645414) (lf 17248813248) (lf 17248813248))) (node (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 12214435894) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8707718964792682594318) (lf 1990885) (lf 1990885)) (node (lf 3522875) (lf 7231970450385677025328) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 1099005865044541500) (lf 40134926082057)) (node (lf 130304007577765) (lf 819738700165857304) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 116562057658446) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 130853695766576) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250851336) (lf 878301994438541356) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 132504104607913) (lf 102265185058846) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898621072) (lf 1004406082405629994) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8892402629997261095088) (lf 7674611236765148987428) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1269787) (lf 13087211596) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8855392010868080934952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 7010609499510527197192) (lf 614427) (lf 614427)) (node (lf 3326223) (lf 8707718977986822127654) (lf 3326223) (lf 3326223))) (node (node (lf 22542605918217) (lf 8264979093723850162192) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305118384) (lf 7822320309438543102010) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 129752305074196) (lf 7047258181) (lf 7047258181)) (node (lf 3424585) (lf 1153035865627951152) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1153035865762168882) (lf 1204363)) (node (lf 128104984289445) (lf 79172890886160) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 900825483691229248) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 91270471270436) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 13087408144) (lf 1153051260133146692) (lf 1138699)) (node (lf 16040419495) (lf 900803496411463704) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 140752454746120) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648379043718709350) (lf 2097336) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 1677893651) (lf 1080971125167358006) (lf 1677893651) (lf 1677893651)) (node (lf 169328817618980) (lf 1008893186003435550) (lf 169328817618980) (lf 169328817618980)) (node (lf 680007) (lf 91268592222216) (lf 680007) (lf 680007)) (node (lf 8121147495) (lf 936849888569327652) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 1335416) (lf 1302559) (lf 1302559)) (node (lf 499771) (lf 94566053675052) (lf 499771) (lf 499771)) (node (lf 6241820749) (lf 93468018163726) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 134152768012330) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 134153573433412) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 6862900447727854010392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135164195684672269221896) (lf 123158187999296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 97867675353126) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1417361) (lf 83570937061400) (lf 140753864867950) (lf 1417361)) (node (lf 26941055115281) (lf 1080947481506611224) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192783) (lf 14161510460) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 129755526299716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 7822257249148155150376) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 1153029267752779812) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 6198817656675055681552) (lf 1400995) (lf 1400995)) (node (lf 1432179320012849182) (lf 8264979114614571089974) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1585320401457348688) (lf 1153011674090078222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211569) (lf 828760199782613040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3359091) (lf 1098982775300014140) (lf 11208351879)) (node (lf 59926672416805) (lf 6715389545532692463640) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 13422755912) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 129753781469226) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 13087522846) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 8855211861385427648542) (lf 16174686381) (lf 16174686381)) (node (lf 114912858284177) (lf 116010826104868) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347177) (lf 2097396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1261056275853246472) (lf 1008916280780783688) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105565532897448) (lf 8265042157312772997160) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368585) (lf 1153014972222357512) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 8707655927592038826022) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 756683910288834576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028272) (lf 8855392018564662329398) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 1153049057485979662) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 8781496952580097933360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 84122371432583) (lf 3506557) (lf 1153051259596275772) (lf 84122371432583)) (node (lf 12684992677) (lf 819738703118647320) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 13825409102) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 103366038880306) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 954870334929666092) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 1071972721602969648) (lf 1728707) (lf 1728707)) (node (lf 1990771) (lf 1153014974101405732) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 1597516) (lf 1302683) (lf 1302683)) (node (lf 103916399648939) (lf 123156577386536) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 8707709954294892953608) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 8781695105466144456742) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241161) (lf 7379562399781945344016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231119024) (lf 1008908577555447866) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778560549) (lf 828752501322055700) (lf 6778560549) (lf 6778560549)) (node (lf 3440973) (lf 8781713125362212110384) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 846777896961278002) (lf 90119)) (node (lf 97318121824421) (lf 864770301345923088) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663171) (lf 113262180548666) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 828760197903564820) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432581) (lf 837759150552727568) (lf 8707908142365311565886) (lf 84122371432581)) (node (lf 12819243179) (lf 7822257240352062128152) (lf 12819243179) (lf 12819243179)) (node (lf 12249124497688531386436) (lf 131955623329876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 130853829984306) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 11544059948) (lf 14027202705) (lf 14027202705)) (node (lf 133602945163411) (lf 109961766567966) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 16376291512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 8560081973902582349860) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 116559172272212) (lf 10671579275) (lf 10671579275)) (node (lf 138001260109995) (lf 7379535393577343860780) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 8560226073697495678984) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 6936768498711723900970) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 882808893406216252) (lf 7158066364012550996100)) (node (lf 128105521225897) (lf 8855391997673941401616) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503843527) (lf 109964048269376) (lf 15503843527) (lf 15503843527)) (node (lf 16577847527) (lf 103365099356196) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 878301993096364056) (lf 8781713142954398154832) (lf 1400971)) (node (lf 16040583335) (lf 7822347312344609701912) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 14966620196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 129754989428796) (lf 16175194319) (lf 16175194319))) (node (node (lf 5704425477) (lf 107214866579514) (lf 5704425477) (lf 5704425477)) (node (lf 34638307680295) (lf 774711502937882664) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 103363220307976) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 7010609514903689986084) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572064459407374) (lf 6346364587667236257808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499757) (lf 116559775957036) (lf 499757) (lf 499757)) (node (lf 1810645) (lf 104463134605326) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 1098981674580410410) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 1062977067757174888) (lf 13221666949)) (node (lf 12550758539) (lf 8855148807692109463576) (lf 12550758539) (lf 12550758539)) (node (lf 128106595147973) (lf 1080973869248512072) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 129753513033766) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43432789794827) (lf 13087473688) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416572945) (lf 7084306415907579953182) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388905489) (lf 15571083368) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510795824) (lf 130855843250256) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 135801968418983) (lf 7379562412976084877352) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 8707601867903835865096) (lf 6510288981) (lf 6510288981)) (node (lf 208915397312572) (lf 1099005863433928740) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 95119098552453) (lf 7379409277394614468624) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691372703) (lf 105565330604086) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942040) (lf 1153014972625010702) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408183) (lf 855785096081817648) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1153029269363392572) (lf 1122313)) (node (lf 103915460059301) (lf 7822194189957278826520) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560226109437932765320) (lf 14227767372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 12349472816) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 900827139132686376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174817457) (lf 100066161770526) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 140751649669156) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057660081) (lf 8560036937906308562980) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428007049) (lf 13423108168) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 1080956277062467624) (lf 1531963) (lf 1531963)) (node (lf 1008925627771322520) (lf 8707655911099364409352) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3350935) (lf 1044936279760633894) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 774698308798349328) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691389105) (lf 131953610063926) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 96766955749396) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 8781505959779352690736) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 7010609522600271380530) (lf 1204357)) (node (lf 97318121824393) (lf 8265042144118633463824) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 116560715481146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 134152767832084) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 107212048007184) (lf 1153051259730493502) (lf 110512261177481)) (node (lf 11879637135) (lf 102264782405656) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 15033368672) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051044) (lf 12752191550) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177395601554) (lf 10603823134) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406084) (lf 78074452492296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443654372) (lf 1153018272636338212) (lf 16443654372) (lf 16443654372))) (node (node (lf 1269909) (lf 123156242038880) (lf 1269909) (lf 1269909)) (node (lf 9224227824150619963546) (lf 105564659515436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 1153049057083326472) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 1098975077510545450) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 1071960077756121148) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 123154966773776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120453701) (lf 105561169952832) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 127554355527716) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 878307490654584856) (lf 8781713156148537688168) (lf 11476885643)) (node (lf 1071961176731369638) (lf 8265096191712208519192) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 14966669354) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 107764890763326) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 102265521111098) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503480342) (lf 819747496258879528) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777863) (lf 127552476479496) (lf 1777863) (lf 1777863)) (node (lf 206716307161176) (lf 8781496945983028166692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 999903581552427150) (lf 684626313297985552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559213) (lf 1080958476622889004) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 16375726094) (lf 1843423) (lf 1843423)) (node (lf 3162411) (lf 8560226092389193351210) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3244399) (lf 1071986466035187820) (lf 2617319431)) (node (lf 26941055131685) (lf 7379454317788934766616) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 8265096218100487585864) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 97867943788586) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113809185431691) (lf 107212987531294) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333661736) (lf 7822176178857304195102) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192777) (lf 1999071) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 130857453863016) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 107215269593152) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 8265006128515753967656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 6936723444023752441864) (lf 6510288969) (lf 6510288969)) (node (lf 141303419248833) (lf 140753864261668) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8412490009117514285188) (lf 86871082516496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 109963377180726) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 7674692289463813898254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 134152768061488) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 1153035866433257532) (lf 22541666230281)) (node (lf 15906218155) (lf 94568200896536) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 16107044940) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 114361021104176) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 1008913530189774888) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766673) (lf 8264979101420431556638) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360086160) (lf 1044957720237375526) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419117745) (lf 6494019616045590200356) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7969822186296669536392) (lf 116561319460940) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638576115755) (lf 8855364989270316662824) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 1044936277747367944) (lf 1007709) (lf 1007709)) (node (lf 3293449) (lf 8560136018197622521894) (lf 3293449) (lf 3293449))) (node (node (lf 8486322021408760414342) (lf 100065222246416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197728441) (lf 7822284280641524072506) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 104463537258516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 8560226095687728234544) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 8707718984583891894322) (lf 1204359)) (node (lf 128104447402121) (lf 927820693310636048) (lf 128104447402121) (lf 128104447402121)) (node (lf 954873085387358340) (lf 1080966173204283450) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449944167) (lf 1098986071150592020) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 107212048367632) (lf 1153035866970128452) (lf 7379454313395251101828)) (node (lf 16040468623) (lf 105563317338136) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644899552838074382) (lf 950356287525617672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307833233580) (lf 15839199340) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013756563) (lf 954870335600754742) (lf 12013756563) (lf 12013756563)) (node (lf 4094058517) (lf 954849990474891294) (lf 4094058517) (lf 4094058517)) (node (lf 729159) (lf 8559928836122088685576) (lf 729159) (lf 729159)) (node (lf 16443539668) (lf 1153019372147982372) (lf 16443539668) (lf 16443539668))) (node (node (lf 14832607381) (lf 16107462768) (lf 14832607381) (lf 14832607381)) (node (lf 4362575931) (lf 109962706092076) (lf 4362575931) (lf 4362575931)) (node (lf 6510321749) (lf 81373390077966) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 1153019372550635562) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122437) (lf 3162467) (lf 1062953978012991550) (lf 1122437)) (node (lf 1400875) (lf 6198817661073102192664) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 17181212708) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1417355) (lf 1008895936929988632) (lf 140753864818792) (lf 1417355)) (node (lf 1071961176328683662) (lf 8855446045267516456984) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53331750412361) (lf 14966734898) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913489) (lf 17181425726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954846693886673028) (lf 13087752250) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669491) (lf 100066832859176) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728663) (lf 17180983304) (lf 1728663) (lf 1728663)) (node (lf 1007731) (lf 1153025969217847332) (lf 1007731) (lf 1007731))) (node (node (lf 352291) (lf 8855121781696298680336) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 837769591349788726) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 6936714440123032567822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326251) (lf 1153049059365027882) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 7231979464182001549372) (lf 11208302727)) (node (lf 59926403964965) (lf 8264898033328603856920) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 123158724870216) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 107763548586026) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10671497359) (lf 1080971123556745246) (lf 10671497359) (lf 10671497359)) (node (lf 11879686313) (lf 92369580261406) (lf 11879686313) (lf 11879686313)) (node (lf 101553901283135817486237712) (lf 1004396186398179364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 16376496236) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1261056275853262868) (lf 13087801408) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717107875993) (lf 900812289551695912) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973286937) (lf 6494019600652427411464) (lf 5973286937) (lf 5973286937)) (node (lf 141303352131776) (lf 7231916401692590342182) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10846928731713944436742) (lf 756683907336044560) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356260913) (lf 8855364996966898057270) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 1153025967741452302) (lf 1876163) (lf 1876163)) (node (lf 3244351) (lf 7674692308155511570480) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 1153049060572987452) (lf 79791760533807327459983364)) (node (lf 12685025453) (lf 7822239225953552613400) (lf 12685025453) (lf 12685025453)) (node (lf 15772278987) (lf 8855446074954330406990) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 16376004656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331250702) (lf 878304193461829676) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 132503030800529) (lf 7379562407478526738462) (lf 132503030800529) (lf 132503030800529)) (node (lf 696403) (lf 950362887279837232) (lf 696403) (lf 696403)) (node (lf 9445818464107209818288) (lf 8560054952304818077732) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2080595987) (lf 622627) (lf 2080595987) (lf 2080595987)) (node (lf 94905178115550791936065562) (lf 116559507521576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1007643) (lf 7231970428395444469768) (lf 1007643) (lf 1007643)) (node (lf 3375377) (lf 1153025969352065062) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241189) (lf 8855274904083629555728) (lf 57727112241189) (lf 57727112241189)) (node (lf 9445602264933595545776) (lf 900822188109135930) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258149) (lf 130851816718356) (lf 7047258149) (lf 7047258149)) (node (lf 3457353) (lf 8707908134668730171440) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 1099005864373452850) (lf 1335435)) (node (lf 101716168319113) (lf 9664299024) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 7600959383852160712768) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 93469494558756) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 878288798956634136) (lf 140753864523844) (lf 2885804043)) (node (lf 12819193999) (lf 109961363914776) (lf 12819193999) (lf 12819193999)) (node (lf 113813078204559) (lf 14161182740) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666995278) (lf 104466221613116) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46730922074131) (lf 12215148598) (lf 46730922074131) (lf 46730922074131)) (node (lf 169328817618964) (lf 123155906297886) (lf 169328817618964) (lf 169328817618964)) (node (lf 974931) (lf 93467615510536) (lf 974931) (lf 974931)) (node (lf 8121147447) (lf 1044936279626416164) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960965571011592206) (lf 983107) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094124077) (lf 11543347244) (lf 4094124077) (lf 4094124077)) (node (lf 761941) (lf 96766553096206) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 140749837778986) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3342691) (lf 1044949475108126800) (lf 1220741)) (node (lf 12550774955) (lf 7084261376612771282968) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527523827993837576) (lf 131954281152576) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500509225) (lf 12349390886) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1417349) (lf 89620399194136) (lf 1417349) (lf 1417349)) (node (lf 62125695672361) (lf 131951596797976) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412305) (lf 14966816828) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 16376168516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 105564055633984) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 8264979106917989695528) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 828752500516749320) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 8560226089090658467876) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 6346391609265000529936) (lf 1466531) (lf 1466531)) (node (lf 106115691405495) (lf 8855274924974350483510) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 8560036925811680657422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 6936777509209513541680) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 1153025970828460092) (lf 13355835527)) (node (lf 59927477755949) (lf 6862963498122637312024) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035209) (lf 1008919572671742028) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742795) (lf 130853293113386) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 878301994170105896) (lf 13892706443) (lf 13892706443)) (node (lf 12953460905) (lf 94568603549726) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353743) (lf 122607895871524) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 6494001601647080685604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84122774184073) (lf 1080973872671359048) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532897432) (lf 900812292504485928) (lf 105565532897432) (lf 105565532897432)) (node (lf 14564368537) (lf 6936768480020026228744) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 1153018272770555942) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 92368640737296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223011888) (lf 954863184614424630) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892547) (lf 1153051256509267982) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 1098981674983063600) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 3539325) (lf 1153052359107919932) (lf 92918464454791)) (node (lf 15906218149) (lf 100065759117336) (lf 15906218149) (lf 15906218149)) (node (lf 59928551710789) (lf 8855446078252865290324) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194605) (lf 104465550524466) (lf 7584194605) (lf 7584194605))) (node (node (lf 114908697059465) (lf 1080958479508570156) (lf 114908697059465) (lf 114908697059465)) (node (lf 3959873587) (lf 864777997927317534) (lf 3959873587) (lf 3959873587)) (node (lf 1990867) (lf 134154580000816) (lf 1990867) (lf 1990867)) (node (lf 13651140118578511626290) (lf 828759099465662500) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1269907) (lf 954876381639639118) (lf 1269907) (lf 1269907)) (node (lf 103916399648923) (lf 131952670539816) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810635) (lf 1153024867827154952) (lf 1810635) (lf 1810635)) (node (lf 3490065) (lf 1099005863568146470) (lf 3490065) (lf 3490065))) (node (node (lf 26940786647049) (lf 864770298393133072) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620096901296) (lf 1080966172667117626) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 1098968478964285460) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 1099008063262523440) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 1062950679075455026) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 105562780467216) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 1098976175545794580) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 878304191582781456) (lf 8781695118660283990078) (lf 110511187370117)) (node (lf 11879669903) (lf 8264979098121896673304) (lf 11879669903) (lf 11879669903)) (node (lf 12249124504285802504266) (lf 14228062292) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016382146554406048989228) (lf 16376021042) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114910844559497) (lf 11543273516) (lf 114910844559497) (lf 114910844559497)) (node (lf 133603213598867) (lf 927828389892030494) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544200349672429731860) (lf 140751649865788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846315699) (lf 8707655926492527198244) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660251) (lf 14228414548) (lf 12550660251) (lf 12550660251)) (node (lf 7010609527555859234970) (lf 8264979109117012951084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 1153035862943596552) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 7674638261661448142890) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3375457) (lf 936852088934760508) (lf 1089541)) (node (lf 128104984289417) (lf 116557896908816) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893165191) (lf 927847081589702720) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 104464611000356) (lf 16040911015) (lf 16040911015))) (node (node (lf 1663115) (lf 837759151089598488) (lf 1099008065410007120) (lf 1663115)) (node (lf 16040386703) (lf 8855364980474223640600) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 14161330214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 130854501072956) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981044251920580612) (lf 954865386523361338) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437260579116744491030) (lf 94569274638376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038938879508502) (lf 104462731952136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 135805928259766) (lf 7674692301558441803812) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 999886538786652302) (lf 6715299469142098378768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187757) (lf 8855446056262632734764) (lf 106115557187757) (lf 106115557187757)) (node (lf 794719) (lf 114358739402766) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 1153024870108856362) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 1071984267011932264) (lf 13221798021)) (node (lf 15772115115) (lf 711652312061558808) (lf 15772115115) (lf 15772115115)) (node (lf 110514274869385) (lf 13422395464) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 16375922726) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 774708756708950046) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446953) (lf 7379454321087469649950) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192781) (lf 15839420524) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 16376266832) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159251) (lf 1008913531800387648) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 864783492532666408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 8781388844198808289288) (lf 5973385289) (lf 5973385289)) (node (lf 1711434935858593852) (lf 1153049058962374692) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 125905692598437) (lf 7600770206279531741200) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 900819986133090358) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 6936768483318561112078) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 936849889374634032) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 8560226102284798001212) (lf 13745036271623)) (node (lf 11611234469) (lf 8264916047727113371672) (lf 11611234469) (lf 11611234469)) (node (lf 8560262138234951729288) (lf 1080987063388209228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 103365904662576) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 107213658619944) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 7084387480700872769566) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 140752454975524) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314385) (lf 8707610890496253411364) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 828746454143238280) (lf 13422362691) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638710399027) (lf 11274911784) (lf 34638710399027) (lf 34638710399027)) (node (lf 778333) (lf 1153018270757289992) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 1062950678270148646) (lf 3514795) (lf 3514795))) (node (node (lf 12282290311) (lf 94567664025616) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744825) (lf 12214796342) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 97866467393556) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1098982774494707760) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8707709977384637136946) (lf 1335429)) (node (lf 128104984289447) (lf 8855337954478412857360) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 8855446063959214129210) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 140749837598740) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 1008913528579162128) (lf 1153052359242137662) (lf 110512261243017)) (node (lf 16040468647) (lf 864774696439644184) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 16107110512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152620) (lf 13154844740) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 8265069173412979130398) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 6051171642093026263048) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443654356) (lf 828760198977306660) (lf 16443654356) (lf 16443654356))) (node (node (lf 1548443) (lf 123158389522528) (lf 1548443) (lf 1548443)) (node (lf 9224218816401005428890) (lf 900814488574951468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 1099008060578168840) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 1153018273038991402) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 134153036562492) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 1080943083460100112) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 12885524544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 129753378816036) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 900827138058944536) (lf 1099008067020619880) (lf 13624500363)) (node (lf 1071953479747289230) (lf 8855392002071987912728) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750412365) (lf 14161412144) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 114361960628286) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295441557) (lf 12482723875) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 7822239234749645635624) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 129751499767816) (lf 2023641) (lf 2023641)) (node (lf 1693419988264484952) (lf 1098981674177757220) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 8191210140077751713934) (lf 7600743184681767469072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565801365676) (lf 131952938975276) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827023) (lf 17181032462) (lf 1827023) (lf 1827023)) (node (lf 3195179) (lf 1153035865225297962) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 134156257788012) (lf 2617368583)) (node (lf 33538393350187) (lf 756688305382555672) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013061) (lf 8855392028460266979400) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461608) (lf 12349423658) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365063) (lf 1008893184392323102) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914660876304) (lf 8264898036627138740254) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750363153) (lf 2097363) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 16376463464) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253401) (lf 12885426211) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8855301938875533361192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 8560036922513145774088) (lf 8120967257) (lf 8120967257)) (node (lf 17248944352) (lf 1153014974235623462) (lf 17248944352) (lf 17248944352))) (node (node (lf 1026913085091496068) (lf 6715371526736136437776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12819292319) (lf 954863182198439990) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 8707709957593427836942) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 140749837828144) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 8707908141265799938108) (lf 40133852274697)) (node (lf 103915728511141) (lf 6863008534118911098904) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 983116) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 127555160834096) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 1080971124227833896) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607917) (lf 8855274911780210950174) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670224) (lf 140752454991910) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 828755800930730020) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972878684850667656) (lf 123158389325900) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 94902964506261946789871642) (lf 113260972589096) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761883) (lf 1062950676256882696) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 8707709970787567370278) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 837748700628860944) (lf 1384489) (lf 1384489)) (node (lf 141300197728433) (lf 105565599039546) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (node (lf 3375433) (lf 8707800048277673082928) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1098982774628925490) (lf 1335431)) (node (lf 101716705222821) (lf 1008885487811264528) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 131953878499386) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 1099008061383475220) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 9663963152) (lf 8707908145663846449220) (lf 7379454317793767399558)) (node (lf 12819194023) (lf 7822320290746845429784) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967755) (lf 1004399483054063624) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957302001836) (lf 15973417070) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 116558836432926) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 81372987424776) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 846777896021753892) (lf 2023543) (lf 2023543))) (node (node (lf 1810621) (lf 16107724912) (lf 1810621) (lf 1810621)) (node (lf 4362575931) (lf 1008900880974053420) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 90169483231246) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 846777896424407082) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 134153170780222) (lf 10000343173)) (node (lf 10994736881380184383522) (lf 6346391613663047041048) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 93469628776486) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187973) (lf 1008913529116033048) (lf 1153052362329145452) (lf 1187973)) (node (lf 1450033) (lf 1008889887468552216) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1728696) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 114362363281476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080579607) (lf 900825483422728227) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091751) (lf 7379535391378320605224) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827015) (lf 6125057697579801018376) (lf 1827015) (lf 1827015)) (node (lf 1007723) (lf 7674728330355460833316) (lf 1007723) (lf 1007723))) (node (node (lf 1351843) (lf 684626316250775568) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 7600896327959819272246) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517712) (lf 8560027918612425900046) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1099008062859870250) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8560145037491505184828) (lf 13355786375)) (node (lf 59927477723179) (lf 756688308335345688) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 1080973869785677896) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 114360618450986) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113810124972175) (lf 107212987891742) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 6715389548831227346974) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 950356289404665892) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363505) (lf 17181802604) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330573011789929414664) (lf 109964249628744) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288604825) (lf 7600959370658021179432) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120901657) (lf 6936741458422261956616) (lf 8120901657) (lf 8120901657)) (node (lf 141303352131776) (lf 7674638259462424887334) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10847144912192706764834) (lf 7600815242275805528080) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 175926223028284) (lf 113261912113206) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 1098992667817803790) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8560136023695180660784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 8781713131959281877052) (lf 79791760605864921497911300)) (node (lf 130304812916909) (lf 8264961083723387158552) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 123159127523406) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 17181311024) (lf 1941613) (lf 1941613))) (node (node (lf 9731956873) (lf 107213927055404) (lf 9731956873) (lf 9731956873)) (node (lf 132504104607889) (lf 864777994974527518) (lf 132504104607889) (lf 132504104607889)) (node (lf 942163) (lf 1004406082808283184) (lf 942163) (lf 942163)) (node (lf 9445818464106941382832) (lf 8707628904894762926116) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2080595979) (lf 1335372) (lf 2080595979) (lf 2080595979)) (node (lf 105016045559987) (lf 8855446054063609479208) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608356753915930) (lf 7674692286165279014920) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408145) (lf 8560226090190170095654) (lf 3408145) (lf 3408145))) (node (node (lf 26940786663433) (lf 837748703581650960) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 109963645616186) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 16375775252) (lf 7315693637) (lf 7315693637)) (node (lf 3490121) (lf 8781695110963702595632) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1153051258925187122) (lf 1597579)) (node (lf 128105521160357) (lf 8265069165716397735952) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893181639) (lf 7822320312737077985344) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 96768029491236) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033287691) (lf 878294296514854936) (lf 8707908152260916215888) (lf 5033287691)) (node (lf 16040583339) (lf 1080947480969445400) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717199) (lf 14966489108) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 107764756545596) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5704425491) (lf 13087719478) (lf 5704425491) (lf 5704425491)) (node (lf 169328146415636) (lf 1080950780041494558) (lf 169328146415636) (lf 169328146415636)) (node (lf 679959) (lf 96766150443016) (lf 679959) (lf 679959)) (node (lf 7986896951) (lf 1062950678135930916) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613777399830) (lf 1597560) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 113261241024556) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 97866064740366) (lf 761933) (lf 761933)) (node (lf 3309861) (lf 7674692304856976687146) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1351813) (lf 3178857) (lf 1062963873617641552) (lf 1351813)) (node (lf 11611234443) (lf 7379409281792660979736) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527527676485877768) (lf 12885884992) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820840) (lf 103365233573926) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 94567664795780) (lf 83570937323544) (lf 94567664795780) (lf 94567664795780)) (node (lf 35737416605713) (lf 10201530392) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434513) (lf 14161674320) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722499121) (lf 17181474884) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 107215269232704) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 8855274917277769089064) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 6936714436824497684488) (lf 2023575) (lf 2023575)) (node (lf 138004951548090) (lf 1153035864822644772) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1351717) (lf 6715326490739862650896) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 837769594302578742) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474257) (lf 6936741461720796839950) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424565) (lf 1098976177424842800) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 7674728343549600366652) (lf 11208417415)) (node (lf 59927477723173) (lf 7379472332187444281368) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906121) (lf 1080977167783411788) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 16375955498) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480967) (lf 837761893560287267) (lf 10671480967) (lf 10671480967)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573265) (lf 950362886474530852) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856689) (lf 828753601907441700) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715094462601) (lf 1080973874818842696) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717040758936) (lf 109962437656616) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272265) (lf 7231916385199915925512) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 846777896155971622) (lf 3252619) (lf 3252619))) (node (node (lf 12282306727) (lf 7379472327789397770256) (lf 12282306727) (lf 12282306727)) (node (lf 106115691421881) (lf 116560447045686) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892515) (lf 90169885884436) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 1153024870511509552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 140753864458300) (lf 110510650499207)) (node (lf 15906349229) (lf 7379535382582227583000) (lf 15906349229) (lf 15906349229)) (node (lf 59928820162629) (lf 1008922872817385556) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 114361155321906) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114910844559503) (lf 1080971124496269356) (lf 114910844559503) (lf 114910844559503)) (node (lf 7717969971) (lf 105563719991326) (lf 7717969971) (lf 7717969971)) (node (lf 1728659) (lf 140752455090226) (lf 1728659) (lf 1728659)) (node (lf 16577896691) (lf 6936768495413189017636) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 13826023502) (lf 1269899) (lf 1269899)) (node (lf 138001394393267) (lf 11275272232) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056413) (lf 8707718961494147710984) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 1153051258119880742) (lf 3522833) (lf 3522833))) (node (node (lf 57727649128485) (lf 7600923328666862616592) (lf 57727649128485) (lf 57727649128485)) (node (lf 565315) (lf 102262635069498) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1153014973027663892) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 1153051258790969392) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p30045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487628c921b8a4a1cb290cc8650a4a218c3965217811643b290ac5ad0e9a47da909d0e910c14846042807b004946162d3854f0b32461288fc4f9223d483e0aa917321a14836417883110d21f3638e872c8f8b0ca41b987c510ea1f32905c4f50812140a904c035017d481e27a85490b3a141a8a2d14506511f0e43f87c2a40b204443a920390c21cb28dfc5a302f616c409f8561219a43f42e283e307ce46fc0cc51ad8b4a46b28c6c4f50b2a46328e7c72d228b45143e1481b90fe206c29351a5876e46948e7485d89f22172900c5ad09c6157c2e051a58f1e0e5c8d251ff8626388a8c7c595231d1f863f187e0a3fb1f643c183d702aa0e4c8d7480790ae201a8fdc06f02b147e638e90d2a3ef13a42e351f58c6e1cba8f9c5ad23d546ae87a91aaa3e30ef48f7c3a907e50f160bd83c4a3db13f42c951ab87920e2c1c68303235547ae0a583cf219947a60378d1ea3cf036c01251e58a4210fa8f1c06f02a543562d883c121a947163ec87df10fe20c43c7882f238a067a8f0d1a7026e20cc0cf87998fc61e623e3c8650f8d477e41591dd90ca1e1a8edc67b217147662d18510a2fb45f40cf51d785f60e2a8eac7d90fbe21fc418878f105e067c2b785b8a3a716c41e690d4a37b16c48bcc3cd22f11e5e09c83b90f2d46c68de878e8f2f15442d38179238e067a1ecc79723620f628e8c0d70945144627c8510a39f04ec8cb450d89f214328e6c831105d472e33186c922d947260888308a38f05c40aa40998846150204bc097001202628e2c5190b71470e39c83970e89470617e900ca3230e848c851bf82de028402891a0a37b21fc41343c58b620f140a581a8a3770e6c3a251038292440a0c2c1850192069a8dcc5a30331462e2a584f5231546de86791b587ae46ce41791b190621f7a8d7c119033146b60978198a357091c2f651a98796052c86a51a78aa216e28d2c87f0fb20f5a8d1c1790e7216ac09d82fd07720dcc3e688750f22067a8d0c12d025200928cfc41f08d146768738744a33721d443951998a9613d42ce81232315465e2d583b502f2067a8cac2fd0639464e40b883110f61d12220c4410fe3204443a87f0a3231d1487390ce90272194409518f89ea15148c6c50721d6433a8c5c50702aa462640888750f09461e09f816aa30b1d142dc90e7a1ce21ca8c1c8310f2d4606396917f905e20c4434517d87ae45ee3c7887f0fb145e609f90d48d2f16b434b41c38066070a8bbc55b0b4a143a8bac55702b118ae31586290a81452e0dc862b229545ce434917190621e2a8b7c5fd0c9d111630084450ca545b62fe8690a2d706ec052826b049145a60d8836d04aa44e28b3c669014a09b412451658c0a1a52107c6df0bfa188c107864e909306f442451638cc2458604e8238a2bf1eb43cd515d837a1c0c186515b837a1c1c18647eb904a1faa8acc7a30f35455e302870ca2ab098c1245153884600928a8c1bd002a0c328a7c6ad0c9d45362ad8540a29701840f650f3808a43ca0c5c18b031200928a4c3bf070d451e365868ea28b21fc42f475b8eb6001a3aec75d000d18fe30a86b70c7d1e360ac87698ed21e320e7c1b70c06073a8a1c609228306dc0e7513f80ba150220cc401083107260db803f04f6072289ec60d039706dc0e5513b8b9a1e9443788369093044488e47658eca21223d1c86d0f451e9e0db80470c1e073a3afc75f0f4d20f62e68765107944e632f8236a26f1a3489ac6650cce164a899c2cd0f731e8c43687b8a26305341a6512f8e061c323d7c86f0f5d44b6371868ea25706041c551298c1a449e0db912683a306dc0e85127807e0742892c401008e183c20b41d78366075a891c1b70c06072a3d6c86d0f594486298834ca23f156c42ec5a50a211fa642e87e8a23b1c0c187511b836e072288cc1b7008e183c0e651178ce602bc12448398ebe20e42e646978b4215642e146938d26174434b5115836a013c0ec47758eea444e43f878ea21f18043264c418e061c4225bcc41221e12dc26184ad1441310662084b7141e12c45054c41988231142598c489883132c25f8c40a22306f40be8181061d443e26884c50972317a85dd0bb216912de50a8a19096e28225c9c04d0c2e0762592cb250c762e4a85dd0b90d5e42ea886c5ff0e15442e1ed886310ca1f72884c867220f215c3fa51058b5a157c27285c2a207033c87e46578dce195632b85cf0ca944062d684f90ab2150287fc1f903e2350a87ec17b034d437e2d790de888b11542228540a1f743ec36086bf208943ee7e486bb1f9543e633586aaa1ef0e3c87ac73d0e7617b286dd0db035e11ae0c2802488cb11ac2968464a1e71004285860b083143c60db860f03a119ae336866b0b2543be0be817f004943b62b1816ea1d720a4874c8751021439e43a8828a1cb11bc24150e388ee12a2404ce29042e39aa3b3c767101143862d684d721bf107c2534389883e16b426b84a2870305640b8c78f10fe1e0a0b3c1710a62059a056c381015a09221c3c3890b220e1a86ec6150cc21a7286dc145030606ba86cc5ff0c99435e1ca83d6a1ab061c0d450d385fa0ca2868c5570e59433e2d385450b2a16e2866c17b0351432e2cb84c9090543262d384d30aa216f2863c5970b4e13242dac5510b69431605190c3814e164a860c5e50ba2010c0e850bf82220c3285ec1b10385) (ReplayFast.packedGroup 6 0x11d434f84a0a4974aec8b9924aa58f061c0d750d98bfe43642ed870a8fe31fc428147938f26201443652c5a57645cc93d52c390ce140a3b3c76710f54b0629181588cd700d405f80130125127e335849f08f14afe20f84a2a57b102495652bb8272056295cc41d09214ade01d8414a56b18dc39452b38c0a1a3a958c5a322094a1e8899286828f05340a352af81b21292956c595219e43ae8758502a557209c954d11303394a9e2048505254b1204951c7fd102947163e191f88d87471487e448f891e1b0c3b38858a54317fc86c929f8bb61c3294ec14500494a6e33d86c4a53314c487e529790ee1d1294ac5a52527143c28892918c16105a38ad2130a051c3e38a85d30e1d4a3e2a5859d2407141c8c590e90a4a480a946c5a30b8510be38e854b09ea167493d885f10c2206c874842f0a054a2e2378490a51315cc248528781820672935c5f5217947562ca85b721d6141a8e2c0c109211d863b08820a323180420b516183be0d32898c1e3226144e641a9138a2ab077c11850ff82b2477487f51398c6e1cc287fc82b0b791cbe21c85210e5d43c6237848ea1b7011420b4b9381aa48b24efc0370076143a43fc14d10eb015c2a0486f8b4217020a3c147004921b62d4926a90cb16648c848638b4e475242dc5a72389215e2d890da8feb158c3fa484f807e43c2425c2b913bd070e2fd81c2908b06ec8aa483b8366458241bc1f721fd20c60fd8b928fc706d489c41a18b5606820eac1b303a916f62d385bc83b306cc0ec41dd8366077211cc1b5047108de0da8236847706d411d440b87fe102a206c3ff081912462d484908a0713d428145bb8b4e16ea0d2c5ab034906762d5819c834716ac0d144958b521252247c5a9091d124e2d484928fa71f8c3e947c18fc61f022bbc8310aed149e41885268efb20c43be47f790621fda40fc86f103d1d76437875c8fcf21bc3f3478190de1e023cec86f0f391ff642b87fc8ef7215c3bd483590ca218a3dfc8650f7d1d8e43a87628ff321d43fc47bd90ea1ef23dbc8750f6d1bf643f86fc903b21fc40e47cb90fe1f2a3ebc7d7109d20963eb88448fdb1f5c3f64771904a1dc23b6c8250ed9173643685cc8eb721b43ad482390da212a37ec85b0df9173641a85cc904320ec2e6481f906e17322bbc8230aed207640f85768ec720842bb4527903a149a003c763000d4a1630b81db8366076a941c5ff0e19067e09d85ab033d16de2d385b6a5031c0c0898333061949fe0bd927d827e06a293dc71d21a1493e2b1924ea39306f48e4517789f245da8b1c1b522c5440e2d89102a1fb16c487e511d837a4472871c5af21c5104e20084128e1313f438440ad837602b208bc4ff022d07360db81cc83db06e40f645c78b5a171a2e2c5ad0b89170e2d685c28b8316b42e0451389f2144a287c4f90a1d11e62028478882b100420a44178802105a251c5af094517262d685c88853100c214424983760922252c5af094912862d784a0894f16bc25344a98b5e12a2187c1bd061d0c460de8310861b06f41864309837a0c22185c1bd061542fe0de90be835b16c40d641a78b62069a0d4c5b1035148b61e5922ca2cf06ec8b351178376445a93cc0b7016249de01291a1027a05a28fbc5a323ed49d62d185ad0abe138c2e1527382f6052c1e781af8b6206ba8f5c5b123d543362d890cca4e31a4c937c67b1d2910862108540a4db131c33d90a8a4d706742b98490a4d3107c26d8468a4cf19ec76b5265802a04d22dac5510b4e05648ef85b48f1b1e34419526381aa49860c383cd035716c40d5525f83d218b292ec0350121496e09c832ca4b3048c8c552578b4a0664099812b249110f631e843ca49302c401251a78b5e107c2a041858b620612433c40708c520be43d87ff90621ffa408c81710f51e1e2d391a7105e20ac418886510d21e1c433443d80e6155c21e85250f1705643c5883110d21cc2067c8110a4a21d43c2815681930324067802490cf155c039863d249116e62d385b88feb139c04581690a7a11a221ec4f90aae18f492b872f0a46219c434885710621fd43c5843d02a2101c08c850ea4af155c039863d02b245cc39752558b5604dc0cf47f390ca1fca929d1df02a1494634c82aca49349240ac524f827e022c0b4524da2fe1cba8fbc5ad23ed47462d8841f09b64742925c71d0e5d1fbe40087ee8a0b13d428252498a4a1cba923c6390c7a2e423b0c007104a1d828f0c5ab23c1491609b8154a48707c473252418116139c084523f80da056291ec1671aa705a40a1835a9a8f118c29e8168902f20c440b477f8fc61dfa3bcc15123ba1de24f1cd8b1a8e07d46a9480190fe20024efc2c7058a278a4d2c06d00e2297a0adc9df00e626920a8c15b0a3205428bcc5ad22f148ee8ee87dca47318f42a98071083a12e421f5237906648d63f083dc90ab215c42a523389b2437a8bec5ab22f921ce3968349869221ca8bdc3b5026e0f5c8bd9196a463435c8dd922fa3361f6a907c557241d48b62d8814b030e06ba915c3970e724612914c46d0b2546062a79181219d489e1cd8eaaa44b155c09b920e869321d44304347868e14fc1a45223826e462a8f2c82910ea21cc8ddc73923751ca68f28728a44304bc0a1855d02d5487e2bf85810715141e27a8506a35316c48d4478f876a435c3ec87dd10fe21943c78863232e)) (q (ReplayFast.packedGroup 6 0x157c27185c8813f0d5c5df8a39013e049438f85768e9348142814721827647e238fc71d0a92167443945778b464c8c546832782464e2a092ca39177e168c9918351024a303438785a326d64c8c17e857707360c9a2bbc5a30b5a0fb41ef85c70b8a137c294857706160c242f08707003619760be84790b2515de17e90210772405a193c199202205f41844125977e4dac58b8a39177e168c9918351024a0f9c1f6819902fa0c24606819f85fa0ee41cd900c824b28e409d809f0e3a2efc2d1932326da067c0928bf2834b460c3e4419f8b4617142a185c7095628e409d809f177e4c8c1ab819f150a27c403792bb0f06444c400930118064e149a08c08833f28e409d809f0e3a049617e817907720ca43e49183033d027e6438357177e28e438785a326464dac8c5809e823f05f40cc409f89ea4ed445f88bb1516291c17e8179077216ac2ce873907360dcc3e787d10f961efc3e391830aee21c48ca831b064e0ca40d28749024a047c38f8721013e013c2fc865c94730d4451c8bdd06ae29ec0918bbf26d64e829e9c39b20b528e61a88bbf26d628e45ef53d18b3e21ca9b5c5a302f606641f6936a94732efc2d18a39264706041d481989f4b166c20493229bd737ac1898dde94732efc1ab83510e1e28e41ab83511f4a29bc8c5c1231bed3e961ab83510e720e6c56b918b1f4a0fc41f5907e9f4b0e6c1ab83511f4a296c1d68ea89f4b0e6c2d1824b26be06647ee817f02fa0c2480883171e5e00fc9d281d120f2174412882491f494d7e1f68edaa31738441f583ad1c064d7c52d4ad78246462a51ccadf14721ce41cd81231c220fac1d68ad71c054f3e39c839b23094f362cc8872a04340845754ad7a6be2b5a8c5c1370b3a462a9e5c70f1db5408617e9020a79316748c9d1930a0d4f1e60382fd17b14dce2a5859d25b6204c9b94c638d0a1d1a5dfcc6306ae0d445df53c58c96139c23253c3a32a30429e0c24d04b609647d153bf84a609547ec5265801249929dec043277718340e853b98016006c09a52238b2a488a9d9c54f2765471e09b91c724a901160228418a76f01bc2da53b5827604e452353b38a92155c55644598b36141a224c459089215029d8c6210c3e15029d7c6ab055d4eb62ca85068883130c22053ab9562154463f53a984a609647c753839e9a4e0c83f53a58c124e929d3c0650c5e08ba9d2c27d03a14e8e38e89ec98c70efc63183570752046401e813502220e1c11e93a2a70f3aa49c38e86a7471c3c1ab835127463aa41d28ba4a7471524947859d271e4bb29d0ca7b15c62f729cfce9d07ce3aaa9cec5492737166c97653998b361c749764505881214129cbc71d17bd4e568e685b698c7046463153938e5a4e468bf85b6a71f1c7453e538d8e3a2f8a382c705217d4d7e1d285490b3a141c40c88130f8221dc190825b0e912b8e2ce935f231604dc571538b8b3a4d7a9c4c40921c94e1e1898e32a70b13742e34c63a70a16742cf8c62a70b321c1ab8abf06a24d7c5f35383862640829c0c5a30b894dfe1df937d847a0e329bac23d071d2efe9ba8bbea6f70fb42e24bbf957e0464643854b0b3a4b6c409887723764d7c5df5379807a04d29bac11906ae0d449ba53778a9216749765375a6ea2acc5ef8c0d24f646543e0886aa6eb15242ce92ed0a0e1c744098bc126e721dc8dd537197ee01bc4fc536f88123af28cac39b23294db62af85c4a6d717141ef8531035121ce43991ba8f5f1ebc3dd5369883e1364234536789a616ea431c86307ad4d960478355028643b29b1c411026645da9a5d34b08c14d860368150a6bf04e48c5535d8016024a9adc547254d455616e9154a6b31fb40035357815200929aac0e309514d4e2e687e4a6a3137435286f6a69f074c118534d80aa49729a5c03b08314d262028592a68f49ec8bf90ce87eb0ea417283bf07e94d162ca85b6a68714b4250534180de18dc925533f83be44c41a3933d8602009299dc1e700494ce63049126a66f0b740ef822ca66b0784115533380da16d2410c8210fd6102a998c06d262221a48b88158848f091c1c6532f818603ca996c1370b694cae3f687a0a653181c20b5327817e4c64862442988521502992c0c325714c8e28192a3091143962cd90e52546140a990c73910394c7e38e85278e62149c434531d8c16104a3e9c3730fa621f28edc69323b54c6e8e685b8a6331c043865295825e157494a5317906a1cb298ac14302dd4c4e20f84a0a62318e4398530f8ae2121a397c8350fe61cba96ec67b25ba1202986c08b02cd4c2e0208414a61314fc0b55307883a43c2982c1af2607036c06f8024a1d7130420490eb0b6d4c0620e92d28e5301c431e8728a5ff02240b352fd8fe620d495a52fb8c1e106297cc13f21f94bde1dc8179033d4bd60a09276a3f30ee48fc52f380aa08b2978c4f90a1e4bbe02092ca888310242cd84410a094bb69028506a5d7010420b52e98e0e42fa973c8110e814b9635284a08f2747743c952e38ed221f2970c0a1017d4afe26c92be8ec3052c1e781a88cbb19743b052df890e4b762b88740a5b716740918506a583101c08c850e8c5b4b0421d41e583ca1c9431652d986ca0eba96bc05101254b5609b92d3818621b2968c8070f29026602c8098a59f486c0aa52cd8ae6120a8c4d18902a14b2e86280be90df156443752c98bda) (ReplayFast.packedGroup 6 0x118a973c56328213c166a58d631e0a07cc7ac529b8436448a8eac5a50a1d33de17e8e7a908b24fc204894488ef029442240cd819a11dc2514cf389be171a678c59d25ce141a677c4cb253533b62d0850e86e3077c1e4834c86df0dc42ba836e8e871d0c2b6874a99c3168ca114cd98a9e475266accd919c233cc12c8cd499c3093c6704cd999ee33641298cf099c70efc8b34cd38012004c05f4c9b80821a8e30384188d431a8c35085ec993327e41dc89ec992716bc2d684ee906306f40dd838e836706cc4184c9199221ba46778ce703e6326a648cc9319a6338c0fd8c90992733b464981f5193133b60f9820119d94d36080934c99c309346705465994a32c41268cac99933294664825b1961518e8ac81d4a8c305e492a544f8c06088401c81cc842b0854a27545f80ee1db43cf545d8bb21a422c2c5850b064df2a22c241047e07aca2281eca8b7188ca2b54598c4e07b2a2bc6db22dd07ae2ee81eb0049515631181eca8a7015402882aea67708fc99d5451939a0ed44fc54478b62511ca289441a8822bfaa28d4471789513e311944d80aa07b2a25c65f047133aea258ceb192e07cc66c544ba89607c40fb8c90a897324c0fe8cd28d0f196c3435449891a43723d7c03701290b463d782d0a88f16c4a238bc1076a2b92a23c5b107660edc57953758b0a160c2d8937507a1511600c85eca8872d0c5a985b1076a2b52a19c04d286551061dc8beea87f027411c41db809a076aa12c5af0b620284a12543d8cc208e2a12c0f7284950ee35b94398c2a1902a1bc04f286550d6177874ea86718640ec54318d5a5052a17c0a101c950b641393458a8a4d12a15c1d928531904a13c8250f55509602880e4a2bf457c11c54238ac21712a10cf21209207fc7e6541f849a507601590bc80c3018402d84a284d3182413486949e1f114c89242cf809e185c16787b903b1381603b87ed0edd37ee6fd8e0506323c3a6fdc315062637eaa0dc3c7117550662b0816aa82f0b8c1f950079e3e0c5c80354158cc61a32997c4b3265d504e29e844d02d1504604587f502d2191c29e841908c53e962a38fa4a81f15342de41318aba02140988168a81b04bc2d2855d0a1e144430580b70162105c04592f502d146d68da85b8a81700ec3008457082d50267698e730d7a3b32a03c12f0a1d35b678e8d6d03e63d92a02c85510594fbe215864c9a97352c0ff81f9040634da6a5d3ef040207d46a553efa7de34ea7c4cf891f423ca41268fd69f133e2412782591de93e2678282531f11491e6968e4303e638b2592cb27248e2c945d654039c4238ec0fa8e80a803044418853ff8a9e131c9c953fda0ea3ed41298f469fa31b248b74f33931e18dc4ad4f019e023f44799825d1e493f4612c825b20b13c067808fe304be3f427d5c36b1f554fee3bf8832a7f30b5c14053f7807e446a9fac09f06bd3c2e337916a9df33be47a482511e154fce16e83faa7e309546f953ef83f63b72926c54f0c7249342dc53ed8432446a7e0cc1105fa2f8278acfc11e2a096c80f53eb8c12072a9f4c5a10ab217129f3c56b0b6d4f9629883c721994f8e2cb85b6a7c3165c26385b6a7bf03a46d752bb8aa2133c03785bd23be4aea9acd35908194f760dc81b7045d4f6e317898ca7b3010c023850ea7af169428653d5906a49ea9e3c119278b169499153c38aae05529a0c55726814ede8cd8740a53b1c0c8ab51e7a0424a74866817b035604cc0a491e6a74b1c34305850ea74315fc2c0838ca7171c34289537f847a0a029b6c4770049495e8819256a6d7156c2345353807a010428740c9a0420322974c38d25d20e1a995d0ef24ad0326064846ba04206b40d5814908d5032e06580d100494a762d290cd204205ec29881490356143c05080410049492601f93a4a40b1ce43a25203899e4eda8fcc84f045d468e243848908e24d4c206518b8aa216e28c0c8250f4140367318e6706d6392a5dfc18703552636298853d08cd1f062fa90bd22b2076204fc98d0f820d5c04f93b3177e40342ca8123240540365df8357131a1f041a8938f23013ef606081d3055d37ae04693c497bb2f746f58317062a38925eecde71cf60c647104bbf86ae027c4c693b30f820d442cc85b9175320ac41a93970e592b8e73d83ed1d1126364c68c86952f0e6c8d1498d86ae2afc5df900c916b02dc92447c1813e2efc1ab8351116a2f8455b87c118fe048c57147c198fe152c091898d131e05ec38792db10321f049e183a921aa0f040a28e11029206ac1d280a1175202f40124a67a656102a4c0c24d1f7905160a290d4916f1cb41a4874a916b027c5df835706a2260453b88b5148606945438357013e2efc38783a903024c8c754857f074a4dfc53348b5916e22d45ee8a9723162a1a5eec17b07520f0486a870f035605240a28df71d5202840128319007e38ca4c0c09f177e0d445ee91f9201a26044c18b1303020ea41e090d50e1e06ac0a481450142009475480bd074a2e828fcd00d16264f1c603918b8e1e0e6c7438ea906120f7c810c1452199405e0bd8198a01b048c3878df697bb027c56b8c80952f29dc17e8a8694f701dc3b688429473126c277449388de124a0d2c721034a4bda4f8c23d070d22fe0a4929c917703540d547c98d2642e23e3c5490aa62a5a169c7bb05a51c7e1d3937e8aef19ec39c8746824b))) (q (q (ReplayFast.packedGroup 6 0x1c342f4940c90cf153c2cf87cd17b653845ea85030ac6022c20f8866972343ac5c854e381b20acaa70cbdb21d62f2aa6fd4070b4a1574a3f946f235a010430592950e1a52142f490eea9b700d41f9834d0202083402a8094932f265c59040cd883e469c0668146932f265c64554d5870e0cc41564c79894a12a420f84f2932f53542a7859f0b7220ac8ee8997157a04649224997957a167c2a785b91052466c3a78c79132e4f1405d86fc98f3167c8dd8c16932f167c2a785b91052466c5c4882b23ba20d441388012226536ca6e80bd016a13e409b854f02b21cb438b8521146226544cb84c900de051c96a8c5918f2156c8d354dda4b23212a6dc693175e1a141d2907aa9af1a1485c4b8987260ea41d694d7171253663428742a9af167c8dd46fd8d261c3c37e86851da91bf692c8ba288fb167c2a785b909ea1bf4414919b104e16ac2cf81790e72207423e8740a9ab153c2cf85b9105620d48ee94d5023249143e68a78a9ab167c2a785b9105620d43e6859f0a9e16e4414919b14f246ec92c8bbd278a2f6aa69d19b0ff2167c34292dea9a34c6438683030715533e8928512a99b022c2b1948524f14e665f293991909532e2559494a993130450754c78aba51faa0bc3c3282d45561a89154a98b10d424454c38b2e462aa60c35105e247c2a5fc597297b4914a5dd1df231552e61d0949f296f0d2428b54b5876e0ed45e04ceb99d62bcaa59c3a129630f5c8be87db0aea52be8cd94ad87421d1292cd41f0a4a49628cfc55f09ae467aa55c84b057e2c9a968c46f018606749688490858f0b1c1608b26a9530e5c2bb94a7a45e0f728bdc39522f552961cf82bf07b94c3e2cf83a307ba1f6c3fc919b0e8e15b62b6930ea947182c98c52598b364962a50c12b02660092a4fc67b0e854ebe56e8b9f0186279a9bec3490e814de60dd80a50049405626e86a50b8614b4253500f8986132c4fd4fa9a6f206627c5cf0727563e2a6e7c71d1789370e0c083ab26f936e66e78db904a6370a7d1c5df037617949d74f939f263ea480a836b20b13e4e8078fa306ce3e4a807c36d06d2403a97ac2490ba207427dbc40309f6150232ec01b09fe197238ac5490e293e3629892f481a303440f3946c9df33be47c6825b049a3eda7c6cffd04aa3e32a4ec5d10bb2194aa4dc13d022d5266294853502d54c262979308a92f07ac0f64d538ac6022c6a9930ca8db108c03148f5811623d4a364ceb876a33aaa4ac46908c6180420c54938b4a1574a41539b80a200d404a501b8ac605a40b5808f06b53ebe7d7901b06d641b250fc5490e5912c626584c70962287a961c5c50b86138c3a847f18aa6167c20484398fe210e2395c54927361cb408c886102d243a429e92c28a2f1cac28b8730a923166c2a4932097e72f240d28bf2a64318dc20487158e2a1cc28e7c17926411c8638e91cf0e41523e62c8be5190a1c74a40548d82860224a45c35502dd4f6e2a485030e62101c9ed54898a9233c2a43c0dd21c552160a0808102d1520ea03947f0c164d4c20b4245848a08f405f54818aa65082a3fc12f10b951f62cf854f0b6e20a4a3dd19b0ff223faa3cc6a521bd51de258846f0cf618dc24054758abe135c2e154218b3e10243a4541f8aae048c9cd44818aa6167c204872f0ff61202a0dc8110a05141626f85c30a5a14c4251858f034d05262cd8504821f05240878024949b18e431b8a4c99d70ecc5724c91992233aa167c1f9059d15de2cf8576a47f155c91f44418a8e1102962c5572589504e2a692bca7ff155c988524b8aae492a055c57d015507ae0dc81ea84d319a413453ed83fa507a9dfc52d28254eae12693bea55b4ecc9d546fd8a8a4ab227bc4f70df933ce2d18cf2a69b08349a64fd18c3a3f4296dc03927d91f1e2ab87c68387152c96d41b18362070a9b6c13f21a933b62ac8ceca4230d4c0a1941887b30f640d0514d894e1294213936c893f13e48a640ab8156127a0c2c13f02de06149084e8d8802179c2ea85a527fd362e1cb857692e33a341ea8e64917705ec45d492582f6506a47dc401080617742ea855b1b151d2e05d8401280e179c2ea871311f64bfc178874b12030ea41df83f291f71004a0388f50baa178c34a85e70e2623ec17b88f7209d23ee2ea85e30d2a23ec59388e70d0a413a47dc5d500220744a1048f58bba17543298d4b0c9d1d2e47a81190802501c1d28901125223ec2ce8507102621dc3a586851249240608c89010802501c4c449018b3a1ce48c988fb8a8a15242a3898f12c249d477448f582321004a03897107260eb447d88f50e7216743a2887b102e141c2a4890092e325c400885d5017607424b8c5e700460c3c9c348ff8b3e4b7a47bc8f70cf61a1447f48f792e219f447b54078b4a501aa39c5590b421432a38c4050806137c06c84a29dd3100420185dd0baa157c2728d8b88c2118c046864e93c7362c4f181fb04023ba2a37c4010bce17542ae93ff8e1a1432850c73f0b253dee8f2940e9e67427c7f686b32141362e6c58f7b03e63d0a782c59727fd353e799898a9a97139ca0848379a963c1441b8ee503fa353aa36c4010806158c2334fa5898a3e92a35d4691f32096c7c15469849a09547e5546787860fe24c0cce307f125ae4c08f1092b325ac25784c112b125ae4b584b512ad501e2ae9406a8231004201808b0ac6) (ReplayFast.packedGroup 6 0x5643c287890ed2534c883886b17561ca439680b5017a2dec38b8351267d197632e8c130e7205e42cf81370aae16ac8dd887310e21474889881d033a11b423780c1257e31da32ec65d24b2320232ed11f22ee103c62746358c7a166c20487148b6b1a94253434b81c20092003c0070a9e165c2dc882b106a2e8a066c06d1389001e0038a49000e219c0668ae517220d2c9e288188697153c2cb8b05098216dc415883523ba1cb429291fb13990b4e14080be800f219c0668007069616942a7859705a64c8c54e84c10b6e20a43fc919b11fe46ec34280bb14b90b4e43380cd000e0b4c2a78597153a13042db8829233644842a7859710ce2a7426085b710561fcc41a8829069616944dc94d30e5229b452c82ef017a0d442da85a70c92313c97585128b6b169489281c7189e144a2d3ca2504650d2e54e941315650b4e2a7859714e213042db88292336504c53a85a526462f6a003c867019a530c414882b0ff2466c41a85a7000e039c17b834b278a153c2cb91bb0e5a145c38d8719125e24cc5fb84c10f0e18d447f8b430d0a19e41a8881f05a639921a5d4c31056477409b854f02b2496417b88350e1e145c73a8e9904060d445ba400790ce169c066854f298620ac8ee92450236048409b8159106a20a48cd859723761cb428b871b0e324dc4a6188290ff2165c1a584c100de01a44cb8635086a225c44c8679107a120c239800686970ef4a61882b23ba20a409b896914262594264923f29a62d7c5ca83510695169ea61882923362f2c2d293232195098618c8e34819b0984524826115ca197427c85a526c6156c88f91770802103c2da932309ce153c38680cd0b2e2bcc58885a7237516d62a78597139a1324863882b106a1cb428b85250c5e4ccc2da891b15a92e469e78af290330bdc2a7870f162e507c09181c30a4a3834701881921d20d443b4886115aa055c10185168cbb496458b426197222edc32e8261278a44c62cb91308b4f21ec2579394819b1c8c2f480cc88f7051c8d3426184c2153c2cb85a7151a2acc23d912084c30ea499183bd29824e8405d823504c11ede0e083a51e5d09862a785970b7220a43db8a5914da070434283a504c1197627382f70a9e04dca61882b106a47748aa85a526c6156c88f91771d1a103c38693190bd217840ac851700ca18bc084846924d2028429b84230cba00928aad4c31056477441a81370a9e4554a6188292336165c92c9195a37630328aac4e705ee0ea499183bd23e2487c05b80b1037a0c04199815900ca455420c84650c5e145a8aac5d501a200925dbcbb7278a29f4a6188292336432e2cb91bb17812ede53e870f1bee048c5ef4b918b2e2edc5c8855b223e45dc2078c4f219644c62a785b91052466c890d1bb1519432ea61882b23ba20d4414919b104e200488981370a9e165c8dd81590e5a145c4fc80650a4218bc26492d526d23012627c3a903020ef4a684b919722313a820c4d928f111ee0bc873909ea21c443d881d239a205c9f1847b0a05313e38785970a9e16e44158835104e200488989b91566132490d8a1f0a424b4c55584d91d8d2e465db94c3105243a4627870f298620ac8ee8835105243a44138801222604dc2a784c9247e070c3968b750a420d4496a904109b231ca1a5c0bd016a051c5c8871722624cf41a54b91a98620ac41a8b90989f070c5134bb797962edc53e4bdba37629ba5dbd177081e101c88f855b0b2e153c2dc882923361fe441391130e1a4c6438191bb176e0ea45ed4bb7826e165c2a785b91056477441a88271002444c4f484c902b21cb428b80650a4218bc9b492d5176d2f6e0c0838b076227b492a857321952f2e53e85970a9e16e441490e903862f7a4aec73912b92ef60dd828097131a242f64a798a5e4482512d2f30125283e1e183f293eb0acc99d82b092bb0e74631491b80ca455248cc68528f923f617283f891231a14243486790ce224461e83c523a21c7447e8119025e24649ce8c7c923304bc08c854f273123f6645874f23a21c742a7891b29261c3c47e871d1231246e92789198a9e1cb443491cd27c61324518489190ce30f44488c8b12321c74512854f17121c742a7817b12361cb443491cd27c61304264895d12be495c507491b8a9e165c627491994f228942a78597078a2f6c5e58133098216dc414919b078a246c48c91bb13ea2ef253cca2514f2153c2cb94e50b4a313e5578c4f24f613049c84a79878a2f6c2d294e4944b153c2cb90eb078a28949a38a98944b14042a7859729c122464488c8a93eb0f04087c17b021e4332448c54f0b2e0f14a668a2529ca046453c871d0e5a218443487bd239a4f8c264817b124a00f408c8891112646544fa83c121aa043e0d580a1021d29e61e28a7929cf153c2dc882b106a477496754e58a9e05ec0cc91d10e3a2e26396886123362e228e8c3c517c928962a7857d0b4a2abc5ed927b10d247349f190c7095e28948e88c70a99b14041e2870f27ea3a62a62c8350f99265e2cb84c12989219e61e8867132d2e8e38e8b918a9e1cb2433c86706a64884387874f20a5219e3a78c8b0a9e2e445c4887b239a4f8c264886714612e46a6f93ca91fb167c05d869321721a1447b8ba311fa53345c854df825e537a433c54f171221ec8e693e3095e12ac43b8835102e219c5ead4070b4a1574a3f946f0c16)) (q (ReplayFast.packedGroup 6 0x101c95783510f4e4dfc33b826d24ae1ccc1c65399982e4e561cd8ea8a6670f4c0cd8007132a168c2ac93a526f64fa43a683e726660604099811927320f4c0cd8007132a51cc9d2884f02664ac420b85d70c024e529d2ce99132b2654387521b85ae283a705d21b249e5224642499587a6066c00385a3023215649f4874d22aa382c9bd83f107ce26540c093a5157a4abca68860d26fd4abe09b92aea74b0f4c0cd80070b461564705937b132a060491493e907ce1d3434b813309f204649de933f2632175c2ff939527331efc974835121954e561e9819b000e168c2ac937b27d20fc43a68e8d0d2e04cc08c81032656432c9c8c1e1045d432e5d7831f16f9265691483d30336001c9f48e0b07ce0fc42d185590e9a3a3434b812b026613e42d6823126d202d40c6859308f2126424b90cb132a27d29b4c23124524cfe2d185ad031a43142c980bf09be11e2914c5d10bc21c32705c3d30336001c9f4874d0232382c9148abd026e0b5c8f892afa5aa483a914c3ad182e0e6c7455155a242455a705c3d30336001c9f4874d2436382a626c5a30b5a0634914848684631c0439f85d12631026611892af0132168c9b4819902fa19ec9918c4d267e455476a537d80a202428aad12104fa45529b8d21326214cfe626933ea6d331341d6933f8d264cf633d8ed4a6772acc2048a9c8133026462694dd15794cce349921b20f20e6c60b52f3813e168c1d6937b07da1a4c2af90b90caa1a1459290b4a5c71c7459a52d58e3a2f928e8c739168541368228f1f040235ba139c2730d253f2e7e590450d6e4132118c3d30336018433d8099189a08c43878edb0e1e3b541f6870f0d2609f438a4e17a7424c8a3e4ce1720f20c647a4423187a6066c030867b01323134803823123a20eb43e442318cf608c476b52af81321c3a938c03524d3098c3df50918c1614ae0208418846344844cb40998b4a424429585ad0ab24fa434b91d919da182c118937b07e20f9c0cc935325d651d42218e8d09f2313438685db0bd2178437f90ef0d5602642a0805f0565432e60b8343834a2f92118c55923b233b430586971d1a4f142d685a509f231341a190cb03324d4c97584530886114411852578b3e12244178740a49f1ce460b423182fe02fc0be860b189a1c3488e85e90dfe43bc2a0805f24de08c41388bdc846308c43d3883716f9432e62683ad2196487e33d921b8d0a2eba865c55923b233b46268e950687182c890870c86830d0c1a085408a570f4c0cd80610cf6401c8658c4d0a563b5a8e8c3fd1dae473e13c86928a57169427c912122621a3438686670cca217488f85130a5644942c99111270545561878bdca26318143038512a243174c2f0868ca1970f4c0cd80610cf631341d686931dae31341d683d3033601841f69270a12342442ac91d919da4ac430580b7082d424662680bb0d260f4c0cd80610cf63b5c803cc4d0e9d382e3498e949c07401c7054c4f874a154c45b4c4d87a6066c3568007180f1d345edd3e927952f2e2d591ce912f225c5e54b878a92154c626489797aa02ec5c380b717b60d5c44b4bdba5fe2f6a5c3c70f0e3a167c1c98c4f07da0f7c84883b9170e301c3428549116d313e0b392ff010a2f6e88d870f17452f2e5ea870f17c602ec1a9816725fe02145dbd11b17472eac5bd8b9183823c82003c00700c22c7452481190b2e539a190c4af27c50bee09d920e80c3001c030832105f6153c2cb85b9105620d49c7872c8e5308f49744321800e018417d8729064129d69be872c8e531ca443347bf814a02fa394c54f0b2e04643df835114b20c7c53680bb137213242dc8cd9104e20ac5599113100220d43f984f902661ca218fc3a5063e29c23dfc3bd0752153c2cb8565137213242dc882929a61efc53647298e521cb428b8a9d0e2e1494290862f0ab64b4c55591a726d2053404847bf85de47c2190c2fb22610c7e0e088770f7e0c8217dc54f023252fa030cab910ce001c0308181075204dc08c82e5077e167c2ab81550f0a1ef48cd8a71175608f438f83870e660bec3a0831f0cee06fc1404a718d0a0e943a14a5d8c1a4502030c11900c1246e1f58e9a80c3167c2ab8c13237621ec8b89244800f001c58e8061000e246c32e4a258b4a271688f94ce932f1814385491b95721c74a0f93c5190122667d38f8f04b23bea40ec427095119760d28c1280c3001c0308b1c8af316942c94061800e018455c456585ee0fca030c00710ce155c2d5859f17c6197403083a9182605e439c91bb10e621c428e881d08da11bc63b84e10d4a4aba030c0b71132159417b859f0aae16ac6098c55132626440bc8739237621cc438887b10ee147440e8817106a11b423781c30a2e31dc640862f0c7a13849958b7b00c201f41a882308acb0bdc05880b701760ef499194c123e24f141fc85790af6487c88d8565037a0c04198833506663edc2a0802500ba21fc08486e7106e2dea44cc0b1016e22642cf85570b56304c4c9899102f21ce48dd8873028e21c443d87170a3a207440b846f038631dc64085af083e127a44cc0b7017653049e28897a2361c3c3dbcbab0f6e2dea38acdf71c660c64754465d8cba167c38a81370aae304c62a8a2d00de46ec97181588e2b197438a481f847a0ab240cc5a50f134e9442e4715877a04dc2ab8c55145a264c4c884c500de) (q (ReplayFast.packedGroup 6 0x6dc8a080250b9e174c02b87271a061502839cce10e9a0d147db812f025a064432a82e9239204642b0816f028233c405a9145203a225c3878f44a03b06dc8a085d524ed3d1680e907306263d128a2c12f023233fe96a8cfe99e31c3c3498cf11c153ede2d185610b86059c7db8453280e4a9a87cd37921de175c0db90a18bca1a349fc50378baa45045ee4fb799c253b49534fa38bba179c3938fb69c2f06e47d14ca18bce178c20290a0941f4ec432647af97be06946064345a9d64a9a174cce10e9a168c2b085c30b5a0d4c0a19221242205bc387812d141e0ea40c083bd23e2041c8e79269070e0e342c482e90f5e51d422585410e4a0d1487c926905ae4b8415a47af820e1ebc00982d7017d0ba61de83a906a647c49348387037a06041c6922102864d941748219044e4c2ca6d80bf0c221c9400f90f4941f4844096812902320d4c910870f028615840b785a30b8633843a68ca1141e0fa4083916100aa025422e82d716ea382a678c67b209d283e908819106a6283a5bacb750a9211648748861262219ec8e88cf096eb2dd431c904899ff4e746424ca18ac2338490881910252050c1a9816f141e0fa4106916097431c3c32a8ecf112f18dc31c8b5e8f6f175c2ef864e8e2b152497642f399421c3c1798eda863f12a436a84a285e733fc0c08ca1000e0bcc1f3835306ae225c9c6871502324ba49bb8b71063e08f45d0471599fe0bcc1f393230afe370c17983e7000e225c67f8e1719421c3c1ab87b70f7e00fc38a47b7816e1eda67fcca1000e0bcc387835323224dea179c2f30e9d2ede18a914485e732843878897000e2edc1df856507e60bcc1778cff025a1ede88d87b699ff0fcc0b392711c2d2ede650870f112e2e8e609839b205d225e44b8ca12795225e44b83e307da328438783ad0752001c67f9037174604b45db4ba382864c240b3816b069a158c02a809500722e8a81bc007028640dc09481df22c30d341a38723061d40de0a1930922c133fe8c89036912f001c1d48191112d339e1f694de9943001c09793c5112e53bc00394df000e157409794eb280e51fc30593c50b4a0eb411887a70e1a1c0c9788ce719420c5c67f54efa9be1574a3f812f278a16941d683ed046205ac29c92f0a9db04bca03929529be00ec1f68166a9d704bca03835702ce023c01d929487fb027c17483fca5f7011c97d54e9882a104c892803b0c0208caa72c06f1a6953860219140a9bb117432a431182fa0c42a68c111061d533e7918f9d04a640c2a66c5a50a26447c89892eaa97f47249c35489a77a4494a3954798dfe1c342e78726a74b15648ec929119d94e6622989df082d3f368278fcd0d7a41229bdc3e71d654da6211849ea67f445c2c952f384b23d2a925c3131e4112261d68692890b12142b58488a323304c1dc8be29c27384c18c8f34a03f07841574b5980da18e492547fb8c722d6224cc74f07f90bee80f86070b261cf4346409988a24642003c099000e19ec17d849925e61c3c3fd8ed50752060435681190d26448413680bb26d21ccca44933ea6d30e341c783bd217d4cfe5ba8ab3144e155c09b93308ff70464003867b254e1c3c97986ad26d24dec95886930f8e19543fd933f215d4dee953870f25e6001c33d811901764da676d83f11cea4da4a44928f0e722a329b4cb750592289a99fd4890c722dd2979c09f254f1c3c74c5007875a1a4c8274c4d85ba0ff23fdc67b0b3e15c439c8c0d17ee130c95347eb813e1faa24cc099000e1264356874f1db5126638782fb8132001c33d85a505f615649f4900726f60fc41f392f30ff63b541af86970ab23a3409581330b4a13e49148a5d0932313405d824505013136255867b0b3e4cfc399874110f621dc3ff8835090e145c23786370c7231343df80bf070e028419882aa989b4ac426f8b568933297491485ad04624da405a82810376063401281e70b2611e424c849705651fee00392f30cf63b548038351000e4fa41f385a50ab24dec34b84ab025604cc27c915d27324e944f880b5245208c40c685ad0cf6167c2c98c4d08f21fec3fe9475106a21e428b91bb0c6e2fda9d2d3690f7e0e1a9ccc0bb02560d448ae93e907ce0fc42d2855926f63a3434b813309f24ef49b48181070e0e2c0dd810326324cac2ff9390a5e716942d684f925e5401e80384f90b4a16b400392f38d5a4554a398607203e1a34332926f831a164a8a1c71f017d407e30386670d19401e93780068fd70b741f9479f81761a4a17dc099025604cc28080070cf61ab43f5900705f60d7c979901f03020ef43cf90b9239e0fe23cfc6ad21e6455452e94d1213641ec7a585ff216218dc31c879ea03f1ab480f86ad2172448418791432705407e8aa8a5d109241ec80f83131e954bce35683ad0d263b5a17dc11906a24e345f182fb15714abe828915520a5495e1d686931da91fae74c8099000e1ab433d92568f3f00cc2fd840d0fd61e7c1d281b0a4af455474a50cb8bfe4a7c32749958bb21a32003c9951db6432c9d2925727720f4c0cd8007132a4abc97985a307ce4e640c08fa9007a04444f880bea1974e9492b92af013e046405d90caa83f34d49efd3df1ced4cce3a682ef07f94abe4ca83d30336001c3a68edaa4af26541e9819b000e168c08c855927d21a5ca39874d274a4dec1f883e726664e640c08abd0956) (ReplayFast.packedGroup 6 0x9141c7447b92724ac409b847b02324f0c50387831002444c912852125a6254449b8c3c927312ac43787512562281c2598951126f2f2c61a447b8abe3a349b184f90302168c2d68ced223e103c91493190e1a20c486285930dfe11ea3c5c5a3201d1d063c58939092604dc2cf867b126e2e3450392590e8124de1d2893692731ab43a88e0b01761c3c8ed478b892624e43c58b8d140e49642cf8741186e168c61285590cee04dc2ab84c500de10f40ac87830ed2444c400886b26021cc43178c3d16a629d461a4741826e155c2d1874102b24f0c0378119183e403e2ac935327491d063c187852226466c3a085750e6649541d88dc2927302ec80e8b8c926f403c33f85570b3e527c45b887b10ee1c6c38c91710ffe205c41a81c30e6218dc31989fb127224dc0ac806b234541ce83990f18abe43862d192c2a0e7124c1d58b8d0f17407409b878b140d40de8cd8a708f17155c61284c500de534c3c5501d9c16155c340c681102229c280ac4d7083e157c9a5919ea00b08941b1494f80de030c20e879322e91c9e06c90148cf302d40a3451d8cf619e2249c51d09261c9a2e6c2cb07421732393d17b24b230322e6d4a7293d124e2e692b10a3a45ec4fc84930ea2305c437867b0996135c33c8c04892714748bd85cd256227e42cf8727296a24c409b8bcb180a030c25986790cee1a145c582db0f32124c34c894f06c62d0c1628e648f33200c405919b0f3252b42ba819c97974d8c2ac8e8d083e1a94a4390e1028e038488094a10e4633b488f840f0e19173628e85a31c1615648bd859f026e27e45fb83a100de131421e917516861e0c3c28769222620048cd886b260252b43a18517180a19dc3178a750b9a493a53ac2e109ba254e35286f28eeb1dd407a478b8f0a056228dc5ab08de030c25992d1033a146c3b187908d03167c61b920b184919e62cf81370aae030c33c852114ea1cb42ba92a910bd19e6061846f0b3e4b442488575276e200a2e6c55700de18dc3c5451da4b230dc705851d0cf619e434085cd17dd253e16d84e30c961bca2e6c59f026e155c8dd8873129e254c503887b10ee1c6c38c9171106a17340ac923f0e6220fc03786408a3b37ec2cf81370aae29d43a0851d10e221ec5f78a0722262f2c8b88179033a11b42378159018230d4037838918493ede09191929e8b09347984e0ba7d21a5c704c4e90ea137ee39c8bee92bb167c4ae4a91876e2f8a43ec2b907b9078e0f1802482ab05546fd8a770276001c43e8a909bf705546fd4bb7876e2e841eb871d026e49ec5db92249bf704dc673889797c621f61db8cfe82ab2ae46739259000e04dc2ab87d31bf61d646458c810cf652e41d08cff255e1d0c31783b106c621ec43e81df22e21f848ba815507ba019408c82b7058208bc5d588971b8537ee6738007026e1f4c1e492590ea632041d085a51bf638241d582db047a53548184e09874249646408557175629c443d887710fa45c441a87e102aa145c1ee81190c5e0adc15c86f116f644c40ef86950cd20ab26fdc3a10d321a9463b8eab08de0e842cf855707562eac538868510e221ec43e88b7100245c43f0852122ea0f74a52849521e2019415b8a2d018212ac0844cff8b3e52ca673c00718752e869ea87dc83c7051c0f1807d01a6109c0314b75900e2052480cc13076a30ea3e9c0070fa523a62eb85e90e19238e2ab887b10ee45c441a8159274e145a44bca250c1a4c623e9cc3b157245ec60947c9802a078c0a6911d069d1ede01f8a5c8f5f173c94f4727826e52ca312c55b22ee447c2078e8d24521c3498c85e90dfe4d8c312817f21de051c9b44625a6c6156c2d284f90b26431423dc47b08f1164681783191e410d166fd8f17200a0c5c70442f38fa646ea174c5d50bce1c320aece8d26a643ba003c00705e633843a685a305d205741ab83ed07ce339c1a2818126464ba40968591220a09122c8cba1291d0d16670815d19ce0d5c174874d068a046467f87af0a92166c9ce850726e24b8a1a2cce102ba0fb41f8835705d215843a691b902fa0c241a28625290a16443db8cf121de00fc5ee45918ac252148dc817f02fa16442c58ce10e9a1f2401a80410e4d1f262d185ad206e4b2c01293790bae06dc44b4727931a05a2312cce10e9a0ba40ae8ce7291e0fb43878625017a00fc34987c88c4b3384174815d19ce1c3c1f691b902fa0c243a68357291e0d142d185610b8613b42c8858f0b160fc42d690372596238c0af80952736015c25485410c4a3d1439385d322821f2633d87c891c746e40bf817d0ac205a40a08f8d203a4de42eb88978bca1a34140434599c205741f691b902fe339c1f8835705d21d342d185610b864ac405d8103016e195488d8169206e3e340dc883725c6238ca4088e882bb0ba42d185610b8633840ae83a903024c8c096889707d204141a24897920205721a2d26925d1057617485a30ac2170c670874d068a3edc08c812f02ba225c22e870f16ea33fa681c62b03d933c62ea85dd0c9d225e2b0816f02823edc0968345112e446c05a901c912f33843a682e91f6e04bc44b870f297d225e08c8393075a382c3d785490b36141c4098877293d05766708fb7025e04641a2874d05d241cc09681910ac2472467880b5228a225c2d6815d0caa04a46814f45a2421c9c4cac5cf1329340e7d1870f1e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x20d43f085cd0e861cb428b83dd182e19dc29285210c5e0adc96886f10d4a3012194c2cf07a60ca4705875307423aac4d5c0bb075d214e342856d10a50dc62d98370859f0e842cf832907a6066c4d583710b66153c2dc91850ea6209c414882b106615d474d8edb1d56444c8cd88350fc20ba42e6874314e2145c39683dd0cee18bc29282b7033a0b3c1d58baf275e1a9437842cf81ce0b3c72481b9075650345c181df06c52a4673b8d3503fa38d2532c3a119fe0f5c3ee87fb8a324862398c6370e610ca61b8870f06510cb6257928a86530f4c2d981558ea63b6a003c155065a001c09785a3201e158409794070b46170c8ec860b2732100427c93630ac205a40a085a30b5a1fea003c3710652001c61b49378ac2438244bcd090a4d1fee98c870d0bd243bc8618f8c8f33501c94a812f0076059a31ac6370ff511663a88ce086e3001c0aa832d19c21d440aa832d0ac2168c2e184dd09c613a4194948318a2289c3cc8c728653001c19483711b9e055419685610b46170c2cd85490956168c396886110e611645f743718652055419685610b46170c0038371140e1394a4684e9184a524444b4371800e0ca40aa832d0ac2168c2e18ce10ea2138c26e8c25186a102453a8b7506e10ca60038155065a33842b085a30b86382431a8155065a15842d185c319c2001c49b832894c710241b843298ea213742a4832927465084509432986522f343cc8bd6926f0cb42d181550ac2001c9614635800e05541968ce10ac2168c2e18e09000e05541968ce10ea214040aa832d0ac2168c2e18ce109c61bb4387893714261024280863513ba0d54a74903a926f14040aa832d19c21c3c2b085a30b861bb42718e991cea0d541628b5f08124c2c75e4897984618d45a747c788de307a22cc1810a9243a4a698459171a0464393c3ab033117361d0949e86530edc19443718a92166c281432982761c742a4859b25da0ca4396432d926e225c3e38ce718aa0dc45f1813b15224e342a98a6514c61c9c39685cd05c231dc42f82bf0d4a444c3e18bab03460cb411e8fbc86e3225c62a815506e2524c64043718286154c2cd863508122dec281835521d221841b8872c912f225c49bcce70f1e304a44bcce7126e225c09d8be2926f0554003875303021f1c673899313220e8449b8bab075641fc3d7870f280e103c8d544218e4a1082532ca91271a17341658c8a94c72a449c685cd058a2dea1b8c71706e1297e13387be8653217c43587c30fc20ca418a83d6949b181c20949b1a80e1004a0649ab876e04ec67f4939883e136ca4a47f59aa6192c3fa48538b3e0e8c63147ff8b3e470a3e3c0070ea60554516876397aa4f2a0aac007063a05522e0c55f09ae1702397c2810cee121a393c553179519ce31c85168b9b442c39644818ce611e218ec4810e4e24e418e85cd1579120693a84808e4f120418e92b11371120649c831d09021cbc54e87270f8e167c5598aab267629d45ba85028e4f1c9c3ff8abc8e4f1c9c26e84c507421c3c49b906b151a0eac536472f890224e418e872f10a62a7228fc0c308de167c2d58179076a1ce40d0851b0f22147c3b14853863a214a3ccc5530b3e1e62429c5530b3e2aac3ccc0c314ea201490c87988e5f0c7454e893909021cbc3ffc2cb098a19ec31b86c710a61cc641a85530e611cbe18e8abd09ba1a5a393c59f2209120649c831d0e4e2a6433d901d135641cc24080bb0d26297c160870f1ffa52e416f8a4c89031f1c33d859f0c6e130c05d87ff28ee10242408a630e5e15c41d192968fff19ec2cf8aa514ca1ffc1d1949e93571f1c2cf89b1264226aa839c7270ea233ca557c6371d952a663938939063a26d454c9073203a2aba839c5530b3e10242818813017621dc37e8a688e4f24e418e8727203a1f1c83989b1135626bc20484ad21c941ce27480bb20e61a1452f8a6514c6102425691219d6e4c747635105876a48c2393c31d1372168c39350738f8e167c536933b15660e8ca0d8742a03b0c7470589b8983f12cc2484bcb94ea2ede98b880494eb131423793248fff11bc261887b0ffe121a49cc31d1529238e19985408f0b15648ec44938abe107c26b8462863b43c418e447b8806454a21ec2c1073e0f7218ec47b092610f418e83ab0d5a1a4c3a89266887b124c23d843d06391bf61d194d8863b0c7438783a11d510c760c0878b023204dc9e1878523361ef42cf83a10e8a33fc18e87330762475a21ec47b09260e4c1d5843d0dfa0d744718e0b254d238e5db89ec887b04dc21e8939098a01bc8ba878529a649645d2443d8b4624e421e84c511c62eba21ec559026e155c49c84c5087a01bc8ba87830f0a47743b491131002466c3ee886b26020f7439882bf0c5e2c9c5cf8a750cee1d0a49ccb95126f29c491794a491c71a1415f930e8dfb04dc23d84930756238c3878cff076224dc05586fc926f496451340ab8302168c2d684e905ce3a6466585c306c614bc29881df069e0dfc1bd8593055602ac15648e3826e168c2ac8e0b1462284c4f3843d14e2277443d917103be0b849e188e302324f649d247418ff2466c96f451da92a0104231447b8e8211ec356855f2562168c3a885c10956135c503851d186911ee23d9259186d11ee3a09073092604dc23d8dcf126e04649074937a6c64ac40c08ced223e103c98c870d0e06) (ReplayFast.packedGroup 6 0x11602285b3000d11f6158842d80b607b218ec6070c0a143217bc14f0639078e2ab931e81a704649474085840238d2030c3b9201d011616787d3008a01841678bd501a6158c045808503c61fd4045835308fa1c745e941e38116158c39584ab098e12bc4338681023204b409480bb0162481c49c9495102611ec43b8a7111f1021603080d3010a2f5402282cf18ca022c2b18bd5075216642a781e30b6e20a4415919b106a29c417b87cd261a485c096853d028652545c084e705da126217bc353272e253a0f1c08b0ac612ac26384af10ce1a0409681290162525449c897d08f5034e030808517aa1c3c02283a9059e034c0f182f70aca2f4c216902f074a02ec5c7456587520ef4a6085650caa307c82442f787520d4c1ab82f706ae10b45aa80bb171e02dc1d281c122363cba17bcbc7165a1894835886883c72f54387874905ee0ea41de94c123e2159417681e310ce195459286930cf642ba3a4c35305ef16642a790eb179a1f34430919b017629c45ca40d380c22f546328061010a2f5438780450b32153c16780d305ee24f45d485b685ef0ea41de94c123e2159417688670caa1a4c33d8635215d034e2cc854f06a60d5c49e85b7129e20ac38e8835179218945974085808a018416780850ac6022c5ea80d305ee1d243fad30d242e0464096853d299633623a4c5630b32153c1a9847d0e3a2ed439c839b2376464c43d88770232205c41a93db02d111f62b185990a9e4ddc3a4894f0232101c2558d4685ef034c04585630b3211f439584ab05ee4c3490b812d0a7a5252395ccd928fa046433d868110cd0bde1a9808b0ac612ac395871d1781034e17b835301a62f0a17bc08b0ac616642a7930d242e04b429e8143292a12ac3fa40d38b320d4c06981a517bd034e1ab88f506a6022c2b1892717721c74782894f10ce12bc17b92411806034c93c4085808a018448c85010e1e021459b8b85188d10b627a85990a9e16ac2164b858b32153c6008739073646ec8c98877023220d497f862516cd2cde2cc835306ae2cdc5c88bb5170a339a5c8c1a52376430c5964b8589ea16642a785ab176a2ce438e813b0c7a318a59bcbf1034a2f1a042c5990a9e43ac23e8bcf01762e14538887b102e481c08c816725fe021459b911b17212f3e1a98bb3034a1f34430919b017629c45c24919808a018448c8bcf0f3231925e7c35317aa2f0e5e781a517f1246602285990a9e018448c8799127a16dc414919b232924f62608c50923316642a7835317aa2fcc26087f58b6e253c414871d233646ec5dc468189ce02dc97341e39232131c433404580c20b3c3408119025e04b40948c3719b2481c25590e91026218443b81e30ac6022ca0894950846145c3178465008a175c93c41e38a9e1f343fa893d127e306c5e184b50c4a309c5a380b103c51fd6538901c8d03018416780bb171a2f54387868120761fd43ac8c2b0d2619f485c4681859e01845ea8681185d10b638e813b0f9a253c3a4885f085a206a340c0bb171a153c34050c38c7a52da839c60b25d540ee05d87f5171a1d6434994d699cf1c744a7406180c2298616787d399ce31a2030c2cf0fa640ec8398061075202ec34988ff153e29841d2867d0e9e41ea030c19b0d5a01845515073a0760b3c54a506ba39a1e3a81dc54f0fa640ec1d48fbd023202ec9e2870f016e3a64754809f0632446c719503b8b32462c414919b059e02ec5c68a71185d1f4e81d87d3154540ee81d87d318d1067609b8381033940ee3e98599231620a48cd91bb180125e61d28978a06f0fac1f78e9a9f6f16747db47d3a06e1f4c16788ff833601842a7859f098e16dc414919b0ff219ec47f5037859e2a543e982cf298620a481b901d81762e32807c59923c13ef62cc94bc9c1701440124dcf8b3e4b726a9c57d07111dd63ba81a099ff1754012484b909652ac16389d8991748ec1ee4c81a18a11e263bc11926ed25e633e874292eb2a0c2568a7e920312b4983478f8a9e2a62341c119240d189631e8516859f0e8431283d301561d4c16783291d360edc3418c6917a628742a78a9906aa20cc5b387e1058a0f72341c3d301561d4c76d870f06520edc1d08625059e3b6c74d8c6917a6153c54c814306aa20ac419813114ba2d9c41a87e11c6a145c0ff83dc8c634a1c155462587a602ac3a98edb0e1e0e841e980ab0ea60b3c6688eab1d361e3c4ba8979154631a41ae8363180204dc2ab8599153246140ef83ab29ce20a441587370e6a39245ce8119233620d48ee86250e86145c8ba8c470d0618c489d81b2815702ac16783d312021c3c2d18c770ac233842e187510dda0e843c78ea91cea287460082bf07562e7263bcaa315ae3192480c0ab059e0f4c34b93e90ab21684255875125861374a498aa3143a311c4808c6081570f4c05585610b46338470485c281570b3c1e98e0b0e1e0e8476d8ea906521e3c74c875107623004055835c98c71d242168526984716748e14c1f983e311431e8b64983f18e431b8b5487b30b2c06183d897c746cc54c4bcb89ca1a5a5bac21d03912a962b8856b29592a662cc85b894cb16644a7c54f2725240609b894e8b9b48d4435437182464a3a194c3a107ae1f7441a921d296615bc8be42cf859e0f4c19483710ea60f4c2cf83a114ca1e3c48089f90a9e16e48c284c9105220ac41985752336)) (q (ReplayFast.packedGroup 6 0x152c1c094608b23164470641db8056076c8ac90bca2c309bc96d506b86f60c3a7ded1dd23f53c4e2d181991d0700f40874e3b898e16ea6facfbd10f504963a6812491fb0f1c47e4df3878e0fca6f7d0e727c51fd62cc85510fea435a6f6c71d22c10bce39c82f29bcf15849464d95879649fa68bc14b219932a61e7928e994f0f1c93f4c9f828202048764c9da0f63cc412a8fa692e3277c94948218b42277c9d24771824646223b2c3ff10411c464b88e8a888b0efc12442778cbe50fa107c47f0866102a024cf13253e4b0c96884450092083c388828f0eca0a343118277194a365c7108e3125ba4bb41988e2b229608541ad848d0d62129c68c82e505c603ac51042778eca188c18c827706c60d6c0a18331196a3a1c2ff87710ca509de1f582e517ba32f413b8ea88e231c4471d47e38f5a1f8a388d2b50e211dc62b193bf0a811c466538ca91c8e09de32a85ff25021c0c32793b10ab61c42107c04925a2083c70d8e4504ee0c6471f469184961a423b2ccb3066241aa107c20f1d060cc4a2a801522ba3b52024d2d11bbe379c6f0833100921d92222cf13253e4b0c96892d31bbe37842228765841e37ca26ac6b109a9111602483371bda17e464e8c9f0c464b74141828f1bc637d412a91690f6a1d9464e8c9f25da11146f88def08fe1a1a024c28d1b2a327464f862325ba0854a2a8d1705060a3c0248de31bea4bb412a8df101d612343b852d39e264b0c96892d325aa188c2ff864f0dd20c5c71a44d5891a1352976c6eb0892195296ec5310676017a96ac3171c653cbe7298e9d06ce0db47284e899d1238d213bc2770bfa1b7ca2e8f2ea5a73c4c96883171c3546568ca91409ca70d9c1b58e52a5873c4c96192d18c0600fc8a0405fa29607b402f8540a587379470f8e391e264b0c19883171cc54b0e31181ed06be44e432985ff1ce94a7e789852f0a7e4b0c19e929f02d20d7a961cf131c724ad430f864f0bfe391a95ac6e91c913cbe36f916e9e2708941098e3888af115c94b4e118026002c04a4e079cce07c471f4dfd9bfa4ad470883131c0d37f66fe8f2f062a3c4a708ce11256b0c6418b9010a55f004c0058090a5530ce411483e506b51a1e3588686a53f0cf410a47b382ca117c04b4771813a458c06387710f653ad63d587b504730764002823887c33aac75a83e11ced4a5e3008652a3f715548fd52358e9a4e120c2c1192421060e3fc923481fb04fc0b7818501fa060c0d3528f8296038c0d6528b8a0210249858d28a31346240a45289824646240e144a389be128a943d4c7280e182c09785a50aba059c9cc8696a4f30f3c93f500b825e4f12707ce0f062e402a744cdf9062e3a2293bcd7d086a4192938c01f002202fa00ec01d001e02fa933c6b70d7a42da8e3c3bf238d49661d382d8a4ab24ac48b898f034a234a925c4c923464fec07a51d7a3ae388a920c87b239a4d1267fc1b719fe450291bc703061548d62048482a44717cc0d9840b0fce1e928c9c5fb0fce464a291ce25049a394221fc5190a4610fa910c071098a34aa90cc6710491485e804924b205d483e65f8cc10b2548362d8817b203947c61a99220a3db49fc80b83df230d47860bd92e1034d476e33486650719476601c81ce9e3b3bf478e81f91dbd06ae0bd81aaa3af39940ff8e92885318ac21451d18032005c00a800901c2032c27551c785ae0e9c1f951a38b2e13242dd458189f213f4389450582f60f040a283a926463ea4099810e8947035c282857d0b02128c29e81a6a32b0034004830d0bb607b28c9c123081946162f0830ea2ff3a6c73283ef1d15435e1d990d6a2eb0b2c91b9366a2c3153c9e651538b3216ea8a2d3f506b933aea5a8cea98c715149d641898312318a5c3c54f170d05262a38148a27703dc9cd51398ac65212898c1b92889442e2ab9330a20b151c97e50ff8aae4b3a217c139085d43ae05b932a9b17167c6c550e5a19e16548f2486d8b32479454c41a1897a50b425e81a08f2b209c3ca880110d9438601180110269054e8ef8152a187276c0378b5ca0d713fc27e830c9f7b473454c41a38aa23ef20d0c8012226030c0d181a10a464a22828c55115312fc61e48bf123552c9631b8b2494bf00fc52f50498a9e491281dc531069d20662ae8818a03b13ec9a44f058b321d1a6c2c9fb097a30726a3c4cf096a27fa673c5d50bce1c42631c301293530ae1d882ac88c3192c2304c03a062414412b8f9c97f3133c03790fe927b153c49e913910550d2e2038dce81bb03741a54bf384be3c8a5f8c1e905652f7e320840b0fce21025eac54f241a2a625e7c67b090a0ffc8d14bc980de4ad2363c67d05861b1a2dec5bd1052466c5e3c5992375201e5318c368f2b1e548898807104e4f9c2484bc38bda43d48f64bb98246488a5d4c64308c92e469a2917f0c492e3e6c28f3d03e63dda16cc2d926fd2e162db8b81a2fe19ca5bbc36b1cb12cde2ca812329cd20c60c08830965f0954728479782321e5a596ce3503e23922592c065087d25f63ab8eaa927b13342de49398a5a128a493d1c7248a15bca5d49198fae1eaa47cc3b5168521a60038b628feb4c6c3ef47d38086446a390c5490e411d261da8bf68e571ae4748468183ee50ca163c2c705722dda068c07f029a03422b2c1bd03760e1a24cc04314b901161678045185d10ee20e84ad0875) (ReplayFast.packedGroup 6 0xde41e8410b809e02740e983ff036a1d9420586fb0fca1e8c3ad911503ba042c086940306460c3210cc03502024b82106c057043600c6018931680f3086c2b5805700f200b40189317041a094410c9272841b09449548d1e80f315ac128805700f2185c98680790c2e4bf402b80790c2e185497f40798ad6094402b92af261a4abc97e805700f24abc6cb811d851a386a03cc1ef259e086c2fb83ff0ad609440da8057013a4454980883f1082210c3f3876d081a148c106804b00f21d6c08e930f040a4c5e0c88ddea61f06446f0530183de17dc32086af26024c3670f8e39040e3992980d2fd25ff386c1478e30a5fb085c1028e3c841b083468d82051a31083610682191c354b3e2fb87a5261a1eaa957c1ef250a15ac128805724e64aa410c822326214aa670f821d1cc949ce68c8d1f042e348a10dc56b04a2095c02b8677260e399c93981ef0432086c1028d251d4638fc942c617086a00b42fb9223036619fca1452738cee015c7029306a123092c88d4e0584964fda6f1c24b109d15ae12580570ad5331e3019126995b092c093c0392235015e33b8b2f198e096c2fc8255195a392c0938d1d006a040498783eb044638dc7028095012e015c0b081650a82378c18b835b066a39323c0c6d30f01381601a8e4b0202092c70280be9c6f014c0af80909c0b10ac72582230202092c59783eb05f21ab46568cc7002602849578d9b02be05840b28de3116a4bf41bf8e371a060cc498048b58da61134024854103a61e0695482b486ff07d430b804f2855049e987825b04aa392c33b8b2f07d606fc09392ff04960dfc11288b505f21e0408284331cad1e0601585f905f2039c07c81050f02366c72b81f3041e11fc71b87e9051e203426a8e5c916b1ba4730437f84aa0dfc72f478181ce03e40828d9b1cae012c702820e86ff19dc12d82551c962cbc1f5812706fe1ab4730870f0eb211ee0c88cec86ff19dc97e812704aa096c72585f9037e4bfc21a820100562cbc0c88de306fe082c71b8617009a4b3c320437f87d60d8ca03870e824f095412d8e4b0bf219dc6638b2f04960dfc093814f032e393c1f58e5f0c16401497e847b06ba0d8c191820b1c6e185c02692850f562094320876b88564baa23dc60b008232b435d8e57020a4c9a1bfc191262d049e12a8677165e49cc12a80410056096c7258cad0cee331c597824b062e4c3c7268e5f07d60dfc0cb8127218a012c6cd80f9017d049e1f5837f250206f4020840100ca065c8629073212202fc215850101f201e43b58781024e042c8ae88b508f60cc4031437f86fe0eba98bc20103e639640248e4ea5ff4bfc71453119c464c3e12a8e4ea61b1f9c412840b0cfe1902983ce1d1c5e095c7125301862e3932663ccab04aa331a97fcebb04aa39526f1d3f11bc54bf672c82551d954bc60208417223e1062597d2f104be2cba978ce5b04a63a92967c8411086464c3b68078a4f3088c0b08362a4e706446f151a78f4606ca80dd2290d293f8e2f086948a4725dc125901b28ca469c93c8523032e063c93991350d29148e7f1824f0a4549e6657824d194549ce3028e750c0a093471951a7a036519412589771956392c70e82591ca2065c0c791350d2a181472f501ba49225de12584f712ee396c1268e2f007e4eec76a49778496096c128856b9c3a00fc9dd8e5e89ef092c7258e7104aa387c01f93bb1ce910a60f38428887f10fc8fd42ff8e3a0bfc27b446d88da15ac632446d87a60b3c586846d154604bc09f949324f2406a2b5c59d08da2a8c1678b0d24fe0ec491891bd180111b6236837118c911b61e982cf161a11b4878869727d2311c3a884e9143a01bc96291eb17a511b60a783d318d21d4c3c78e9b08da2874939835c88db20ac8ee8835166e31942368c47243a47ea236c82b23ba20d42ab846d02324b3a236c82b106a30bc88f91770c1649ec8688bd30e2e148423682cf161911b62d2855b09f220a48cd8827100225ec4bb85b102f6052c1e78421234e06bc63080c1097a12442b5846d0b2643d48e18c009f6f152c7db527398de0b3c9398b0ca5db1d449c051978a62465a96dc035012549ce06a9272a5a701bc25c80f2a58722fc2a0416d825e15740b652b588de22428f6c5a5025e15748f6529f8b6247ac7d1528f9002240291dd23b02a1494e2d09474a24310ac20484c5224148e62a99388a38b102421d519781aa43f2884c13f21fa0a4493f4f1387423aaa336c6050d1911e633684788efb1df43ef4519a37621c443d9113239a465c28c8a98907705ec1d483c11e2505be7c6816e868f06f40dc83468473186433082388b971e8c3d691150b9620ea7f2cfe51dc607ec5c74fe5837e08045c74fe39c96399c1298e1e9fc317f43464f85a6060a7481045b9a4a616e263bc71d18ed280e27e830e8e83166c33d8a1f0e822182417ca71105e22424fec655044a089c0b347fba21248e20d3c13f034d1f3e7c289e486e70ecc39c83a105fa1c741b9856f295a21cc438851923890dce38e83730f8a1fec3e7484b90962e344fe8b4f058627424fec2bb057a280a393c1810e4d270e4e1800713f91fb67f08fe50d5e3f8a3b7c845127501d63f6876f00e946260a08874983f001c60f4c819902164a8b4c1b903760aba7c2c2cf13793bc677893c127563e12778ceff1e560944778438180da))) (q (q (ReplayFast.packedGroup 6 0x11869588460a3b3267c9158954a27b156c9eb44618802004420180190abe1184271913ca383234c8dfc00712dd469ea57882883c704e40f1518382f632827bdc0c3113525ce4aa8f7b2306168c4bf83650bc6179c39f920d234e25cc44a851f11ad469e2d185e706ca178c39f920d059e236a8c1c5ad06ca13ec2d18ca102f6267c02288da9ef725547bd895b245625827bdc97f132612d42cc8f7aa2c31df41ed51599d1a260a89ec09108c5056e2ab815aa22b156c74645bd8a9e16f27d1c13f1f4543b667693bd28e539f62ac8e8c88c31004201855f09c61182729ce9d1ca639f2869c1ed0569146e09b851aa013178c2f3873f0b464832802c85b07ad3f1e4498d8b11193d960c083d09ec7158409f929e9ea316c40c3901c9c1b402470683171e413a3e11091d8965f2cbc9834e11895650444ac45838b12160c2a04ddf87520e1a663c3b5182d09be137913c97131a2c5c44bad8fae1ed25ccc21d14b9296e2be84a893fb166492091ba93cb151c8fa47ef9a3a34841b58d2489230eb4999443b883a1024237843b0fde12424f0c74d23ed26f669f81f71dc126968de8b8a90ff21fc4ef8090916b2eb40038b98908713a434b48098272434a3e7c35326291e4e2b0874d2701035e06b90fc88432e543c985a3256251d42108809171a2e744f38b9f1716147c95885a30f9e2b72404c809173920ee41d89bc884306042d192b124ea379c2b085ad10862e3499183a920161a4c387812d24e2007405f87bf014e10841df92e888430d4c0a19365077a43b488d838d08a611742c4873d0c2210845e1484387a624da41dc9e1000e2792404c5b3121224145d891bf0fcb001c56e47cf827e43f41d79017025a4b823c9c79317291eae07192608f271eac3c992b10d5a1a4c40489e10cf62e343e791eb0fc920269588b9d171a0b2c35686930cf639c417c81ef0fca0c8c0ef8e451d2a089410b82231d9638bc69786170bea076a3f2c35d1d291f168ac81b28f5749d45d74793973a1eac3c947b3878e06aa3d5cbb10b3e0f145368909120a2e0c2ab883b0e3a21cc5c5479395ba2e742d9800717611e062aa91e28ee7030c25c841d026e1e4c8fd44398a8e1024256841d08711dc62048e9e847704ec11d45078b3a141a3b2c3c307f51d6e7e38f6303e23c6a37dce7923fe3a2a369cf6503fe3d42283c5470a0d15ae70d81ff1c8511560fe8e1a888f13fc27c858b1f5100de01b8134885304fc87e913b02d1103670f833d8626398a19dc3c723cd08ee17e817907361f12113d18325ed086e26c93128417296c09d8a3683a7176c32941b582f6478401e8198833b0cec19e842882b701b40bc819c821726940ad409d8766470203cc06f0ee1015e9f4809e80930ddc185403180620124988404f8c024baa018c0490062378c7474049806215ac128825700ae19dc1258049260e3a7c73382172231012602491270392183c4044049809217c470f8e2907d60104085804f1c5602fc0cb8191014e028403c81d303de082c70d861703661eac412809d0856190435687511c69027620a92910f0a4a4c27984eb0a5a1b6425440799c5634642298078809f042c0208ca51946027468c82231c6e013c70d8055269a02540b28447018f150419e8d02809f088c1f582191b2e0be435d804f0c2e031c0ee87ab0fae51240da8e30818f088c1f5832306b5027635d85f1086e02746cb80c7051a386c08e82951c61047630a8641234e20fa063c1fb0239027603280c1013a012c07580c6821717c4073810101f2041468c8d971c56027402586bb018f042c718848d21ba086c063410b9a32365c21b810b051e386a0dac6d71c69042e30b81fb0c82509c88a4049821606d471680491c51086e3eb87728093387c1f582250cbe012420682f88093387c1f582250df638ac03280e701f2365c04e804b04361ab43698e31091a031c3b987d70d3a18640c880488437086c11283eb032227f422a923c84370fac80241b58eb6213c73540318ad6094402b824b043600c40da822704761d6c6638e6e8eb7085c0e4423b805a17dc32f8e1f1c5a0fac11286fb1c56083c3f287ad081a0be407c8d97013a4b6411d46fb8dd6041417c4227844e4c4203ac04b005a17dc219820f01d601d2113c0311d26092c66341b58062086c2b58251049606d41138d1f253634b2113c24b289e458473741b580ae346402b80311c5a092c2b5821b04a2387c11381010df606d417c46fb8062015c716856b04a2387c206c6e91c69042e2068ca3194a387c68c8e2d07d6088c01a81011c6e1ecc17c82190216025c04a80550f024622085c3eb24f222d2018c21b0ad6094402b824b006210ac21a8431021601e603c840d8392085c10e8d1e80f3387c68c8079044600d470880be86f31574286410b82164c42106c6ed0eb1042e0188435043615ac1288e6522c2348a03cc101020a34aa018c21b0ad6094402b80790062072470f403180f2086c0e4821b0ad6015c0858e1b0bee197c1478e310d5e185401887e510461a6a018c031081a14043878e3283a70fac17c86ed1c6906d61f78e348217015c0858d19021b07ec942410b841a185c02b856b00f218bc10d824b1c4604041f582191b2e0be401a8e3703a6329465185f70cbe065c0c890fd1bbe042c23f80bf259638ac70886d908b6112c15a85410672) (ReplayFast.packedGroup 6 0x221e2a889269107166c9ad48458b3a46ea0f4c551248904c60f4834c819304fc09880c89037087c52e44198b4a10623dcc5fb14ce06c2002c0050006518c85e47b38082326c9b5932886fb17e485e411586fa045488e474b83f63b7a38fc3171e991bf637e871f1e0607e479e471f83ea07c47f646fd9eee3d5c0ff8ee28da71b4c37e8f1c8da71b4c76f46fd83e207d47e445b78b62164c29a81a889e312bc510446b8376002c00f80a908d511860e5911b0ba2002c12441d7875a1ecc0eb80a9049217840dd80e300460cec04f85d111a510e62928fbc879717e4a0e41d7875a1ecc0548249078e40840eb83ed079510be25992b4879717842e8830f039648a47064381a8120e0435986b71d950e0673886af1cdd075e65387b3078e0a1c1fd83c506bd021e2b1808702d1043e16687b903ad010e0bd8043036e40842d881a924fa14c409a810f0b4a1754200901d26321432190ced91d921ac476b415b849200c2011c32107960e040ad8023133e10bc21c93c51d1a04642ad89590a9e0f4c2cc85b71056477482488ff116110e64cf8023085e0f2c1c083d3087223fc4b6443987a623fc5dc88b0885f0e0401191bf133d0f2e1c0815b133e25fc80583cb0e96027c47a842f130625bc476895b0b3e18f421c442f82b6402c4cf838107961d2c04f88f5170e0d4c70891fb105620d4396871d123d0f2e0ad900b07020604011819b133e25fc008801f00320394217888f144e0f2c66c8119264615fc8a1442f8bce1754805870b11050e06011899f0b66001c4bd43218046267c1c08321000e24fa1c0c99f0b66008c0cd897f003e006402280e51ef60e02190c023059e267a0adc15b1269061e2af93808047056c01188db030e402449541cd89f63282011c023030e264a011c8db2352267c19085310046168c9c08e8d0ea24c8c08c891f0e3a4ddc4c44023804625fc4cf81cd064214c42d484010bce175400c85a32702118474685c30e9a24ec385894509d222b4487884525b610bc6c14023839a0c842988011004613c42d18e8d0b8613a409a8011003e1c9c05f44f187a60c8429892ec8643474c46d41cd91b646f446d818702b63d8c495418791b60c84653815b030e07344548923078a243495d8925110d0a3638e81391035073686a85311d1a0f045df92632352061c00c8011012616cc4cf897f0bba175437e82dd05ca0a3416b86530e3e23bc27891f5039a2e3a38fc8eb11ba4d1c44f46fda28a47ba1e5c4bd095e22320c3d115133e25fc1e28187114a166438e88b1095e253a0c3c3c5133e25fc0c389150e3a1664466894e830f0f2c4cf83c5030e153c4bf8595219e4634414882b02321fe441a932324f615fc45c846f095e224438f88f28797267c0ad88a9222a24a41e2934712190c860ad88db126a0c844cf897f0802501c746855b079a22ec2a788c512d2226c25a8bf90a4a2992190c3cb12aa26244cf846d0b2a3d44399899f0a9e25fc8d38320879715fc4aa897b12fe267c2a78321105620d4414919b0f9a1bf448f89090796370a45cc91311624d1c4b648b381ca0aca457c8330efe03ca404c06f238916f68d8915287fb1b8c76443d99cf20c5c71143818ea636ba0adc15b133d0d0e1e383f882b70d0c1b2897f0bce13ec2ee85d507b220242de88b90b5a168c2308e7d0e9a47dc2e3870b095632840c7927105de0ff41fc865311ca0ec40ad88b3115e222c09b8380916718f4767415b944e22cc061815a91cb2394475923911cd22e69e789108b7b22e42de93cf131516f64bf85bd117224468df83d891df244431b863d11dd24464af863911c922e640483431cfa0d9400885e7004617541878ce721c23a1c6fb92d51d32027c8a0480987b20d0c20085dd0baa501c40488b90e960d5c32788f519ce24442d98c1f1d9d24462009407068622e43a5835711ea0d4c40483d903360d944bf9255122237b448a49118e422f9446e891109762e4245cc3d9033625fc00f801901ca22e2469c70b1d3122e6200940719ce3dec6d64883818636b2404c3d90686202444183530e96226a441c8b911a6069444148d38a9e1004a038d4b034a245448992bd122122e63c98992901300641ec819b003e039c072897f01861004a038ce71b590f6646d83d9068625fc40483c511712336257896c9173247c4c9897b0e3a12bc53248939f3e3e1c12c8ef290130d0c3a693e527010f661b284fb101216b42d1918307b220264bf880911a623542dec4bb0b7920264048343078a224c1af874f1d35224e45c88931d1922e61a1874f013e0f1c9f94893a7ca0d0a404cca7068747644cf895506860ece003846c86870d0c8f183b323d60f6646688d50bc6179c2ea8e7d0e161a3499e43b3868647648f34343a3b2478c4cf897312aa25fc1d98343000e25bc77491a511050d0e1a18179076a0e5c1ec43b3a3b2478c4b9895507662f9448b8ee911060b2ca548912876747648f1899f12e6255438e83b3112623544c5817b0abe168c7d188b90aae04e48fe87c31011224e4aa8973133e478c8ec889307661c748ff87dd106a43c48f08a1f0a864562449c89321ae1f6c8cd8fc71dd2362c4b7489391263ba44c551ff85960f6a8fdd3e3268a25b28fac4bd0976224a8f1c955133e48ac8f151e7a3d6234a8f1c97324ea264a7d1c5b11f45478686b94c50fb9)) (q (ReplayFast.packedGroup 6 0x3c603683dd0efa03c22d4c77901e511d623a86748a4f09e476b452598f213ba176c6b51fad0b662548022841748fc292924c820f12a429e92c68193038c158405f80be168490a8c8f18da16cc492807d800e2c8202fc05f01760b6202fc05f1796168490a897f1cf61a5c26f810500fa0d44064407d8d2e040c03e40c99f9a3f2c91487af0d5501f65e585590b4223cc34b92151cf625fc03e81050c762abc5af405f80fa2f2c2d0921512fe39ec34b84df0ab213e42d6820b11e6032402f810705da0b648268526819301f41058bcb0ab21684479921512fe03f473d88bb0d2e137c9f483ed07e20d7c06489710b5219ec16c8bd3161a0a040d2823d180116a631d8b5f16de4b8c59a8ad50aa618dc20e85a90276225a31dc6391fea36240fe8f408a4f2d9c5af92e3164e167c62742d98cfa19ec5ce405f9f9a48a43d794790d56017c3698a211f95082e03e8bcb0b4248544bf8e7b0d2e137c178820b05b21e645518a9d0cf618dc82242d98aae3f3491487af0d563f2c33d8c6117a6311c2d4871d027218dc20e895a841701f434b84df17960d5c105867d0cf631845e98c4715462e742d48637083a1cc476c81e310ee30042b491ba841701f45e585a1242a25fc73d820b155e2f32105c35700fa2f2c2d0921512fe39ec34b84df0e3a0b645518a9d1556167c2a98637083a16a443988b71a122a341d2852724c63b6410542d980fa16cc492927b10c2466c3a1897907360b6476c848f8fca2e7216ccc01000e2bca03ec9c5179615642d093e90d2e485473d897f09be31ec637867b091e2f9c16c82f118b601f411980651042022408c8abf0aaa04e40ab8fcb0f061a64947407d85e22f2c2d0921512fe03f445d93e907da43ac03e939085b331bc33d8c5b16fe23cc31d8f41208a07041f68bb105b241bc1cd8c18891f1a5c26f8c7b18de11bc5e58c5b083a168490a897f1cf612ac2ac84f90b5a24a45bf88f30c76123c7a0869905c63fd40f88f79033a3f2a494cbcb0b4248544bf83511252449487683ad282d25fe2d08559254214344bf4edf815e164a76cc9c50b4248545e58e7b24b127165e59125017643b2479d3d911e629744e240fd8bae23a44bf40c981920f9c07e4e7b8ab2455418e897e8a0b14141d483c10ac9394e2b0813e9c2306ec0de91489c1f17942eb91469c070c346fe4e01837a06dc6fe45b98aa216e24b8c55d02c225c2449c8931c06094c7004e039c063c9a0e9c5d303a535566ae82531aa9382e35082ac9c07224c1278f029c033e7c1268fd49bdf37bc700825304b2392a700ce1f049e38726f7ce251ca209347334899913237bc7a28fde9bdf4ea41278f0c9b3b100c20284a10045362e7788d8b1b3a093c12e8ef69b3b3c1c12b8eec9b173bc49e0825f1f1513862018405004613849724d83814a0922472c59b11c91a8635280230d411c262f487230e120092645c305069d1c261828708965b2cb473b4bcf99162f3a6a5c0311d292f3e5e78efc9a03070415e8efc99cf130c2048484994300c466c8ca11ce133660188e5a994309347174c8ba8d63bbc1288f1e9887096c7014c1f9c1e3c8a5fcd2190b250c5e77e8e01062e3eea5f8c30b0612178400d8248979f51a47c14bc988de220a5cccecb1d7610c47614b9183020e325c7ce3d1d2607d47114a679a3207d468d45bd89a616f2526c06f158d280e298938093eb4fa4670813490931bec4fa8e991092280a4fac9f50df73a2c73c86fb062a37a424c8e9894730e1c8ad838c94432d9c33d8b7c94073a2c71183191bd1276650189d9098e2752501c4d309922d924face99223a003452e49599ca63cbc4ac83691c99264e2d185c693171d442e3413f827e05a2457c8af2689262686381372555260e35886b91ce102b6056933e879f052c1e7930492ff51cc86d878492f7322c0ac47f387da39da316c5550fe64774316497392e603b40778d0c92e7347c0758d9c92df284c62580c3160925b62fa8201217925a69a185c28a974ab49d985450a962ada4adcd010a4d25667978e7a926b417449a9012929f06e40dd82ac926b0db47d34577898e37bc2bb492392463532495c4d313f924a61a8933680c305e4030450d8c0217fc286492392463db2493c5590f11248e1008ee08caf13fc501453388a64ada294c32306c1117622e8656807713e429985290d46293401d84688faf1b34a0a47b58cc250f435b86150f6a1f5c34d491f843e073a48bc6e10d19245601d86a2922717d40fa86170c8124462158096806f058401b48d3886a234a27ec4fd09f24432487c6e109e5243607789d289f700d427d84ff0142382a107c0eb08fe083a47fc619286e23d648c869c91e7449424c850c91db135461748eb8c0a1602473c4cf09a631122bcc4f90af10dde2c883771c1923962a3920a901b203426584c71419203650484d318851fa62be84a0893b16bc299849d0b2513562368c6e83b718640ed420f841e10cc3f4880d09a9237636c8a3891b714fc96e48d3805a488a466c02f232523162aa8bf88f7300cc3dc442f8b3e10ba410c5591041083e2fb820e84ef094413b405787ce015a024c32f00911bfe37f9282917751c401148b980722e62454c2712535120613e93ea815f02bc24048a58b3e2f3a44fd16917e1226e2a98bc8912345a44fa488f89ce4b9a446c3c929a9) (q (ReplayFast.packedGroup 6 0x3c2148c29116dd03c66f380c1056e0e4c17082e714662dfc0788abe94230adc376810b05c20a445b782e7142203046f38393059e2b540788a4896df168c86685310b85042e170810a953716743a2497b8b464a642e1469f8aae04dc4bd410b8dda1ba437186d702161ab493a89ad16de2a6c16d8d2b164e34c46978d0d0cb600c434f82831a352dbe6958d311a1a123463d4a9b9a5634c46968d0d091a18f46254a11859e27324d6c9ad094d278e68a8d1103ea343a4d7c0311a5d26b6252852d04df15f42e1410b8dda1ba437186d70e9a0b6c085826f2232119417389af1b7a26b24d7d11908ca379c4f18363135d278e6f380710b46170c2968531094e43f44f18b6f1bad01c6508806d00e22a6a508ca1100e626da5b7c63d12dd278e21b896f1b5926be81e90471b964114016903882170b6c37686e90dc61b5c6d982e7021626b693a8b6f13ba03ac6d448b7935a2682085c5a31bce49d42e1852d094e042c45b8db701d626bc24689e3215a3d0c1418f7a9b671bb436b8db305ce49d46decdbd16dd37668618a569b8325c45af4b6f8b46379c2e1852d0a62129c87e89dd147e369c0618b6e9b7b10dc5af4db39b661d3410086ed1b823c6a6d9c74d05ce0804376843724ea36f46d98dc19bce0d8a6dec0eb142522de84f8f3d116e09541418fac9b6f36dc6ec81f304aa36f41418dc09ef709547d949d793a648cc4eb46538856194a4c0c98111313dde26489d29c07003401e8e029aef35d46bb4c218b9e30827b2c60904fa1a527b1c4f1145113062608c289843176434a44c1984213042578c1c9eaf12cc2648c309ea309b477f4d77a0ce35dc21a905e9e9b05ec7b24f0380264d7277fc0a52411308661084ad1861381e7038e24937b3c0c4de8f529b8f13245a34bad975a1a726a6cd4d1dfe35741008fd691eb23d46e38d5c91b72eb446d4f4581f61bd22e5c2550b950f2e1e5804d28bd3cbe0378d249b8f371c7ea4a0b9416399a78bc42b09e5172e2e5879b079521d602988749e0726f47818efe9af33e5c81582551e2d2036268880c93ab27545aa806f149d35d66bc9061086e35d26bcc431086635e2794cf2920dd355e69f8d7b04aa355a6dfcf5f03ea3c5a491cdbf12453ca679482551f4136fe79781f503f634fa6dacdb504aa36fa797cf291af207cc7b64f2783e61a7a78ec43506fd3c0e0f98d5c9b8f03ac6e34ef78b624b0a771c8bf21f9344e7128da31d460dfc71f41af917e06ba47ac8f51aee03b46894a0b9dc6368a02cc0a901ca016489f49af93ae26bc0398a0a9de733840c3809680b301640724ef181de3a8211cc7ad04713bb689986809dc703a469240c780aa00d408180c69a9b353469f82031e5135360ff81fd1af126f64de81fd03e2353271bc48b1b9b10ac27644178856105a48cd181287523d607780e91b991f9e30c88f52865102e0dd90f52431076632d8918823b10dc08e40018c2e190441f88410f461f9c0ec80010815286612591ca922707fc2fa8617122620fc42087a30f3a076400090bc88b750149f040c79c6e0254225845b018d133626688e78992239a278c4f114313b6630b86411cf7209475a49198d02246446e4e0b8d5e50e26a9d15f0361133626684c7299128261258692899b28642668a089a13181c9754cc789ba0392275c42b09d5313e0468deb0c9647e205fc24b017d2f4601a937c85f3092c17c4bcba4ee41d2526c4c3142d28fe5268a3f00e228d2526c06d149921a64348b78976f31a40038c8c974f2f440038be095272a3c0038a92935b26dc00389ac972f2c3458b8409160920860038a1c8e6f1cdc58b47498e922e5c56a89cd00da20825cbc7fb14791d265ae88f90e9201cc4104b5d8ff62a52557cb21198e30f2510c00716b91cfe5108ba70cf62e5a39bc737164519c6338873e954b00c47524a218cfa1a146334a0f8ba63f8a4fdc1c10576387a098c7250261271633e8685153d20464088a6292eb4e7c7454839a86a0fda3fdc7fb13a201cc4fd47fb80de01b45a247d987e23aaa3eac739183118963fd86248e6f2c84586949116091cd61f383e91f851cb61678af28a2b092c12693391c490eee39b873507761c6c28b87430faa17c441c44498892193224ac7d90fb61f74400919b106a2a9424a85150a421cb22e6c5cd0e5925c6037807114b108ee1dc823a91bb186434e4505a6da14123f9cd9d2299083e1f587f2805b00b410740ff81fe237246dc6b52891111e2bd84468a6b14d446d46a188061a824b6c02b12d9256e02080988307166c0c149298a024482417c59f105d23fe215928a9137134444d411d83f6047211dc73904750a362ab828c86ff17d41bf48f38c0a406a45bc0651fc9225e256923890ff06ec7c2471582461c52427cbb70f8d14ee392853a90432a341da8a488fcb18ac705453b8a761c8c964469f891a23fa286c50d141d11d642790ec84871a7c12184748f8f11bc3e346a18baa179c35042d98806101416c447d847a11f23e3c4ad25711e6627c887e8f0720043e3431d89f20c7489b46758cf619d2217c42f176110ee2a384ad0875032e01180ca8d431a8420293550045187630e82ae8c77354c2e0447d88fa207a175c2eb0c751df671c8e6f03f6347a3bcd2d105011cc63db82808da725d454046c5a33a2a6233ac4c70d8918ee34586490df1) (ReplayFast.packedGroup 6 0x16cc4d78127087d055e02987510156014c2d989c30ff6055c21f410b8b3a042a0abc14f0156014c05685b3024e270a0a5c1390aae055c8b987cc819f16cc45b40ab887e014c0568065072602ac6f38937058612ac27484dd0a6623b4067870f0b3e052c6068c8718a231cc8dd82cf08de21c458b8801085e4be20a5c14b26de316a0a5c2cf02962bcc58283739022308a0a5cde70956158497c80c1029604648c3842906aa0dcc21d94810e3a2f5a1b9cbf706e62f32067c0530156379c26e88ed075612ac0678bb1105e31ea067c0530156379c26e88ed075612ac16780cf15ba20bc58840cfa2f202ae02980cf1356033c02980ad024e02ac5918af3149227342ab927511da2c142cf87ff10e610e443b40ab819e02ac55f917b1831049e93a8184819f168c02980ad00ca1b0c09384e90d2e170c2a180cf162e011464340cf8b3a0e0c5918a490246070c06787148707011424a41278d86014c05680650b6623b409384dd07061a5c5598b1705ee321a1c1c69f2512001c55f41278302168c05685ad024e13e42ac89df070649d404986970dda1b54a2941278d86049c2d38ab3162e289c639877318a1169e36180ad00ca1a7c1678495a5122afa093c70f0d860eac02980ad00ca16b41c9855f024e2acc58b8a27174a169c643412780ca0e4c34f812725122afc555832905c21a7c1db83b1157e29b44dc8a7d0a920afc06194a503be173467e8dc9092a1c5c02c9250824f0194093836325123c8453681c114b11a7e5918371149118d663b8b828b4f0afc34f450d8cfa1a14585443f80a61d421c8c14306aa05aa161cde70ac2168c05694c7280e277c2299290830b061400c92da830b4b6c7818009002e014477140898e660e42029c08907521d341c9924f030a014c02f82c280a70614044874d0752493c1d683ed07de02b41c98053058732147db8abc830b02243a683a907da0f8c1c9927f250e493c6478c17164232140d2854917ca06149e44089875a0ea43a6839301120b0c02f870f087e19f492b443f94da2e2c5b78ba4858702241d6874d07da0fbc056805305860eb41d4874d07da02b403283930e1e143421089e709a210fa044c2c3075a0ea43a683ed07c602b403283931bce49fc25592870e1e10fc363867d256202243a185a729ba18d476746c79bce12ac1f1927f05860eb41d4874d07de02b403283930e1e10fc33e87430d8e023c09384891dfe3be2363c87910aa169c5138c510c6e1b1a2d3c87b102e21dc882920717ee2c1408c872124222f3221fc42117162e94882873910ee2a6a161c3ad07521d341f683ef015a0e4c3ea82c3157e3edc643805f00a50b0e94382c314664ac421f42c397620b0c33e870f0d263ff2286c67d200d014e2d185ad0ab21a5c23a805308a606448ea405393be13e404b80930b4e014c28647478b3e052444188130ae221dc3a3451b82f2146a21fcc6f18b630645d88c87087e2572502ca49000e2a8a4fdd4b71535270e51e8c3e90074b54743447b9a3e39bc1008e1e8463041470b418393862812078d441178902b60c180f107de0fb405683ad0462017c23a847b175e28c44fd8b7c84630fb495340ad87520eb4953847b08ea017c27c8a930b4616b41c98a231d3248a411892b3015a2f3c40189e6944729b46808a5888f711d434b8a2308f52a4e0b3812f254d200e8bf88031a45288e119822b08a2188c88748038586200a4bcc71d24b522d633d867d15b20b3c5cd480380de10821c1c3831dbd1e0e21e922f12f10a461488aba8c4b22d456d443f90f6205c472442f81824ae21d7c24b075d0a465228007153d099631b806f09a210fa0c1c75101e303c43a68c3f01e21d342d98265152a379c49b84ab09ba309451e8c2f186a4be423794930182060c61b42658b660e4c51e8c2f24ea30941328a93186d099653190e91026218443b927b15362f148d48dfa81e309943a680f11bce24dc25584e909ba316c6378a3318f611bc1488b2325f2524c0608183190d0a4653a851f100630643fc83ab085d03c613280f10e9a49d462d8291146613a434b80bb2616321c5d88c6f08121a1475b8d291d7610dc36d8eb885232afc037829117620eac60c917b1a46189459147679a3e39ac21a8e6e83071f1c0c1880284cb1d341c9927504ca288c6f392f91ca6524c25584e909ba030408c88ed22f2052e2cf814b0f0630346398c5123761d9c3e347838a924f2490393770e72203c29087831809052e51385490295288e13286c3a4ea1d34361482f88de20ba361ca93172d052e2cf8a1313f2288c8dd8873083a11bc43893a31002052c3614b978e1e189474c4b6f8e723eda549c1910f151fee2749197251918968f9835c85230afc8f44265a4ea1d342d982651bce158425584e909ba23b40038b05139a2c442378625105e2b5456e83ab15e60dcc57281432915099693a82cf149209944e684e90d2e06449858b170e1e2e5c0918e1484cb49d43a682cf160a2924078806f1a464a2468f836306ba2c5c15f869715ba1b5437381df075623b41178af30b3e099461592308217167c63240f18e9a03c461f810b0dda0a44078874d0ff6011457f4a3d95fe001c61749af952628f23fdc0f102161b8c3a6828705c20b6c5c68b6f24ea1fec4d74b6f8dda379c078874d152928462e1853d0fd103c608586ed1422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc1a593cf06ea21a45674375a6e604dc5138b71221631f21a5d3cf0e720d4c191881f155a2ad431c889e85ff0bfc1a58aeb0d3e2bb21a5c137069627cc607910b16790d2e09b81a30246289c604910b16750bfe2a58a8513522a1c5258a890b2a134c5c240ad817602b2146c3b9182102b614680ad17cd067e1cd8974815b0a342ce80ad00ae306459193e907ce16941d68057023e067a056c28d00ae02b458f8b1b13962bc42cc84d323ca454a056c057015a0a3417f93b50b3a2a5c195cc1113ee30541dc855109a6046454c88c510522fd43fc919b17fe0d2c8bb42ff9516291c55d89b7156e16f497b428d81760a3417f831b95ca16cc41042ff851a015c17f8ae1279e2b7a17fc057015a0a345f282ff0aae167418d886d174d0c6e5dd89e9127a068c26990c91766046441491770ff2466c2038dcf100d0bfe53793cf14ed0a362ce85a5075a015c14682ff023e2bcc17e839b15c50bfe2d98057034b001c0d28c00851b1c7402b824b0e8204e42ab8bd50cba2bb446788d11632272439c887103de21cc17e839b0f9a159c2b7856910be218414687c30f960bfc3de919b06560dd418d87430c36197c75a85f9107921c65ac8ace8cbb2f5402b865c8e8302b402b8bd511062a1a2cec0ad22890ee654581a315e102b61d680ad298e501c8d6812f11d20ba430580bd25d60bce89c90ee815b0d5c1d6805705e616cc2d18de719c212ac1f383f1023e02ec387859d015a0ee44f58b3317ca0b241cd8fdc823f472408f8308815b02b45f2839b1fba416c3a089bf05922b023a0cc9905922cd2056c71d073606940568b168b3b30642ce8adf000e2ed22cec71d0b3a2bbc575874115d116760038c0085e70bcc05d887087730bf4387839b20210bce02b888711222f847e08b1b18fe0e6c0bc83b90b3a0bca448c14f1122207c5f28bd90c721ce444fc39b13f5224638e839b034a02b4589488795da30440038bfa90e31c3c1d693950e1e0d5c02b887113ee2d0460a82c91db60fc473a487186ae015c5ea89e916522f942cc84d310e1220e5218a77034a2ada43cc8e91c0120be75086c11d45207e40f835106ae29da40fca5506a62cc2282c9a306a6273a24fcfab203111ee4da89b70c7227ea1e0cfdd21963f5a1d3c39b0a090cce8ef8a9885573f9c7ee83671f7d033623d882f1a32080c7164057874e0efc11e838727420b5c70880cd00ae060405d81991b86044405e858925d2345c1a98333066a0cc440f8fa9055601748804145940a2afa066c3a7019a0f042b28145177e02f421c40cd819a060402b83a7077e38442c2823d05ae370c6ef85890176220c1a9833306020cc419a82ab017a4df440f805d10f2127c8e88731176e27245849221160121e61df823d1bbe220c1d393a103020c041a98fa890d32724589885580da4a22398c869159d03361d383bf047a370c6ef93a10e7603341e28878819b0efc16b823d1bbe220c19883a700ae0c04443888d066a0ccc1a980cd0e61207e11e82ab01424e842c28025103e33fc2ea913705011cc61df83a7047a4e8405d82d7055614e4050858503020fe49918fa90e9e1b2c08c881f0e6234cc0d19369147e26ea066c887077e0b5c11e8ddf11060cc402b8353074e0cd41808333111a16641df82d7047a0aac1d393a10a72060405080bb0b0a0fe49918fa90e9e1b2c3688119103e1cc40d193691a6621543c380cc910f015c441835314b20e9c02b823d05ae0efc4418ddf066222341a982d7074e0efc11e82ab07f214e43a786cb0da21cc43be8d3303ee080c7be481f847a207c15586a501c9220e1df83a7047a4e846e1873b1bbe21e685f932290e3153c5c24855812e01c43be8d2d10a707e468d482f88f607fc0fe8d2c8e531664036878c8a0b0b243844057813e14141d3805706a2060439493c49043001c5e9480d90422732282c80d013e169486a85050a623a32406c80d1646323404f8357157e4f1c0d14811826e28cc9018c5b223e45dca518dc2901b0d441ab809f10222c7404f835106ae2034408ca6103020e9c05d93c50232204444383b10e5120469c78bd514e6269c2648a64901b2f5457242619d5609846fc430d861a485a3c6c551026e1e348c541538aa204dc0a9918a900f2f545da4061957e01845f347fb8cc61aaa105caef15e2082c56147d98e3a279234fca3b166e2bc2121c69f2061071e5c48243038d1cf66a38d848e6b0b24107c20f0e111c863578ff0838f071c2f6471595162f5453747098fb2399a08ec6b502391b1e0fb8eec818f084406342f585ea313a362c24d12250b1e12582c68a674e6429945cb83e6172a361c0e710191a862f88e0a84871cf4121469f87c61cd229cc0f717a114d629c85348bd7014c8dc45cd8bd61a82021c3e700850b6616c889e8b4f0b64448449580a6399a21fc5e70e1102761ca809c83b707cc0ed443b8b42249a21cc0e300464c0a123c73d048d10be338859288530b3c60c4383897a309a1a4cadd059e2ec2161c5990d89055e2cc8df52409049e8d190e72346132441487f910a503c60188ed680a7014c5ed40ad8b3a287c1a49204815733ac0784053815a014c0558157152a38246f340ad815a0b0c09380ad0156014c1c98937021637ec3a2887b102e30bc61f88071849049e0558053015a16cc8de89c2815b055c0558053015a) (ReplayFast.packedGroup 6 0x31bc6478b230cf6471c09c8c1902324bdc3c8878b0ff2339c64340578282155c38e81a500c2067c01484910b66015c0e18b0d27a22bca0e1c00718da4d0462341a580c2067c0a085a328ea06940148c6f18f62c8c2cf91c70faa146c60c41a582821c7403080290922015c0d2811921a248944308b0d16422bcc8cd839b293d06961d6871d0b46157c2e1802921a2047c42f8861068a1f0c874827103860fcc0d283b10f0a45dc4bc87b70c1a256c299934e82e3001c58b413982722c8c60c8c5b25ee05c43c041a5981a08ec58b414180c216cc0a28061075a02d40148491017a4a1c6f384ab034a015c10581410232323c6378c871832316c33d839b0e8d0506a0c8141133e0732105c5a328ea327c01181cd02524684184870f036e485a0e6c5eb10f243ba0d2c0610052124402b81cd250e16cc0d28736839b00a41d685a3016a1244a3a8c9f004607348d085d7036e06ec85041cd805202f424883ad0bd605f487c419f80c216cc4068a3282b305648d64061851a01840e6819f17c22c6c54b8c12833f067c03081cd157e154454c882722262f9c59192f718310736148819f00c2073455f8b230b32068c08c83bf10210186146829117aa0b5c2a783ad041600a403042d7833e29f2146c3ad00520b5c6f9420b87622a64413911315ca51841df8bc0839b0b5c1d680291be60eb401483f3077e0734148419f875a00a402b819f29d6082c3878ba284170eb4a7581cd839a1c3c9ca8c18839b2f549e78bc0833f015c1d68029109105ce35d8fd6824b485c8e485908247048c29e842710ad048e87184a90b1e06ba038c0292435018641c83f280af00a48e340438b2e16546324029875a00a4030805700e2010c0bd85b1013e16940e6819911fa0f9c74188e927a624c2021c3ad00c201c404f85a502f600a417785b100ae07340cc83c5023e0ec41fc8e83008623a49c3407182460186014806105de0eb4199805700e201841a8873116864f3c5bf40618052015c092809f00c205cc0568b1c82e705cc9e78b2282e72b7c5ea8af080c3049404f85a506ae00a417783ad00ae01840569191033e304a030c11f041604640cc8173051a4f3c030428d8b321c545ee8137201e462c1038267076218c4413420b8416068c179420b83461c52092c0710052015c1af879304161cc409293cf0519082e5698acf158237b4561412596522f545a04071817601c2056c74d27d101c60568029075a082c17f835300e207bc195812486671d34a33412587362c74092874d1de628fc6be432b976e1d34913407183de203451581250e9a3bcc1cd80711af90bfe10581ef06be1e4c148cbb71639082e148835304160bce9e78abe85234f3c591828d952e2f9a0acc12f26c60bca056c0ad00520bbc1d6805703de053c1af8159110e04943a6809727d20fe438783372006364c0fb8f8082b3154454c882b23ba20d42cc89f900da1e340ac921d15e102b60148057015a168c91a81250f261d345418a7f0da62a2c9f48a81083a18f43f88a84815b015c0568353151902b602b888717822f5460c402980ae0eb401480ad051a0b5c1a183ad00520f148a285a5017a05ec0cc80b5088e16c41f390cd008614c429e853f1d1a0c745de8ef6851b0d5c93f91ed07ce1c3c83f839b1685048e1e28ca706bd02b601483c5194e07bc1af4029805202b41a88b7f024600a405680570176323c1a98abf051a0a441cd873514650a4634b93e907e20f9c2ac85a30b5a0d441a989f700da0b2468f80970f32277c229809100aa494c392937d227a0acc91486aa851b0a341cd93730e6a289a146c9f710aa302a091c029015a0d441a9805702462d045bc8a5704171ce42a8839b0585048e01480ad06a60eb402b80bb0246082c1468291145e2c7c3948c8885230e6c38482c9145615442bb8a1a851b2bc409b832a84172a2c55d83a7136d048e10581230522320a091c12326e60a32148ca2718fe2c5403684d30b324cb2105ca8b15762ac44db892b156d00a605d8028819f001c56a4029819e00a4056835106a60eb402b820b27d20fc414882ff15aa16cc0038b6685ff0ccc1a582ff16410d2e03685590b4616b409b923f0ed221ac1cd90d11a4a1c5c3cc43338b662032148c29116862bcc09b923f0ed221ac3398c16852316cc4e0800713dd082e06780ad06a20eb402b870f272a082c57589c110aa2b0a105c29104160dc459d429186e23022105c1372216289c9ff92130385033e01480ad06a20d4c1d68057019e26845228a3b146a1ce41cd82ff0c720fc44fd93e91481033e01485b3015a0d441a983ad00ae001c10593e907e22a04067829105fe293a148c5b305210bfe31c82c907360f02105c0290b66001c056835300ae1c3c1058a81052216cc003835106a6293c1d682c9073641fc1f88fdc84170d441a98323144e14144d4839b0e7211ea014c2ff015a0d2c1e9805706a200a41058aed16322724567839b0e69082e02b835107a600a40038c67000e04dc1a88a1722161cc2014c55700524f3c2cc89c10666082a014d3cf0052219c5fe40298b32462c415883521a21c6c38c851710521fe43c681a30052140449e93ff0c66237c59c89d911490d2e056835306460eb402b834b1366207c54383a715690d2e02b80ad06a60d449e7854f14962a245c08a9885ff015c056835306a2)) (q (ReplayFast.packedGroup 6 0x232449d88ad00de1e32008c01f0802501c0228e7d02aa0d7c3c788330efe004400c8e8d0ab6024c01182cf113a232c440831f29c901162708023844205040d08155003e008c7468e7d0a62035c1af8045119624f446a4141803e05040114221803e1004a03801f1cfa068400f875904423a3400f8401002217742ea80190a86156c04980710c9a13cc85190951b0e36746a784350d32222c4ab895f05960e9a110c1a10eb217542f1868d003e251c49f894924da445427941a18342007c73e8378834305543c788292336007c2009407034200a40438a711161068600f85a502aa10040d0882b05d2144c08c805683431e3c0aac01f0b4a10041748513023239f44c785991d1a156c4b08531280e230401181a30b72235c03780d71129007e0118155044233cc67080110032168c2e080930baa17740d0864d003e014c2f3870b080242d46c9909d20fe10d44af8961111623bc1d182cb010e0b548014221803e0f4c3a881a18342055200fc01f02aa22ec1b9893e803f05541ba801f075a00a445d9270803f17542f1868d02aa014c01184010022101400f8ee90926135c1c490151b3a0a541508cf104420b4a1d6c94d128a24eca48894886eb05541ba874d12a90dd61ba802302aa13742f385d50e1610042f1909d215611fc85c869500521dba1bad27502ab0dd42f385d50e1605521d3c45b0ce90de61b9892506bd0dd601485e30baa0dd4347874f11ee179c2ea870b21710dd62708373805249c20d0c02309ba06821afd1c1131d0c7e011840508060c7c06083ad11950d262cc83a122e90d0e12f8f0c8417082c552433380a63aa2021c0430b7509861e880ab1cd106863528d9c815b00c47528e510a2a399a043c1a1010e2e341af835323e24a9a043c1a104c2021c1c980ad153220cc3f08bb1059e0f5c1d8927f15b90986056854f176107a61db94b083430dd404383a9171a0d240cd80ad010e0ea45c683650726240c4838a6d176203462a88a9910661f841eb882b106a20a48cd859921a252b45ea83ba810f021c068890513ce29b44d88ba5010e279c0688a6d015a1404867918f105204643fc90e9233602dc5ce88e50686223c5ca408781a202b404381a1171a166453681e91052466c8e189a48343021c06880ad14da47b49b68ba521ca2e2a043c0d114da07a45ce882921d2021c5ca88e529262e92043cadd01a229b40f48b9d1052466c3fc8905121205645d283330686034453681e91052466c484890502b22e944228b8b030206642bf857d21d202b42a28b9d0b2e140c20380e7010e4b843df92bf071a2e7c1d881a0810f158c0438035007e14f44c684630dce09820f4c0ad23462e72068c373105647741b9837506f22e942d2818101a202b456e91af03d103461af8375245a03040688379174a039c05688330efe0e9c5ca83ad80de133c07943a7a6c64b821bcc0ad166e2ec2068cbb106ea0d7c06889e7008a2e4c56e40d186ea0d7c1de8565015a24244f394c1164e2e742cb8b370f0e2e945ca80d121d50dd65c580ad279e2ec21b9d05101590d7e5c18bb117aa02b21a1c0ad0b322ebc90f84c725bd0cee088938682630f2409891aa866702b408c918e815b2eac5d880ad06be04649038815220e0ccc1a1833b171a10842d18373175e1e4c91a8a6d173a20245cf437397562ec4056835f0232481c8748861102a441c199834306762e3421084d10fb2226c4f28b8314da14842b08b250f9d0d7e5d58bb10b46014c0cc817b091d0cce5d584210a8e154c2aa8ba5066629aa1a1cbab06762e342d189e7242a2eac19d8b8d00be2e945d88bab08422e74a488bae8463128c06a80b1004625ec77184e904610cee5d88bab015a0cec1a18b8b15ae06045d580ad0b46014c56e91a90c6a06621a1c33b175602b42d1805322f6308c56e887b02f6205c341819886770cec0c083d3175629b46f384590bd60b3c274812d15ba4b8497c433b975602b421084d506e62e2a07ec5990a3102b65d2833b015a128c01184210856014c07e910321d502b605689e686772e94210842b0d2e02b402985b3107613a402f86930c4a25fc5c68637116a0e848374333825e1084215878a815b16840298333015a51bc19d88c7025e05643c5433b815a168402982fe815b1084215833301ce014c19d834300de2ebc56e80ad171a0d2e0c283a11a490d0e51b8a69068602b45c6434381ce15642d0805302f64e040c2869703321bb409992e10742282a19dc3330ab21ab41a18a3725da228c450833a868701bc31b86ad08560ccc073869312fe2e7456e867b030a3622199c5b3000e2e72195c12f0f150c6e20e84b50a9a04dc3ca940e85230adc14882d6861332741848f4b04ae3bea184c25304be3ee217fc12f202d0bce7bc81f31b110bbe1778fed1fea1ac47fb42ef85de1aec35a8ffa85df1c847f742d79e661ae435f90ac85231adc36090a4851b1cf4260423b84ae36c2105c4f7049e33620e6ce3507c2093473041c38386096412f8e708387387c12e8e2e834b39941018d22833f37044ee40cb81b2032a014c0bb0051050626d88fa80e301c42668a0d149a28a209cc55d0f4e4f6452e837880e3239c3618c53098a319a030c0bd0cf1015e8ee883521fd00a601483ad00e100a6146802917ce018418d8029851a01840cf8141034a015c014849118b6) (ReplayFast.packedGroup 6 0x5be008816e85fb004445f42f1802221fa174c01117850b8e0088e8285ab00447c642bd802252820a3c011028d062e008818a8503004487541e3802246820b8c0112355035e00890ee81a7004487a4089802243da03ec0110bd90096008802480bf00a4043805300be2784958930b00fa02240698c6f0c6e1a4c33e80d718c2137c679817105e2027c0f190d9214e41e484c8ffd086609646c7944f1e91078e87d909e82e300a4043865516ce0af482283f11fe9035e0698c6f00be319403e8029010e19f44f08693124a2c342d580890c6e0a0455184f52562014c20e81e317a60f0c3f586550e1e42ba069c07d0112034c2048029010e19fc02f805325624c2c4f08029010e1a4c1d2906281a7017c643892500be16cc0b84089a562311c49292b1160a16cc00392b118b501f649292b113c216cc03e8b0318ae001c622407d81a6017c02992b12616168c4f0807d18d612b46418029010e1a4c16a8685011246bc5e4407d81a6278403e84ad18d901f601480870b66017c4f0892500fa034c0858c6d08de23942048685254901f603e8c6481a7278406b80d300520e9404340d7a56216cc6248c57188a128c0038b0281a7017c02992b12616278406984df18e21dc462f40d380be014c958930b13c20a040148087251a14c434982d505c6035c05d8c7101a62a9a171c029010e014c02f89e125624c2c34982d50b6601f463642d598d6320c204868520c50a0600b89b10052021c140870f074a4d7c75442d3a8ca44d2140c01713624a9a121c25f1ade07cc7b3423d847a3d041298fb0847b097c12b8ef4846b412c79182011ae1089e1278d3883af00a49fb41cd8212513410a8c210de506ae1858e0c834308f40434195885619420adc3d91bd105563028c40806300ac0f983ca80430ec40148087039a38d41298e608017056c0ca800b00420d443b2402183920552005c1ab0052021c01881d707be00a404381ab05020ea40d080530e7e002c0aa84610042027c1ab850d144a1e5c4e241d78052021c0d583a903420a0417e819502b6002c1c983fb0762075c11a836f078e1f44113850c83af00a40438f9b04a23f3a0adc15502b60ea4014824282b700a404380310355002e0aa81ab075200a49dd800b0052021c914815a8357122476b83ed09123a520cac0530e9d00861d4802902f606ac2358021032a075a161c029075208820aac3a902a90a0633e8be482ab0a040aa83eb091200a46a58086850300a40438155091232820aac1550cae1224014808722d61784835800d0f7e08841718cc883431a1433e8bfc82ab12240d0828105860fbc0aa42c380522f3c04342818052021c1f58ca083430684140802907d612240438cc922d61744014858104410a06014808709120b4c1618289050e445c029828085a700a466e8cdb04410b0e0c88c43062d0686014808709120b0c16983ed0322068478a42d383223832161c3eb07de414a140c2e318f214940ab8e9084870b742304221a22e02940c7819717f1055e1108157048612cc25e8c6684873d8c110c4b1044212ec25f8a16844312c450a84d318b9055e63a84f10992317a044c39d0302305202bc0311d85008688b829d243216da00bc057002e252c00b8057011222ac01081b7037a23a42cc880329cd022600b8057004223a40db81bd298e250c401918e80af02240c880568113015c1c980210442090c1d888d902f649fc4618551037606f40ab82c3011224c2121c0210b32015c1c98243050215144c385e91032230a140c599072646d2121c5512369088601080fd0442090c0dd81bd0762261c498886503020222110c5e90bae1694110870d25e108862f485d72715015e43c85e9036e175c0de8057025e1c4c9c340578042088443c811900ae4f3c45e83a10aa2055a02bc8a70aa22a6441580571259088601088310e6615fc2b283b1044223641d0886507ae261c3ef82ff239a41444614221874216641eb87db10b6466c2ba8744813b0b540434021813a2644029801703760084110828102f60b4c49883cd14710b4e4a8891d00a606f41ca8cf68503236400b895104870ca44cd4221802e26448f988d912a20ecc4cd409d9322014c00b81bb037a0ec41c38951126202741da891d1a2e23620d0c71f1c3105061408d8b010d005e00b814107c60fbc01481bb0372068470782ac8343005c0a083ed07de00a404381bb036e2f3a0aac191183d05060a080290bd217942eb870d0d2a00a404381bb036e3be20a0c91b002f00a404381bb037a05041d285e5036e175c110801702aa068449a8f1104aa44b47c941418052021c2f481bb036e06f41218d8b02820f9c8ab9216828300a40a08086848700a404383e902830e940a042218052021c2f281bb036e175c34a8d8a828300a404381bb036e3cc47d38899049a0f941214017828206ec0de83870052021c0db800f0372005c17182dd110a23840e08f251dc20c94485834706a6229c048806d1a7d05060dd81bd070e00a404381b71f223c440a081c105ba23820d0c1550052021c1cc836d20460fc482e41558052021c1cc81bb037a3e5c1f88934828306dc0de896a816b02d404340bb8b46014c80b40458176021a011c01103764d5a00fc3ab010d004601185cd002100661cb81568023011400f8401280e3a342ad8e7d03420d7c2cc80111112))) (q (q (ReplayFast.packedGroup 6 0x168c0ee84610436013426e8d2b1bce038c14c80a900a606ec1a686450c9208ac1a383d3093a12841ca817106b90f4e2d1858f12d10d3626e8de70b6627541a689bb000e276a10dc5ad0436124c2c3858d07c50d3626e8de71b81077602684dd1bce0a1c011847901c60a6406c85b30dfa1184117919f1a56277451f89d5000e3762026c4dd0d4a0a1c011847905320364029804d0de64d44334874d08c208bc41b919f13ba0dd4303804f16be01de1d18d74809f2d142628b46809b0d3401180d90d4a014c23081dd07a6096412d81f1006235ec83b80ef009a1a0401587a90eda01dc2158433009e418a1e9c1dd00460d3401886a501b20a1c01184610916014c21283d31aca097c6ae44259fb6097c7fd43d383e61ab43f3865b074a3f620eec6a501b20a1c23c802308c20d3426e8de709161ab41e98d3b1e12013430c8f0d0e9a1b6c783865b0d3a1f9c42681ef0ebe3bf429481dc87a71a9406c828708f2008c230834d01c60a7424580530d5a0f4c69f8f2d03ee1f9c32d8f2b0db63cc21e9c25d09ba014c2d980310dea3c046a2874d07aa03bc0c1434d804611e4143829909ba014c1a683d3084a3b8476e825d1dce1b6c4c9442580a610947a9825f1eb61b6c7ae442580a6096412d8f6f0db63dc21e9cf591dca09647b6434d89ba1a94143802308f2038c14c80d900a616cc31786f308c208bc41b919f084a0f4c1a6843114422b1a212c62f00a608bc41b919f07a60d342188b5487a718bc41b822f1a6e3b7421b890c869b0d346848f54869b09646848f6a845b096479c41e584b23502092c2591e6d00c633485fd06e9008e011803108f20a1c14c80d9005213746f3835d045608b432580bd25ad008e0188241050e1a9426e81bb024a07943918022863f14b426e928c8047038414e8299037613743528287048200c409281e5017a02a40dd8023028e322a092c42502490796185807d0c921bca092c64503c900c60d0828705320a7407086a5037600c41e981250d4a13741b9831f00520d8c53c8a1106990f4e26e83d30de5124668d8d1f03e234621e9c053037602f42d1927501ae170c0e9819929a20f4a092c4dd1bcd00c601481a101c602ac23c828705320a7406c80e10d4a137401891670de500c6014835b09ba459c24881250856379c92e8f611e3235ac81a8fc5206603bc018412580a600a41ad81d30e1a0492248c05300520d6c2ff812488f3036452f443d8142016c012418b83160e3a202cc97192a164a1e9c52f20750c6e10e8cac85eb125c23c42ef8c2e39ea0eac5090e1d06a60ea89ba822b4a043818115009206a20f4c8031bed075603489d083470cc419782ac81931a94064417986e61f94185413b82560d7a093c0530ea50486029812700d2048426984bb138d049e0938c31097e2802093c4d3097627fa090c127097e0482093c053161e01a4618402d9c6238a46cb8d19005a38aa090c053139201a4500411b86f61012062c0530eae3a22034c0c500d205e41da83930b324012034c0c507a6014c3a980690852007c3b183d3059e28cc09388ec80d310a403480c580a60b3c646406989220b3c82888330fc201a400f843d191d01a6167813b17ce1244167839320a220cc3f083dd056e16643c681a3023604840f483b102760f4c00f82bf10fa007c0298999133a1d4c5198b7f03be0bbc17a8c7b18b601a418d80c50eba1e940ea8e4889230b3c55f448fa26a181c1ba41e98726154409b886282770e4c1db813b22fa15bc0f444898cd20dd223ec11700490ca609984f9057a0c9402e832885df1a94a7142d78be2185c0fd864085230bbc14886bd05ad11ee2f984310c2a2f7a1b7c36f017511d62ac92ec8497092c6c14221849608820e6c24b0399021e1258a0e80c30184043446f93e2021a0e3c1c7010d00a6014808688d7092c97044638496334a230c24b1dfd0bd612582f4868f092c1a3445b849611d2222c47d010d10862938086883b1de404342eb85d6021a205c24b225110161258bf08807092c8b644018496212a185c30b010d0fbe12587d287d3092c47943e58496459210cc24b04310f8e12592ee836b092c0da43e18e5e021a1ecc24b224d0f3e39380868797092c222401d849600721e3c24b29110f1612587be8783169c04343bf84964bd21dec24b289d0eee125912287734dd404343ada262021a1d5c585010d0e9e12593bc873b092c3354399849644621cac24b222d0e2612590c084fb09f404341c5838a021a0e8c24b03a109fe13f808684f709ec043426784ce021a135c26b010d09c6138808684eb09d4043427984f2021a136c26d010d02f605e808684c7098c04342418482021a11fc23f010d072e12581ca86f31a2404342db85b6021a1bac24b0d290926125824886e71a2c04340b38166021a05cc0b9010d0dbe1e682e2846302dc118436d8052021c1d28eaa86bf10e4192435788b21d6206fc1290871036e97c80bb01b6037c00b81e282b3531ca03815920e50d4e6558353049e093466f435399ea094c66b43519ed235cc82a9057021a416211cc7a30471070e0c9926e8263070c7528e2504b6399a008c01102610566008815880c3004403040dd80220372091c0110245071e00881c6868f0044205432980223bda192c0111dc506be00881ae863f004429d431780220f3a185c0111711) (ReplayFast.packedGroup 6 0x2fcc827450d8a06141412f8d911bba3dfc8588f1d2135141e02092688a0b41ec83a90651ee204346be45039e8e3cec7758d49021a3d2a27bcf3520ba097c84642e985ca0b841ad84f683d706e40f582e889ef01a416d86e3074a40c211ec06905ca0b841b0823d0dc640c416d82e105ca0d840e5823d05e61b8c7ce82531e450bce24482da847b0b8416d806903960fc20dfc25f037e0a0c179820103ea35420dfc25f04a606fc11e82011ab11336034830905b507ee0fd8e1a885f0b9c17282e109e627421cac395085d013e02789d087270edc56a428d873201041e2824283530a3404b8b5d1a5501a603482db05ca0b8426681a9072513d67a38eeb03f63522279cdc7169913360e08b5280d306a403482db03820e4e71a82e5024d072617282e106c506a617081c880d3014c1708b7b05ce0b844ee82e1072601a407180c105b60adc92594a52366454c25e8b6080d30e4c060806905ce0b9417082b70352492c564439385c201a426692f9072615442a78a5687270adc1c98be307b913361708ad48983086415a449d8052014c23185a30939082e01f820a897f0a2418444b587362fb48cc9289026e01bc57a43f98cde198c0a043f793a62b1c0618b5687eb014401243e790ea035a1c2c40b04e108360eb820c85a702d401242118b22044490b420b83a200a20e6c46519361ecc211828080431334924802905a606444c082d30042082c0c9818d0322492401483e707ea19a423d80f7020612fc36583750566181410881cd06624e1a19dc03d005227d402f800c84170b4c0c8802904160fe47558ce30969082e1c282d3007a0644924820b0cd2005c0148a0906ea1b8430281090676032a1c2c2d3032200f401483c50159089e1c28259044d0b4e16991670cd200a41ba8605249200a41d483c79c6639d412c8ea887230cc4a2642d380520f1c9248def031e065c47582d307210f1e010935f004200a4a66809f090237ba113c2271a7500860148a09078e00840eb83f719c60fca1fbc02107eb4924105402180420fd48b34021a4920f1c01083f68417075c2608029015b082c05644c189820fb41e3c3c71d3113060eb8ca100510b762608ea280e312ac0ab90df00e1075e26681d6841f395c75082531c55075e10782dd03ad13c67158ec304be3a82270c52d0a62018a1f8ce231d2a097c745420f87e20adc0148e23041e097c74a44dba04e40fc12f8f1a847736e46da825f0475095e69c82571a8908ee11d8db8899b00a41728a08898f181474c44c19cb2094c2408e2c897f282401442e385c602ea11ec23d1e5112ee25d8fa5149e2d843b98ac88977294c566877316d1006e334838a801b006c00680be8417082c25ac4b504b2093c9248e1c896b392c12992491c3d12c60209406895b00d401e8166805b00b471744a39a3a094c68c449d81ae0662249ceab1dae097c71a40d5802e02c405b80d5064905260a492a319cd11ee0cc803d078911e63348690887b165c71d4439a4760f6a212c46324b90f8e35a847a8443088413543d3807e380a107c20f22fd0ee601483b884571c1c11543cb837210f217fc5a505fd0f1e1f4827e87230f9413f438b879600a21a5c3350e090c0e1e4856501a60e2c123830300f906f60de870300f90ce60fc8ed88463182430186ee836b0e7c16d41a79752119432382e8830b162c7a68143072205a40b58035012a0ce48c4414b8462036a09dc5d7036e17941ba8d8a8217210c09d40dba4ea036c62d80db027606d40a5927501bf314405d8119240e1524874881310c221dc3e68c2317ee46a45e640db827606d40a580bb01b60d2c06f8119240e204c43b88150ffa042c26a84c508120f8a06fc34b01b604ec0da814b017600f493a8053034e06146f384dd01bd061605d803d0276069c060834b01b606d40a5811924ea014c0718184834f005c0bd81a727720c9206fc017007a046406080df030b06141e98aa107423cba1a5c0db036a052c2a380bb0232141c874881310c221dc6118a330f9a27e48d489ec86530bc419240db8276036c513413b884a02ec01e92750d2e1b8437680170276014c05a80a5078e050206dc425036a052c93a817b00a6036c05a80a1074625ec0d386ed030a282a06dc0bb007a49d406d832906964a5497c8129130a10e21a5c0bb007a2ac445e813a865306d40a5927500a6053c037834a81b706d40a580bb023249d402980db030a124c0378f2f1a4611e42ac801706ba0b8c19c832888f30e5c63284c508f203049308c0c8927154c05d803d1566156434b84dd002e0c9419480c10e2e13544278aaa88f301bc2d44425836a052c0298f1287c7120c2b894ac87a7052440788010f8e2aa403788fe836b168c02980290e9a280c0da414b987e30bc93a80bb007a281c0a58501082a0f4c61284c5081230d426e870f21250f4e0a59275112e30920a5c0bb0232168c93a8053186e0bfc54a8c2500de052c8f98bc4870b355469d41e583ca357a1a6c6e313250d1e1cf8b5c848735e41218eef04be3e62121c25304ae3c7a115c3850ce1086e2be893883bb25cc7368da701d234aa0b8c9cd05ee28ca011c4dd0d4a008c4d640a996be1314476404d9ada36fc02682430e9501361218d3c8047137414c828708f2379c02680a9004607bc1b1875a8153168c91a40238d4a036414384790046)) (q (ReplayFast.packedGroup 6 0x2a66f3845909d224dc2b085a300a616b40c2819880b3116449b832b2616379c67086e70e1e02a405780591d7902be49b83a1184902a649b832b0e1e0cca00ec4591bce338436a818309d2014c00e81810bd604b409480a3848a223451c4059886a3b3a00ec0a3126e0cac3878ccb1bce116427480db0b66270c2d68de708b2137449b84e901b602ac2b0819d06aa0074195870f19c21b540c1805305660ab402c833501520ed415582c515a902a63968c18814724dc195870f1d6501de2d180530b5a05040c680af0456164a004c5a5001204cc039407581ba2074012407382ba0662008c28d002101b61b08e8a809f067c0398a1300da2a72026c0dd0fe500ee0bd8316805b00fc235401185b601a401680a900210076a288a06802301d4026803b003a050c00886e50dbe013c03482e705b60b84006811702da326c23282352086028c03b842e822f0dd4043922927060c3c888832f23b501d6026803b00221b9436786df005a013c03482e705b60b842f786050c0e4ff49c1807506620e948558d7d20fa04747b8407588ca08d482183a51796028a026c03b00d20b94170804c802300ec03482e505c20044026c23d0ba618141084011807601342638075003a005c0c682e1028601340348011109101d601d801d0286013401a806905ce0b6c00b85910c0a0d14231800d01ae004488e404d85b6086401d86cf005a00740348161009a2f741978331056900ee266802d803a053c03482e705b60b9417081bb05120a141438283014a00b401d81710dd21bac0268143034e13dc03a8601008210640d480d703c600940c481b5022e0c141ca41b59922510a0d4d46d00c6188494b4171807600b4141828700d20b9c16d86ad02e2141c2864171809e145201dc01d05b60b9c1e284b105b60b9c0348283005a1b7c37186e5009e0b8464d846505e61814855803b01460e946ba403b838213d2016c283050a0a24173823105b5007603482db005a124c034802d05ca013c1738eab05b60b8436f86cf0dca0074143916700760f140c0804108f611942be84a5073e06a201dc2e71ea1007617082db05ce01a4027802d0dbe1b940b88eab003a118c21284a3036a119401d87b3008214dc06b8419091d06d617382db05ca0b841a34171841e0b747558607084a128c2328437010a028a016c2e5005a0b8416d80690dc60d8c121402d805a01041739268805b0b9c016926905b601a4054c6e3165d00b601e802c81472d6c7bb8b54805b0b6c03486e3014606642be8b2f050e0a0c17082db05ce01a436b86ed0dc61ba405480650d5a129401691eb009900b623284f1005a05c41fb8da282e305c412f8b988147028c05480650dd21b8c37686d700d20b9c16d82e505c21ab40c0817b165e0a141438283049619640da87490a263a720dac465008202fa054c2db00d21b8c02780a90dd21bb42788b2f085e0a0c0e48b8e81531ba4371806905ce0b6c17086ad165e0a1c14180a9012e10ac0da8d1282e3097c6d58e4506fe3b2a054cd191a4a097c697404f80d20b9c16d82e505c2118c06d818324ba06fc37686e30dd205c411d82531a560a1c14183c50046010423280a9009e278c26a84c512dd08ee2d9823b135e01b45628b4705ee2d4211dc5b309aa05140368ad505ee2dfa0b8c0db0b6605c20dfc2e105ce0b6c0c1846324ba168c06d80692402264c37284dd285e06fc11d825300e625ba129cd5704ae097c1298d5880e7067c4b88073137106fe4c986eb0dca0b6c17385a324024fa498582e10306118c92e80690506140c184819f037e248a184cd7d04be3642174c52f0a5a497a0c1cde70dda33820b8c9b9030605c426a404f8956025c02782e9244212e461342e9983612cc60e404d85d20b9c06d804c85d30ba41d282da85d30ba403482e505c20d643a9903085d34424026c04d051b0b8470282da84230d6c108404d8a2e08f42e985cf00d20b9c16d82e1009a1b3c302846303da0f4c1e2846b056908c623084c0809b0ba411e85d300d20134108c2110619013603482db009a1bb418486ed047a182c2ff806905ce0b6c35682870506118428641a79a0e339412f8d0a809b08f42ff804d00d20b6c1728753097e1bba026c23d0bae17442e7806905ce0b6c17282e10b5a12ec29082311bce118c21281ed0b460d3412184db051a008c057926908ee00f40c08591034e17fc02680a913b908c625d851704621b5c11e85d70b9e0b9c16d82e1001a297c01f846b0fe6146a118c2db047a182429084bb00d208c41448c028a4312ec17282e11bce0d8225dc4bb0dda0b941708ce106b112ee26e84e30dda1bac372823d00d20b9c16d82e10a4e1834290828308c233849f4804d16be277425d8d710d0a2752293c4dd0dd61b643728517047a0b9c16d82e10b9e146c2838a5f0c21146e231942f21a5145e14282e90a2e146a290c60d0485146e03482db05c238141214519891a2eb228bc23d00d20b6c3718609299d0ba617282e106b508f6174823d0dda379c28b43f7924635d41fb451785d2145617287528a27389c12f908b1ee6374c6bf8f27210101d628980751e96364485b8ddd1efe426c85480eb086612340f989d680eb097c79d8f3f1b7601d46a44513a0f641b48328dd100ea35f2174c2e905b60b840e58069061208f417282e70a0e501c1ad870f2062) (q (ReplayFast.packedGroup 6 0xe2e002912a80db00140364389800a13c2181c00506050e1e00283f0870b001447a437f800a11ea0c5c00503150d46002835086f700145e54377800a40321b6c0051e5d0bfe00282fe823f001408f4361800a11ba1aac0051c0d091e002824686a700146a6434f800a282a1a6c0051de10d1e0028aa4868b001420e4343800a25f219dc0050df50cce0028848865f0014449432b800a256218dc0050fdd0c5e0028446861f00141f042d9800a0b62186c0050e210c260028564860b00147d742f9800a0ee2179c00507550bb60028f8885cf00149d042e5800a2f72140c00505010b8600291ac8113001404442dd800a409216dc00520c90b460028fd28587001474f42b5800a417a159c00520d10aae0029070851b0014753427f800a3cc213dc0051c490506002814084ef001465d4275800a32f2135c0050719097e002906684b700148144257800a40ba129c0051d5109360028fd48497001471f4249800a3d7a122c0051ccd090e0028d24847b0014745423b800a0e3a11ac005070d08c60028e50844300146d14219800a35a2108c00520d9083e0028d7c841700146e84207800a3f7a0f4c00520b9076612d81728037006c002836c815b02b412541d784ba0d0a0e8c0051721072e5a988f915a907260028ea08383001410741bfa9a206f60029386836b001475541a9800a0cdc19f8344826304c40d441ab81b6331a0d4c00509122262018c005006222620cbcc070b66036c0cb8a06834f00148168fc31ebe07646b4419f800a26f20ccc005033105660028158833b078ca4d419794660ecc4e6419180361d420c7c7c512d9062610b807704e100062f98000830b0eec13341838bfe06f20b9c0051d4905be00283a702de33541a983e50cca199c0e1416f8cd20f920b6c005078d04c63028eda824f007c0224121800a1d4c44c411d800a3a8a08dd249081600147548ed504ba39d2017c0051bdd00a60028492803f0014098400b965e00160148191023609ec08d8275024e38d400f800b024e0014730401f824e39da002c1730236061413f801f005e049c69a8e89152248dc19183311c923b5c2fc93ed0f361eb4002944a82370ebc00fc1271db6007c005812707d203c208bc2a71c9100a6014800b024e03c492481171d3500be0938e9b16ea00bc014811787d6045a017c02f02022dd402281178016049c024ce61023638d2017c02f030a045c08e8363066a065c0938b751c6a002c7308703009200d40c882231cee093400f816c823b049c5ba802f030a045c71a800b1cc20d6491b8223003e046e1268e76822f049c5ba81911d11045601a80a107e900be0c28b750322049c01781151d1100be017835b02be05945ba80350322049c71a8e89199e3344198833510ea39242a080950856113420f844b1da250bc7648daf02420dfa017c18516ea0644005812703de088c11483551cc239dc7688df91c6a3a24017824d24d648dc13f879b06ca1f8c76b40c591b6458a034c2d104ed0086150829f0359004e0b790b321621acc7fc400b84d606140c8800b00d2004c010811706f6031208bc385001500860059037075d004e81b800b83220614205800b00260eba005c0210015004e1bd818280170ea48b585d124520f64005811b0239002e0938191075245ac2f092290ba20f6408b83fb031e3c2c08e801306620acc7a2800a822f0f7c1e18116830b049c76d416fa4ce3ffc35786bd2001027e7ea82ed1fb501ce2eb85e50d1a0162029c053003900368fb800c80bf02d415e807280a700a402f83d900360084029849280bf006c014816f08b6017c1f7809f00a6313202fc16f002e017c01f849c82df006c9f485a30ba6014ca11816f0e1e0cec6fe4183824e3a220b9c1271d3505c685490a30d7a3fca09dc1bb0275032e00d8758815b17440e540a381461afc0b940a3a0ce1af47ea401b83ae049c01480ad00360084098803f014a028c1f9838b0ba20742051c03f0052082c3068a25013e424200dc1d70052049c00d83a70305006e0b880ad03ae049c01080a500360fcc0c6803d037600a40988de307de0efc04f820727ae04ac15e84e10542032c051401b8052006c1c58389026105c60eb8029024e05c40c1c021026105c605681d70052049c18d8029014a0fcc1c585d1006a0742056c02903ae049c056416fa22206640888fa8824f064409383ed005205c40b78e99253a056a0b8c12707da075c014816f1d32056c6508cc90e0641ac27f82c282df102c74c412d8fda04b435e86b3210d04b6096908482db1c0c38787c90f12156c04941678cbe0ce20aecf571851004e32b80a50026046c7858221065e0cc43b085af116504b635b908a823b06440f44013802600548c28248822f0ddc0d540dd80221d62057c4ef02ae3b22054c147069d01de00882f8803b33846f3805308b224dc27481830dc213741958059003a02a4057870f14be014c90b8d0500ed02be2b085a300a616b40cc94992612059c25683e68153014c22c818319c2379c3708059003a15842d185ad095a02a40cc949926120f9c0b340a980a624dc195870f1d5211640c1893706561c3c73a8de708b2014c0c18ce10dc2016400e86d5126e0cac38784ad0ac202bc05a80a902dd02be12e8ed48153514c0f14059836e06ec0a0401d926e0cac00e870f00b202a409480371a65) (ReplayFast.packedGroup 6 0x22c03f8481036a040407b810300ca011406a92b105820ae40e4827b005e06ec1408c9b058600cc56882c7157a2ee45b94033806617ec110842b0d961b6c820828d023a50ec24683e3108229445658b6b16d2166c4668152877f0724161843102390846684891500fe0a0206fc21101bd05fe0bf8029805206620bfc17f007e06041df43a78196420a193c465074e00620cbc3f9032e10744e64083810600620cbc3f9032e26e402982ff24fe289c1d883a1236e28b20cbc42707420c9c5138197145a2f5451941978b4a05ec2d881970ab21094518442f87420cba213d1eb13d9107e20f8018884b0c741a18a1c883b0b3c51944018abe0062011c21703690076008809d06e10036011801d001a00440a041898022254a00dc01b0311048600d812081bb006c06e43fb803613ca1fcc01b140d0d5e00d835687ef006c200426180360982055c01b0155072e00d81ca87eb006c4e143f3803626ba1f8c01b155d0fb600d898a87d7006c47643e9803649e217bc01b05ed0f9e00d944687cb006c4a0435b80360d6a1f0c01b169901de00d807687bf006c61743db80362d1a1ecc01b184d0f4e00d8af687a3006c61643c7803630a21e1c01b18650ee600d8c34876f006c5a443b380362faa1d7c01b15f10e7600d8c3686f7006c5f6437180362d3a1b1c01b15890d7600d8b4a863f006c5a8430780362d4a174c01b151d0b9600d8a9484df006c5f442338036248210dc01b06c5082600d8afc83a7006c57d41cf80362b9a0e3c01b15fd069e00d83d081b3006c61f40c9803630e2049c01b1879022600d8c3a809f006c5f7401d8022007426e800d12a50076301803f003a192c8a0401d80461a9400881b7003a0abc10480c8803b006c01186a509ba06dc01f804d0c06038c06c846b032e1a5c00e817d0126073c322821f0412013c0db8089060e071a027c01b0d4a0044006801d0032122c2d986ad03a6069c00d801d0b660e8402741d3803605cc6b7806f074226ba006c4dd001a1b6c364821a801b00340e9421b8b92171c29687e883a700449a8404f803612d44d7400d8d961b8c006919f09ba3424027802303a63d9433385a312d1013e00686cb0dc6137413e821b01420b9418f84a10b1a02f434b826f009e0ba418580e10e1e10fa027c00d008a1b8c13e801b003a467c1a48233009e348a1a4c01b06b909be26e86cb063e09bc25042e583724f7441b88f08437137436589ac801b006c26e8035001a1b2c10d82e5003a024a172c00d0d960b941b984dd0d2e4052172c4dd043600d4172846b2465086e07b89ac801b086c26e85d706e6003408a863b19e60b92049c09325ae109c253421b89ba0d2407b85c90436171a1a4c4dd10de4054172827926a10b966f3839c83f7491c10081fa80631b6c018421780361d4a0b6c19905ca05f40c0911c80bf169402f41558742094a043c5a503264924172815504a638cc18c8df68053021c188801b010e168c0b6840b002200a20b6ce99010e05b4008801b0b4600a63ac802882db085c70240878b4a046c0439249132e05b208dc11b003d0c460088a08844f022c00c41d3844e048e232801881fb3b4476484311d7d023e047801881bf0dec37083a6819352740e986230c0601f200cc0c90032315406f8c5a8193006c091801918aa007454e80c922f62fda00cc0190246032407e8bf680332c1462d8311153a03245fb81230fea00646548bcc862303245fb82ff21ca3142064c31102460d240648c5a86230c4462c43498036311c00e8a9d18b60bdc06fc0df02450c46188834914250c4618880448693006c091837118aa007454e83af06922f341db82cb07b62e8462d43af82460dc462a831112ca2c141718045016a02f462383b114260c9426582cb0182458407a437180361ab42d9875503b2048a188c6ad0622048a1a4c12306e20ecc62a8123075e2fdc5c9834914250ece00d83af17ee46a4582801d153a311c17b8c5a86230e8c33e8310875f0ebc8f58b04875f006c091917b01fa315400e8a9c868719ec0b9412380363092083c1190331032600d82cf00321d4c1b891bd079a004407186a501920d0c18481ad0246041c0d08c510a6215f49ec813086e3316c1678b0485a702f4169410b872e072200ccb0501be315462580df0032258c4b3810b15390d0e1b88a9c80330bfc5c383431b2a315400c8bf6868731545e6871d14ca12bc236432f80360d0a085d0511052466c5e383a101a1037e08580df1609042e00d847502162c12188ca0902e5084636d86dd04210bb63708a08844f0cbc1768437044e0e9a0d4c181062105be0d4833702dd000e2fa863f107e21043d6879d287a000c93542db866245440f6421185b6083c219821082cf3b5472f8e751c8e059c76743ab84da44ec15741af82f606ba1c1c0d708f9095e0c0808882bb006c0ae84c9070501b600d8b2b00da2b041678b3280db006c595835b074201b417f870f04ad01b600d8b2b074201b21acc01b06b10ea653d86a084ff006c3a981d9874206d20b7c16f1d3104c609881d78752075c0ec827e83af075c97943a9840e075c7ff409f890225da002c005013d0e9e0028d76872b001441740a3800a028a09dc005027501ce002807280bf001402f4009800a00220e6c00503990e3e002850480b3001402c4227800a089a1c6c00507f1))))) (q (q (q (ReplayFast.packedGroup 6 0x34640748d968093158c00c403b9cee3b243608ed0800739b47628ec11cae000c715401b8bca0e3400d806102821994017945305a613fc333803b009217642f0830b008a04d42d885ad19260f9ca128071034e0e9a00dc02f008a17942ec85e102820c2c2e8805d031a064c00d808709fe02a42d89136810f021c02e81930bca17642f08141005e01140c680bd016a0c2c3328667071a01d40ab84ef241d021e0a086670cca01742d68053062e070a00dc5e1009200ec02e94010bca17640a0802f008a063405e830b0cca199c1c682b105f2070c2bc84ff0036065c29281dc80bb017404381408153005427f942f0b5e44da02ec02f016a17942ec85e102820c2c01d8667071a06640be81a90152032c02e40a98076014c1a4815a80c300d4a2980d6809300bc0a080870091017605e804500ea02ba024c5d90bca17842e88257007642fc1e7403b8bb2174401d8181060500ee0a080490f3e0e342f28a09016a02f4030803b055e0ac40f381df067e0b4c06b8383033a02a201dc5e50092050450480bd071a00eca2984fb284a035c0439134807701240a08a09017a1e7c01d85e50cca199c1c691eb01f60b4c026805d021a330465f81c91c56070c18c8df0821b12dc0ab855f07c503ee00a84ff02fa50bc2d781348093050401783788077050401d83790dc2012201dc141071a1e7c01d80fb055e043407084ef09da06440c3410d8f3e324c2f28a090cca199c05e80d7026903ee2f28141141202f405a879f1926199c1c681df0276043201dc5e50282282405e80b50f3e065c07d83230cca199c1c684ff09f20b4c01d80751936079ca2984ef00a605bc0d581a3024106aea2982cb060e068e99a81a324ca0644744416f8b1615ec6748cd719f633e420285fb03b504865b6837116ca2cfc28f8ad081f707340a0838d06f205bc07d812082df0504157816f0561048623180a1035604820e6c1ef0282199c1c685e50f3e282464980b5017a043409d82ad039a0eaca29925d09f60454225856301ae0d040ce41cd83de17648b7883682771794332866703ce0f2c06b84ff026b021c2c9410d80c202f415782b10a4a079c19f8053070602a604880a8820b3b0c76286b31cd9008617e802081d7032c0eb40df830208ea06ecd890866425a016cfe9086a3fb2005c00b01d5006e0298134801704ec016800b11520c9c082801b00ee081406f80dd02e503ae016800b027622a4193810500360862053c0a705e9037612d82dd021a0922005c00b005a0a0c105400b8016082c12180eb141200b40da80dd01d600b409d8327020a0a141a88173036a06ec2df82e3039a0dfc0c083f0839b04ec33f81cc81d704ec10080db071d002e016800b00ee089410c802d0016082c03b8225050e03ac0cf838681d703ac0cb400b801600b2105c0df04f605cc12a8230840304ec01686e50dbe0c9a0e6c2c3023a234c125418f80220cba075c1c901d6088209dc04102760f1406f8346827700b40088041027610540da92b1019504ee01681050d2e0cba005c2df0015037e188802d8236037c64d84f91a120104504813b031e00b43d986db0c960eec098402d8236037c68484e70059063e30384190a6e108c06b848e824f119c00c40df8236063c3cf818f0236037c00c84e71752049c6f5832728ae04c20c7c18f023600b4504811a833f1b74504402d8dc200b20c7c1970392090c0778244824f0c9c6f583ba8203014c55e402d832e081c107813101d200b410540db81b61bb43708101003e09ec1258243031e0472080c0db042e138c00c91250486047421a82c281f3094407c40db81b6085a07cc5f10671036e19380db0d2e4c2a06dc0112562157c2348423032e0e1400680db285d02a600b80a9007a0094088819701f2126473a8d3301d236b207cc197069e103407c80e91a420c4c68c40f99b3e0c4c6cb40a9814a027c05a4099853a02a204bc2171db5022e30b81f50f8100ce01982c70902065c122827b01160d3c07c8243069a00ac37083f704da08c404b811d0bea49ac3cd87a10f46208c41281b304960a9c14686b7287638dc86e409780660b1c12281970116090c1a686e107ee09b411880bd01f2120413d8099058606c43cd8fd128b60a3411c824a811700cc1638245032e022c36d8097044203b4a6e81c8812f1b6c01a835726f9022e08080330116006404b83bf00a6243a080c03301160b0c240827b023a17d41638245058210ac08081b10f422094a1d828d0cc61b2c336825282030b1c7a8809e8117047401a848104f60b1c12281971a1224547a8842b08a608c40e483950d8a03b41258221037205649be403380160114093809f0376067c00f821100160114093809f020206ec0cf801f04f609141608103072a072406a80f700ca0b0c1df80192562022c03f82b9050200cc1b8419f808a02dc848409f813e00ba093c00b008a049c0178481068d049e0058101008a02dc0cf9091024d067e0dd804505da0c9c0e68d08820301141dd802f003e1b6c2fe847881f312040cf945b06a5002e08281c901f208840808243008a004400588a904f61e7c0b9834705120a0c146824b0cb61ac4793400b808a040412180f90442012c08281c901ce0c9c08e83990f3e10dc005827b02e60a24100802b07520a321f1c6970a390b1e03b8278858309ec0ff811c8573) (ReplayFast.packedGroup 6 0x188c0dc800f0716034c2fe801f0341003e02a829703de0a648b3801f008a01741a781fd001e349a034c1a103020b642fe801e80ab07bc05280390c4606e402a8391006a00940ce821a807307bc01c8069012a033416081290ad606e402a80b90282007c01a8297014a039c01284ff018e0cc40d083e701ad031e0a0801f01a102e60348095025215ac066803903de02e404f80c703fe329465180d7806a01540dc804505a6035c0488161293605940af83311a05031e04a81ef013e033403481290ad601540dc82c1007233146618e59018e3b0409c814f01ce0da4169802902220b9c1e74139866e0a94a268ecd0546184c33086b91b5214648b1412983f207c471640b9817209b2068c1a1001f00a41b3800e8173025403483a505810256094809501a201a401c81ef04ce02e2094c1ef07de05fc04f40958072025403440d180d200e40f7809b012b025445c8e4703f23b3a04dc3310136465204ac0950406214a04dc5d30b9e0b6a04ace4303ee34b2034c0391cde01a43be8e3903ea387c45c8e7480d300e40f7806906620d6a034c0691bca091418a8e6280d300e40f78069019a05841ac81ef007201a470f824506620cf2034c24507de01a419883371cc639a41b080d080d353842e787a7229651341ac876702c6049a01cce6503de475c2408e951d2607e435e81a51c7a00e404a82a7054a0a6c6d0830d00d2393a04ac103027500e68eb81ef1d26069401c81f91c7a015465b8cb91d2a08f412e8091012a012409485cf0bb6189c3158e97028604f4a4b83ad01361ed4727412983de3a4c8eb81a503f238f402a80390122025402481ed028605ac02c8128817303140a780b900520f248a581b902720154a268629006a062c1ac815f02ca160a09dc29102a904e6066803f14ba34cc1018ece818b053c05c8029079202b419d40b9829e0d9405c8337067502e60a782a3027600a405c822106d6366a05cc13b029e027c17c802906ee031418d80e9040607f405c81571cb2387409c8e4e82af0dac11e811d04f6206c12940c5805208540628b770239031601481ff018a393c1b5823c818b0854152809f0052055c1b58277051a031c06281c882af38746558e5d0902031c35b81558de6024a09dc14f013e00a41bb8e4d054604ec6cf414f865604fe11a8028827732d4659813b1a42015410a94591d023a140628e7f018e39e209dc0e9040607f473c8e811c4204e6311860329c214d41ac865304b1003e14c81b90272015401a800f22ce0294012801f033a024402241399b3e398c69080e9001e459c00f804481cf3ac471381ff1cd103461b38028816f00cc0da404f8b46039a014c0b7033600a40278139182630641d08933125e034209cc139012600a40a7814b027504e602786ad03220762073c40101cd04be0ab869680532a340148053182500a60148a8c825304a40f182d3014a01dc29140b783262bca014c029002e0564058c70f02a900a6119815906f609bc0148101016e046405e80b505aa02c40b440b7846605648c7837a805308cc0ac802906f5020609785a5027205b2014d18f023209bc01a90cf10661dfc4148065016e073c11980290992504c99788af28f602041d980c10cf6035c20f809303321a9452d40b780524be417f80c106f6433c419877f04de132405b806501e502de13782ff06f6433c41490e918c60464a098049027d02c6a09804880f7107c2da4029802e011405880b7074a002c03d81e301ae00a212cc049044e05a212bc0110125095624384830bee0ffc9ac40e782ae170a049c0e7085e024a080c3a50015039e073810082b70dbc1e6830881cf039c0a78e9902b647cc1a440e78e1e005c0ad85590176039c04982e30762046412a80b5025600241af4255857e0e7c005806508710946200938081cf03540ad409581ce0252125c0e71b99092607384ea8487039c78b409181ce024205fc0e7017d090607384ee81cb039c072419781ce244203bc0e700ed04260848196811b02340cb407f80fe065a113c227032d011602281968477137c0cb423989d2065a081c103032d08c616f819681ef03dc0cb40b7816e065a059c0b3032d02e605c8196816302c40cb407b80f6065a06ac0d5032d0486090811c81f703ec0e440218376008207cc6bd01f107ee03281fa833b05f40ce406984a201a2056c21306b5003e05682668013003c004409588560252116c42b082508662158414842310ac32a401988d20062107c4110031082e26c8018840b114400c420188a600620f2c4430031077e3258018811b023400c41db8c8600620e6c40f003106ae22f80188353113c00c407f80fe0062040c0810031069e2ad80188347108c00c41938852013a0c3c22929b905be0c893e882b7024c59082cf191d02be0578d8682af0064272819682a3138c00c40a3814605ca09dc5b307d6051457982f71831049619a88e2805b119400c8125027600b46b0413b886210dc6af412588ca04ec00c410d88ca00640058125021a05442198d6304b2350a0a8c22d1fd504962328019001605440ab8437024a00b20abc1e50015054621884351a5504ee7f68d6308663faa09ac2591c51048671682591cdd043679e82591fd903ee71582591cd902be8518435212902a626b8018810f090400d4071a3ba18b4960815080c3003463d405d9c3e)) (q (ReplayFast.packedGroup 6 0x54352804c8003032c00040198032048c11781a725f5007e0188217000300840178e77004e000401f80ef01da34d46d78035006e3b4401d801f012609b413e82eb0dee398471a80250d8a045a01bce7701de00dc69a403f805e009c022403784523a6a017c02f006700448e7402f80660044049802f008900ce12b89930042134c2658c68805f0c8414480f0804f000c73b4025882e03f2010cec90322009471580271d6e00840e08e570d5a004400d814103621e6c411802f1d823b243658ec50cc2185434d402f804a008400881410db63b22013c0251c56072418c8ec721e637c2012c021004a009c02b83fd04e5009e13880259cda000c13e8e6d00023b0c01280211cae197c0138e6d000600040e281c900aa34ac15482a71d5e39041b482370f621d7c74881b3123e3b02013ce6d000600040e2827d0276247c7484025843a3a42010c02f1cda000c00d826d1d86099c7158033004e0df43ce87bb004a0a8402e8020806700bc736800304da006c01281a105420a6414e82f11d8a01747208eaf0c32024408783230155009601780a5037632fc0e48cc11cda0154001803504ce38ac18983191d8e39fc6f88e9102220d2c01280370a1221d2017c2891d8a098c1888ec3071222a476086af04ad0086001801b03420244166401f80761be4049400b83be024a001c11b0002000c924802f003e02943348a0906ea077c303810d006a02fc04640038002002c001802f003e19a450483750c9200ca001c11b001609a4304803f082e008412780028043395421884331cb20ef468e400b839203ec12e824f1d8609a472b4003877e0ef400540018002000c017801f0cd20dd4000800301f6007c01085fd0067181c09083bf086204d2001c01b16ce006c0228021006601441658093000213140e4809107aa06847648eaf02820f3436d86cb019e000a028c3e107b61a5c494835c806716cc0228021099e085c76440218002006c018803300a202d405e806900b20504010809300fe0684014809101de0ca404a8731097a13245b087b9159201ec1da829d1c4d025601883290e6212f42648b611592062403d83b503b60a7469384571d590246085802880ff006c01883e1000200cc02883db234620cc3bf83fb0042024c034814100b202f405a807f1b4e03cc1508ec505321b1c720407f81820c941b180c300f60eda010c00100d2050400d8051017a02d40198031059601740d083fb053e00840e58eae80d3006c0288001006600c433b826d00d2024c16583e107b60fec21e85971c56395c41487f9061e121423884731aa501a600d80b700a202f405a800100660dcc0348c9b083201fc1cd802880ff069c27c8181079e0b8400b82bd0a1633340de81a31d3204941ac4069806201fc1fd839700d200a203fce2b1d923adc36d86cb036217ec76089191d8901a6018806916c612cc5b587ab0e6101a62648b6680a30004019801b006203ec15f83fa8067011400f8131074a00ca018c5a30802170a000c0010f6e3a62000c481007e2974000809b25a21e9c848914104ce17bc0188ed48073197c07c40319d9e3af476386bd0862059a000c03f14ba120476a803f14ba0004763825d016a01140db80ef01da34cc0188dac80034b4400d8481007e06dc13a8277023a028c0e487a721220efc19382c3008a02d406b847f01da00c40008d988063045429c80510339006e01c81ef0062027c1a2801b012a07bc240405d820a260c73986bf1da5006e01c80310036050474780ac8037006c01c81ef0422006c02e80ad0072024c1648227020607bc7e8821b016501760f780ad006a00e42fe801b0062027c6588caf1cca061c73680690356193c30f93b100ba21d40af809080bb089c03f81ab0bbe4ec402e835880d300e42fe80ad0036024c0f7803100d213440ca80f70c3902ce3958e96815b347c00d8093059207bc018809f0089006e0f780690072006c96880ac8037006c01c803103de027c36d8344803701a400d8b2c806301a401c81ef00620614056c491012b02540f981f71c3d025603484551c7100c6034803903de025401880ad035602e40598e3c817300e405681ab012a00c40f780b9016705940cb8044815b0254034835503de02b405c80b31c3e0c6410d81611bc902ce0f7803901660254056845d006207c471580c501261b6c3688e2f1c62196c946940b1c5217dc23f8687108e208c46e848b091a365c07b82c502b9031635c86bf1c623f4471740b9a486388a059c09500d22cb2056c09500d238f470d835503de086c0b083191bc1025601c81ef030901a601c800f03de4b4200dce8f0071003e007801b1cc9017601a8143028e0244059401b801e091401c862303de14d400d829900620a5c73481ad01a20cc414d844504c1006e01c862303de05042fe801b07220cc421680550dba193a00dc039029e0cdc056400f8072003c02e809500aa085400d8331066e053a00dc0390c46003c0f7801b00d2031204ac039001e07bc31182a3085a053c00d833100d3060c74c405d8072003c0a081ef0c461b748b7405583ba0422018c039003e19a40188402801f00e414c800f00aa007c50c809500d2085202ac1a1001f003c0f78332801f07bc01c82990c460154007833103da00548ae8095008a01740fe8d32812b00e400f82bb033e0422007c039052e) (ReplayFast.packedGroup 6 0x95c10b8131036a39dc127825d1cc209a476b408b8b6603541fa407f80fe074a042c3af000e0f0a03fc3c7000e032203ec6ad0ff501ee356824280eb1ab4125405180a2024a01ac035012501ce356824080db1ab49f740278d5a009a034c239012500a606f802880c3018404940638d5a03aa02ec15b0051016e3568072809b052c049404ba37a00a2021c3cf005100fe356844880771ab418e40398d5a0fb2015c6ad1fc100963568994803f1ab48aa40158d5a1aaa008c181005100363568190800300040208009001a1a5c10c400d800200240184001801a00440048000801b0024006876b003d00363038601027500260068015001205440c84015801206a49c0800c801f0e5c1a1400d801e09b4021800904020814007800d05320a840d08029004a00e4065400d8082003c009804300120804102800d045e0a6c00a86a3007d003602180450012080402582410056003c021804b008a090400a8009034201043518029040a0804012803b001208040078043001a01140d08041047e06ec0d781cb0099012e004820b00860114100804a809b39a469380e91b49010e131800e802b003c131800904020814009804d045e011402182410126003400781a1002a09b402d829d01c6072c096405b8012081400981a904020114007823f0342083c00a81bb0086090402680470b4a08bc0f2805c809b002402280430402003c14c804b8196507a021c009001e0114102820103420054008826d007f085c012403b852e00e61cd80da802b0a24150801500571b54a0f401580520e6c197400f801e004c022803b002a002401581cd00720a4c025403b802200ea01cc4f90482005c2d784970d4e1aa403e80cb03d200fc383870303864bc2015c013008a003c021801500120814100804d00220a3c149803901963dd4015908d1baa36042e58f34809b326c0a0404380fe03fc01dc6cd0281003e00a800d008a12ac203803b056e0274008804d0182003c02d80f50eee1dec3fc882d00862d8c5678b710eea166c966405b808a00ec0088241009a038400481a9002e017a026c01700120794022803b00220904254858f0afa521c04e82010352013402d852b00bb0174879819880bb1444a6382bd00c605341ac8e9880b7002401d801101260814303860b041a42ea026c009007600440498015040a0a2c02686070196422484786af2119013600481e5008a00ec0088241095216342c7828b04d615f40d4852b029e017c0f3811e807700ec00981410c0e021c02280090402245ca0f403b802e002400981a90282326c022805f01c209043708013008a00240d481410c0e326c102801500760a8c02f80e104821ab47308e491da238d43628e76807702840a08087055a253c02d82bd122e384c0f440158026005401d80870282181c48b81b48077063c00ac01300760054025c0390281005601d801500260024102820100220a5414780cb00573bec6ad8fb51b8a3d3c015804b011500ee00a83b1007600440498009040a09e472c8e5b0d5e397201dc013010e050415882ad129e02d43038c9b00b60af448b8efb063237fa00ac01507620da4014830905ce0bcc1b08013001206a40c081d10b121cec01d814105620ab417d80410796044c0bc403b876207442c6830906c20034022800903ca027400882410952038c07082d3060201b41c98306802b0da401483b1002600e40a0801101960024100829503a216340c0824705ce0bcc1b08013079e02d405e8111002a392469a8e351b5e172c21040398c0e1f5a00ac28f03d6181c0a0400f81c60902006c015001a004c008800e802b002410282010026032c76880851a69003600482050026080492381fb14cd00260228013001a00e400a80090ed60dcc01d4009801209240068013003202d43b585d30bae010435280470b4a06fc0cc40478b1e05f403a4039802200361218009801a181c20b822d0ab2002200cc60b0ed50036006801580820862006c00d02de1bb49f4400d8b4616b400981410082105c10c85d10c1613e42ac885d031a00540068c81045606f200ac013008208642ac84170c1621740c6895b0b5a024c2e98141034219c42bc80a70701001602680050d821ae415540138f4e07bc023860f082e09f4133827100261ab40ef80150df23c3c0128045283e0a9c00c8e611dae3b4401c8e4880333ffc7fc8f8f1ace3d7416b865f05dd00563d3860f008e105c009827104ce4bec0d381b70032017400a86d5203e017a00ac1a7036e011400a805e80bb054401840198f4e183c02384170026077c05a8271008a085c0a58151001a0064072401380d2032c034805d012609c4022827d0026023403f807a811b028c02c817080ff126c120407b80d20174049804504fa01fc046817300f6016478790a8811b1af435f90a31bb63c3c0748d8c80ff01a40498271008a081c02c8ff31e1e4f7c6b3407b9bba03a46c8406982de4bea02ec60f008e105c102801e80b3132c26983a1078d00660d1808303c2006202bc20b012501560a8809280a309243738126807f00fc09f404d800a097c35b82b2805f00bc091403f893e0da41b38f94807706840a04037801a024a001c003048900d60a58b11000e0182017c4d1015d009e049812709a2090c057402580261bc404940158042007c26284cf097231742688093017a))) (q (q (ReplayFast.packedGroup 5 0xa039c08d0005016602c800280e301ec001406d80ea000a002c005000501ae0398002805f00bc001406980da000a013c0270005018e031800280b7016c00140678292000a032c265000500fe01f8002807700ec00140398072000a015c02b000500960128002803f007c001406199de000a02bc38100050146a188002809b1104001404b8596000a024c67b000500de35f8002806b130c00140218d82000a00ec4cb0005005600a80028037453c00140198c6e000a006c00d0005002e3c180038032006c2a8886d0096169400d80190aa2000c54c88330efe20ac8ee8599009200dc0088199002e046428490f329ce4d8400e8021097a4b4c07980650202017c0d1812700160c7a010c01d0096006400185010036154454c88330efe20a43fc8599006e00d4264802101e60134037806b00ce262402b857302ea05dc1f28254806b006c2cc804b0b4a006400881990232539c01b83d0803b006c2cc804b0b4a006400881990232539c01b83d10182006c00c855100062a6441591dd0096169401a8011033204649b0804921e6142400b88290b3200dc26494d30042017c026813702a61e04032805703460074028941e809b0064026804b0b4a00440cc801b0b320464a738037041101560d391d4809b00dc1ef80190036012c2d2817b0b2e013408394e6809b00dc06c401b806e006a025c70f009300d404b401980aa006417f8037073a012400183df099227f40254049806a2ae400c801b05fe02c200dc0350111006602a8037006a01fc0e3801b0092501c00c94c68093006c00183df234620a487480d914c60e7200dc00307be132400d80570041006e1ef804d04ae012400191a3104e200426483b900360084061832d060e002420d808f0016049a026c3df000613248d188290ff21a142b6919b0099015601b82e4809b0e94782403784fe00d62d9804d00a6051401b8055006a000c3b98030806f01345868055006a000c2598020806b013401b85b300c200d4583405580aa013401b8b1100aa01862d983eb000e018202ac04d010a2c340428053009a29240458055000601bc03484ab0b4601e42ac80710fba2014a5287c712020024060869923aa04cc09583a107ba0f5c15b83b1078101e60428055009a000c03c8b1681170154001806f010a013459192c515c9021602a85b300060fac003877300a62afa034c05500a6013401b800300d20f4c1ec877305d101a601b80690b6601340424069809a000c02a806914ea071a034c05500a601342d9880b0efe01a41f9800300de4cba034c04d038d000e0458257012201a40018044812309fc04540038746000a045c0450116) (ReplayFast.packedGroup 4 0x2ec08c8021003201bc026801f0739003600985b307ea004c06a85a30072003403682508047004c2d18401001a1712010c0a90061007e00693e88027004c10b8e9a802700340098eda8003181c02880008037021c0154013802617fc00f82250f5e006a00fc05b002617fc00f870f0f5e1bfc27e85a5003601a410f81a702824d4c05280210b5a014c1a48147007e1a5a010c2170e1e004c2ff87af00d2069c2d2801b043e4d4c010801f028202941098229225e1bfc02d8037283e02641a44021802617fc00f870f0f5e006c034821f025e018c0224013804601d4118870f004e1a5c013801f0046085c01688b90816004c01040278046009c0148217005a102c0224029804648a43d7823b0029009e00f8056804701d401190f303aa005c00f870f0052085c013807307d200ba013c06b00e2107c01388b90446020c0eb805e8053008c387812b007a00344fa40238082007c011840b00ee018a011c70f003e010410b807500aa01cc111802f0c1644bc98c802300b200a202ac07100120152014c07304c60c1401440418b5a168c387843b09f215642878701218a01042e14075843602043874037802e0564387402d82620112010c02d00ea048c010803701b901de03b8223020101060048041017d01d60578122800701f4001400f801e)) (q (ReplayFast.packedGroup 3 0x2ac400b800c801f0034007801300a6290400bc3a1001a004c029804b0016125404e819706d90056006800b016a004c2d185ad0ab233b40998017008e00ea008c3eb001a004c2d1804b0b5a0184428919b0ffe004401085590075000e006800b00120094009869900a2198c3029473002a007c001823b0043321c1f5800d0096018442c87f722e2004c02985b3001e01940a24015802602a400a401f87d6003434c80250026012420480030476012c03088510ff21212007c3eb001a007c007805d0025007e006801301aa012c0198245072e017200cc3eb0232019c010400d80260fac00685b300a60fd406c82e501aa) (q (ReplayFast.packedGroup 2 0x1a64003840900220112003c00d0006004c019824d0096013a000c00d00160002001c023001a002c001806d0089000e00683eb0006002c00480130476012c00a80070812003c1cb827905a1003e00683eb0006004c11d800b0012005400380490032003400985a30016010a003c3eb0026014c2d9800f000e) (ReplayFast.packedGroup 1 0x1f580130002007401a804e80030fac006800100920e840b94001801a0e840018001001a002c924803300360012000c00d07d6000c00082b50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30045 : (runProg 6 (evenMask 217) (s30045,get4 s30045 0) p30045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h63 h64 h70 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30045 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R Z7686 u64 64),(R u1 Z3 1)⟩,⟨Z1005,Z4863,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5731 u63 63) u102 102) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7228 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z176,Z3984,Z7804,Z176⟩,⟨Z1143,(R Z5004 u102 102),Z1143,Z1143⟩,⟨Z1964,(R (R Z5856 u63 63) u127 127),Z1964,Z1964⟩,⟨(R u62 Z2751 62),(R (R Z7348 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4360 u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1292,Z5280,Z1292,Z1292⟩,⟨Z2155,(R Z6549 u28 28),Z2155,Z2155⟩,⟨(R u113 Z2924 113),Z7426,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4674,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R Z6862 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,(R (R Z7566 u58 58) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R (R Z7732 u58 58) u64 64),(R u65 Z31 65)⟩,⟨Z1031,Z4885,Z1031,Z1031⟩,⟨(R u107 Z1818 107),Z5756,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4062,Z7834,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1190 87),(R (R Z5033 u102 102) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R Z6232 u64 64),Z2043,Z2043⟩,⟨(R u87 Z2817 87),(R (R Z7364 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u26 Z473 26),Z4514,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R Z5309 u63 63) u127 127),(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u43 Z2222 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3019 43),(R (R Z7451 u28 28) u58 58),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4734,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5494,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2356 109),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,Z7600,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3794,(R (R Z7757 u28 28) u58 58),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u87 Z1072 87),Z4931,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1863,(R Z5789 u102 102),Z1863,Z1863⟩,⟨Z2651,(R (R Z7314 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z300,(R Z4112 u124 124),Z300,Z300⟩,⟨Z1216,Z5196,Z1216,Z1216⟩,⟨Z2060,(R (R Z6272 u16 16) u80 80),Z2060,Z2060⟩,⟨Z2859,(R (R Z7383 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),Z4561,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1398,(R Z5370 u124 124),Z1398,Z1398⟩,⟨(R u107 Z2241 107),Z6786,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),Z7479,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z894 26),Z4773,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1601,(R (R Z5662 u63 63) u127 127),Z1601,Z1601⟩,⟨Z2482,Z7102,Z2482,Z2482⟩,⟨Z3570,(R Z7642 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,Z7777,(R u65 Z130 65)⟩,⟨(R Z1120 u6 6),(R Z4958 u102 102),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1884,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z345 87),Z4270,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1234 87),Z5253,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2085,Z6316,Z2085,Z2085⟩,⟨Z2880,Z7402,Z2880,Z2880⟩⟩,⟨⟨Z605,(R Z4612 u124 124),Z605,Z605⟩,⟨(R Z1464 u124 124),(R Z5390 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2275 107),Z6823,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3325,(R Z7523 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u87 Z968 87),(R Z4805 u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1653,(R Z5699 u124 124),Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,Z7662,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R (R Z7695 u28 28) u58 58),(R u65 Z19 65)⟩,⟨Z1019,(R Z4868 u102 102),Z1019,Z1019⟩,⟨Z1742,Z5739,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7248 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,Z4012,(R Z7811 u64 64),Z184⟩,⟨(R u87 Z1178 87),Z5008,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1969 u6 6),(R Z5863 u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2764,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4368 u63 63) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1301 u90 90),(R Z5287 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2197,Z6673,Z2197,Z2197⟩,⟨Z2942,Z7431,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4692 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1514,Z5460,Z1514,Z1514⟩,⟨(R u109 Z2323 109),Z6874,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,Z7573,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z7736 u28 28),(R u1 Z37 1)⟩,⟨Z1035,Z4894,Z1035,Z1035⟩,⟨Z1833,(R Z5763 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R Z7839 u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1194 87),(R Z5039 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R (R Z6240 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u87 Z2832 87),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z486 78),Z4532,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1383 u28 28),Z5352,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2226 107),(R (R Z6772 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3073 u58 58) u64 64),Z7456,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4740,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u78 Z1548 78),(R Z5500 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7063 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3505,Z7608,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3817,(R (R Z7761 u28 28) u58 58),Z88⟩,⟨Z1093,(R (R Z4936 u63 63) u127 127),Z1093,Z1093⟩,⟨Z1869,Z5798,Z1869,Z1869⟩,⟨Z2667,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨Z1220,(R Z5200 u102 102),Z1220,Z1220⟩,⟨Z2064,(R (R Z6280 u16 16) u80 80),Z2064,Z2064⟩,⟨Z2867,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),Z4576,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1408,Z5375,Z1408,Z1408⟩,⟨(R u43 Z2245 43),(R Z6792 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 (R Z3183 u58 58) 62),(R Z7484 u58 58),(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨(R Z930 u90 90),Z4779,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1609 87),Z5674,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2486 u80 80),(R Z7116 u58 58),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3578,(R Z7647 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z150,Z3863,Z7784,Z150⟩,⟨Z1128,Z4962,Z1128,Z1128⟩,⟨Z1888,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1888,Z1888⟩,⟨(R u113 Z2714 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z4290,Z359,Z359⟩,⟨Z1238,(R Z5260 u102 102),Z1238,Z1238⟩,⟨Z2095,Z6354,Z2095,Z2095⟩,⟨Z2884,Z7408,Z2884,Z2884⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4620 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,Z5397,Z1468,Z1468⟩,⟨(R u45 Z2298 45),(R Z6839 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z7531,Z3339,Z3339⟩⟩,⟨⟨(R u87 Z980 87),Z4838,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1660,(R Z5709 u102 102),Z1660,Z1660⟩,⟨(R u113 Z2519 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,Z7667,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z7703 u58 58),(R u65 Z23 65)⟩,⟨Z1023,(R Z4873 u124 124),Z1023,Z1023⟩,⟨Z1772,(R Z5744 u124 124),Z1772,Z1772⟩,⟨Z2574,(R Z7263 u58 58),Z2574,Z2574⟩⟩,⟨⟨Z188,Z4034,(R (R Z7817 u58 58) u64 64),Z188⟩,⟨(R u87 Z1182 87),Z5016,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,Z5972,Z2018,Z2018⟩,⟨(R Z2783 u102 102),(R (R (R Z7356 u16 16) u28 28) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4480,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,(R (R Z5297 u63 63) u127 127),Z1306,Z1306⟩,⟨Z2204,Z6734,Z2204,Z2204⟩,⟨(R (R Z2996 u90 90) u124 124),Z7435,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4706 u63 63) u127 127),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1518,Z5477,Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R Z6880 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,Z7579,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R (R Z7740 u28 28) u64 64),(R u1 Z44 1)⟩,⟨Z1040,(R (R Z4900 u63 63) u127 127),Z1040,Z1040⟩,⟨Z1849,Z5769,Z1849,Z1849⟩,⟨Z2636,(R (R Z7304 u16 16) u80 80),Z2636,Z2636⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R Z4092 u102 102),(R Z7845 u64 64),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1198 87),(R Z5044 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,(R (R Z6248 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2843,(R (R Z7372 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z500,(R (R Z4550 u63 63) u127 127),Z500,Z500⟩,⟨Z1388,Z5358,Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R (R Z6776 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),(R Z7460 u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4745,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1572,(R (R (R Z5507 u63 63) u124 124) u127 127),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7069,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3521,Z7623,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R (R Z7765 u28 28) u64 64),(R u65 Z115 65)⟩,⟨Z1099,Z4945,Z1099,Z1099⟩,⟨Z1875,(R (R Z5806 u63 63) u127 127),Z1875,Z1875⟩,⟨Z2677,(R (R Z7323 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u87 Z332 87),Z4235,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1225 u23 23),Z5204,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2068,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2068,Z2068⟩,⟨Z2871,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4586 u63 63) u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1444,(R Z5379 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2249 43),Z6802,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7502 u28 28),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z934 u90 90),Z4789,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1621 u127 127),(R Z5682 u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2507 113),(R Z7144 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7652,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z7788,Z160⟩,⟨(R u70 Z1133 70),Z4993,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1898 45),Z5839,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2725 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z4310 u63 63) u127 127),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1244,(R Z5265 u124 124),Z1244,Z1244⟩,⟨Z2100,Z6404,Z2100,Z2100⟩,⟨Z2888,Z7414,Z2888,Z2888⟩⟩,⟨⟨(R Z617 u80 80),(R Z4636 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1488,Z5403,Z1488,Z1488⟩,⟨(R u45 Z2309 45),(R (R Z6847 u28 28) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3388,(R Z7538 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z990,Z4853,Z990,Z990⟩,⟨Z1669,(R Z5717 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2523 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3653,Z7675,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7711 u64 64),(R u65 Z27 65)⟩,⟨Z1027,(R Z4879 u102 102),Z1027,Z1027⟩,⟨(R Z1782 u102 102),(R (R (R Z5751 u63 63) u124 124) u127 127),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7292 u58 58) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,(R (R Z4047 u63 63) u127 127),(R Z7828 u58 58),Z193⟩,⟨(R u87 Z1186 87),Z5025,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2026,Z6012,Z2026,Z2026⟩,⟨Z2787,(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨(R u26 Z1324 26),Z5303,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2214 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3002 43),(R Z7445 u28 28),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z4725 u63 63) u124 124) u127 127),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1524 26),(R Z5484 u102 102),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7054 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3467,(R Z7593 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),Z4925,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1858,(R Z5780 u124 124),Z1858,Z1858⟩,⟨Z2646,(R (R Z7308 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u70 Z285 70),Z4108,(R (R Z7851 u58 58) u64 64),(R u70 Z285 70)⟩,⟨Z1212,(R (R Z5050 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2056,(R (R (R Z6256 u16 16) u28 28) u80 80),Z2056,Z2056⟩,⟨Z2850,(R (R Z7378 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z522 43),Z4555,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1393,(R Z5365 u102 102),Z1393,Z1393⟩,⟨(R u107 Z2237 107),Z6780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7469,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4750 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5657,Z1584,Z1584⟩,⟨(R (R Z2458 u16 16) u64 64),Z7078,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3545,(R Z7629 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,Z7772,(R u65 Z125 65)⟩,⟨Z1106,(R (R Z4951 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1880,(R (R Z5813 u63 63) u127 127),Z1880,Z1880⟩,⟨Z2681,(R (R Z7327 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4250 u63 63) u127 127),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),(R Z5214 u102 102),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2081,Z6304,Z2081,Z2081⟩,⟨Z2876,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4596,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1460 u90 90),Z5384,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2269 107),Z6814,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7507,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4795,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5693,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z7163,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,Z7656,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z165,Z3877,(R Z7792 u58 58),Z165⟩,⟨(R u70 Z1137 70),Z4998,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1939 u102 102),(R (R Z5849 u63 63) u127 127),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u62 Z2742 62),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u70 Z382 70),Z4342,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1253,Z5270,Z1253,Z1253⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6466,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2892,(R Z7421 u58 58),Z2892,Z2892⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4647 u63 63) u102 102) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1496,(R Z5409 u124 124),Z1496,Z1496⟩,⟨(R u109 Z2313 109),Z6851,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3394,Z7557,Z3394,Z3394⟩⟩,⟨⟨Z996,(R (R Z4858 u63 63) u127 127),Z996,Z996⟩,⟨(R Z1675 u80 80),(R Z5726 u102 102),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2529 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3672,(R Z7681 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R (R Z7687 u58 58) u64 64),(R u1 Z4 1)⟩,⟨Z1008,Z4864,Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5732,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7236 u58 58),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z177,Z4004,(R Z7807 u64 64),Z177⟩,⟨(R u87 Z1175 87),Z5005,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1965 u6 6),(R Z5857 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u62 Z2752 62),(R (R Z7349 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4365 u63 63) u127 127),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1293,Z5281,Z1293,Z1293⟩,⟨(R Z2176 u58 58),(R Z6550 u28 28),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u113 Z2928 113),Z7428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4676,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1501,(R (R Z5453 u63 63) u127 127),Z1501,Z1501⟩,⟨(R u109 Z2320 109),(R Z6867 u58 58),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,(R Z7568 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z4888 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u107 Z1819 107),Z5757,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4064,(R Z7836 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1191 87),(R (R (R Z5035 u63 63) u102 102) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,(R (R Z6234 u16 16) u80 80),Z2044,Z2044⟩,⟨(R u87 Z2820 87),(R (R Z7365 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u26 Z475 26),Z4520,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1360,(R (R (R Z5311 u63 63) u124 124) u127 127),Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R (R Z7452 u28 28) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4735,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u62 Z1534 62),Z5495,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7059 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3498,Z7601,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R Z7758 u28 28) u64 64),(R u65 Z69 65)⟩,⟨Z1077,Z4932,Z1077,Z1077⟩,⟨Z1864,(R Z5791 u102 102),Z1864,Z1864⟩,⟨Z2660,(R (R Z7315 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z309,(R (R Z4118 u63 63) u127 127),Z309,Z309⟩,⟨Z1217,Z5197,Z1217,Z1217⟩,⟨Z2061,(R (R Z6274 u16 16) u80 80),Z2061,Z2061⟩,⟨(R Z2861 u64 64),(R (R Z7384 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4566,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1399,(R (R Z5372 u63 63) u127 127),Z1399,Z1399⟩,⟨Z2242,Z6788,Z2242,Z2242⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),Z7480,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨Z906,Z4774,Z906,Z906⟩,⟨(R u87 Z1603 87),(R Z5664 u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R Z2483 u80 80),Z7103,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3572,(R Z7643 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z7778,Z139⟩,⟨(R u70 Z1124 70),Z4959,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1885,(R (R Z5825 u102 102) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2708 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4278,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1235 87),(R Z5255 u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2092,Z6332,Z2092,Z2092⟩,⟨Z2881,Z7405,Z2881,Z2881⟩⟩,⟨⟨Z607,(R (R Z4617 u63 63) u127 127),Z607,Z607⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5392 u102 102),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),Z6824,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3327,(R Z7525 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z970,Z4809,Z970,Z970⟩,⟨Z1655,(R (R Z5701 u63 63) u127 127),Z1655,Z1655⟩,⟨(R u113 Z2516 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7663,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R (R Z7696 u28 28) u64 64),(R u65 Z20 65)⟩,⟨Z1020,Z4869,Z1020,Z1020⟩,⟨Z1754,(R Z5740 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R Z7253 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z4016,Z7812,Z185⟩,⟨(R u87 Z1179 87),(R Z5009 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,(R (R Z5865 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2773,(R (R (R Z7353 u16 16) u28 28) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z406,Z4470,Z406,Z406⟩,⟨(R Z1302 u90 90),(R Z5288 u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2201,(R Z6698 u64 64),Z2201,Z2201⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7432 u58 58),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4696,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1515,(R (R Z5463 u63 63) u127 127),Z1515,Z1515⟩,⟨(R u109 Z2324 109),Z6875,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,Z7574,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R Z7737 u28 28),(R u1 Z38 1)⟩,⟨Z1036,(R Z4895 u124 124),Z1036,Z1036⟩,⟨Z1837,(R Z5764 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4082,(R (R Z7842 u58 58) u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1195 87),(R (R Z5041 u63 63) u127 127),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R (R Z6242 u16 16) u80 80),Z2049,Z2049⟩,⟨(R Z2834 u127 127),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z492 78),Z4536,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1384 u28 28),Z5353,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2227 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),Z7457,(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4742,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u78 Z1553 78),(R (R Z5502 u63 63) u127 127),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7064 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3506,(R Z7611 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R (R Z7762 u28 28) u64 64),(R u1 Z89 1)⟩,⟨Z1095,Z4941,Z1095,Z1095⟩,⟨Z1870,(R (R Z5801 u63 63) u127 127),Z1870,Z1870⟩,⟨Z2673,(R (R Z7320 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z329 87),Z4220,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1221,Z5201,Z1221,Z1221⟩,⟨Z2065,(R (R (R Z6286 u16 16) u58 58) u80 80),Z2065,Z2065⟩,⟨Z2868,(R (R Z7388 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u107 Z557 107),(R Z4578 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1409,Z5376,Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z6794,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z7485 u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z4781 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1610,Z5676,Z1610,Z1610⟩,⟨(R u49 Z2495 49),(R Z7132 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3589,(R Z7648 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3864,(R Z7785 u58 58),Z152⟩,⟨(R u70 Z1129 70),(R Z4963 u124 124),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1889,(R (R Z5832 u102 102) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2718 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z4292,Z360,Z360⟩,⟨Z1240,Z5262,Z1240,Z1240⟩,⟨(R Z2097 u102 102),Z6356,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2885,(R Z7410 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R Z614 u80 80),(R Z4624 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1471,Z5398,Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z6840 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩,⟨⟨(R u87 Z981 87),(R Z4846 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1662,Z5710,Z1662,Z1662⟩,⟨(R u113 Z2520 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3639,Z7668,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R Z7704 u64 64),(R u65 Z24 65)⟩,⟨Z1024,(R (R Z4875 u63 63) u127 127),Z1024,Z1024⟩,⟨(R Z1778 u102 102),(R (R Z5746 u63 63) u127 127),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2575,(R Z7271 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z189,Z4036,(R Z7821 u58 58),Z189⟩,⟨(R u87 Z1183 87),(R Z5018 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,Z5976,Z2020,Z2020⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7357 u16 16) u28 28) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4484 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1312 26),Z5298,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2206,Z6739,Z2206,Z2206⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7442 u58 58),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4708 u63 63) u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1519,(R Z5478 u124 124),Z1519,Z1519⟩,⟨(R u109 Z2328 109),(R (R Z6883 u58 58) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,Z7584,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R Z7742 u28 28),(R u1 Z45 1)⟩,⟨Z1041,(R (R (R Z4902 u63 63) u124 124) u127 127),Z1041,Z1041⟩,⟨Z1850,(R Z5771 u124 124),Z1850,Z1850⟩,⟨Z2639,(R (R (R Z7305 u16 16) u58 58) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R u70 Z276 70),Z4100,(R Z7847 u64 64),(R u70 Z276 70)⟩,⟨(R u87 Z1199 87),(R (R Z5046 u63 63) u127 127),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2053,(R (R Z6250 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2844,(R (R (R Z7375 u16 16) u58 58) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4551 u63 63) u127 127),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1389,(R Z5360 u124 124),Z1389,Z1389⟩,⟨(R u107 Z2232 107),(R (R (R Z6777 u16 16) u58 58) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z7464,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4746,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1573,Z5654,Z1573,Z1573⟩,⟨Z2435,(R Z7072 u28 28),Z2435,Z2435⟩,⟨Z3524,Z7624,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R (R (R Z7768 u28 28) u58 58) u64 64),(R u65 Z116 65)⟩,⟨Z1100,Z4946,Z1100,Z1100⟩,⟨Z1876,Z5807,Z1876,Z1876⟩,⟨(R Z2678 u124 124),(R (R Z7324 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z333,Z4236,Z333,Z333⟩,⟨Z1227,(R Z5205 u124 124),Z1227,Z1227⟩,⟨Z2069,Z6296,Z2069,Z2069⟩,⟨Z2873,(R (R Z7392 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4587 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1445,(R (R Z5381 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u43 Z2250 43),Z6803,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7503,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z936,Z4790,Z936,Z936⟩,⟨Z1625,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z7148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3596,Z7653,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z161,Z3874,(R Z7789 u58 58),Z161⟩,⟨Z1134,(R Z4994 u102 102),Z1134,Z1134⟩,⟨(R u45 Z1899 45),(R (R Z5842 u63 63) u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2726 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4324,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1245,(R (R Z5267 u63 63) u127 127),Z1245,Z1245⟩,⟨(R Z2101 u102 102),Z6416,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2889,Z7417,Z2889,Z2889⟩⟩,⟨⟨Z618,(R (R Z4640 u102 102) u124 124),Z618,Z618⟩,⟨Z1489,Z5404,Z1489,Z1489⟩,⟨(R u45 Z2310 45),Z6848,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3390,Z7542,Z3390,Z3390⟩⟩,⟨⟨Z992,Z4854,Z992,Z992⟩,⟨(R Z1672 u80 80),Z5719,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3654,(R Z7677 u64 64),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7722 u64 64),(R u65 Z28 65)⟩,⟨Z1028,(R (R Z4880 u102 102) u124 124),Z1028,Z1028⟩,⟨Z1784,(R Z5753 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2591 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,(R (R Z4048 u63 63) u127 127),(R Z7829 u64 64),Z194⟩,⟨(R u87 Z1187 87),(R Z5026 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,(R Z6028 u64 64),Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4500,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R Z5304 u124 124),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R u43 Z2216 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3007 43),(R Z7447 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z724,(R (R (R Z4726 u63 63) u124 124) u127 127),Z724,Z724⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z5485 u102 102) u124 124),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2334 45),(R (R Z7055 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,(R (R Z7595 u28 28) u58 58),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R Z7752 u28 28) u58 58),(R u65 Z65 65)⟩,⟨(R Z1068 u23 23),Z4926,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1859,(R (R Z5782 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2647,(R (R Z7309 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4109 u124 124),(R (R Z7852 u58 58) u64 64),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1213,(R Z5051 u124 124),Z1213,Z1213⟩,⟨Z2057,(R (R Z6258 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2852,(R (R Z7379 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z531 43),Z4556,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,Z5367,Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z6781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),(R Z7473 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4768,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1598 u23 23) u63 63),Z5658,(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7081 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3546,(R Z7633 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R Z7774 u58 58),(R u65 Z126 65)⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1881,(R (R (R Z5815 u63 63) u124 124) u127 127),Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R (R Z7328 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4252 u63 63) u127 127),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1231 87),Z5218,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2082,(R Z6310 u28 28),Z2082,Z2082⟩,⟨Z2877,(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4604,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5385,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),(R Z6817 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,Z7508,Z3317,Z3317⟩⟩,⟨⟨Z960,(R Z4796 u124 124),Z960,Z960⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5694,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7166 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,Z7657,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z172,Z3878,(R Z7793 u64 64),Z172⟩,⟨(R u70 Z1138 70),(R Z4999 u124 124),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1944,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1944,Z1944⟩,⟨(R u62 Z2748 62),(R (R Z7344 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u70 Z383 70),Z4348,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6482,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2893,(R Z7422 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z4648 u63 63) u102 102) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1497,(R (R Z5411 u63 63) u127 127),Z1497,Z1497⟩,⟨(R u109 Z2314 109),Z6852,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,Z7558,Z3395,Z3395⟩⟩,⟨⟨Z999,Z4859,Z999,Z999⟩,⟨(R Z1676 u80 80),(R Z5727 u102 102),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2532 49),(R Z7192 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3674,Z7682,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R Z7688 u28 28),(R u1 Z8 1)⟩,⟨Z1016,(R Z4865 u124 124),Z1016,Z1016⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5737 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7238 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z178,Z4006,Z7808,Z178⟩,⟨(R u87 Z1176 87),Z5006,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1966 u6 6),(R (R Z5859 u63 63) u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u62 Z2754 62),(R (R Z7350 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4366 u63 63) u127 127),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1296,(R (R Z5284 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2177,(R (R Z6562 u28 28) u58 58),Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z7429,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4682 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1510,Z5455,Z1510,Z1510⟩,⟨(R u109 Z2321 109),Z6869,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,Z7569,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7734 u28 28),(R u65 Z34 65)⟩,⟨Z1033,Z4890,Z1033,Z1033⟩,⟨(R u107 Z1827 107),(R (R Z5760 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2612 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4076,Z7837,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1192 87),Z5036,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,(R (R Z6236 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R Z7366 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4524 u102 102),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1371,(R Z5324 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2224 43),(R (R Z6770 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),Z7453,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z750,Z4736,Z750,Z750⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z5498 u63 63) u127 127),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7060 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3500,(R Z7603 u58 58),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z7759 u28 28),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),Z4933,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1866,(R Z5792 u102 102),Z1866,Z1866⟩,⟨Z2661,(R (R Z7316 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z315,(R (R Z4120 u63 63) u127 127),Z315,Z315⟩,⟨Z1218,Z5198,Z1218,Z1218⟩,⟨Z2062,(R (R Z6276 u16 16) u80 80),Z2062,Z2062⟩,⟨(R Z2864 u64 64),(R (R Z7385 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4568,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1401,Z5373,Z1401,Z1401⟩,⟨(R u43 Z2243 43),Z6789,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R Z7481 u58 58),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨Z921,Z4775,Z921,Z921⟩,⟨Z1604,(R (R Z5671 u63 63) u127 127),Z1604,Z1604⟩,⟨(R Z2484 u80 80),(R Z7106 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3574,(R Z7644 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7781 u64 64),Z141⟩,⟨Z1126,Z4960,Z1126,Z1126⟩,⟨Z1886,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1886,Z1886⟩,⟨(R u113 Z2712 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z4280,Z348,Z348⟩,⟨(R u87 Z1236 87),(R (R Z5257 u63 63) u127 127),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2093,(R Z6346 u64 64),Z2093,Z2093⟩,⟨Z2882,Z7406,Z2882,Z2882⟩⟩,⟨⟨Z611,(R (R Z4618 u63 63) u127 127),Z611,Z611⟩,⟨Z1466,(R Z5393 u102 102),Z1466,Z1466⟩,⟨(R Z2294 u124 124),Z6825,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3328,(R Z7526 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z971,(R Z4810 u124 124),Z971,Z971⟩,⟨Z1656,(R (R Z5704 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u113 Z2517 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z7664,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7697,(R u65 Z21 65)⟩,⟨Z1021,Z4871,Z1021,Z1021⟩,⟨Z1755,(R (R Z5742 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R (R Z7255 u28 28) u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,(R Z4020 u102 102),(R Z7814 u64 64),Z186⟩,⟨(R u87 Z1180 87),(R (R Z5011 u63 63) u127 127),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,(R (R (R Z5867 u63 63) u124 124) u127 127),Z2006,Z2006⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7354 u16 16) u28 28) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4472,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1304 u90 90),(R (R (R Z5291 u63 63) u102 102) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2202,(R (R Z6732 u16 16) u80 80),Z2202,Z2202⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7433 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4698 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1516,(R (R Z5472 u63 63) u127 127),Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R Z6877 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R Z7576 u58 58),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R Z7738 u28 28),(R u1 Z39 1)⟩,⟨Z1037,(R (R Z4897 u63 63) u127 127),Z1037,Z1037⟩,⟨Z1838,(R (R Z5765 u102 102) u124 124),Z1838,Z1838⟩,⟨Z2626,(R (R Z7302 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z237 65),Z4084,Z7843,(R u65 Z237 65)⟩,⟨(R u87 Z1196 87),Z5042,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R (R Z6244 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2840,(R (R Z7370 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z496 78),(R Z4542 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1385 u28 28),(R Z5355 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2228 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),Z7458,(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4743 u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u78 Z1559 78),(R Z5503 u124 124),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3517,Z7618,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R Z7763 u28 28),(R u1 Z91 1)⟩,⟨Z1096,Z4943,Z1096,Z1096⟩,⟨Z1873,Z5802,Z1873,Z1873⟩,⟨(R Z2675 u124 124),(R (R Z7321 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z330,(R Z4224 u102 102),Z330,Z330⟩,⟨(R Z1223 u23 23),Z5202,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2066,(R (R (R Z6288 u16 16) u58 58) u80 80),Z2066,Z2066⟩,⟨Z2869,(R (R Z7389 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),(R Z4580 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,Z5377,Z1411,Z1411⟩,⟨(R u43 Z2247 43),Z6797,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3310,(R (R Z7488 u58 58) u64 64),Z3310,Z3310⟩⟩,⟨⟨Z932,(R (R Z4783 u63 63) u127 127),Z932,Z932⟩,⟨(R u87 Z1612 87),(R (R Z5679 u63 63) u127 127),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),Z7139,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R (R Z7650 u28 28) u58 58),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z158,Z3866,(R Z7786 u64 64),Z158⟩,⟨(R u70 Z1131 70),(R (R Z4965 u63 63) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1890,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1890,Z1890⟩,⟨(R u113 Z2719 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z4296,Z363,Z363⟩,⟨Z1241,Z5263,Z1241,Z1241⟩,⟨(R Z2098 u102 102),Z6384,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2886,Z7411,Z2886,Z2886⟩⟩,⟨⟨Z615,(R Z4628 u102 102),Z615,Z615⟩,⟨Z1477,Z5399,Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z6843 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3357,Z7534,Z3357,Z3357⟩⟩,⟨⟨Z986,(R (R Z4848 u63 63) u127 127),Z986,Z986⟩,⟨Z1664,Z5711,Z1664,Z1664⟩,⟨(R u113 Z2521 113),(R (R Z7180 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,Z7708,(R u65 Z25 65)⟩,⟨Z1025,(R Z4876 u102 102),Z1025,Z1025⟩,⟨(R Z1779 u102 102),(R Z5747 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2576 49),(R Z7276 u58 58),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,(R Z4040 u124 124),(R Z7822 u64 64),Z190⟩,⟨(R u87 Z1184 87),(R (R Z5020 u63 63) u127 127),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2022,Z5982,Z2022,Z2022⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7358 u16 16) u28 28) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1313 26),(R Z5300 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2212 43),Z6743,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7443 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4718 u63 63) u127 127),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1520 26),(R (R Z5480 u63 63) u127 127),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2330 45),(R (R Z7037 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R Z7587 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3765,(R Z7744 u28 28),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1042,Z4921,Z1042,Z1042⟩,⟨Z1853,(R (R Z5773 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2642,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4102,(R (R Z7848 u58 58) u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1200 87),Z5047,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2054,(R (R Z6252 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2846,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4552 u63 63) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1390,(R (R Z5362 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2234 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7467 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4747,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,(R Z5655 u102 102),Z1575,Z1575⟩,⟨(R Z2456 u64 64),Z7073,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3525,(R Z7626 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7769,(R u65 Z117 65)⟩,⟨Z1102,Z4947,Z1102,Z1102⟩,⟨Z1877,(R (R Z5810 u63 63) u127 127),Z1877,Z1877⟩,⟨(R Z2679 u124 124),(R (R Z7325 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z4240,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1228 87),(R (R Z5207 u63 63) u127 127),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2072,Z6300,Z2072,Z2072⟩,⟨Z2874,(R (R (R Z7393 u16 16) u58 58) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4588 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1447,(R Z5382 u102 102),Z1447,Z1447⟩,⟨(R u43 Z2251 43),Z6806,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7505,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4791 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1627,Z5689,Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R Z7151 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3609,Z7654,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7790 u64 64),Z163⟩,⟨(R u70 Z1135 70),Z4996,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1930 109),Z5843,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R (R (R Z7341 u16 16) u58 58) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4328,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1246,Z5268,Z1246,Z1246⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6458,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2890,Z7418,Z2890,Z2890⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4645 u63 63) u102 102) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1491,(R (R Z5407 u63 63) u127 127),Z1491,Z1491⟩,⟨(R u45 Z2311 45),Z6849,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3392,(R Z7545 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z993,Z4855,Z993,Z993⟩,⟨Z1673,(R Z5722 u124 124),Z1673,Z1673⟩,⟨(R u49 Z2526 49),(R (R Z7185 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3656,Z7678,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R Z7725 u58 58),(R u65 Z29 65)⟩,⟨Z1029,(R (R (R Z4882 u63 63) u102 102) u127 127),Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z5754,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4056,(R (R Z7832 u58 58) u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1188 87),(R (R Z5028 u63 63) u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2035,(R (R Z6170 u16 16) u80 80),Z2035,Z2035⟩,⟨(R Z2810 u23 23),(R (R Z7362 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z463,(R (R Z4510 u63 63) u127 127),Z463,Z463⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R Z5306 u63 63) u127 127),(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u43 Z2217 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3009 43),(R Z7448 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4727 u63 63) u124 124) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 Z1528 62),(R (R (R Z5487 u63 63) u102 102) u127 127),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7056 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3489,(R (R Z7596 u28 28) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3774,(R Z7754 u28 28),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u87 Z1070 87),Z4927,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1861,(R (R Z5785 u63 63) u127 127),Z1861,Z1861⟩,⟨Z2648,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4110 u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1214,(R (R Z5053 u63 63) u127 127),Z1214,Z1214⟩,⟨Z2058,(R (R Z6260 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2853,(R (R (R Z7381 u16 16) u58 58) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),(R Z4558 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨(R u107 Z2239 107),(R Z6783 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),Z7474,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4769,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1599,Z5659,Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),Z7090,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3564,Z7634,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R Z7775 u64 64),(R u65 Z127 65)⟩,⟨Z1110,Z4955,Z1110,Z1110⟩,⟨Z1882,(R Z5818 u102 102),Z1882,Z1882⟩,⟨(R u49 Z2687 49),(R (R Z7329 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z342 87),Z4268,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1232 87),(R (R Z5221 u63 63) u127 127),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2083,(R Z6312 u28 28),Z2083,Z2083⟩,⟨Z2878,Z7399,Z2878,Z2878⟩⟩,⟨⟨Z593,Z4606,Z593,Z593⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5387 u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),Z6820,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3319,(R Z7511 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z4798 u63 63) u127 127),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5695 u124 124),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7169 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3616,(R Z7658 u58 58),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z3879,(R Z7795 u64 64),Z173⟩,⟨(R u70 Z1140 70),(R (R Z5001 u63 63) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1949,Z5853,Z1949,Z1949⟩,⟨(R u62 Z2749 62),(R (R Z7345 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z386,Z4354,Z386,Z386⟩,⟨(R u26 Z1255 26),(R Z5274 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6486 u58 58),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2916 u58 58),(R Z7424 u28 28),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4650,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1498,(R (R Z5414 u63 63) u127 127),Z1498,Z1498⟩,⟨(R u109 Z2315 109),(R Z6855 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3397,(R Z7559 u58 58),Z3397,Z3397⟩⟩,⟨⟨Z1001,(R Z4860 u102 102),Z1001,Z1001⟩,⟨(R Z1677 u80 80),(R Z5728 u102 102),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2549 113),(R Z7200 u58 58),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,(R Z7683 u58 58),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7693 u28 28),(R u1 Z18 1)⟩,⟨Z1017,(R (R Z4867 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1731,Z5738,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z7246 u58 58),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z4008,Z7809,Z182⟩,⟨(R u87 Z1177 87),Z5007,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1967 u6 6),(R (R (R Z5861 u63 63) u124 124) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2757,(R (R (R Z7351 u16 16) u58 58) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z398,(R (R Z4367 u63 63) u127 127),Z398,Z398⟩,⟨Z1299,(R Z5285 u102 102),Z1299,Z1299⟩,⟨(R Z2178 u58 58),(R Z6598 u64 64),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u113 Z2937 113),Z7430,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4690 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1513,Z5459,Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R Z6873 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7572,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7735 u28 28),Z35⟩,⟨Z1034,(R (R Z4893 u63 63) u127 127),Z1034,Z1034⟩,⟨(R u107 Z1828 107),(R Z5761 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4078,(R Z7838 u58 58),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1193 87),Z5038,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R (R Z6238 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u87 Z2829 87),(R (R Z7367 u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z481 u14 14),Z4530,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1381 u28 28),(R (R Z5326 u63 63) u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2225 43),(R (R Z6771 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7455,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4739,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1547,Z5499,Z1547,Z1547⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7062 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3501,(R Z7604 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R Z7760 u28 28),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),(R Z4934 u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1867,(R (R (R Z5795 u63 63) u102 102) u127 127),Z1867,Z1867⟩,⟨Z2666,(R (R (R Z7318 u16 16) u58 58) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z323 u23 23),Z4194,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1219,Z5199,Z1219,Z1219⟩,⟨Z2063,(R (R Z6278 u16 16) u80 80),Z2063,Z2063⟩,⟨(R Z2866 u64 64),(R (R (R Z7386 u16 16) u58 58) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4572,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,(R Z5374 u102 102),Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z6790,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7482 u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z922,Z4777,Z922,Z922⟩,⟨(R u87 Z1606 87),(R Z5672 u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2485 u80 80),Z7109,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3575,(R Z7646 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3862,Z7782,Z146⟩,⟨(R u70 Z1127 70),Z4961,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1887,(R Z5828 u102 102),Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,(R Z4284 u102 102),Z353,Z353⟩,⟨(R u87 Z1237 87),Z5258,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2094,(R Z6348 u64 64),Z2094,Z2094⟩,⟨Z2883,Z7407,Z2883,Z2883⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4619 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1467,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1467,Z1467⟩,⟨(R u45 Z2297 45),(R Z6828 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R Z7527 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4812 u63 63) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1658,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1658,Z1658⟩,⟨(R u113 Z2518 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z7665 u58 58),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7701,(R u65 Z22 65)⟩,⟨Z1022,Z4872,Z1022,Z1022⟩,⟨Z1771,Z5743,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z4032,(R Z7816 u64 64),Z187⟩,⟨(R u87 Z1181 87),(R Z5013 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,(R (R (R Z5870 u63 63) u124 124) u127 127),Z2017,Z2017⟩,⟨(R Z2782 u126 126),(R (R (R Z7355 u16 16) u28 28) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1305 u90 90),Z5293,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2203,Z6733,Z2203,Z2203⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7434 u28 28),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4700 u124 124),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1517,(R Z5473 u102 102),Z1517,Z1517⟩,⟨(R u109 Z2326 109),(R Z6879 u58 58),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R Z7577 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R Z7739 u28 28) u58 58),(R u1 Z43 1)⟩,⟨Z1038,(R Z4898 u124 124),Z1038,Z1038⟩,⟨Z1841,(R (R (R Z5767 u63 63) u102 102) u127 127),Z1841,Z1841⟩,⟨Z2628,(R (R Z7303 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z4088,(R Z7844 u58 58),(R u65 Z239 65)⟩,⟨(R u87 Z1197 87),Z5043,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,(R (R Z6246 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2841,(R (R Z7371 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4549 u63 63) u127 127),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1387,Z5357,Z1387,Z1387⟩,⟨(R u107 Z2229 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7459 u58 58),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z776,Z4744,Z776,Z776⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5505 u63 63) u127 127),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3519,(R Z7622 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R (R Z7764 u28 28) u58 58),(R u1 Z100 1)⟩,⟨Z1097,(R Z4944 u102 102),Z1097,Z1097⟩,⟨Z1874,Z5803,Z1874,Z1874⟩,⟨(R Z2676 u124 124),(R (R (R Z7322 u16 16) u28 28) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z331,Z4233,Z331,Z331⟩,⟨(R Z1224 u23 23),Z5203,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2067,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2067,Z2067⟩,⟨Z2870,(R (R (R Z7390 u16 16) u58 58) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z565,(R (R Z4585 u63 63) u127 127),Z565,Z565⟩,⟨Z1412,Z5378,Z1412,Z1412⟩,⟨(R u43 Z2248 43),Z6801,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7500 u64 64),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z933 u90 90),Z4787,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1615 87),(R Z5681 u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2506 113),Z7141,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3593,(R (R Z7651 u28 28) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z159,Z3868,Z7787,Z159⟩,⟨Z1132,Z4991,Z1132,Z1132⟩,⟨(R u45 Z1892 45),(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,Z4300,Z372,Z372⟩,⟨Z1242,Z5264,Z1242,Z1242⟩,⟨(R Z2099 u102 102),(R Z6400 u64 64),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2887,(R Z7413 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R Z616 u80 80),(R Z4632 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1487,(R (R Z5402 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u45 Z2301 45),(R Z6844 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,Z7535,Z3359,Z3359⟩⟩,⟨⟨Z989,(R Z4851 u102 102),Z989,Z989⟩,⟨Z1666,(R (R Z5716 u63 63) u127 127),Z1666,Z1666⟩,⟨Z2522,(R (R Z7181 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3652,Z7674,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7710 u58 58),(R u65 Z26 65)⟩,⟨Z1026,(R Z4878 u102 102),Z1026,Z1026⟩,⟨(R Z1780 u102 102),(R (R Z5749 u63 63) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2579 49),(R Z7288 u58 58),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,(R (R Z4045 u63 63) u127 127),Z7823,Z192⟩,⟨(R u87 Z1185 87),Z5023,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,Z5984,Z2025,Z2025⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z7359 u16 16) u28 28) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨(R u26 Z1315 26),(R (R Z5302 u63 63) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),(R (R Z6748 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z7444 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4720 u63 63) u127 127),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u62 Z1523 62),(R Z5483 u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2331 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R Z7588 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R (R Z7746 u28 28) u58 58),(R u65 Z63 65)⟩,⟨(R Z1064 u23 23),Z4922,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1856,(R (R Z5778 u63 63) u127 127),Z1856,Z1856⟩,⟨Z2645,(R (R Z7307 u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4104,(R Z7850 u64 64),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1201,(R Z5048 u124 124),Z1201,Z1201⟩,⟨Z2055,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2055,Z2055⟩,⟨Z2847,(R (R Z7377 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z519 43),Z4553,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1391,Z5364,Z1391,Z1391⟩,⟨(R u107 Z2235 107),Z6779,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7468,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4748 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,Z5656,Z1578,Z1578⟩,⟨(R Z2457 u16 16),Z7077,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3528,(R Z7628 u58 58),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7771,(R u65 Z118 65)⟩,⟨Z1104,(R Z4949 u124 124),Z1104,Z1104⟩,⟨Z1879,(R Z5811 u124 124),Z1879,Z1879⟩,⟨(R Z2680 u124 124),(R (R Z7326 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z335,(R Z4244 u124 124),Z335,Z335⟩,⟨(R u87 Z1229 87),Z5210,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2080,Z6302,Z2080,Z2080⟩,⟨Z2875,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z589 u28 28),(R Z4592 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1456,Z5383,Z1456,Z1456⟩,⟨(R u43 Z2252 43),Z6809,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7506,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z958 u23 23),Z4792,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5692 u63 63) u127 127),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7161 u58 58),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7655,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3876,Z7791,Z164⟩,⟨Z1136,Z4997,Z1136,Z1136⟩,⟨(R u109 Z1931 109),(R (R Z5846 u63 63) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u70 Z380 70),(R Z4340 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1247,(R Z5269 u102 102),Z1247,Z1247⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6460,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2891,Z7419,Z2891,Z2891⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4646 u63 63) u102 102) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1493,Z5408,Z1493,Z1493⟩,⟨(R u45 Z2312 45),Z6850,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3393,Z7552,Z3393,Z3393⟩⟩,⟨⟨Z995,(R Z4856 u124 124),Z995,Z995⟩,⟨(R Z1674 u80 80),(R (R Z5724 u63 63) u127 127),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2528 49),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3658,Z7679,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R Z7729 u64 64),(R u65 Z30 65)⟩,⟨Z1030,Z4884,Z1030,Z1030⟩,⟨(R u107 Z1815 107),Z5755,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4060,Z7833,(R u1 Z207 1)⟩,⟨(R u87 Z1189 87),(R Z5032 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2038,(R (R Z6172 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2816,(R (R Z7363 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4512 u63 63) u127 127),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R (R (R u26 Z1331 26) u28 28) u58 58),(R Z5307 u124 124),(R (R (R u26 Z1331 26) u28 28) u58 58),(R (R (R u26 Z1331 26) u28 28) u58 58)⟩,⟨(R u43 Z2218 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3015 43),(R Z7449 u28 28),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4728 u63 63) u124 124) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1530 26),(R (R Z5493 u63 63) u127 127),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7057 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3495,Z7599,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3793,(R Z7755 u28 28),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u87 Z1071 87),Z4928,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1862,(R (R (R Z5787 u63 63) u124 124) u127 127),Z1862,Z1862⟩,⟨Z2650,(R (R Z7311 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4111 u124 124),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1215,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1215,Z1215⟩,⟨Z2059,(R (R Z6270 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2856,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z545 107),(R Z4560 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,Z5369,Z1397,Z1397⟩,⟨(R u107 Z2240 107),Z6784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7478 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z883,Z4772,Z883,Z883⟩,⟨(R u87 Z1600 87),(R Z5660 u124 124),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2475,Z7098,Z2475,Z2475⟩,⟨Z3566,(R Z7641 u58 58),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7776,(R u65 Z128 65)⟩,⟨Z1113,Z4957,Z1113,Z1113⟩,⟨Z1883,(R Z5819 u102 102),Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R (R (R Z7330 u16 16) u58 58) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4269,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1233 87),Z5247,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2084,Z6314,Z2084,Z2084⟩,⟨Z2879,(R Z7401 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z599,Z4608,Z599,Z599⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5389 u63 63) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),Z6822,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z7522 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u87 Z967 87),Z4804,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1652,(R (R Z5697 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u113 Z2514 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R Z7659 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z174,Z3881,(R (R Z7796 u58 58) u64 64),Z174⟩,⟨(R u70 Z1141 70),Z5003,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1955,(R Z5854 u124 124),Z1955,Z1955⟩,⟨Z2750,(R (R Z7347 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z389,Z4356,Z389,Z389⟩,⟨(R u26 Z1258 26),(R (R Z5276 u63 63) u127 127),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6532 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2921 113),Z7425,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4672 u63 63) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1499,(R (R (R Z5416 u63 63) u124 124) u127 127),Z1499,Z1499⟩,⟨(R u109 Z2316 109),Z6859,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,(R Z7563 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z1002,Z4861,Z1002,Z1002⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5729 u102 102) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7226 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,(R Z7684 u64 64),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30045 ok30045)
