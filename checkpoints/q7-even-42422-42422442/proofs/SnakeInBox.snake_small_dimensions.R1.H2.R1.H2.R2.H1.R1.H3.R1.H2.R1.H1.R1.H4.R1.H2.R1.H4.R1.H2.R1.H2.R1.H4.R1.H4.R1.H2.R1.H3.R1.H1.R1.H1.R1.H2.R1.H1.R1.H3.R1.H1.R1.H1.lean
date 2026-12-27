import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33383 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3309875) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 29140078370853) (lf 7527082316872943042590) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823350956063) (lf 123158993305676) (lf 69823350956063) (lf 69823350956063)) (lf 15101272273)) (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 9371765736944066543656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 6493992581253686394892) (lf 57729259970569) (lf 57729259970569)) (lf 16846282987)) (node (node (lf 26939175854093) (lf 116557896908816) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816619602099) (lf 139650460008506) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322920481182758551622) (lf 1441840) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1135041812513849524)) (node (node (lf 3691241495) (lf 8264952076524132401176) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 9372080995515052818484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540295949652901910) (lf 107763548586026) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 17114783935))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631049348) (lf 102265185058846) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 864796144299327646) (lf 76974940848136) (lf 864796144299327646) (lf 864796144299327646)) (lf 7315693637)) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131685) (lf 123156577386536) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 114358605185036) (lf 128107668906181) (lf 128107668906181)) (lf 139104127590573)) (node (node (lf 114910844559503) (lf 9371783738148436525072) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339638579221) (lf 138552156323916) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1605700) (lf 1712209) (lf 1712209)) (lf 1693418338862825560)) (node (node (lf 10330573011789929414664) (lf 9371810764144247308312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639465) (lf 9298086854736732602422) (lf 3825639465) (lf 3825639465)) (node (lf 729161) (lf 104465550524466) (lf 729161) (lf 729161)) (lf 3260675))) (node (node (node (lf 4764852231) (lf 3457357) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663461) (lf 123155906297886) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 90169080578056) (lf 1613893) (lf 1613893)) (lf 7047274567)) (node (node (lf 112709673787531) (lf 3506559) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053955576194228362) (lf 90169885884436) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139654017663182)) (node (node (lf 801725406134829203) (lf 7379409281792660979736) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 134702322573461) (lf 7379517383576880857140) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858284177) (lf 6789149506826970382372) (lf 114912858284177) (lf 114912858284177)) (lf 16980599027)) (node (node (lf 1269787) (lf 139648178307096) (lf 1269787) (lf 1269787)) (node (lf 864792845495992488) (lf 7822338323837052616762) (lf 864792845495992488) (lf 864792845495992488)) (lf 1810635) (lf 3293461))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 139649252048936) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276964839556) (lf 127552476479496) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047028777)) (node (node (lf 9961593089371192508422) (lf 92368640737296) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 106114751766697) (lf 105565330604086) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724033677) (lf 107763145932836) (lf 114912724033677) (lf 114912724033677)) (lf 8389566549)) (node (node (lf 117108257235077) (lf 7527046284777389129752) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 7527172400960118521908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308436063486509076) (lf 129753378816036) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16980599029)) (node (node (lf 156136825323532) (lf 9371720695450234617886) (lf 156136825323532) (lf 156136825323532)) (node (lf 105015911211163) (lf 9298113881832055013440) (lf 105015911211163) (lf 105015911211163)) (lf 761933) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608644) (lf 98966650126366) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 69823216672799) (lf 123159127523406) (lf 69823216672799) (lf 69823216672799)) (lf 1892581)) (node (node (lf 7379454313395251101828) (lf 3195245) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 8264979106917989695528) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527523827993837576) (lf 8560036924712169029644) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15772246187)) (node (node (lf 44531361882121) (lf 139647641436176) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213615283) (lf 1572928) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858300559) (lf 130853695766576) (lf 114912858300559) (lf 114912858300559)) (lf 2023543)) (node (node (lf 10268893319) (lf 7084369463003828371480) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 102266795671606) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 134151828045866) (lf 2023623) (lf 2023623)) (lf 17114833089))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 1324114369164148775) (lf 9298023791147809767454) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1144019321196298398) (lf 8559919828922833928200) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15906709733)) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 139649252048936) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 91268994875406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135037413930598572)) (node (node (lf 114910844559497) (lf 9298059812248247402512) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412501) (lf 139651802185806) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 1949806) (lf 53331750412361) (lf 53331750412361)) (lf 1693418338057388088)) (node (node (lf 10330573028832560971784) (lf 109961363914776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 9298113876334496874550) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 130854232637496) (lf 14564368585) (lf 14564368585)) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 139648580960286) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910847266820) (lf 6789149491433807593480) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16577798375)) (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 100067638165556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 97866467393556) (lf 59928551661581) (lf 59928551661581)) (lf 7852679219)) (node (node (lf 1677893637) (lf 92369177608216) (lf 1677893637) (lf 1677893637)) (node (lf 134702322458773) (lf 100067638165556) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556881) (lf 93469494558756) (lf 123709085556881) (lf 123709085556881)) (lf 17114816747)) (node (node (lf 3959676955) (lf 6715371534432717832222) (lf 3959676955) (lf 3959676955)) (node (lf 864792845361676440) (lf 113262180548666) (lf 864792845361676440) (lf 864792845361676440)) (lf 1663131) (lf 3473689))) (node (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 7379508369780556333096) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 78074720927756) (lf 13893181639) (lf 13893181639)) (lf 128108541542600)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (node (lf 864788446778294416) (lf 123157516910646) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130306960629957) (lf 134151425392676) (lf 130306960629957) (lf 130306960629957)) (lf 7852433461)) (node (node (lf 954846693886673028) (lf 102264782405656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 109963242962996) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 96768163708966) (lf 134704470204565) (lf 134704470204565)) (lf 16980549853)) (node (node (lf 1288063580369010702) (lf 105563719991326) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 855786745484361882) (lf 112163608428616) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980386013) (lf 3227941)))) (node (node (node (node (lf 872488965) (lf 3506487) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 7822239229252087496734) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200686117051) (lf 9298167936022699835476) (lf 140200686117051) (lf 140200686117051)) (lf 1990887)) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 7379562412976084877352) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 8707628891700623392780) (lf 128106595147973) (lf 128106595147973)) (lf 68726792233005)) (node (node (lf 10035389073414974177288) (lf 98965710602256) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602945163411) (lf 123158724870216) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532717255) (lf 1507384) (lf 131405532717255) (lf 131405532717255)) (lf 17114783987)) (node (node (lf 10671546503) (lf 9371765728147973521432) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558553) (lf 109963377180726) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 8707691961886615994416) (lf 1777753) (lf 1777753)) (lf 17047716032))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 7822338308443889827870) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926223028280) (lf 101164197019656) (lf 175926223028280) (lf 175926223028280)) (lf 16443613413)) (node (node (lf 3020005387) (lf 3416479) (lf 3020005387) (lf 3020005387)) (node (lf 59926672416781) (lf 102266124582956) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 114358739402766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135037413527748780)) (node (node (lf 936845489248256136) (lf 138548129792016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 139652204838996) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 134153572876356) (lf 44535388905489) (lf 44535388905489)) (lf 8389615731)) (node (node (lf 101715094446217) (lf 113259898847256) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 9371954895824997842998) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564270233) (lf 129757942218856) (lf 14564270233) (lf 14564270233)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 100066832859176) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 9002758780282980319240) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047)) (node (node (lf 7527046280383705464964) (lf 83572547584016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 112162266251316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 129752305074196) (lf 114912724082885) (lf 114912724082885)) (lf 16577880243)) (node (node (lf 3556941829) (lf 8264898033328603856920) (lf 3556941829) (lf 3556941829)) (node (lf 1098977826827436180) (lf 7379535397975390371892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322190992) (lf 7010555471708161441828) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 9372081034555501134010)) (node (node (lf 12550627475) (lf 7527028273677414498334) (lf 12550627475) (lf 12550627475)) (node (lf 11584834533905444192282) (lf 123157785346106) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6510321749) (lf 3391773))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824393) (lf 9371756729744811786280) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 101164465455116) (lf 13893165191) (lf 13893165191)) (lf 1925227)) (node (node (lf 711647915559436422) (lf 7379472327789397770256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995911824) (lf 105565599039546) (lf 105564995911824) (lf 105564995911824)) (node (lf 8117504253868195217548) (lf 104464745218086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664576181)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 9298077846437966217268) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070629994644) (lf 127554489745446) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2089087)) (node (node (lf 105014032031887) (lf 123155906297886) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 9371900862525073948744) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1135030266232471756) (lf 3309863)))) (node (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202318980) (lf 9371765731446508404766) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 105015911309471) (lf 9372081013107238862932) (lf 105015911309471) (lf 105015911309471)) (lf 7852597349)) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 128654404575370) (lf 112161460944936) (lf 128654404575370) (lf 128654404575370)) (node (lf 128106595147913) (lf 8707655913298387664908) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639757)) (node (node (lf 97316511015053) (lf 9297978747454954586128) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089973376486105234) (lf 113263388508236) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1071971074416656582) (lf 127555697705016) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577781943)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 112162400469046) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 127555160834096) (lf 5973385241) (lf 5973385241)) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126455112851590) (lf 113260301500446) (lf 126455112851590) (lf 126455112851590)) (node (lf 12953575609) (lf 127552476479496) (lf 12953575609) (lf 12953575609)) (lf 16443547813)) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577771) (lf 7527082324569524437036) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 91269397528596) (lf 13893214411) (lf 13893214411)) (lf 140203773485263)) (node (node (lf 10403094675) (lf 86871619387416) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 2064508) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858317001) (lf 129757942218856) (lf 114912858317001) (lf 114912858317001)) (lf 8523833451)) (node (node (lf 972878684850667668) (lf 9298113859841822457880) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703145) (lf 7822284280641524072506) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007691) (lf 8560226103384309628990) (lf 1007691) (lf 1007691)) (lf 3440913))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 112161460944936) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 6789203534629336137736) (lf 125908377182341) (lf 125908377182341)) (lf 9076870068535266164902)) (node (node (lf 1171471) (lf 6715326490739862650896) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 1474612) (lf 26941055115281) (lf 26941055115281)) (node (lf 112713566560397) (lf 96768029491236) (lf 112713566560397) (lf 112713566560397)) (lf 8389566579)) (node (node (lf 99516071190675) (lf 94568200896536) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 102266661453876) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 101166076067876) (lf 64327135043605) (lf 64327135043605)) (lf 1711436586065756268)) (node (node (lf 1279072873453092876) (lf 9297915704756752678942) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11585104749883086422042) (lf 139650460008506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6241820749) (lf 3522845))) (node (node (node (lf 110511187370117) (lf 3228003) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 7822239234749645635624) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 127552744914956) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235)) (node (node (lf 927828394321764486) (lf 100065222246416) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 63225878470707) (lf 116560715481146) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707854109071898083468) (lf 134151559610406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664330421)) (node (node (lf 3691192343) (lf 139648178307096) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 123157382692916) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 8707655929791062081578) (lf 729111) (lf 729111)) (lf 1720444884563640382)) (node (node (lf 104464276209806) (lf 6715425577628246376478) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738356244511) (lf 139651399532616) (lf 35738356244511) (lf 35738356244511)) (lf 193520556802136) (lf 3178801))))) (node (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 10773132750418941878276) (lf 7600869293167915466782) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 34638576148511) (lf 138552156323916) (lf 34638576148511) (lf 34638576148511)) (lf 123709823844560)) (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 7084387486198430908456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 90169349013516) (lf 57729796874249) (lf 57729796874249)) (lf 16040943819)) (node (node (lf 44531361898509) (lf 123154966773776) (lf 44531361898509) (lf 44531361898509)) (node (lf 100617462112403) (lf 112163071557696) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322785372643846045710) (lf 104465416306736) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1103514964915290292)) (node (node (lf 3691175943) (lf 98966247473176) (lf 3691175943) (lf 3691175943)) (node (lf 9076626847213796245654) (lf 7084387493895012302902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 114360618450986) (lf 1777863) (lf 1777863)) (lf 17114718399))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 9297996769550045495326) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689398) (lf 6124949611188743929864) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7315693605)) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 9298167911833444024360) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 127552744914956) (lf 128106595131529) (lf 128106595131529)) (lf 130307497500845)) (node (node (lf 97316510998665) (lf 8265006115321614434320) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325255864371) (lf 139651667968076) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523156041) (lf 1704016) (lf 44535523156041) (lf 44535523156041)) (lf 1693418338862825528)) (node (node (lf 10330573028832560988180) (lf 7600959361861928157208) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 9371873831031705026614) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 134152364916786) (lf 5973286937) (lf 5973286937)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 9298167906335885885470) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 8560027915313891016712) (lf 46734412161093) (lf 46734412161093)) (lf 7047274535)) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 109962706092076) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 9002758786880050085908) (lf 1679437) (lf 1679437)) (lf 139654017630414)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 7527091336166825705524) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573265) (lf 91270471270436) (lf 123709085573265) (lf 123709085573265)) (lf 16980599019)) (node (node (lf 253979) (lf 9372080980121890029592) (lf 253979) (lf 253979)) (node (lf 864792845495992472) (lf 8265060181606887161914) (lf 864792845495992472) (lf 864792845495992472)) (lf 2056413) (lf 3375385))) (node (node (node (lf 79791760605869319544422404) (lf 3391835) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 6715425583125804515368) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (lf 13282128667113555558440)) (node (node (lf 87420906365067) (lf 6641584550441164013584) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390276241) (lf 109963377180726) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306960662733) (lf 114360215797796) (lf 130306960662733) (lf 130306960662733)) (lf 8389566517)) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 7600959377255090946100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 134151425392676) (lf 134704738771141) (lf 134704738771141)) (lf 16980599021)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 138001528610987) (lf 9371954901322555981888) (lf 138001528610987) (lf 138001528610987)) (lf 1024093) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 9297969747952281223198) (lf 99517413531813) (lf 99517413531813)) (node (lf 11732696719070832541726) (lf 138552290541646) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 1925349)) (node (node (lf 7379454317793297612932) (lf 3244397) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 6494019602851450667020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941613)) (node (node (lf 44533509398541) (lf 6715425569931664982032) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602810945683) (lf 138551351017536) (lf 133602810945683) (lf 133602810945683)) (node (lf 131405666967751) (lf 134152230699056) (lf 131405666967751) (lf 131405666967751)) (lf 1040503)) (node (node (lf 12282175639) (lf 8264961083723387158552) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558581) (lf 9297996782744185028662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1630359) (lf 97868346441776) (lf 1630359) (lf 1630359)) (lf 17114603713))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368224616454) (lf 9371810767442782191646) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1581121) (lf 78074452492296) (lf 1581121) (lf 1581121)) (lf 16443580645)) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 9372080988917983051816) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 96766553096206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1067481769849749676)) (node (node (lf 792713258540826760) (lf 112159850332176) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 123159530176596) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 1998964) (lf 44535523123217) (lf 44535523123217)) (lf 1693417238545760312)) (node (node (lf 84122774184073) (lf 7600977376260437671960) (lf 84122774184073) (lf 84122774184073)) (node (lf 94298575369917379513745432) (lf 9371900852629469298742) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368537) (lf 134152767569976) (lf 14564368537) (lf 14564368537)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 9372080983420424912926) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565911115702276) (lf 91268592222216) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15638257863)) (node (node (lf 112711552835717) (lf 83572547584016) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 102266661453876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 101165002326036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896691)) (node (node (lf 3556974613) (lf 6641584554839210524696) (lf 3556974613) (lf 3556974613)) (node (lf 828761849185206420) (lf 9297978767246163886132) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085524113) (lf 8707628904894762926116) (lf 123709085524113) (lf 123709085524113)) (lf 17114816699)) (node (node (lf 10671579283) (lf 6862945487022662680606) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (lf 2056347) (lf 3490073))) (node (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 8264952085320225423400) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 81373255860236) (lf 15503794375) (lf 15503794375)) (lf 128108541542568)) (node (node (lf 113810124972175) (lf 9297915697060171284496) (lf 113810124972175) (lf 113810124972175)) (node (lf 105564995944616) (lf 1490998) (lf 105564995944616) (lf 105564995944616)) (node (lf 130305886822541) (lf 96768163708966) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461)) (node (node (lf 954862087250813074) (lf 105563317338136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135802102669491) (lf 9298059832039456702516) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854716100) (lf 8560081975002093977638) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 16980484317)) (node (node (lf 1288063580368977934) (lf 112160789856286) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1126004372998078634) (lf 9371864833728054919240) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832804045) (lf 3326245)))) (node (node (node (node (lf 1409359877) (lf 3522871) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 8264961087021922041886) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691372703) (lf 9371954912317672259668) (lf 106115691372703) (lf 106115691372703)) (lf 1990891)) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 8265006128515753967656) (lf 129205167022219) (lf 129205167022219)) (node (lf 110514274869385) (lf 6789194529629104635916) (lf 110514274869385) (lf 110514274869385)) (lf 13429788191944845590572)) (node (node (lf 10035389090457605750796) (lf 9297969740255699828752) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 837769598330101906) (lf 1638472) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 113813078204559) (lf 104465953177656) (lf 113813078204559) (lf 113813078204559)) (lf 16577880247)) (node (node (lf 12282224791) (lf 7084387477402337886232) (lf 12282224791) (lf 12282224791)) (node (lf 4362543159) (lf 9298059833138968330294) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 104465416306736) (lf 6510288981) (lf 6510288981)) (lf 139654889996480))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 8265060166213724373022) (lf 127005875298439) (lf 127005875298439)) (node (lf 175926223028272) (lf 1114120) (lf 175926223028272) (lf 175926223028272)) (lf 15906676933)) (node (node (lf 5167489035) (lf 3441021) (lf 5167489035) (lf 5167489035)) (node (lf 59926403915789) (lf 1409068) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 127552879132686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1957999)) (node (node (lf 936845489248239752) (lf 139647641436176) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11363716797751741530132) (lf 1835104) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750395921) (lf 127557308317776) (lf 53331750395921) (lf 53331750395921)) (lf 8389615723)) (node (node (lf 119309428007049) (lf 9298086838244058185752) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627771322520) (lf 134155988795496) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3293453))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 102265856147496) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 6789194527430081380360) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015)) (node (node (lf 918828891648401546) (lf 9297843639466133225488) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693858444) (lf 113261777895476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 134150351650836) (lf 130306155323595) (lf 130306155323595)) (lf 16846315699)) (node (node (lf 5704425477) (lf 92369177608216) (lf 5704425477) (lf 5704425477)) (node (lf 1098979476296204436) (lf 7527109350565335220276) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008921229322158224) (lf 8560081973902582349860) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2072701)) (node (node (lf 12550627467) (lf 7822176178857304195102) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909034) (lf 9298167921729048674362) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6510321741) (lf 3440925))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222821) (lf 6863008542915004121128) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503777927) (lf 1146892) (lf 15503777927) (lf 15503777927)) (lf 7449976939)) (node (node (lf 7600770206283894702214) (lf 7527046280379342618640) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 109963645616186) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 114360350015526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134706483601589)) (node (node (lf 1677910035) (lf 123155503644696) (lf 1677910035) (lf 1677910035)) (node (lf 105015642841239) (lf 113261777895476) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653250196) (lf 134151559610406) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1720444884832141422)) (node (node (lf 105014031999119) (lf 1294366) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 123158724870216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1843297) (lf 3326247)))) (node (node (node (node (lf 2483134469) (lf 3440955) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631073957) (lf 7084387480700872769566) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551866551) (lf 138553498501216) (lf 140200551866551) (lf 140200551866551)) (lf 7047258181)) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578930204810) (lf 113260972589096) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311039013061) (lf 101164465455116) (lf 119311039013061) (lf 119311039013061)) (lf 139104127639725)) (node (node (lf 114908697059469) (lf 8264979093723850162192) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376620322962) (lf 116561923440716) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 936862535504150670) (lf 129754720993336) (lf 936862535504150670) (lf 936862535504150670)) (lf 1144050111280365750)) (node (node (lf 31337759301641) (lf 9371783742546483036184) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 9298077847537477845046) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 129754184122416) (lf 6510288969) (lf 6510288969)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999046) (lf 8265096195010743402526) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953575601) (lf 129751499767816) (lf 12953575601) (lf 12953575601)) (lf 15369543845)) (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 96766955749396) (lf 15772262603) (lf 15772262603)) (lf 140203773452495)) (node (node (lf 12013707411) (lf 6641539518842936737816) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 2080894) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085573325) (lf 130857453863016) (lf 123709085573325) (lf 123709085573325)) (lf 8523833403)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 8265006138411358617658) (lf 106115288703129) (lf 106115288703129)) (node (lf 614427) (lf 8707800055974254477374) (lf 614427) (lf 614427)) (lf 3457297))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 954875284611965060) (lf 101164197019656) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908841)) (node (node (lf 17043571204107) (lf 6862900443329807499280) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416605713) (lf 138550545711156) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 101166076067876) (lf 130305886871693) (lf 130305886871693)) (lf 7852679253)) (node (node (lf 117108257235091) (lf 6641602569237720039448) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930791) (lf 9297996781644673400884) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308438262711230532) (lf 8560118002699601379364) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1711436586065756252)) (node (node (lf 156136825372692) (lf 9371702681051725103134) (lf 156136825372692) (lf 156136825372692)) (node (lf 105015911276715) (lf 109964048269376) (lf 105015911276715) (lf 105015911276715)) (lf 8389369941) (lf 3359007))) (node (node (node (lf 110512261111941) (lf 3309923) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 8264961092519480180776) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 129751768203276) (lf 57729259986953) (lf 57729259986953)) (lf 16846266603)) (node (node (lf 927828394254614662) (lf 102264245534736) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289668611578937106450) (lf 123157785346106) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1695823) (lf 101166478721066) (lf 1695823) (lf 1695823)) (lf 134705544077493)) (node (node (lf 2080563219) (lf 6715425574329711493144) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322663) (lf 9298167918430513791028) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 101166478721066) (lf 974919) (lf 974919)) (lf 17114816759)) (node (node (lf 104464276177038) (lf 6862999530218191224862) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823350956091) (lf 113263388508236) (lf 69823350956091) (lf 69823350956091)) (lf 193520556802128) (lf 3162419))))) (node (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662084) (lf 7822230222052832739358) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (lf 942183)) (node (node (lf 6198790635083801870468) (lf 3342697) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 7379535391378320605224) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877828) (lf 8707601870102859120652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943787)) (node (node (lf 26939175854089) (lf 1179664) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602945179827) (lf 116561118134336) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322920481182758551566) (lf 114361021104176) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9298262528114529304756)) (node (node (lf 10268893331) (lf 9297969744653746339864) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 7527109351664846848054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 127554758180906) (lf 2023641) (lf 2023641)) (lf 1148555360443678910))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 30239321546759) (lf 9371783745845017919518) (lf 30239321546759) (lf 30239321546759)) (node (lf 1144019871287689374) (lf 6493884492663606050824) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7852564517)) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416811) (lf 9371954888128416448552) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668971721) (lf 129751768203276) (lf 128107668971721) (lf 128107668971721)) (lf 139104127393965)) (node (node (lf 114908697043081) (lf 8265042144118633463824) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 1687630) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 1900648) (lf 53331750412365) (lf 53331750412365)) (lf 1693418338862694456)) (node (node (lf 84628054252196339615170568) (lf 7822320290746845429784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 8265096208204882935862) (lf 4362543145) (lf 4362543145)) (node (lf 729113) (lf 127555697705016) (lf 729113) (lf 729113)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 9371954882630858309662) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412128261) (lf 6494001586253917896712) (lf 46734412128261) (lf 46734412128261)) (lf 7449927719)) (node (node (lf 95117487743109) (lf 5829855753602429288464) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 123156845821996) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 93468420816916) (lf 59928551710733) (lf 59928551710733)) (lf 1144045712696983758)) (node (node (lf 1677893651) (lf 9297870665461944008728) (lf 1677893651) (lf 1677893651)) (node (lf 134702591025317) (lf 7600878312461798129716) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8560036937906308562980) (lf 123709085556937) (lf 123709085556937)) (lf 16980598971)) (node (node (lf 221195) (lf 92369580261406) (lf 221195) (lf 221195)) (node (lf 833265998702641304) (lf 112162668904506) (lf 833265998702641304) (lf 833265998702641304)) (lf 1810587) (lf 3408153))) (node (node (node (lf 84122371432583) (lf 3490139) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 6862999535715749363752) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 134149546344456) (lf 5302198343) (lf 5302198343)) (lf 128108608430249)) (node (node (lf 113809185431691) (lf 6862945479326081286160) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766673) (lf 112162400469046) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301325) (lf 127554355527716) (lf 121510062301325) (lf 121510062301325)) (lf 7852564565)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091763) (lf 7822320306140008218676) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704738771093) (lf 93469628776486) (lf 134704738771093) (lf 134704738771093)) (lf 139105067245805)) (node (node (lf 1288046537603203086) (lf 100066161770526) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 102816351084699) (lf 139650862661696) (lf 102816351084699) (lf 102816351084699)) (lf 15101305045) (lf 3522847)))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 6863008537417445982238) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691405495) (lf 139651802185806) (lf 106115691405495) (lf 106115691405495)) (lf 1990885)) (node (node (lf 7379454317793767399558) (lf 3244399) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342130966025822218) (lf 9297996775047603634216) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 99135754527527676485861384) (lf 6789167508031340363788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68726792478797)) (node (node (lf 44533509398537) (lf 6862999522521609830416) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619585683) (lf 139650862661696) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858267791) (lf 101167015591986) (lf 114912858267791) (lf 114912858267791)) (lf 974903)) (node (node (lf 10671546515) (lf 100065759117336) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 9371783759039157452854) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023575) (lf 101166881374256) (lf 2023575) (lf 2023575)) (lf 16980385985))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764806) (lf 109961766567966) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 35738356228145) (lf 90169080578056) (lf 35738356228145) (lf 35738356228145)) (lf 15638241477)) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 98967589650476) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 101164599672846) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1135037413930401964)) (node (node (lf 936828446616682632) (lf 113259361976336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 1736788) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 130854635290686) (lf 53331750412305) (lf 53331750412305)) (lf 2056315)) (node (node (lf 101715094462613) (lf 112160387203096) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272265) (lf 129755123646526) (lf 15101272265) (lf 15101272265)) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 94569274638376) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 7010510420318724866056) (lf 117111747322053) (lf 117111747322053)) (lf 15638257831)) (node (node (lf 774698310208405636) (lf 6641512492847125954576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 105565196386356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 9002839851673342902292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846332147)) (node (node (lf 5704458261) (lf 6715371531134182948888) (lf 5704458261) (lf 5704458261)) (node (lf 1098979476296319140) (lf 9371765743541136310324) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008921229322191048) (lf 6789194542823244169252) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846315707)) (node (node (lf 10671579275) (lf 7084306415907579953182) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 9298113878533520130106) (lf 34638576115755) (lf 34638576115755)) (lf 137453719077018) (lf 3522841))) (node (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 98967321215016) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 81373255860236) (lf 13490512007) (lf 13490512007)) (lf 128108541313192)) (node (node (lf 113810124955787) (lf 94567664025616) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318323159184) (lf 138550679928886) (lf 97318323159184) (lf 97318323159184)) (node (lf 130306960629901) (lf 101166210285606) (lf 130306960629901) (lf 130306960629901)) (lf 112434676543674628493180980)) (node (node (lf 954862087049461892) (lf 109961363914776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 9371846808334429126708) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573102740) (lf 101166210285606) (lf 990910679573102740) (lf 990910679573102740)) (lf 139104664527069)) (node (node (lf 10551816850382935736334) (lf 113260301500446) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1126004372998078618) (lf 113263120072776) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353237) (lf 3162407)))) (node (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117047) (lf 138552693194836) (lf 140200686117047) (lf 140200686117047)) (lf 133056612319460)) (node (node (lf 5033287691) (lf 3178869) (lf 5033287691) (lf 5033287691)) (node (lf 102266125508746) (lf 105564391079976) (lf 102266125508746) (lf 102266125508746)) (node (lf 128107132035271) (lf 96766418878476) (lf 128107132035271) (lf 128107132035271)) (lf 13429720636300764741676)) (node (node (lf 10035389090457605750792) (lf 6863008529720864587792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089973376620331187) (lf 138551887888456) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131405532717199) (lf 107764488110136) (lf 131405532717199) (lf 131405532717199)) (lf 17114783975)) (node (node (lf 12282159239) (lf 7527109335172172431384) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 7822338321638029361206) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385289) (lf 107763951239216) (lf 5973385289) (lf 5973385289)) (lf 17047486656))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 100066833784966) (lf 112160789856286) (lf 100066833784966) (lf 100066833784966)) (node (lf 1441187619047669808) (lf 104462731952136) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906676901)) (node (node (lf 3020038157) (lf 3506557) (lf 3020038157) (lf 3020038157)) (node (lf 97318390292645) (lf 138550008840236) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 134149948997646) (lf 1663051) (lf 1663051)) (lf 1648386740300103782)) (node (node (lf 3422724115) (lf 9372080975723843518480) (lf 3422724115) (lf 3422724115)) (node (lf 11363716797751741415444) (lf 138553498501216) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53331750363153) (lf 130855843250256) (lf 53331750363153) (lf 53331750363153)) (lf 8389615675)) (node (node (lf 828746454143238280) (lf 8265096191712208519192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 139650191573046) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 134156257230956) (lf 1007709) (lf 1007709)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 105564391079976) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 96766150443016) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927)) (node (node (lf 918828891447050372) (lf 6198817656675055681552) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 9002866873271107174420) (lf 114912724082829) (lf 114912724082829)) (lf 1126035163149394098)) (node (node (lf 5704687637) (lf 9297915701458217795608) (lf 5704687637) (lf 5704687637)) (node (lf 1499191) (lf 7600896326860307644468) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 8707655926492527198244) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 68727732084845)) (node (node (lf 837756402512576650) (lf 8264898036627138740254) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957909018) (lf 9371954898024021098554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8389402717) (lf 3473693))) (node (node (node (lf 110510650499205) (lf 3539297) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121808009) (lf 7084369471799921393704) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035941177416278150) (lf 107761535320076) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7315742763)) (node (node (lf 927820697673220230) (lf 94567664025616) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284441139) (lf 112162668904506) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854109071898132620) (lf 127554489745446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664461525)) (node (node (lf 2080579607) (lf 1245208) (lf 2080579607) (lf 2080579607)) (node (lf 135802505322675) (lf 8265096207105371308084) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 6789194546121779052586) (lf 729159) (lf 729159)) (lf 1720444884832141374)) (node (node (lf 87421510402190) (lf 138549069316126) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564735) (lf 9298167929425630068808) (lf 1564735) (lf 1564735)) (lf 1585320401323098192) (lf 3162411)))) (node (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284316102788) (lf 7600896314765679738910) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200551866527) (lf 139653010145376) (lf 140200551866527) (lf 140200551866527)) (lf 7047258149)) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 128655344099466) (lf 8265096200508301541416) (lf 128655344099466) (lf 128655344099466)) (node (lf 128107132035269) (lf 8707691942095406694412) (lf 128107132035269) (lf 128107132035269)) (lf 130307900154029)) (node (node (lf 97316511015049) (lf 102264245534736) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 1071971074416656526) (lf 134152767569976) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 7852597305)) (node (node (lf 31337759285257) (lf 7822284261949826400280) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 9371864823832450269238) (lf 4362543157) (lf 4362543157)) (node (lf 794713) (lf 134152230699056) (lf 794713) (lf 794713)) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 126456052375686) (lf 116558836432926) (lf 126456052375686) (lf 126456052375686)) (node (lf 12953526449) (lf 6125057697579801018376) (lf 12953526449) (lf 12953526449)) (lf 9003074085041038983332)) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1212436) (lf 13758980235) (lf 13758980235)) (lf 139654017663206)) (node (node (lf 12013723795) (lf 6715326495137909162008) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 139654889193596) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858316945) (lf 134155988795496) (lf 114912858316945) (lf 114912858316945)) (lf 8255332411)) (node (node (lf 972878684850667656) (lf 9298167903037351002136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101716973658265) (lf 105565599039546) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007643) (lf 8781587032269226901566) (lf 1007643) (lf 1007643)) (lf 3522833))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 1376296) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878649892996) (lf 7010591485112017682440) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047274569)) (node (node (lf 43431850270731) (lf 86871082516496) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416572945) (lf 139650057355316) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510062301381) (lf 1343524) (lf 121510062301381) (lf 121510062301381)) (lf 7852679221)) (node (node (lf 117110136283283) (lf 6715389545532692463640) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 105565196386356) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429617172) (lf 114360215797796) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1711436586065690716)) (node (node (lf 156136825372684) (lf 7527046288075924013086) (lf 156136825372684) (lf 156136825372684)) (node (lf 105015911276699) (lf 112163071557696) (lf 105015911276699) (lf 105015911276699)) (lf 761941) (lf 3408159))) (node (node (node (lf 92919001391241) (lf 3342691) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 134149814779916) (lf 57729796874309) (lf 57729796874309)) (lf 15906726091)) (node (node (lf 1187857) (lf 109960827043856) (lf 1187857) (lf 1187857)) (node (lf 11289920813158069854226) (lf 1523770) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 61028331806735) (lf 1392682) (lf 61028331806735) (lf 61028331806735)) (lf 1135041812513980628)) (node (node (lf 3691175955) (lf 7084360455804573614104) (lf 3691175955) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 581655) (lf 8707691958588081111082) (lf 581655) (lf 581655)) (lf 17114816751)) (node (node (lf 855771350710796430) (lf 7084360459103108497438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356211743) (lf 8265096220299510841420) (lf 35738356211743) (lf 35738356211743)) (lf 193520556769360) (lf 3195187))))) (node (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173188) (lf 8264952079822667284510) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 69823216705567) (lf 9372081008709192351820) (lf 69823216705567) (lf 69823216705567)) (lf 1594336947366314084)) (node (node (lf 7379382255801213173892) (lf 3178861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 7822257249148155150376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135164195684672269221896) (lf 6494001588452941152268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846250155)) (node (node (lf 26939175837705) (lf 138548129792016) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816485367955) (lf 123158187999296) (lf 102816485367955) (lf 102816485367955)) (node (lf 12322920481182758518798) (lf 127555160834096) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1135041811574325428)) (node (node (lf 10671562903) (lf 6863008534118911098904) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 129753781469226) (lf 1777815) (lf 1777815)) (lf 17114833121))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 1324087979945549830) (lf 105563719991326) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1144019871287656606) (lf 76974940848136) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 6778560549)) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 138549740404776) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 134149814779916) (lf 128107132035209) (lf 128107132035209)) (lf 1135037413930598604)) (node (node (lf 114910844559501) (lf 109960827043856) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412517) (lf 138552290541646) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 1933420) (lf 44535523155985) (lf 44535523155985)) (lf 13872483031964266987576)) (node (node (lf 10330573028832560988168) (lf 8265042148516679974936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 116560447045686) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 129754720993336) (lf 15101272277) (lf 15101272277)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3408207) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 138549069316126) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512800755716) (lf 6567788562548890320904) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040927463)) (node (node (lf 112709673787525) (lf 6198790635077291409424) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 96766955749396) (lf 59928820162629) (lf 59928820162629)) (lf 1990771)) (node (node (lf 5704425491) (lf 9371657641756916432920) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025301) (lf 8264961099116549947444) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724066449) (lf 6494019616045590200356) (lf 114912724066449) (lf 114912724066449)) (lf 17114816755)) (node (node (lf 483355) (lf 6641584558137745408030) (lf 483355) (lf 483355)) (node (lf 864792845495894168) (lf 9298077849736501100602) (lf 864792845495894168) (lf 864792845495894168)) (lf 2056395) (lf 3424537))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999369) (lf 7084360464600666636328) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912811079) (lf 7674701293364533772296) (lf 6912811079) (lf 6912811079)) (lf 128108474212521)) (node (node (lf 87420906365063) (lf 8264898028930557345808) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 116560447045686) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323533) (lf 129753378816036) (lf 130306155323533) (lf 130306155323533)) (lf 7852564533)) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 8265042163909842763828) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206549) (lf 6789194543922755797030) (lf 134705007206549) (lf 134705007206549)) (lf 16980549869)) (node (node (lf 1288063580369010710) (lf 102265185058846) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 138001260109995) (lf 9372081002112122585152) (lf 138001260109995) (lf 138001260109995)) (lf 15101305037) (lf 3178789)))) (node (node (node (node (lf 80273610948740) (lf 3424567) (lf 80273610948740) (lf 80273610948740)) (node (lf 125905692598437) (lf 7084369466302363254814) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405471) (lf 123159530176596) (lf 106115691405471) (lf 106115691405471)) (lf 1925351)) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 9371783751342576058408) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614661) (lf 93467883945996) (lf 114912455614661) (lf 114912455614661)) (lf 68726792429645)) (node (node (lf 10035244958226898321416) (lf 7379508356586416799760) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213631667) (lf 116561655005256) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967695) (lf 1458226) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631)) (node (node (lf 12282159251) (lf 9297978751853001097240) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 8265042165009354391606) (lf 3825655861) (lf 3825655861)) (node (lf 135254427353238) (lf 8560118009296671146032) (lf 135254427353238) (lf 135254427353238)) (lf 17047716064))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 7600977379558972555294) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047669808) (lf 96766150443016) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241445)) (node (node (lf 1140957195) (lf 3391869) (lf 1140957195) (lf 1140957195)) (node (lf 59926672416805) (lf 100067101294636) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 1163278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9298226494919463764140)) (node (node (lf 936845489248256140) (lf 123154966773776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 114362363281476) (lf 53331750395977) (lf 53331750395977)) (lf 8523849851)) (node (node (lf 101715094462601) (lf 9298077831044803428376) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 9298167919530025418806) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272217) (lf 127557308317776) (lf 15101272217) (lf 15101272217)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3211601) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 98967321215016) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 8560036922513145774088) (lf 112713432342661) (lf 112713432342661)) (lf 16577847527)) (node (node (lf 918813498284261508) (lf 6715299469142098378768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693907596) (lf 109963242962996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939107644646129676) (lf 127553281785876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443662515)) (node (node (lf 46732801155093) (lf 6862945483724127797272) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 7084387492795500675124) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 941365585509941392) (lf 96768029491236) (lf 941365585509941392) (lf 941365585509941392)) (lf 16846250171)) (node (node (lf 12550660251) (lf 7379454321087469649950) (lf 12550660251) (lf 12550660251)) (node (lf 67624193450035) (lf 9371900854828492554298) (lf 67624193450035) (lf 67624193450035)) (lf 1810525) (lf 3375389))) (node (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 9297969753449839362088) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 96766418878476) (lf 15503843527) (lf 15503843527)) (lf 128108407095464)) (node (node (lf 113810124955783) (lf 6641602564839673528336) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995944592) (lf 139650191573046) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898132676) (lf 1359910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664576213)) (node (node (lf 954862087250813060) (lf 112160387203096) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669479) (lf 112162266251316) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716052) (lf 8560118003799113007142) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 1139548161054703836)) (node (node (lf 87421577519247) (lf 116558836432926) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998013082) (lf 116561655005256) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16980353229) (lf 3211559)))) (node (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 9297978755151535980574) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117023) (lf 139652204838996) (lf 140200686117023) (lf 140200686117023)) (lf 7315726437)) (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 128655344107691) (lf 8265060171711282511912) (lf 128655344107691) (lf 128655344107691)) (node (lf 114912455614601) (lf 8560081960708442816524) (lf 114912455614601) (lf 114912455614601)) (lf 13429788191944442740780)) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177462849682) (lf 139651399532616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131405532684431) (lf 114361557975096) (lf 131405532684431) (lf 131405532684431)) (lf 17114783927)) (node (node (lf 6715326495144419672198) (lf 8264979098121896673304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655849) (lf 8265060179407863906358) (lf 3825655849) (lf 3825655849)) (node (lf 729173) (lf 114361021104176) (lf 729173) (lf 729173)) (lf 16913268928))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 126456052383911) (lf 9298077834343338311710) (lf 126456052383911) (lf 126456052383911)) (node (lf 175926222979120) (lf 114358336749576) (lf 175926222979120) (lf 175926222979120)) (lf 16443547845)) (node (node (lf 5167521805) (lf 3539325) (lf 5167521805) (lf 5167521805)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 90169885884436) (lf 5302231115) (lf 5302231115)) (lf 1648378493627318350)) (node (node (lf 10134659219) (lf 6198817661073102192664) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 139653010145376) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 134154378182736) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523833459)) (node (node (lf 972861642219094152) (lf 116558433779736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107875993) (lf 9372080996614564446262) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 7674728344649111994430) (lf 761883) (lf 761883)) (lf 3408145))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 8560081958509419560968) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959)) (node (node (lf 918828891648401540) (lf 86871082516496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 91270471270436) (lf 130305886871749) (lf 130305886871749)) (lf 2007157)) (node (node (lf 83418980840614172431630340) (lf 9371702677753190219800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930803) (lf 8264979113515059462196) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 97867541135396) (lf 1744981) (lf 1744981)) (lf 14020088513050675347548)) (node (node (lf 156132396138508) (lf 92369580261406) (lf 156132396138508) (lf 156132396138508)) (node (lf 11585104751532957843482) (lf 138550948364346) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 794717) (lf 3490077))) (node (node (node (lf 92919001325701) (lf 3162467) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289445) (lf 7600878305864728363048) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 114358605185036) (lf 1646665) (lf 1646665)) (lf 7181262891)) (node (node (lf 927828394321764490) (lf 98965710602256) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 32439284424723) (lf 113262180548666) (lf 32439284424723) (lf 32439284424723)) (node (lf 8707854107422429315212) (lf 129753513033766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664461493)) (node (node (lf 1677910023) (lf 138548666662936) (lf 1677910023) (lf 1677910023)) (node (lf 100617327796375) (lf 116560312827956) (lf 100617327796375) (lf 100617327796375)) (node (lf 974937) (lf 96768432144426) (lf 974937) (lf 974937)) (lf 1720444884832075838)) (node (node (lf 104464276209814) (lf 139648580960286) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356244535) (lf 138551887888456) (lf 35738356244535) (lf 35738356244535)) (lf 1585320401323098192) (lf 3244331)))) (node (node (node (node (lf 2483200005) (lf 3244351) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682362613892) (lf 8264979101420431556638) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 140200551833759) (lf 139654889193596) (lf 140200551833759) (lf 140200551833759)) (lf 7852630117)) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 104463000387596) (lf 114912455598217) (lf 114912455598217)) (lf 139104127590605)) (node (node (lf 114908697059465) (lf 9297996761853464100880) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 1671244) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071970524325265550) (lf 1556542) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7852466233)) (node (node (lf 10330428896601853558792) (lf 8265006119719660945432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 113261912113206) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288921) (lf 101167015591986) (lf 6510288921) (lf 6510288921)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3391821) (lf 2617368583) (lf 2617368583)) (node (lf 1384489) (lf 9298113863140357341214) (lf 1384489) (lf 1384489)) (node (lf 106115624272048) (lf 6493992579054663139336) (lf 106115624272048) (lf 106115624272048)) (lf 7449944167)) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 102266124582956) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 134150351650836) (lf 13893197963) (lf 13893197963)) (lf 131407344877774)) (node (node (lf 12013756563) (lf 6862900447727854010392) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 7084369478396991160372) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085573321) (lf 6494001601647080685604) (lf 123709085573321) (lf 123709085573321)) (lf 17114833147)) (node (node (lf 972878684850651272) (lf 138548666662936) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288604825) (lf 109963645616186) (lf 106115288604825) (lf 106115288604825)) (lf 1558312547454107674) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 138549740404776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276696404100) (lf 8560117987306438590472) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047274537)) (node (node (lf 43432789811215) (lf 9297870661063897497616) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381381648) (lf 102266795671606) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 130306155323589) (lf 104464611000356) (lf 130306155323589) (lf 130306155323589)) (lf 8389566565)) (node (node (lf 99516071190661) (lf 7379472332187444281368) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9371810779537410097204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262711230484) (lf 127554355527716) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1711436585663037532)) (node (node (lf 1279072873453092876) (lf 94568603549726) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 138001528610995) (lf 113262583201856) (lf 138001528610995) (lf 138001528610995)) (lf 8389369933) (lf 3440927))) (node (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 9297978760649094119464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120437257) (lf 6272631652368769122316) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059)) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920815357093109778) (lf 138550948364346) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 61028197556295) (lf 101166881374256) (lf 61028197556295) (lf 61028197556295)) (lf 1135041812513980596)) (node (node (lf 2080563207) (lf 7379508360984463310872) (lf 2080563207) (lf 2080563207)) (node (lf 9076653869361651925158) (lf 139650057355316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974871) (lf 104465013653546) (lf 974871) (lf 974871)) (lf 17114816703)) (node (node (lf 1351717) (lf 7379508364282998194206) (lf 1351717) (lf 1351717)) (node (lf 69823350956087) (lf 116561923440716) (lf 69823350956087) (lf 69823350956087)) (lf 15101305041) (lf 3277107))))))
set_option maxRecDepth 524288 in
private def p33383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e45087c69bc7378c7934eeb9dd6079a773cee711711f6e7a187da9ed3143c35f4f678e921d1c30a4f07805a059c00680d48fc71f8c78384329ecb1d2c20e87849ec703ac28d4f618bd615ba7afc44d0ad53d7631486a89eb707747acc0ad02553d5e43988709eab04ec1894f53838e076a7a8c1db1e9f1f443e24f4d838605d477081e69bd337a40d1408f88da163a046c08d0006023a7a5c14d1dfd3d2618083e89e8f1cd43ad4da185ea36827a2c30107d93d0e45d88689e83104c79fc19303ed3cf62fc886911763cee3ed88b91e013ce643987d703b53cde0e680e303e93c162cc8f04902720bc4094f3588623cce4388f0790e620aa429cf0710a53cc64348f2f917622e2796c30107013cae38783ff0ee93ca60e78dd707da06340c983169e4f1c3c20487749e4b10640c98dd69e47167c2fc4f218eea22e445d8f1f904610c278ec1c90e6a3c6e0c082f508060f5440c88b10fba079a78cc46909613c5e45888ae9e2b0fe40e481e69e2722cc42a855e9e2321ac6e64f0f90ae21cc45a875a90ab228442a4f0d8b263c2e2af8e091b993c263978ee30eea22bc783c8b111793c162af81a31e07214c45887c49e0337dc0f34eff8abe3bf642a88a10fa6076a77dc75b0bf237fe6ff88ae9df3062c0dc4ef78dae1d6a77ac8730fc53bce70081da8fa322c43e84ef18e4a3bbe438887311493bb61fe8dd11dd710c4774c7db1dcf22ec4114ee583161c5c1c04ee38e5e1d6a770c1db1dbf1f6c76ec8bb0f9d3b6e0c38dd69db307340fb42058046081276bc5eb089a15b276ac3a70b4a069a6f9c4bf1be53b4e04e8e3c9da3195c32a858e9d9f1a1435e4e8b8cae3a2a766c3c106de3abe2c786571d5d3b2e309813f06313b263078ec7808e08e2762c02d01a93b0e45287cb90e61f2a760c09d01993afe3fd87e69d7b19fc04e82bf05353aee3268e8481af029c2e640d381a6001406b4eb98cfe0a5a75bc00904713ad631b86fe9d672944527830114a53ac62f2856e9d5f014c11c4ead81460a62225c4c908953aae19d8ea98d9e0c5a753c7ed0fcd3a9606a8ea389b613b42e64ea182763a7e01681669d3b027414a4e9b8c92185274cc46d001d3a5e2ac84489d2b04ec0b646938ce61a4a749c5a90b1d3a46314866a9d1f00d42b4816c9d1b18ac3354e8b80a608ea707c0351c1d3a2633c86a89d0f074c0e8800e9d0b013411e428d8cea0a32741c8bb11353a060e883ec8f371e6c0004e7f8c6a1aa2445c6870b991fe644c888a85bf1fe416f4e7d89d6118273dc5a90add135e27484d70b991efe3df87fb91521fea3e6c1a70f571eac3e64e7980a6163a44bc88f112d39de32982389c8f013411c488781461b0a3ccc235046e0024307829c8d2b1a5444387991c8d1fb645487ec9ceb00dc31d821e9ce7191c335487d8ece1a9a3d4c6070f5221f2738c02f044139be14f8e3c9cdb00cc735c639044139a602785170ca211d2733c6a71ccb19ec33e85cc8ff31fb445487f89cc7185400782330c2a003c38c8e61832a0e1272fc00d051e0c6272ec319001a0a6a72dc02f1cb318d41104e578c721b3c1108007062d395636786fe9ca709a4728821d1c9318243058e489ca3000c00282391c9f183c14c47ff8cfe0a623fac13505f51e8e3d187fe8f631fd43d847c1806e18ec22e47a782ae1e9c3e047f591521fd2726c67f0d551ff645587fc9c97027414c4e498472002414c44f98b0e0e12279c4f90b8213ca3d9c8670f65391e3fa828c9c8b1b3c18c4e43806e18ec10e47e991321fa200fc623003e0822720c68901520a6a43cc13b06311e7e3cf88790c0d38fe0518e3d8d0a0a62358c5e50b4e180a356c6ad0c161ac271dc8bb0fb538e6316866881f316043ef88a110b903de07b800901f1249e367833f0e05149e2938e391256148c4964527924e2fa42938bec9c7314c42958bfa9c6f00f471ac643045538ce55386e1153d38c6143827f0c5e19a2717c0a90b9938b6367862b0df938ae0518e298cfe0a72362c6530cf21b12713c70b0e52389621a8e23913e2284413466f8cde28b241ec893107938862d6854b0c05387e31b845e8cdf19844eb466d8cde18243364e1d8b4e163a70dc24d0482310a250c09d056e0332248c4a10922163a70cc6850d7d385e34382989c2b0fc4709c74f0e9a1852708cddd03fa12ce0e6800e895b12cc2c184ac9c1f15a431b84608d031a0c34085cc9c1b16c40dd4e0b8b6206f2704c86b1c0f22c44294e0583b2380e42a88a10fa538063e88dff916221aa6fec4b7099937ee2c7877b0b9937e61de8163037537de2bf87749beb11a425c85390a3537ce234853f0a3537c62f285e9147d37be3a2876e9bdb3114629825118ad1b0e342829c8d831b0c30786c09bd7069c6f4c7db11761f0a6f3c1c90e7607a46f2c7751bc71f8c43988c09bc3163c38c8614909f071c1ea41bf8d1217320dac1bf0b0e06d21f5c8331156213a1f4c3eb0b960fa26efc005053137760c681cb03f9376e31586689bb30e7421846998d321a7c30a4dd18386374234dc69b0d4218526ebc1cf03ed375617a835e9ba716941cc87249ba30ff46e44dcf836e06e403e83c09b9b164c2e885f89b9707dc0e581669b9306040f34dc78ba614cc26645f58b3e17d204fc09b013e17326e2c60b1b8700cc1104dc182760c5a6dfc02d019d) (ReplayFast.packedGroup 6 0x22a61cd904e8f7314ac3dc48a18bba411244fc1931efd22662f18edc9127174478648918b3a3e42447c5e31f0122262038de6910b0b5c80642058c4e081243dc5e31dc51a4e30b86928897188422548778496386a439c2531c6d20be2d58df8903b20bc40e4809905e20222dfc8730b7d1e8643987a08faf21cc3eb479d91321e723cdc8ab0f3520ce455883290cf22ac4444841912621023ddc8930f751606450858090cb228444f48059142201242ec8b110b920fe458883e900722c4401485f9176217a40bc8bb102d2086410889090c720844424839904220e23d7c8670f5d205644788148c0f22a443b860690c321ec30345bf90ca16fa42fc8610b7d217643185be8b0321742c047a190be1602000c7a100011e763ce80009feb1cec0e48ff4a15b0f6c14b8613052a003418c50ab86761b3c09e8369062d3d7e2d485eb1ebd42a60c381f69ba71c346e950098bda4022836c5b120d9249e31c89269caf0cfc72b50a78ca6386241ac5ad10693f9620c8fe49ca70ad472950a5830a06da851c46b0b1d42860f285bb0a05427e2348541096117d62cf81a71ed617d23e6c7cd10e942767d48724a13700940425099883e3cfa84bc6110cd542560bc8362a0131bd4804504b829e412a849c32f06623562848c1b9037a056c7d948718dd621c241ac5e70a8a180a3fcc7f91069423e2f18f52a1171bac845504983863df2421c873108521c62f188709e27215c45a48718eb6055478947c79e4621c44368873114222943e390488e4f16943708fe91f6a1c9a846c0e301ce003a7f4c5a50bc63fa2824c5a50752017c3309048a117178c8225089830e3e22843c58b096142161cb870d0e49420e39a8faca10322bc3ad507f9ea2067a83ec70b0e5e178c3718fd10eb541ee44e8720a0f30ec40b18fc6a0ef05d40f34ee78bba05347a94e83828615ba217cee7085d21167418844a0eb1d0c3a08614a0e717142e5876e9077228441d50719ed6067a837c8751ea61f6641787d8a09341240d3506d830e01fc0db4fbf8e763efa835c729113622e645d88b90ee941a67778728a0cf22ec45c90658e7610143878774a0c7175c830c73b1e7b071c2038f3d0af2417e2bb8de4a0bb1cec2028f8aa0b702dc63b47b980ba1ee27b1c4690a823d8a82cc39720af1c3439450078b56401a82ac0c7001d414e05b81dca0a315ac7af84510d55413e0a59015086d41360a585dd20971ba478250498afe1ca2807c7d110491ee68078115107622843dc4ac38cc22b0a823c46509153f6e2f08fda9dff177477f504582aa3bfa821c03302d141060aa81daa07f17143b75027869a409c1a7503d8652076a81dc8010f4b000443387a4a017106c80550398bae070c7b950078df2401a81bc1d31c7940d60ba81a29f4317b47d05033897a1732818c059034d40be0a181daa05b0c041a6502b88123722814c1430abd409e019821ca04b06d40db818b0781408e0a180ad03b140862d8807f026604c404c80d5006200b4255901f8b1606da80ec7d10f6d215e43988568f7b20bc3de501b809e03d280cc8bb10893d163a28f4492bf016402e895e83530094066419f835215e40cf50178b7a16d40ed50158346404e7a18826a023165c0aa86e90bba157a807c6610b420174232852b09153cce7ca8f331bb1403616e88eca0170c04772500988a215aa73dc5ed0df239ea7cdc5991f35401e2f68f86a007061c0fa81bd0372038c8014ded9ad6099c6f65005809a08d2801c1591f6540067ca8fff90e221cc41584369f4b3e947ca4ffd829a076a772c3b11dc93f4639288af9fa222ba774c3f902ea10c47748f149ff73c5c4124ff98bc6052c7c08ff79e9e068a7fac4071bc93b0e2d28ec29fe716942f1814d1fe31b847f7c55f1fdb3ed43924feb8e5e3f827f4c14d1f813f9e0b2815d001d3f960c98fe3839e07f27f0c6e31f593f7e0e38f809fbb17b43b74fdb816e07627ecc4b90b993f5e0ad800e9fab0d4c1b383509de316746e686e91de13e3e2ea872f1f1d3b0e0d18ec30e493f4e0aa85dd0dd23bfa7e8c8b111390dfe176843e86fb0df42c6837e9f9f1f5c43988b49f9b17740a681751e093f2e39a8fc98dc61d6a6f2cde503cd3f1e0c58fc58b5606e27e1c5c30b8a0fb27e0c6e10abd3d2e2f185a50dc23d2a7dfc70b07f63c827decee708653eee2d58f609e7f171479f4fb988363cb27dbc07f1c153ed6703889c9f6701c4032800e9f631ba43924faf8e163c227d6c59d1df7175477d480d86be0f54406881991622062405c8bb10153eae44e87249f533cbc44d485b9176216c2c04fa78e221c5430a4fa59e6610d27d1c5bd1e4d3e862d5856e905b20bc416484b9126212a7cfc14d0dc23c127cec05b034d3e6e0a681a29efb10247be4f99816e31ea7cbc3bb03693756386838f1ba93e562ce8f938bae17e27c8c70d0e7610147c7c7751e6217e27c6c3f708613e2e17a884e9f1310746eb4f8782c615ba7c2c09f001d3e0e3978f269f03052c0ed4f3b8c5e086a76ec1c30e5e101c0ed8edd1e753dfe2098f7f008607ea7bfc4131e823b640e5800e9efb1cbc6f1cde31b913dee2cd85350bed3de62078dd69eef175c7914f7582b2003a7b9cf2302ea21d40f387e5905e1f927b8cd111a560cb466e4f6f8bce1524301480f9142203a7b6c5d70b3e3c8c0d18f6b90da)) (q (ReplayFast.packedGroup 6 0x3752922c6130d55490e26085cca4833bd4408523f877e0ee40b5523d8dc6420a6eac4031ba948ee2ea91ec9e1f3c3c2af523981f6150c07852378e1a47e23a4c7490f0948d62af91f5a3ea0cca919c6910eb948c61648e2b05a548be386870b176d47b637191ec96eb1b8c3708b74a45348a4918922f1aed48c615082ad191d48be1538c94a453353c9148d48a45b0a841578d86a4570aa46cd52298546320a913c137032d489691289e5080e2b7a912c4050812279a4dac59d136937a60ba8de920ed488e01a84608beb016c2fa49b58b2e16944da44a5894a12542c752218c9619242c75203a40634aa45cc8b90bed487e31a82c7044148762e88feea43705e40d152198b2e485e37485d91fdd4856221855ca4273c4c77152118dc64276397909d0ee9483e385870d175548363928eef0bed482e385870d13214826385870d1761481e2d288651e861ca42bf81a2a40b0fb470b83e8a407343c1938cdca4030afc3ff51ff8b6e16d46f251fd85c20b4a8fdc2910c29204e40988c2a3f3165c37085db1fdd47de0bc8ec2a3eb215c40351f3880a37524dcc6e90dc626e28f8c58703ed3ea67d49064a3df1b845a55067a0ce22b28f6cfd11f9547ae3868ff2a3d302cc3d24cab838e178c0ee4c6998d230ac0838caaa3cf175c2ce9184a2d7175c8b551e58bae3e54700916aa36f020c1db818b1c1512a68db84a8a3c7052c7b646958cea187c34a51bb829646ea8f0c40d06023f0a7fac70b02ea3fd245cc8b910d1477e7049010a3bb0ea4788c059033d05be3e88f1082d705bc003816aa3b705347b651d98dc21c928ebc64d04794756370875aa3a742d48e8cf170fb9473e0028086a39b3c5c3ad51cb82960e8c7b651c98296471e1c68f6ca38b00bc06651c38146003a3a7c4130e9d47060a691c0a06f0c043a591ab0e2e0fa481b87849cff19fc73f51c187323c128dfc14d0bba070c7798f76a37b38047bb51bb871a068a818c3a9206146e67d18868958314cc29a8ac0a36f00ac230512b8dc644aa8dac6390df942ce8598eef1b9946ce2e885f6a36338ec89d51af8d1202a414c4f2d8b0e16142068f2c9e8b073c7a2504386023d141a7834d0272410a8d6c70b0e49199e33286670c2946ae18091a98e960fb289cc0df227214128d3c0df03c920e64368f4310d2202c0bc81a3034e050c02b834f050e0bcc11183608fd720e43f551a58d761ae430a51a38c6611728d0c00f233f073407681f4a057070c815519d8386079a8cdc4750b1d46667da8720a32f1c048cac6eb02aa334a8c9c581117d45068a081e4a32338ec0f4518f8c56376c8c6c6110dfd20761ea881d116d462e25e84f6a3131f944535187a2d6461670085f8a3073d5c2fc51818d9a1bfa8bfc189011145f604c80cca2f70e3c392517990ca1c928bbc74b0f0945d60c581bca2e711a428c51719e6e22aa8b7c06b031206da8b6c86b21931f4478b90c8a2d7070c0ed5169896e217a8b3c5850b1a06da8b2c58d0371458e23290aea1ab17442c9852f088643528b0c0e9001d457e22f863309e945763309058a2b71f6c2fb515980fa06d28abc07d037945560e081fca2a70c3c36a51518b06162c0dd514f8e1e432a8a6c4b90a3d452e0b881e4a29318ec23051479a6633cc1238ce29c5b0d2c7168352a28b16340de486f909621ba8a1c187037945062be8502a27f1acc29290aea27b1104257513b880607246e451398b76079289bc4690aa144d60238280a267110436b856aa2631f440ec512f82f20e647cd512d883e07da895c3a30e4944a606f8888a24f00c422e51258da63702891cf130ead448671b8288a1433d0c85050f183261c5c20f8380891b168c36b8573088212348788486a23f15f40d3511d8b8e13da88dc02b010d446638b841f0f09445e42087d4a22b010c0435113810e44460058166811f012c047510fa0ea1732814c6d7205144361d181a3221715fc3925109805a0332883d0110dd23fb2882c699097613ba881c713060a1b52880c5bd0ee943fe04f80d09f4738ec7978fa3205543f645e8f17216943ee2d290fa8e9f073c1808fe507da0fa43a78eaca1f70e8c83e486790ce22023b9c72f0e161dca87cc027010d43de0068166a1eb18ac6ed90f38c221bf2850c7df10924282878c57d0e3a069a877c73b21db1c2c3ba4e838dae3a0a28ac6810a2a130282bc39920ad43ae234851aa1d31cfc3ca50e7897a13c2872c1790732069a7c7c70b1f1d438e2328502a1c318c435448b1832a22c286fc1750386079286ec5d70bf2070c4348e3b03c9436e76f81e4a1b3202c6ea50c18ba21ba486050d781b2141286ac55d1c0e434e43585f6a1a304e40fa50cf831a003a866c70b21971cbc3ba50c9a02e1d6a863c63708b943167da855a9f5712e428c4707868e1c06383860d0e013c162cc86e10bb6157c7828e070afe3eaa861c5d10dc243062fb8e090abd42fe0c68140a17b0fd40fe50bb8ae61f041a950b98f4a218285bc62d08b942d62f18f469cc308bc73050b38dc2374a858c0370c760882857c4b70a01424619e826f0705413e23d8728a08b1f44447500d86020df27c8c56b0ade059422e4f7f806a1172786c4b90a35134e26985cc9dbb050c7b04e37804e00ac2b64e1b832a37e6024858e9bcf1b5c0a18570917700cc2b848b1831e003a455c5ab2121) (ReplayFast.packedGroup 6 0x62c2c7537783260e129bac20b05c20a229b9c2f51a1d4dc61d3929aa6df0df411782311d0e384c1f6536d81ca12fc28d51238bb6448c2af43d38bca15b21e8c3d30b7a0f423afc00302cd1d663ac85b50ebd430e2ce90c2a6d7100c81c4f319eee3cc483253698b6a16f47b94fa98b4a3ea482b536786a618c49b2c34b0d9e1bf273ec0310c6639f29b1c00326c3001407d535f867a0fb29aec295052e00149aa535b85320fc2900c09d24010ba609182e8a6b3011c04253578c5e087296fc02f25bd4d56305821ca6a718bc9a8c02f04394d3e3268236a69b1b2417f534b84b20ab45265349839241da9a3c62f04fa4d16014821c884f0c0421353438c1e1aaa9a0c64d1d214cfe023823aa67b3afc104533b8ca608da99cc40915d94cde19b83eca66b007c75f87f4a667009c04453318c9a1852997c04704694cb61f88428a657271452d8a6123fe2942753cea7263d4ca611983829e7b178c39a8f3c845700f4115532784e2011c73b5325807a08b2991c42b0f2908a63f68228a64318fc331531f807e08aa98ec7530f1d4c6e1d881bc84571914115531993ee2ca406f89088d3b1a7430a4e35807e38d298bc1c30bae076298ac52d153546ce2c991b290c7198c43187f2a627194c72353118036080a987c32b1ac5489e1cb8abc835706ac913530d8cfe0ae47564f698cf2194c7b4530b8f8211740158288a613052c1cf8f6ca60f16bc7b753058b5e06e25fdd30517d214a45fd53058a4a14bc5f653038cf21a9a980c5190a3e047c2aa52e7808a06ac973510f8bde443a97fc1390142003a97ec59b0bf94bee0269296a5f3064c20981faa5ef16ac0388161036d4bd62eb8f350bf14bce64a8d4f0566366a978c297053a027416944a3805618b4251845ca58719fc31a82bd0d55311615d802f01a930fe14e82c88f73037c3dc4c3d987e09641268265187930fe61f825f048e311261fd2c3187d4bbe6c28d5f05423662976cd5f19460ab46cc52eb920a02dc58f52e9987233d41228ce495872b0c52652e7804e022a650cd5d054e3282972c35302760c6a96dd2e525b6323c1548c82a5b70aac96d52e5994a35841538d86a5c7001400681689b5b000c00581689aff091c1268d4e993f36b46bf82ab193d4b860ea85cca5bf18d410e4d51848e09346a847bd8f7a21d296ec639043520263748808a5b70acc6a452d9805e086296bcc1907894b5694c83c4a2b7456c0f252d38806278a968c09f22114b3e3e292cd8fa2075a965ce0103b9434e3e890d29de73bcc2fc4809a022055442c880906694b263428296a58f01dc035800ea58b097c13292c384a634fa960d1bd1fbd3fde13a82189e73167c7fb480786663ce440352bf801a05b295ec09f2506033295dd2bb07320e3c4b252bb92ce0e8c56452b98ad605b27e9c5971fa54ade07586bea56b18d410d52b3805a05b2742c5e10176077a0f0c6531d09075e0eb85b703c14ac6324871aa55f16742fc52ad8ba617da955c7610b994aa620b908ca54f027406752a58b3e14d402d85fd1ed64392951c0330ae547c62e291f10ae14a8601980370ad941a683485f6a53f182c35f5297847a1c543298784a3ff0604386859d081247fc8dcd1b90bf147de4328f43252d3b5e2d48f5f1dae1b5c0a191f6a53b1f7c2328580a26344c43ee529b8b4a068a94bc5a5252e374a94cc3b915b14a5e74181a2a51f169c2f2928d0d9e370494751f78e1a47da94ac6cf252718c437f52918b4e1794945c56b251615ba947c6ff0c6e15b2946c56f0ad604ec945c03502cd4a262e185c507dd4a1e768823ca50b16a476b5283805a00c42b6508d831a4232892c3ef224a0fa2846d08d096706340fd81f9032212ca033c07300ce003a90fc02f243d47a604c80f48beb14d42fa4f05829a3c121b0c87306c121868f48860a47f08f41414c19877e48fc1dc8c1912c94a0639d88b8a4ff103c0e783eca4fb073c0fc52798b0e162c2574c19877249e460c923f15ad3bbe6e98eef1eed49e61dc9279247e2b5293cd23f07720ecc93c8b48a4f705d48ed527982f20e248ed4a0388e203a428d4a019402149450152778c261c0a90ec70b243947ce6878cbd064a3372409c18120ca204c8f9418d839606340fb52758dd6224a785c5d11e1549ce3f58446a17f072c85f4811880606046ea81c910223bd40f65271881e07e2937c18d1ef149b639288af0ebd49ae0ba91e2a4d31a9427b523fa47e49441c483b3077e30644b889b50dd217740aa8fef0e1a2632933d01102aa0bd48fa52658f5e220a931c86b1eed49860bc91e29fef052c2eb8ff71fbd497e0bc8f6ca4bb0094067525b8a4a141625b8504a4b31b5c76151078b2e441a92bd011166149066ea9241227549563a283eca4a7074418b5251829632f2867c6d3062d3fc60c890ce98330efc1d983891fe230644b886e90bba0554928505da0ba206445e9064a4a3165c3c5920b1fdd26962cb85a1134930667f8923f0772052c928878b0f1a1c049298c190dc6334a929d0fb165d49467f8923f07721ba40a5878d0e02334a927c5ad0a9612c2393c70d0e4d49360e19076a497169402d90e49fe30ee456a878d0f160efc1dc83b307123fc44bd8b4b169a491e3858ff29fe3165c3c683bf07720e2438692470bb63fc4924c14d1305491e1dc8ada9fdb3fb42ad4dd58302))) (q (q (ReplayFast.packedGroup 6 0x19a29e3c4b7278d52fe20083fd17611ff62008b3685ff1fbc3fe82fe884f0fc421383eea7cf1c543c24be38bbe4fc23d6ce3b1e5e4f9a113c2270f592eee5f18bbb08022f525f1c3f9080e2f8aa5ec1330a1e04aaa5dcb0729730fe457d54b7805e50928c6c609231952d66ac8d9f064a332a40ec81d1e8d52ce9fc86e9182952c611e846f0ca6147aa57ced10475515e3049456a95b488433444bf897e173275dc27f1d760a22a55d2770edd3fbe2cb8feea953010c0784f0f8b2e3c3aa53c38506fa1c4c18c54a59e5e1de28a4c0372291528e1d1839916955286305860f0cd5527e1a1949d8066087a880c725113638ec797910120ed129e253866ca937050ca0f549980663962a4bc20b06a54b96972834ca92b026407854938c1618343a854918e321c4c34d406fa26a01bc144548fa4423a42a46c7c12711522e36586ff0c121c6aa44c235046e014476850b7a16e463c9c45487a5621292a42d13b1501520e2d38eb1218e0f4aa40c49f1c6e1172a3fcff517ad51f63a2843907d951ee054829ca8f311b474952458c1a4912a3bcf2f21d951d637c90baa8e70a2413f864d1bb551c621d8d12a8df10fc208878ea8db082c8fe546b887e10543c750b7893a42daa34c13b06720c5aa33c13b07d93f062cb8fc0844f1fb411354658c52515c74854638a1217324adc3a912b5518631a821ea8bf19ec3c2545d8cfe1a9aa2dc62b231a19aaa2cc6290cd2515e30786a69e1f1cd478754558b0a161c1c054178b0e1614a0b8382a8a705d476154518c16184c37f544fa8664a4aa26c17507461c2c761538b8e5e4e2aa25c70d0e162a02a24c60b0c261bf2a05c70d2815511e39a872f151d511631c82c126a1510e1d48aa8a8830b0c356543fa87e0b2a9fbc28127ee0a22a1fc60b25e15086a199420a87b05d48d3543b8e6a1cbc5ec538ba7164332a1cc2c50d5950de36793fca86b18c43198572a867183430986a6a8633c74544542f8dc65022a16c28f282d45861cc81811d8503a6074813081a3027406840e581ca4582a15c28f07dd50a634582cea84f39d425654258c72087aa11cb37080e2bea908c70b2421508631886fca83f0e643868865101e374c1af86d705e60d3aa0ecf432061345e0d384831a2d506e2348e92a83319842ec84432189505e117800ea26b44d414454159bfe3d1a27cc58509f1504e9ba820b226b44d40435411880e43baa07c3b9087d5036304823ca8171c2c5da54098b3a17e443688651e864432a03c0eb03f144de25791370959501673e84aca6db11a49b6517b8e1a45eaa01c24d19f15006012843f070a048c13893ff808e02229fec6390dfd4c0e28e851f08d215523a4d3030e921a9a717c74b1c5e0fba9fdc6910eb1412e1d1904aa7f31b843718b76a17715bc2d490baa7ef011c11e52778c1649da9fac6e90abd41463b785a920a14fce71b81b6915f22bc391497f873a0e9c4bf53f188623bac41285bd1e2e3f2290bcffb0eb1412e90b857f20954fbe001800501e13c662d6853f1e313c7e2008f1f27d338ec79793e8a7db100477585bd1e414fae18c83869e3f0e9c78f504b8bb2412a9f4c40127cf43b42de9076a7cb38ec79781e90b7a43b29f1c69117ad4f862d283a70e511d5e4578756a7bf0a6c3058220a7bb17b439f809ea7b702fc062800ea14b16ac0ad90a4a18b165c86253d99d2218a49a153d7860e4f560c28140a2cb16148b253d3831201529e8cd951b3a1564663501f8b06407a9e7c46d00a94f3625884ab0c5a11829e5c5b1036e06e404183c09f63165c7d853c9917a20641ea53c78bb221729e2c16327814c6e0c5931a8e471c8c2bb872aa18b431439553c3831601f41db81bca247165c89153c1877a45629dfc35306961b3c18d53bd831201b40db4fed8b42176422186e91fd94eee04183bd03693c261fd8f08a1d7150487547118e2e1c4418b4f098e1617643708f08a77316b429f8602a76f1a444ef52178b4a053c90b53b58bbe1b842218f471e26156a9d9c5830c054ec62a186030b06161c28d85c903e948562ec9214a75f175c8dc521d8b3a487278dc1c91e354eb62f09052a37705e48dd50318b4a40c2860c59d21814dd61dc9374a75718ac739530f865e4c3a915c2a1245546ae20d91aaa0af169482b50e58b4a43920d5c0450355311604e8c449fef00a47fb49a58b4a26929d4c0a305293cb61d68f2ca25b064c8964f4588323d12225c01d08951b4636886130c221afc3698784a74f061c7bc43d38b4e0f4a736c3491cd940262d49008a74b1cec1fd90ec9f3f178c7cf53a3876a062c98253a187263bb2438c59710e14e7e0aa9186a6df0c04109821126dd4e7639a81c910bd14562e680a50a293ee638b8fb89fa31c2c7e88ee2905f062c041882e892701242498474a6cb4d941a94871a11616f4438539b839e1d149ccc5ef0b994e5e0e781f4a72b061c0de93939e6e3eca8c3c5d10b26461a9c8c51f0a994e3e14c83ee9e1f1bac787538d877610fa9c5c8bd1e2e1d5a9c4c5a70bca15aa891c6e122454e1e13a821ca6f7174445c4877987a4dec43b8d4504ae313a9c2d2791c1532866508d829e03101c78053838afe079a9c0c3e10b994dfe3ec81dea6fb4bc416553798e2e4de264ec7450b99324e03f85b1095532366498c9d054a32329bdcc3d18ae354c1228d6aa6f3) (ReplayFast.packedGroup 6 0x302c0e483f929ee037c8c8882283d7142c1ce83650ac216bc5908835260e179c301853b17ee24c460580df03d620145d941eb81be168438683fd03024a740f5480597ee106c38b818b22ee163c734865108ea32b470d83b71856017455345618a160e741b28c03106a20143588701134a30544df8bf7029e40d43e287ab1c0e229ca598d370ac211f439148058a42152429d8931137e2fdc605873382ea5322285c6e329c2142c57e46dd8dc60e74218882710ca15d49f885b71dd515d62bc910a8a170e741b2887129ae4e8428587010aea25c235ad4c71dd515d6371839d1a3a15d436e883517fd15d61db8ae68a17178c0e1839d215e070c9d086b10aea142c2a28b990bc61b8c1ce8717031646dc7498497203e050c0ed87d30fa220144328825066a1c8c21b82591531142e0e193a1073a1b8ca6b85e30d6a0fd42ba88070d6214842d387330a762e6438b818b22ee142c2c747338bc64e840e186e3073a1ccc42285a1172121162f193a10dc60e745c88b9f01be119442286b322ee1c24392889b113a406478b85030b723f22422c0df0dc60e7442485070afe2112403c6b10bc61b8c1ce8847100e151447f48478a7623fa403c5a7122e1cce38b818b22ee163c32884751c36014c80f838702860bcc403457587ea0e7437181c329ae4e842f186b511a215d48bb8717131915d635885210bc60e74a6b86b3108e1ccc2bc85750b4221244d588351345212606f884d0a0d1cce290839d29ae1ccc2a289ac908f14ec4b747338bc60e74a6b86e3136226a406f84651092141a35ac6b10a9226b45cc841b0d62150c2f28e210a92169c38b818b22ee163c97b8651290611d40a1805303b60e1c3e982f3100a0cca1b2d13306ca2b6c39985df06ca070c35a8735111a2b5a399c73329f61ac429085df06ca130c0e193a116b20fe468f884729f22d241d383890f02169c3588975031606f47e38e1d004e050c24b90b703b634943ec871d116e42d2423c1c30bbe208c412939d0fa2211c265488d8b3a17e4434886b0fa23c5c28281dc8d6b1ccc1b28aca8a0b177c42f84c50eb90d968998505242e1ccc0e185e10d6a0d942ce85f91e6621ac1fc87d120a6247a35ac5e103861b8c5f194e1297216742fc886b0fa2077405b88fa8a0b53ec1ce87330386178489e93a103861ccca7d86b10a42485c3b886e3111a538448e8b890d6a1c5c2824eb58ada3ad42b74365873a34449d081c317a62ebc1fc94e11bb20d9468f521788561e5ca7d86b10a961ccca7d839d03861784446913d97ae0fe4857d4e317dd22361ce8d112742178439986e329ae5384695918d1bb63494a738b89076e2662423c4c503b9132e41f8f17099653143ac47338e662b62265c5df0eba16e426547e99f9e0772399c84722651ad6371839d0bbe02dc90b81dd0fa61f543e887d9100a21944208825116e1c8c21b8fc90c7e0b742dc8733099a1ad4220888d07a61fa40a182050669211e4238b3929da2baa496c4632279211e59c839d29f6106c38b91770d661b9c35881c329ae1414423850b1c3a062c4ba484788361c5c8bb892d108e1ac429090aeaa0f514435f50af88361c5c8bb86b32a0a062c70e8463215e2c92a82c9b122c626a2496c5a70d62177c3e881dd03b602dc0a18eb1231a514435f8543120914161ce94d703861ac4a828825108e10dc358853f0a96148449688d10a0a26c2496c6b10a7e152c290818b236e387423190af15360b7449655058a96177c3e881dd03b602dc0a188d107a6062c2478e1c97c71b8c1ce8be3298e10c2a6bc1c302ea16947fc54c7904e45e62bc94d6a26710ac3c84bef8386169c1ce8dd91dd62094413857f0fa2219439294c703b5141606f8504953f1b8c6954365904a0d943e8903d1a1d21860a181b68dcf10ac3cb46dd8cda34f45f78661153d05462f081c3073a1c2c20091792266376479086dd0dce05ec0bf8823104a209c39c8f2f0fa221943bc81db03ba1ca431f815110c1540e7a89370a9ff165c37494fea9f72cb4a7d87012a031b8469554ed873a53b2a7dd4fb15b6165ca7fc1c3114125ee1c9839d074e25eaa7ec5f30f2d53ee3748adaa9f30fe421854f787f23762a73d4e70cc229b4a708a8aa9cf2efca708ffb16d5536ea6d85cc96eb539c5ba8b7aa1471c6485154f58576034287fc29f21fd53ce38b841b22ed53c60c583b703753ec64058fb0a9df062c5a354ed87fa06045f1504f8b022194827446988d215049e6517988021c2c9f684310af245e441354eb8316020c1db8e0ca9d30edc8ac52338bbe48caa73c31d16ea1ba460854e58dee1bc430a4fb191363ec2a70c39d03920fe4a7094e38af23baaa70c3f903920e746ec8eeb29ae209aa6fc39d1f7d53363e094cd08b921164228724a9bb38943924ffb87f23d1c7fd8430a9b71d2c71783ef29b31a24260484990922134a6bc8652215133ea6284cea42f0b6c90b54d58b4e3ac2a59d4b327f22df2a69cb3929a31b8c56c52178d22485c21b54cf88f61602a66c63305952cfe1d18399167d532e2d39283290544ce38593ec895314fc23485ad09523c62395c86510761cac8998484a993016c06f846521423b52880c3a70b4a1c2c2009100909b211c4268f170fca3f242de81e4a98f050c36b8eb0a98b110436b9388a987150c35854c18e1a0e4c39246298c52)) (q (ReplayFast.packedGroup 6 0x473445e4ef98de6440a75fc5d51ee53ac61d6946a98f7165c8ec4b9f8b4245725c8c433201e077255ec0b718e129f60ba8181131d26960e893d6922f457c27848858bc2076a3fac07d05c606f4144827f0312475a3dcc07702be06d200fc01f16711e9e2a486b08e7b178405d81dc8e3f00bc04e82bb26aa0a621e8c7a507ae0f44400873d05f91ad61fc92f48c472c9c06f89068a4f01949ed812e8997176c3708f46898f1ad421844bf90ca1b5c2ba445b826a1e9a17dc65d2171082637d81eb88aa15ca00fc01f0dcd00e625c853d09e9007e38f801f0bc64e840e184cb0b5e07ac10485e7260e180c29d80390b2e1b8477f8143131a245c5c4913d173d00e62d785e70c0614ec98385e32742070c01c8ba7122e2e245cf81631ec20fe406f86d7227108260e184cb0b5e07ac10485970dc23bfc0a1898d0b2e1b840e18eff02864e8417d93bb0bc64e845c48a7d074a3fea17dc59717222e249da8b9884134e8426581eb04122e9c35885e30b5e066418e85e502c60f4c2b786370dae1bcca4090a5036a0c6c1c48ffb0fe9082626581eb007341e4596401f80721b842cb84cb0b5e07ac21581c327423bfc0a981470286263400f88350bce4c1c301853b0f221d2c69582fb08b60ef410442fb931a0f2c14f82fb08b706e40da8d11030a06241d2845b14f90bee18e83bd06760d143368d0f19ba349417d861d2679116e03b89a5001d082653e8b9f1722245c44287b8803f07ac265803903864e840f1842b0f22155c3708c7b0b5e165c77f8143131a051c0a983cb0e9612fc3018209157a34ac691801f037206d4688858b074a116c75f852688b7170428d85190f064a2414794a88413155c3708c7b278208240da807f00e219b422d8d271a46349469084c7182908269e086e10bb6155c2d78389041201fc80f84ab249e110432d90c4897f155c3708c7b0b5e165c77f8143131a051c31181b9036a06140c48eb11a2217fc1d284bf1d7f020c53e44bf836a153c53e80771d0e12fc0074abd81a62af2758c5570a964f04038812508b63ac263dd4211a552af655e8b990d2202ec63d4eb18cda349c6928c731a42132460a46238b5e050c4c683cb1a56007e18e942106760d146878cdd1a4e0bec3fd87e7003e1a445cc4209879634ac336831d28420cec1a28d0f19ba349c69282fb0c4630543fd86910fce08224c6c3b11df100e675881eb099610ac35885e502c626343c883d30e9613442e681d10d62058c1e984df09c216bc2f2856f20f20f2c9d08039063a3aac1a28d0f197a349c6398cdd026a0bec1598ebf003d00e601c818903713ac626581eb27422cc48058ae6931b132c0f5831d03320f2c0b186b10bca16bc1e9856f0c6e52040da9079214a3aac3fa4805851e0fc23fad3a11a1e30cc65e87f5026a004c3d3c7a710011efe16d84328e3f1dc489944cb899610ac38f87908eab0ebc7dc471f8e3e1efa399c0b503b91c7e38f83a71dd216940ba86b10a761524290883503d6070c3aa8eeb02860fd41e98457131a20145e48bbf0e6624724c6d3a1122e2e443998b9e900b1c5c180905322ed1c7e358853b0a9220d40f593a1131a0e2485385e303861ac429085a71196458c36b871f0e3a4e247588441028620143e9883b135226c42328484a2c726c44cc913d81be0fe489ccf4723a207a2853c53b12ce1c5c20d830122ee0df485383e88073074c7438fe708ae38dc01c498d8b4e263489c86d71d62050c40287d1104a53e44cc51398bc63fec4cc498da7421ac441a853b131a1c5c20d917706021acc89c81711c3a0e1c328805308e944e69d086b1131a152446886b10a76148489e82dd086e208c71d9019227226c289ecd11075e2522265c4cb2265445e02680f0a15f4a0c0674f4b88a638dc9418039a54200e23f1c7e303cd132e26587bf92ea070c282cf4b16591336291916282af055c3df82fc89972c7c88590af0d6214842f285a72742070c0f584cb07f225d42d28755028615b428293b908a6123c57e85e50b4e050c2b684410d6214842f1913d122e2e7c05b93ad096e445c266513d8e2e38740ca8e87235514164ba85a50eaa1ac429084cb07f20fd49d081eb08561412857d0af22170e9c4ba50af8d62152c29093a103d610ac26583f507f225d42d287550a0b42bc2828717171114160a18d110b4e3ac419d8504a15f17942d381430ada1f04a658eb1215e344418e833b078e343c6398cdd047e1fd405d8ebf262142be38b83010a0a34423aad0351e9e2012282c5e50b4e0c7475894cb0df60d14639874919ba343c65e80bb266a349a265c5e303863bac2188823104a209c3e88f17099621940ee85750eaa1412829d1ab07d2074c85388b1070d40ce2ce84010e1605d49f49369100f21a44038de49f8316742b04805838620127d5c5db1f8134de330872283d707ac8994d1d889a16a474c8069095530ae2ed8f46982b2fa43308a9897ff0e9c6f44be3819204ca5d9c14323c926ae2f3853b27663eaa487ca69121e25fc2d593c2934b3a1c81949a3874e25924b8c53b0c0525be1c98ac8911b152c358484d8b5e180a424ce870b99211e22a938883d707ac56c4845813204ca403c5b70bf120162f181da8ac317542fc450b8baa0d920f5c1eb0dcd0d962ce920c83d707ac28583650ac216bc60193070bce180c29d8bd71262) (q (ReplayFast.packedGroup 6 0x15bc2b985a90f81243e22b857290c317440a786e9281120ae2948bde8ffb18cc230447b855233f20a8c7fd08f640cc48785a127422e244db882b260e2e645da8151169120ae9d0807d03862e9c4d38eeb086205c42bf882b1eae3e545a88bd50b56218460b49a7a742070c20094bf169a175c7ca91e529fe21a4435887502862eac71d87d1105a16ac21b81b72296269a4dbc7fd206611ec9e194e90b5e26da60bcf2117df4cd42184b89a7422e245754ba787120e748ac8bb3168d2e2623d91630f0e1ff481993c329d226de2d5814323ca2e223fec9b7121e40cc23d807d077a305c9e0814322c6401c0e185a123ca1ff45d6930717322e9c2f08efd24291ff69e08143200e4f0c2d7904f05aa1ff45f7504f83c6413c3a294c4a09f0ef4a638d10982f16840c0870d07263744618904f0fbd26de23d916320664f040a191e5136d2fbe0e18433104a1f440ed85dd181d26de3c38b3288f7442c8b1909f299e243ca6b85a1182e11ec4c189c129fe1c2c7908bef136d11ee0e185a108f637a40a58b7e982f535c4ba81c30b4211ec6f48143029a51d460b54d788022ceaa67d1630f0e427e5998f9510d238ec6e8909f15d553261d38966a13f40cc885909f23ca052c4ba509fa13e2b629f4c057050d3ec69ed812a88f705d42d0870b08024fa47d8889b0f8616f423d8728a98f10b42128d1ea98b26941de87b900fa4f0c180941703a6109c051809d02554246143909104fd11ee76a90ed08f6464aa5dc8210fe540ce8198a5ca97317cc3ca53dd82863d4a906c56d218e15ba8c1d183105541ae385906a96cf0fe45b351d98cda3492800c3a5200100e62f780c90d4a00e283bc033043140ce48784770cda19846924fb1874e05d42d0870b27d2100444d87c320ee1ca476a94cf0fbd3b869358a6c9bab440c5f8c6990edd2fae1c386530c29243e8b1890f0bd238845894bd5a7422ec24d2c15913492eee1de91d8921f243c5994b89965653fc56b4b65825604cc2a080fa96a32e94a7f8b4692ff0294095490f92fe243c5b28f95162321a471d8dd115d52b8e2d881611e95243e5888ae3121e2e244bf8b5100fa0ec468883a514ad2e265f88f33159d243e4bf8b5100ca01c4487916315c6402c5c4851183161c5c20d91770e8a17b42d5858f1d0e194423a85110b992d465718bbb171225fc0c585ab16a12eee4bf83b117d52b8e7ca88691c7637445714b89961e53fc5674a698e1a3ec46ea4503825604cc06c85210a05243e4bf890f17122eec0e4807f22c62f549d09033071229a47db81b5200e05c40a18ba51e2a17747705033a7420fe40e485b11dd610c40b88825104e06dc3e8886502863d4c2ba85dd0bc21b5c5d28f5f172d2f565dd83f9039216c403f818b263606dc53481430862208c4128e3b0fa207a47a981d701b21784056812d0a8e30025ddc5b100fe48340c5931b206606dc5348b5717762f540a18dd90e163c8499ac8250fa2405a906d3a1170d40ce0e185b100fe458c0c58717263606dc5348b57028653fc5e585ed214a4bdc7498e9927ba40cc41287d103b617849068bc2a06752ec2184b8992fe243c03f859d17121ad41c48beba66a47925c4cb651f2a21a471d8dd117112d9e1fe8b8896cb16c403f818b16a32ecc0db4a6987120e4c1ce94ef1f6d243e4bf80fd20662fac1c9839d074a2d9c5a88a69168253a4487814316ca41be2e8906f1b9940ce5f58b1112fe0e948f281432782295a5f5caf320662fca4bfd16312fe17a4710896d12fe458c2f48e2129721e1c78f8beaa973458c1d385a512fe17a4710878717e2070c6f48143029a51d45874bf188022c5a5f7c5b517dd2fae1d385a516da052ca7f81c3206a2fc43e286b10fa215240ed85e117d551d637c94d4a7e31b5ca6a4885963a1f44442497f92fe2cca9ebc15321714ed60e18eeaa7671bbc8a95355849608aa4bfc97f12e9427e1d78d10885b10b468050338b3a1ad24bfc97f074e40cc9aa93b3213e05d48f18adca13f458c84f8f94a27f46943c2509f874e05d484f91e323b62b5284fc59d074e05d44368f43034e015c81a814310ca21a480c87450bda16a4942856f0dae1c9439187090af6196c84f91e320720fd43c28ad1227e2b4a9d9c97f22c63e541d3859d10da3d0c81a81431cf60e9c0ba91db16594d561d38ee926aa0e9c0ba91e315954d561d38ee91f2a0e9c0ba859d22c621b47a19035028639ec8ed8af897c7151c5f14fdd8df23f727adc5ed28e9269e16a8f5a92ff2c444b689a712fe05d48f18ace934f269c4b68175074e476c8b19355074e05d40e18f9520723db4434886d07fa050c71d8f4303ca069c06c8057161e1be42f685731bde4ecc26f84eb02594ece3e0933d15c54d561d38ee915e5269e2ce85a5134d4cf61808350a66b050c0da53118dc6493e432917aa42f21ac3e8916aa41b12f47b951d984161fd2823c83d208d4746852800ea39b18cc318856aa36f1b8c8bd514b81b2452a8c8c02d02d1458e00f8b08a2bf3d3c81a515d8c661aa289ec20b05c60b4a786c53d1e1944e636b8570a18b100c75f50a7a37a32aa829c60f0d51403e5df852917913fee7fd88a48e4322fc43287209a6f0e8469b4853a19a214c7d54ffb9eae3f026bac68b191a0aac1588d749bd705d46f581e49f071b848414f738a8e11342784eff9f06) (ReplayFast.packedGroup 6 0x27b6074807f05ca429464e93db0b624ef40b180c5017e3a640c48fb7077e050c056888d17c6148409884ab009a383c4f6859d2209436e0e190db262d27b659a8a5b15ae1b8c6b98c6504963672074c07f05ca429464e93db01d216c49de8163018a02fc74c81891f6e0efc1da888d17c638aca4789f113da14944f540e98a8203a2a47ca4127a728d4523859d255a21b44328a15236e28228adc5d7262e1f4443585fa9c57039ca4493d2993b01fc85282e517c616c40958c9d1c560eec1df915b29f2028c74c945b05a619fc353845128ae3a44257545b9cea087c31784aea2b701fc2d8845325ee05842b8945b24f1442e0e1859d0bae456a715cc9d00fe0b94099854b0a4204ac06c8e0b036a54cc0b8818b0286058ca378e2b2216523aab5c6e30a15442e885953aaacf2de44088bd0a2171674885553b95f62b5c78e8b34a91f2ba49fcc59d21b938ae4f2870d13e227d44f189e7071e48ea64ec07f05ca04cc2a0854b025616c480485ed15c638ac70581b52a6610fc0c4818b01f61e2497f80a5193a10a2715d00701b242941df83b5043e0b4c1648e2b01464e9c0078189009a4c945288aa1138a16740c090dca64b523c43b4f9780fe16c425584af023619ac32693d28f7b01fc7cb41138f7a044a77bcef729a933fe67f953a8c0b1fb43fd93250c0a0bf25a6c70b0e1a2d3203cd5670ee201e4ab551679c02423a67dcd1319f60f346864079a7f216140c3841703ee55a49fc83892532105c2f1818703ee070476c818d0b3a1c242fc886b10da1f4443281db0e52050cab29167277a01e400753f98f122df43b8956b2ada4fe4841556d830e105c0fb85cb0f0a171476c818d0b564fcc2c78e991cd155ae56b878b15b955a60de81b90086009c97f55678f122b6aab2ca6d0cc22da27b4c4f109ee3da4ab1c7850f1d55867a081cd0396061c20981fb274e0ed4a53804d001e45940da838100ee0c643088e46a7e716ac0b093f2aabf1b3c18a555d830e3cdc0fa813103963ecaaadc1c90302100c0f650d38bbe02dc8698caaaab30d24a4e55578c2e190c24186629067186c439844710661fba918d2310066518410f82cf0c165556051829caaa73f9ca6a5551a022055442c87d903ad553e021808725e7001407a4c83a5e6320a245d29725f606440fe419b8b4615f40cd848a9f0f16ac7c34f4b8b523d2a117c40d2a9a0c041f4837d06960d34118822f1fce1bec37982930c295536206936eaa971a1c14d4d639b46358c18f8daaaa1714b4a8555498b4a0e9c39255478bc61f4478b908f27e23d1aaa2c7cf115a423c85a93f182864fc2aa1c5190a3a11c40784eb79d6e38f2aa0c345284954fe04880bcaa7b011c136808a9a9b35346ad824d1a8154ee66c8cdb04c63392979d53b25e60ab4652553b85660abc64a4c839ac2320c9794cff99fe096412a8d1899ff341c12e8cfe99c333a465b855919c154e6768919aaa6f1c3c1b155358d0e0a5aa99c1871c1554c62e985330bf554be2e991689f7b3ef49d2552d8272059aa95c42b02a14b5696a83c289ff13fc42e55298e2e1e129d8c0eb276217042e2851b0b1607d28c9c17102ea06044c28b4b0eeb0ed47db40f981f2464c3ba40f98b7a03e40f65527830e07eaa92c0110c2e13242408446aa470af472c55218c2208f2a8fc15518d922860e388a08fc70ff40c081c30fc5400e80181cb2729547633f8eaca477167491d551b829a37a2a8cc17523951f6e89d87db1f81545e2eb8890a36b46d41a75515837a10fc02382710471544e3708fac9f33034c7cc5511832a0e02a87c14d1e994b5e96b83c2aa1b0e6c77454cf83a2533a8a9c71322a548562ca9214a77b16c49de547b8d1251ea8fbc39923ed44362d2910c9daf0e6476b550b8a6a2fb28aed15d09e150562ea94150ac11c1619f86cf0e0954262ea8dfe9e0307247978e3b0e763c0297ec6531d9d445e05191168ef314d497e47779c763cbc3bb87790b7a4e0aa7dc6390e0953e616794610591320e1588c82a9ef18bc6e14f6b9ed606829fac56927e953d673694990edd07ae73581eb044153be397875c905720ac5ed536980b24da29fad0e109ed4da61ca81a69de316749fa4b3f967e25f41c78988900f2d0c7788b948f5b4da40ba859d0e161eb440354bf877a52fa327c64f0e354db62a0936ca9db00bca7a54eb8baa3f2aa73c4bd0155538e3e38af2a9c3390c31d94eb08bd46d68da834aa94b529443454d789ee13cc25c85529b6b36d46c482a51b39533e18693d49c1b01b470654c789721472a62c6a50edd4fd62e893f4a6e305d49b84dff9bfe1d7236ec3f90db952fe0418e0ca283406471d85bd0b724502a4dc4570ad95076a4d886ca4b3507443651df8dc62b2a8ccc08d0cda21da8c2d2851ebe050c92c516389ce136c28c48818cc6111c4198880a29712ec14c5145897214e48b9513d9c2617327dac6e920223ed43914141861a0502885c5d7242e17da882c5d7230a4c5a84fd1990abd413e374859722f6227470390108f730ef43dc504d83123e12819c46f0b1d3bf68ef8dcc97ab162c9e68035095524b62ae892d10b52ed62c29144975705342af4b8982ea2e225d3c0ad0a052e6635280c922792e261d1904c96a3027c06a415182a22c224dbc6d7235902062f7854701023d7c22686ef095a19948828666934f))))) (q (q (q (ReplayFast.packedGroup 6 0x3407a40f9800a123a074c1e501f212b41dd80e905ca10e423183e9051e0a442578495018a3a1ca3e83ed0b9f1d2c3c744af8006002c0b693bc83cb12b41df83b5077603a403f82e517c616c40f284af277a06dc0c283170c1a18443098c9d1cea11841648005092912be03f82e501d212b41dd83bf03ca04cc2a0812b01f24e9c1da8be30b6204ec6e0860d0c2219ac91184af08da4d840b6446380fe152c71081331f8607960628e950ff903e625681e501d201fc1728be30f7a03143fe81430b9e0ed41dd8389087242345bc807f0b621e342a5878b02624f3406c846316922d345bb859723f22d6c50591931702100c07c45cf895a1ef43fe814305ca01fc5f180e903ca02b406285d9076a0e2421c8703211a201c3c6854b1c4204c42e780d910222e545cd8f0f170920464088bc7246e2f02408c8110e1a28c48fc8a36900f2e5c5198bc314d22ff23fec07f0b624ef40db818527b51c0e1dd83b5077e0e2421c908d0e06201c3c488130ffa28ea409d2190e1a2eb2403c807241248645d28bcb1026304a3fecba518223c745e5470380fe16c43c6854b1c421c0409893cd01b2162c23687fd125a1b8c381492d9be22f344088ba88ffb1ba438145d98b6201fc1dd83b5077e0e242ec854b1c4204c49e685c50f1610e406c901f2152050c54c8a6d125a1ff4543492d93a21ff44088a788ffb512c90c45d9953a2a5c5358a890bb2055480881c71c091ef625683bb077e1ff403f82e50266152c09583b503ca1ef2403ca13146628ec522870f24311ef606c87bd14811ff6172807f025648c483647bdaace2eb23a4ce2905a51d0ea3282d28e0731946ce8265049636cc6b9922104751b5609c81d4895b0b9403f8e0b030a062425693db0256062ca9981b501d22f8c5b280050142028c0b6843f05920b3c19e82170ffa27b4a2b87890ec64cb2256c07f036a382c0c5818501d216c45dd86d50fe90796074807f0b62079460c93c31c1606d40c284ad018a2eec0b644ad83ca01fc17280e909591b56106816c895b30647058189030a54cc0da85b127862eec5b2800502d907962ce807f05ca03a42d881e5031206149ed85d70266148409580d90316061c0b885f710d221ac4368e0710ca12b4885901113ae285450490590e1a1ef432d8143125912b69fc8a3c83cb01fc17285b1036e0794062803305a601fc2d881b703ca000c01982e5018a0014164867f092b01fc5b293a70539123e05194f888d3028c09541e580fe03a47db85b1036e0eec36a860b092a05b450082e517c6003430483b5001608ec0a18e2b03ca21dc73a8789095a14843a4874283cb01fc1728be301d23edc36a84950b6211a430583bb036e05b400684c1140238ac09c8143076a0e242f9848f1cea1e2425685f10a421734381872d015a04ac06c89d70bae070c2fd886910d638ec0f2857f0302217440384b714ed123e03f82e517c603a47db86d5092a16c4234860b077606dc0b6800d0982280471589d3001604e430685f30f1217c438085cd0c7a1d2c8ad848f1bf5274e30483b5077616c40db816d001608ec09c85d7028617cc34586a10ffa518499285f1095a1734290872d13a6485c2fd49d393b2448c4e94a0182720b9493781f5140248c408d94049c571b543048fb7076a0eec03f85b1036e03a40b6800b0476003424a82e517c6050c1c4859d1c561d248824e2b93a221dc73a84ad0a4238aa4e8d44b13a6274490c89c69c5728f48608a08940304e400682e524de07d4918829d0236509c16544959f6e0eec1da807f0b6206dc36a860d0c160b945f180e908d2050c1c4865b02da002c0068139098238ac24a8131026603640568f9722b61e2421c818d1402175c8348b4d20d243049074a01a1b628045248a3d146a1c2c90c50dba20a15e486d515b826213042f985f10b9a1d4495480fa9f2f4e9c07d4e2b8b6206dc09c83b50b1e4ac43c485f30be237ea36ac07f0b6206dc07482e517c6488c36a846b244212ba3b6c6eb11411d260568b648e070eec1da87428dab3edc1da83bb00fe16c40db80e902da002c11d813b0272003410f82e517c6488c23481430eda02b438182cb0e9241d434d866b264a12b42578521023616240fa86d48e933edc1dd821f05ca1c0c165807f0b6206dc0748be3244617cc03f85b108723a4425785890e921e3a381cfb7077601fc1728be30b6206dc074922302da003409c813b0eda0ed4005823b043e11a415f80ad00fe0b945f185b1036e03a491181431f6e0ed41dd866b10ee12b42578521023616240fa87030e87456c9e94703877641d436a87030e86173c3c483b507760e242ce944b220a0d944e386e913a51b561da83890c261b5426086d70b9a173c2ce83650e1a44144e4476d843e01fc1728be30b6203a423482d329f219ac33f84af0982185435385890e821b543b685cc993b01fc335927893db01fc335938481d301fc85282e517c616c464e80ad018a02fc9ed8e99277a06240a181631f6e0efc1da945b01d240242f68f971c1e38ac3a189ed29124f3c99280d9138a29440c090da93db0b9405f85b100fe4ef40b180c503123edc1df945b0bda2f8c8048f971c1e1d0c1da888d14b65224992474385961dbc6f78743053903a603f90a5193a02b49ed93bd028603a44f6915b111a2cca834c59d20d1142e371870d0a15) (ReplayFast.packedGroup 6 0x220c3f687af045a0d64687833d197a067400980629043049c410486385d233f4152847b053e33746908d0104e6390a410c4e101a5181e31f86068f6b1fb443940e18c8a13f407086b710421ed23fdc5ab0ad51b261298cec85d333f4152847b19ba3404174823f04ea09dc1348c331a4a33bc32184810c42181e431887285d31a2c23d8cdd2a5e00bc67e82a51a02188433a829f04324d4ca22831d1a4a34acab98cbd0ab254cc68883371a1e04d436482e908ee3a5c41888370ff6181c44b934d125a197c376843d24362952174c6c9026a34442ac8621053e10f41748e97106220dc3fd8607112e4d34496865f0dda486c54842e989020ba46195573854a3404a228d2b053e00bc9a98d2504320d0c38e8d109d2f008474b4605826a1812ab8c5eb254555be043956d801203329a6c135269954bea978c72aacf11ec693538780524e1aaacc02b23455186a30948ea94b02ec495548f99fa0a9c66e5461aa5e52948a495671a42523ca529559197a518469554a5a94a54bcab3c76728c55296a4794a52ab30a7c019952f0c6a526410e834304ee344469295338e3a34aaa52c29f294a54be69382ab19f952964d385ed0d59523ea2d947d9a0231cc1518cfca8c70a7c35654618ab202d4480545b853e034a90cc7b9001d46860c387b9077a48640de81b90a9e01ac0ac91a087370e6c8f151f79c8615c278ac17923ed37de2eb81c7016a4b2c2fd47eb917a1f7439d8df71e29081631384490fd60812951c037254550be3688318a85744b42e591189bfb0ed438b8384974f119425b8ba71bf9509e173807d0255206e0c0870f0812206a940c70f25013e361c98f8ca207165c84ec6e10e1642723a0c7412205044e2eb80b505b6044aa02c14d0ab92eeea528f7690831b8478547d59f1210743a5858d177607e2267c7d50fb2210445b875d0eb216e426753e785ca10fa9e9c73d0b7a48ca9e6c5e3029650ba9e4c63f2171404e8de916a9757073c2e6419f8bba2eaa085c14b0736042c0eb87d30fa23d0c412819f021a10da085c10b021210dc809819e9a3b227445288a70fa21f2c416814b0736075c68e819ea77b0024067448d8bba05340ec419b891a050c0cf81a10e3a066a9d8c5ed0b993f3e7e7887aa6c316bc1dd8163152e06d2996c07703754c961f483ef03a23aa298bc8b70eb9044e08985fa9bf7082c6fd4f7382e215d41c481b89a3b041c21b46838d061302428d47710a112be95685c90b8a151c9428f73095e04e4a9680c11a3a3f9a956c5c90b8a151c22780c709e14a7628786c09cab18e41f4833f1ca92eb60c38baca4f318e4aac523b8b1e12640de522d839e1d2c20e83eea4572c4c2918b24a44708dc99d93e6889b17ac22684eea437178c39a81c707ee3e344118825102e1f441eb82ab03b948661de92178106382a838d0710bf140b6aa6902ca41f0c04206900d07d20d348fcce53087d3906720867f01ae0a6a79acf351eed464e07f81a0a2ff15447af8552a2f3050ca6a515b8136033a86cc4bd01e9281651f8a0491b3011c999481ba53a07b2406c01f11b116de39a86e3073a0bd4386880d0b6e3f248f688ad0af24362406c70d07aa20348bc881aa27f007c4eb512385ae2972885c01f11b928165028a0aa1cf029407a4a3f8dc61ba451f4c6f98de03fc61750dba91221da868cb6713ca0fdc4f350939ece44fa502c6e1140941a638b858e9bf306246fc4d478556351a829c60920a54136a2490e0892f125c0248474a0832bc44f4840315c135860c2904c83e307c4a314d4f8b5e4f0a248c4910cd935266a4922d245635da6a4cd4f1ac20a946a44f9d81d64be2789c6e1216a3c4c7d54f97830e06f49ca811d21a13e3e0c2831a9e1f07340fa4eed81a617bc04f4ecd881e104c18d4ea784b6093c6a14e9987b63ae26abce9919950c9e1938323065a355a193cd59064e367a74cd0931b553a5613b8f3a9c5704ec6e0840d063137ee17093750502011c94b4df1801e368e743942a9ae70e2c7764cc98bba4102518ca31291132760c3939698cb062c1c049718bce25c2609c02702d92ff62c2956897c71cec2028bc785ea4f24832484f8e6a213a5e1c38b08612f062ce8f8e8a7714eca634bbb8a2a1e125d6c5af172b2e54a93450d8b5e064c38b841f2132549c76c86030b1e143480d4ba58eaa29da5cbc70f07fe305a5cad56903ed2e16386923a903b1cd440e4b778e6a0bd440e406d831201b47054b6582f20e640d14b4d9eae3e525a4c09d23892b8e71b920c952f179471b9482950f030c065800e94f31494956952f10d129dea94871726260e1a534c74b0e2e0fbc7308e86885b347c2168d10948b50d42b9856f09d616a4893432f997a34ac1978d10947b0f947514a3b853e1aaa51bc64d1d1928ce2c3836d14010f3668f83cd19f928c61b68ecc942b18bc326866a94033a2c11d80510b1d081e753820693db0024002808893a73374680824119dd0c961928cc9064e334a192c331064a368a4e8c009000a0212496c6c905f9187630e82068c0b0d643024813832654a42e581fc90230e4490d48078b463e723fec14327451ef60c38703837a4e5408f81cb03e917662a193b0895f01fc2d885eb089a4a142a38ae30956056c74c80c121cd12b60dc917f036912560da94810d61123e31b912688c70d046e041e58016)) (q (ReplayFast.packedGroup 6 0x73414a444f89ea154c22784f6a7eb064ca5350978c1a425a7b2cf890b1a3d929cac40f01d649f2800c16d001e062445542d785ae40028abc3b5031616ac8ab47058bae1c129bdc20b1c594bce2f593f4a5971bf437f83d3068e10fa940c3d3068e4e221a4c56b069215b2938c33d067e15ca918c1670ae548ae6418a4ca43b052ca044f0b829a3c2a8aad15503b9379e6e98de716c9485602b8110a4230efc8ab51bd838607a2408c14d10214116822886aa2e3073c9384ffd8bae3ff28b6c1430dae400a8afc417215143f63708d3ca1ab0b7480050c384160a0a84ec1871f6d421e4128f8ca0f746f477350038bc6423c3ec88b71e8d3f169d08aea9f2f05347894f7587a639b49c44813883e204a6b1c75b1e2e41ea3d8c0b525950c9e1938d62817b1cd42f18cab211e1d7400c8093017a1ec41464f519ea240d2615cc7b0dc2227478b8c2a9b5316ac2b648418b3a21025e3c5ab2a652e66ab38cdc965716941d1847a961f457c0eb46738bda15aa070c67301c12be67328f5c912f382c2d890868e0b3ddc0a5916c8a7f18e4382452984f2550227fc4ff081e104c20b8b3315d62bf4a8b8b3a89ff1e3459c8529112e2c3c358853f0872103c209841715d62ceca058af912ea05e42d2839909fd2c3e44b841707ea2cec3818b2c8a532c4c20b8b3b10a2225c29483f50e0514a6596841716761e3459c8897087214a420983f5219a22fc57589051e862be4925897495f3104c57583f5030e4c140b18bc715b1225e2078afc8b2b165444b921495e70d0c6df82c894af0404610496d82da000c97947f38fe6252402d8a568fe7016402e896c8f530eec2c04703a19a1b8487e458182c63f12294c4170e06160459b840f15f61cec294841315d205e457983f50b4a0e64876906b242222f445f8ad710323c5c4328f43101e374ca9b86df0db2190c2f181c70eba0f5c33a87a90fe621cc0d281430872507a2c0c5d915e614a42078413082e2bac2d2817907321c3427fc5e308722bf459d86c128762c9483281c7117a22fc6d484ff0b012bce3818b3310a31e3459c45298a5225d2381c8510e0614a4207841707ea2bcc4b48979178e2592579c8510e06103c20b8f7715e621b47988f431b962b2a579c17916022b741c68f38917317cc3c7485188721c0c29483f512ea05e41cc8f77283a3db2381c5290826259c20b8aef081e2b7c39d83f52b0a43b2294c40f0826105c1fa88b910a20eec294870315be2bbc39d870b0b2e400c2d7937b15d11c0e42883bb0a52061c7db88b91e6e103c20b83f515f217442c98af3161e1c3c94091b310da21945cf870314a60b9c7ba80e72ab92c3e1fa8417081e061c42883bb1f6e14a457c88b90ba2164c5798f37236621b44328b9f14c245643dc814302b2430c86a800f167a2c8c0738b992b012bce58b928115e52be69158b3290a322e42078413082e214456f8b011596165c374838f02aa41f490e8aff0f1a2bea428c8b90826105c1fa8af915de2b2439d885120212be645c841707ea165c57c8add161e2b5c3c68f9715b60e2484e4b0f91722be42ee841711222b7257cd267117310e459581871e6e103c209841707ea14a4587859b22e22b9c5988af90e1e1cec2eb88b8a2e3061c8b84b0f9f6e22ac5874b2b830e3cdc2078413082e0fd49158b3715d22bec59588ab07762f1c56b522b88723e5e0c393050b5e3e5c0c385af037a01c48ab93050f1a4c1c20795832006045c91886ad156608646414529a4564e540c38fb7162614a459253958a42061c07581f50b92072c28d8583272948ae290922b01d610ecaae522b9666061c7db930724562c7a381c7030a42103c1fa88b90e762bf2381c1870b221c0aac5c80f2a6d562665e819d1865561e90282990c260c5aac2c8c11eae3ddaac1c7bd1f2e55728ebc27f23ae0a22ac0c2e7030e01f41df8fb722b2509c79b81f5026200b406a84e70b8a172c3b78e6d28e53dd68ac87b91ee955fe11e8e30aafb0cdc4e9540f85ce503a8e4c179239155ee7bb8958978f071c39d8bc6aaf3052cabb47418486363a378c6f10e8155de385839d182d55d61d38fbeaae700141105557a5f24c4ca15553987924c4c1c2551baa3654c2700c0b72a6238040eb553382c615c2907c3b522e94286180900d070240de38c9514a043104481b4bd5911a20d42d7854b204201fc21e81bd17aa06d27dec1431e253e661fd8fbc9cf30e9c7824ba7875a483a40dc057174d201e06f881a8a57037c295846502ea42844034e6ba54239aa560ce792a7123ce07e8f9891e32b04479852f11e13b7e0e1916b1dbe079a8fac6e923e9546e70093ac837f06fc1f944638d9e118aa87ccf504ba335aa22c2f310060cca9b4c6110e320c641c05113804e444a933c6e9071e499a8fad01102aa47d290dc39102f23b9c7cdcf4f1f353fe620a83849e0735bc12c8d6698973a9c6254e9783861664a8d4dcb8b3e46ea6d0c59f18e305e49b44a91a00a08d400184b292bf257c61c4a558b5215ac2b784531b95225e78181a491074b74951821890c71774a87482187ee368223dc1c302ea3fe2174c1c31bd108b6aa180f6802711ec0098cdc80c731c463c871d18f9004e43182e919fa0a94345829f2a5e34846808d110c76390c9c38e71047e09dc1348c331a4a33bc321803d1042348c241955710fe) (q (ReplayFast.packedGroup 6 0x422e2d3928aa05f0f346874ffba2fa000c8f44fe18806259a664c0032221303e91e8972915f22bc85a47478c5a287c410872d19923f8466485c30f16071c3a3873f2b022d9c6074cc98f162de40e3873f1ff616ac6648fc0981f3f4c6074ffba966420a78dcaeb1e3a2902664ce8310d52d762c9908a960b08c41c2499f800a43da4ced3fd291921c65608386904318b450f8821133a2d742f187470e7e170c7e58871116a1f5c847814316ce2c124cec62d143e071c2f188210e5a33244ce899f1772076a4ceccc90c5a287c41087470e7e170c2f18fcb10e222d43eb8fdf211e26740a18a3e999320845ae4bcb9da20e1a4cfc14b1fc2267a5dcc7d9116e3f2a5a7c179238d287e31685e310421d1c39f874b0e5a170c50f8b4f0dc61d6c45a88b30fae215c432901117722f2c50d874b0b9644b43bf8b832152374c4c94bcb969e178c59581c31ff6264a50fc74b159618b42f187470e7e1d2c2e5872d0b86332478d915f0f16287c37181c30eb622d43eb885720222f2c7fdd02f16cd3c6e66485e30e961cb4371875b116a22cc3e588651e36052c8864f1b8f16265a664c72d1fc130462ce86e31ff645ea5f0c5f710d63c5ca754ba9871a5422597c1c92189053e1d1814f0dd23332316c5cb24c618b48af958c8c5b1cfc316882125ea498c5978ba916152f36a9e83869753070c3a3873f0e961cb42e1877b0efe1e2cac9818b076a0e0443c8b671fa63042597c73f14521e2c521462d8e7e2cbc4fa462b8c5a18ac2b54b2fa4c64bd43a3873f0e96170c5f0877f17521c5c0c583b5070221e45b3873f0b3a3e4c43587d103862cba5d4d1e70e8e1cfc3a5872d0b86070c8b58cc902862d9c5e68f1b17512f8639f882125ea498c3a385c3273e2f845d98b66a4c7559c931959525ea0e8c39f874b0bae052c7bb8f6d10d605d43e88fdf1445559e39f958d0f162cd2931c8212ace4bd4aca92630f165642931c73f0e96172c2eb92630fa23f7c7bb886d1e86372c8968b8aab2b1cfc4bb559397a6290c78d8baeab231cfc59a558d9042559e39f8b0a965f3324597529b87464a6a960c5d7258154ce00380888eeb062c3ba52f58e7e2b6a518c3f70726167497a445b826a006422d892c90432b6441095330e5a0e7421888251e2e178c7e44821aa66007ca9985e30e9656340a185cb104244b4518872d2ace563e3718fc9116a22cc3e588652219559eab3893eab1b172c410912d146232f40a5874b12720fe44b450d18e7e1e5a7d6cd49156528fe2d38eb4946354cc00f88211462172c896874b144128c62e58821225a1cfc3a587470b860fe4518887916ce1c0451f8d2a96cf16ac75a4a3187f2172c410912d03161c5c1fa873f0856170c1c08387076e2d9c69587010b5628c25b3c6d7147e480c2d58a119cea15aa410c3f52a661cfc3a587470b961cb42e1831516ce4344410958521521b8c7d688712006284c50881430b5e3ad2ac2c42b078625ec68855818286559e3719002a1a3559c1c590d107ea172c0fb81872b01560e1ae8ceeab0310ac1e18d10a1a31d2c86855678e962b7a5b3c74b16cd3a0e2f1872d0b861f4478b81db1d061d6a5ffc14b17fd55761649229156945768ae86acaa7b0edc51855338e7e2ce29c1c8171045432e9c190caaa130bd46cf54bb876206ea98fca61081227126c8c3530ece4d9a6bec24d1c6935de1408741149935d633c86310ece1aa26a5c26d1d8d0b3609481250599081e12282069067120441946b78cf21afa29bc03b020a01821f5c44707d614da070c10301c11916322931f29761ada3cdc1350f3532466cd8c95055635da646cd75191a0a8c6be4c859aea364263fcc7f055a0ac41518d4a98ff31fc64282a1192131fe15282af18fd538614f82eea9b31f0493c856aa99716845fc549b842e0d32a0fc3a50726272235ec6090c161af2a02c53517d1144e28985cca61f028c0784d579aae4c3c660832d19a54e06005800d01e146a62c4838287c70f8c9c041098022042403040e1807e02440704e9b8e263a6a433c13b02d117f6a8485fc8d27073c8d444498902112230bc6170c7e1a4c4338662946716345195041a1a24102419c017106503e604c80f8a1a714cc8694f0b8b263c2a5b2c5a516c9081601182049bfb062c6fe534d8b32501254bc5a7152d2e161c78b849cff0af473f432986524d32a09c6791eb9067e2cc819ea5bf00a4a9e4d6f8e9a35ba00fc753003d14a60148528858f0b1c96f53b3815253629b7ce470c1e3ab2395c5a10e5537562f78dd49a2f168c68b51d382f2507a8a9c2e1282541462f69050a1230ebc84847f5a7861fd25ffc5a517fd427e2cb909e80df000c037512b875e4dba81ac03729c107ae2f581ea9e0716948954e2f83a638ba6f6c59f206935be38993b29ad71794a654d67a3a644ea6a6c1c30e6535160c392f721191fe63a691528d2f009404e81250199112e30d84c908961fe434b4d4180660d0c10c4d3f884613fc2144c538f064a72627c5eb293531266298c491bda098c1308c4e9893314c6248d6704ca35ba629cd3f18a6092c1268c5e98a734fc62982531b1d34fe1248251049e315a3a0cd3f0e82353412482511aa534fe69f8f0304aa09746b54d3f9a8234fc1318d448e8309041238740a94f001405184b2a877086c10c860b000a0a6aa0ed3a903f2) (ReplayFast.packedGroup 6 0x4aa71ac2c70772487a16fc24d05be38d2a84c23b2a07000c00480d49b2f160c2c2865887e31d141f84d839b060a846cb54d399fa0a8468054c59b1a326c1588da6a93b0c1c74054318e8a54d2a11c09d28613e6e04e829a9b0f377c10e45298a5255049b1812a9acb35646bd82a11b19329e6b282a11ad1325e7838a4499233f344c04c89838605d47cd848c990f508c4f84c299b3a329c1518d889847308c126824b1851308e6118265191130966128c8704a6325a647cc91191e361c1518ca49b0f361c647c2b1054a323aa23c00d000e0352a18c02501a91eb652d8a6112921eb44e253eb8c221c649f54e0382aa40447018e84a707002c001816ca49316ac7354c81a70629c256ad24915a931fe63f8c80a80f0a549d481f5814e07d2735c5ed216239ac33953e18bda15ca646c297052a182cab94c85991a32126a3cf95170d3266735856a9917101c4314c81993232041598d46990332041548c8aa73b2b2c2028ac89d4b001c09f8ea49e7305d479c538b801a001c066530982ea4c229c1d063138d4d2678087cea57f001495f4e718c7239c298fc02904312c3e1d1814b0b4a2c3a988d299051143ce30490f2a487267ca969242a5d3207421f52c7868a4b728c5c4110cd639cc38a9176a19f104468f4e0d8c9a3b1c7064dfd882a37f2850d0a12a1e33b2850d0a11a32090c67250a1848e41061288cda9fdb4ba4123825318593e2e1d48e969e3b344461982671a493c260dc8185277d3bfe02d89ce9d1f3cb40c590a09c1b062c705866c90af215c1be4d8fa01a53cc18088578ca6215a6b3c71703260e146add42b262607ea6a9c16303692bd602180f701ea073485489d0953b3b4476344a98d7a39cc36086bd09512a0e1918a9d15060cbc0038ea8953b0c8c71584630c1a52747b84a938e020cba191cd111a1e0c7c19183211a56337493c8cbc95070cbca12832a94ff0fa486783ee8657344466e832b197929d63a28a678bde53124e6c5c903a23a3c27b487d91d214cc54c4857846e08e438b9510843f183410f481d85c229723eec18d032607ec9fa93691c8d1f0e5288a53080a29823d2d31f14a11e8e16982c90c6219fc43e46df863a0eec94c808c8dbb01c40da4641831238322adc70d27c10d8635285ef29ad0ca6194825b04c2354a194cd8f04ae356a04ac38f20f900ee01d89c4812705542af404187ee3e2c9c18bc28077010452940018e1a3bbc1cc9057028a439401d80010f4a1e8c3f8832906c10106528875303c6273436e93a11526178c2018041153a024c7a6895102c6359c36b913b012a1f7417981c99032213a049d3a115261c342f1840303921cd40c081431ace1b5c36c86df0ab6226c3e187cf115a1d7489d87dd0fbe2064407884f07ae0bcc17b8675012a25441cc90e520ae05246558363012600f432190b88ab738ec40b9349109e2544179809587760d3a020c70d0bc6100c0e487350302165c3708f13216a358c40e8153028e22b445a82f91c76205c9ce885b10ae556c1eb8677012a0104320855b0c3642e24e6c7db14a11b7636e8f0915e91b7636e8a6f14c6271c53281c9139a3df453849cd94c6271c9d0878b14cd1b7653f86dd14e6272c9d08a830bc61b8c3c594471dfe2a3a36ec9cd1392178c7e588ad1e5e5044540878b0dba29d24e6cf1d0dc60bd40e385e320ba20744ed83f70f16273257acaf514d53c267848fed14ff2a344ec924114fd3fb62ce86e30ac25054436931114e53c264e38a6f14ca1f6c5314af594f62a8ca1889d493d717ac8c5496d83ca25b2210cd4f13d634fc3c585af1a9e01f44f5842122860ef469f878707ea4c1c59c8af50bbe2bf4a698aeb15b2071c5bb4af595ea2b9458185b715a127ae7f689eb0f1a4b1a4f5d40713d60efc21f49ef8bbe4e2a4f5d5031fda353c98395092a56279c4f589f5208227dc78493c513dd540e7f694072a060ef43c5842d2a1305444f455039fda353c3c58151208341044f389e913ca27d42db89e281431b5404f80a102553fb6a038d4f00fa16bc0c390a92a4e48440db85c50b963884301811b211a00cc7f6879125f60a0c910862929d7320ca46c2d315653fb603e85af22860ef46a793070f0e3fb457a8b2315ca41745684fed8f0e42a42e28e2100fa16bc6a29143077a0e246a7948d0e162cb45898fed15b152365808aef15ba499c59854078b5e501c85495270b8a0484301540785ce4b1e0a889f28a7b000c94c82e70422475a278c5c90b8a031c29e80eb09e200ac0964d79877e4b1c0da41138bae1ccc3df8113038235e29fec2d505a542f62de91d49af3036485e4d558bc6540a64ccc7f1aaa35e41538c98a72f3d0c8e9814316c94d0e0c39397273612f407a80432285219e0b5886706994cb614c91af052e074c2e652f5813e3b1288fc2971c5e0a6234fc69f09ed43261de932c8d27178c8644621a7123dfca6a45a38b4620ec7a1911f090d111e20e8692803b188400e8446a5a7028c07a4c779a0a30dc0838c76a4c7143c2a74461800611827efc6092685303e2f784f4977317ac7ec41419d0e22c40a0452f963e14bc29988fc943f105ca0347478df615ba316cad90e8e18b450f88218bc62ee47ef474790421e2c56c87470c5a303c50f449b893616ca8e3d2d315911fa60e385e30fd242d287bcd5710f20c9a862d2b519b9)))) (q (q (ReplayFast.packedGroup 6 0x1ab49b78c7f149a2b0c1948c5718be095462141218bca169c0508e3725062234166866d0f4e1e3443b956702420b4c092d1cd28b90486356922a814322343d3948301420b3433681210f161e34358837909260494973808b008e012470e952b2916515c1a382d3190635da249c88d0f4e520c050878d0f160254166837909260d1c21f86f30e571e2c69f46f3911a1e9c2f286b10a86025409082cd01420de4379948302861b5c336878b0f1a169c1a3843f29120fd420788770c420b2c345872b153227bc553472b92ae2a044ed944b22c11bce863866d0f161e342f285a70d5a124c37986fb25965224aad8621a7660f8a249c66d0b4e4634a458a0110850de644687a72906028409085e50d62150c3c6849306f2514439543798926188444687a729060284166866d0d62150c3c685a702ba0d1c1a0843f081a0de44bf87a3023602fc9ed88b1235201524bfc6ad1aee556c445ce9d1905188644687a729060284166866d02421e3435885a7024a022c00480471c361c4c37f834706820df43a087a32ace103414a4493911a1e9ca4180a1059a048437d84932222022a249c6b10a861e2c2f286090c16028437d860d111a1e9ca4182cd0cda048404a878d0b4e490c3a8840d1466293a050c5e50f161ac42a187a70f1a169c44694d50ad6188401a860b0926222c4ce8ba729262a4c05085cd0982027c4bf4a93882642324cec5a709261e2c3d3888d0c42182430682cd0cda1c6c500887714b9222e24985a70bca1e9c44686210c1215aca6a8035059a19b4090809502ce002c11c884390ee293a249c6b10a861e2c2f287a7111a1884304860b0b4e18342b594d5006a0b34090878d25ce022c2498e1d0012002c38d84c1113e4a2c5d3949325c10b3604a85e50d621e9c2d3888d05ce4a6416687dd1086222c31086090c1618ac9888125133a2e9c8e6937d0f1a1ab414b8c7f1565267617393f691171f7437d948128e5210e44685a70bca1e9c16687dd05ce025494c86b10f1a4e24a3981250f461ab440dcc8315650de61bc837b15811f763e08348859b22342f282e7012a4a6409086b10a861e9c3c685a7179e1f74a4182cd10351cae8c09242859b22343d385a70bca025494c82e70f1a2f3c3ee9483152604843588543024a1cac4cf952d10862ea416693b311160a72421c5e50f1a2a4c6418aba8e571ac444687a70b4e179404a929905ce1e345e787dd290604842a1872a90370a24395c7c117462672090c88d0f4e4d8456c80958f161e9c3c6888d063a2f3c04a8bf902421cac55483a10cc23692395c72b024222343c687a7063a2f3c2d382e7278635aa395c12110a217943d3878b012a30142ef86e30d62150c606888d17f211942d0878d063a2f3c29085a713820e8c69b8aa905ce1f74a418143162e15fc56388ad116a22cc80c87cb10861cac0d2848110352b1e3c580950d6214844468bf90a86303442886e3138234dc55487a7180a177c18e8f4727f62f645d48ac6962f1e2c04a86b10a4222345fc8543181a214437189c11a6e2aa41d187a7180a177c2d0831d1e0647b444e8bd91e2e2ea49fd8ac6824321443c585e5012a1b8c3d386b10a8630344468bf90f1a0c745e785210b4e2c5c4e08d3715520ecc0908b2b149134de2d086611a6e017c82388a2962f10f418e83bf076a54f45ce90db155126a627f908c8fbb4a8489045bf9e4a1f7204ac851111a1ac42a185a7135216fc5f685a1012a43ec4d84095a786025457545bf90a222342d387a70d622c7c2ef84b7162e16842df4b178b4e1e9c42889a9163e177c371872f162e42048d64b1787460e3c57593c312e926a6428888d0f4e42dc4d48b1717d126a644686b10a86214485b89a917da2c5e2d0907c935321442ef888d0b4e1ac425b91fd0b7f1b8c39790fb1dc626a445a85bf162e070c51651fd94ba21442ef870b0dc61cbc2d086611ac528ce21f887714662b041b7952aa16f0e8452e4d6ba42201f40c48289050e54844ce4bcf8bca169c8c7862b0c412ea6173878d0f4e2ea42f2888d15261ac42a185a723fa0b2c0628d6b024a4ecc1f190b702ce10fc141800b026e0ecc9434ba98d62150c2f285a7111a1f04950899d07a62e8e9c486130d9a490a5ced2a129b250944d34b3182c2400258bcd4508721ef2549c5a7289e473431041218ea60c740cc81210f4e05ac96b8a92824304843a983cb063a066458b816b1eaa169c2f28aeb175210e421e818d211a422c950928328a2513c641937d156d2c5e09083cb063a066458b955f29aa4b5c1974b178242176439a937317462e740e385e3096e16fc45a8fca82432c5c5e78bd908ee0c740cc8f2524de45c42078f790f1a039c090811f0b0e2cc42f2908b211a46348c792a1047a21dc1418a6096631e347928199063a05ac5984bcf863a0664358816b17b23c943c68b31a5ae1c040a78b30962f0c740cc8b170b5a3884446854b106a1e342e2816b0e023d0496b9573029e2f3aab9c40f1ef242342c58075095645246ab50e78b5e061c0db50d98bce3f62289c04f0b9a144c87349ab8bce26ac86c85cc97570c5c18986d31755559e91482c91499091e1238d6caab721dc6a48a4c9407280c25c9502a0e3167c8385447a88e4acaa9ec5ab03622b8a6c1d28316a135766c18d5caa571b2c38d5511877e4562a87d005265e) (ReplayFast.packedGroup 6 0x2462485c393073a242a9f8c5e50b4e3c544138f8c9fb3219490393f10e4535564ba8d5515b13dd68588f749f4f10740e7874b0bca3e9c7ec8e00a7434e844f953fb8bca169c78a87df1ba227d285ac93913c635561d386e3216a052c2de86931aaa22742ba51a18bca17349d983eea1b31d1437c8fdd09ae4e227d3c5e5039e1d2c2e684bb097a10742d38fff1fe2003c7f1804f1c3a3e9c819c6fb108d1086800842107811f560e787d4a02b18ac3344fff82ca313a77bc15b299d11c686c84711d0d1d56180841b0e2e1d5475783869bc3107c0c98e21285639a40fd4ddd8bc61f4478b91a11ded2f362d38d4f1c422b8c812497f8e3240ca3cbc51309761bd46f04517896e40521c8cf7707223ffa0ddc5ab26f21c5c0c590d1083e194402987970bda06ec5dd86bf0a2e11c46ee8e111c8a05842b741bb83162f341c040538e2e062c20f85ab26f2058c1d881bb00a6020c734897ea7a71bd46f753358d363f72020c14b00814ca657589111266417448e525ba0ba2f5a7d8c2e31f61494e2f28e2129862b027a8c5e11ea106fe70981bf0c2944e62f294d521164a3409b8382a1c741d45334edd8dae3b7280ac52321c5400e80189e69dbf05846274ecb87d2494c1f7473794124b044a1470fa2d63b7c3e885790e6d0e6e0ba839a87ff1c3c1ff8391182d38060f28ddc917722ec4bb4bc3811a30ca020c3f700824cd45e14dc7aa623804a8d883f10d6050c2de84411e2e44e43ad483f816e54c4a8d886b0b7620fc6e34befaa362c7a5ddcecb0d0121be292886f24b50b36229857084573ddc4368f4310d23cbc405859f0e1e0ffc1c88179059a4c6ca9b8f2b17760d7c0d38145045515de5f78f21086215fc2bb90148717052c1c54e67a39a399a437c86f0bf522ee9608ada8c4b42c445d445188a215c2103cd29186634ac6778cdd195e31cc0088625040d45b6942916d1ebd4c6e1c8925e9e1f399435447a3830e4ef4787442783160c041d889a50f464ca42138e8700d64c6a9dec187077a4ef28d0c14303ad34262d787450bd23b6c64e860318a6342417881f1077a4d0c8d05377934a327407381871e6e4dda9e3c3bd00fa450a9dec7a3041646848a180ef0d4a01ac8f492d305a14dde7d9800f02be439a814d02906994d861808f4906fa51541488ed10c294ca6148828f0c2a003c38c9328a6931bdca4d533782be08541a5531180fa53c2973d04912cd4b2e1598c72a54f3d1457e529f80e6475a943c02723ad49d60e18401158d48ae0af922aa487062403281bca45708541a94f0f80d63c3c007521380da003a563cac7156540a6814834a972f4f1c45e4805832a22c474388048abf484c2af48118b3220421c5c38b172d486620f8bac8feb062c1d8841f23fa406c6ad46a38b5e0ef43fa469d8d461a72864d40719f91e8e0af90c88793107c0c987a31fc909ce13983c8a3fb1c5c20f9376a35332f469085591a55434638b841f21a1191e323929f1ce54346868878493db33ac6838253185d221e01289ed019d07d6361888703e93fb67f68cee89ab135427285cca337002c0c2919aa33f0b2ca5b82cea3073b4c64150b78aae42da409c3f715f9014e0c3838500a6204c7688e4680a7194c11c805326f146067a9916b13cd458609484f2a2a300ec551512180762762888c15524e9403e8078bd09e1b03ac78650db87b2431e15580bca16f055456a40efa33e03bc00750b58bc6052cac7503f8b5e107c79f942b2a4e388473493788a8b179c2a28602a0374f0c2c194e9076e01f40c58f370f7205648469417001e0dc40738054912b071c0ee46018e7e107c88c86f10c011ed6287901a8ddb1acc29d461985f2186437687b511291aee39f80eb0c031aec35c81fd0d36539481f4545883e064c38b8545285607ec73486010b1d42061329058a0fb1c4c1c05055841651b4823d2a7059540f60c481bc908b2114098503582be1b720e4c1c91179408e30686689e8f4d2465547f584161fd25eac0e917a93c4600193bc9d1f0e7c7884551a6061542638cf4318e1171e2e385c907d935e678b87d127a535ae1728c428e7b071c39e4d37a0922baa63fc0d9284d317e1dd840d1d1d315e1a79023059d310e20983ad087d2ea668f843b1a012e9627f843e97470a2ca144b9d8d1651b25c8c3a925d12c5e09d83228f071e0c6944ac7816a0b6c5c84637876240d41a9863726c92a66a598d2a9467050c6bc4a01a0ba2baa4f7c1c70e65267615583d882af21a443588170fa23c5c0ab497f883e1c5c73081871c2201dc0af915126f1210e0c38ed924311f761ce84368f470c043a58ba48e6f21ac7c944938182415222dc287266e0a0a17fc4e105a50b361ff83910b3e0b32115c73704960bfc115442f816a075a166c2cd086a16d48c143298b5e483c44f80272745055e0e3884f0bc642d48478cab207a116a09ac13502ad0b367958391085d025644685a70bca1e9c16680950fba2e7204ac88d059a19b435887a70f1a025421e8129024e0b9435683290de6124c52e46f39b62357c1598ca289270de412e825f18b50de666d826718590d1e3488c14865319b45268ac304ab30e468c825b19c904863d28d1e814319b48504095911a179416680950f4e1e342d380a11c6e4a0c0958121024a1ab412a8c8315760eb4a44412585a6049416442558cda)) (q (ReplayFast.packedGroup 6 0x15240c7810b037e09ce78f89f2837f052c00d87870bca29240e1950d161e2ffc843937117b202b41fa8aeb0f8a2f2c40186d70ece0ccc27a82f30b8d03ce00d810b0f0e03cc46e85791265063e085818f097e24e20c7c01b0f0e25e2085c0f30f4e042c1ce83a71199042e00d878701e61e9c48880f30f4e232c0a585a50f4e03cc00d85a70bca24ccaba9579071624741fa8aeb039e35bc5e581930dae1bd48d681bf288a2272079c8351346006c2d3810b12e21e1c24380f3031e27fc6f48b6c831f28242958b7281e7169c21580fd021625c400d86b10f0e56142f282fb0ad615bc423908b251a1344270899f1992444c0c78139221e03cc38c8ed10f0244e41399202890f260c4a185791381042eac2801b0f0e14341d3875502162dfc7df8b5882171434ac28755074e064c00d87870b4e179408582fb0ad6211c84584410396168c243857a8b4712e44bf910e8af72fe47df8bbe890f03f402d85a3104e10c41fa8e0085f73474085814b0b4a0e9c00d87530aae1b5c3b3910d2a9246b439185751a4e1f143e4857b11521f4441e81d717f2041c17d84868a1b006c3c3850d2b0a1d560c980fd0036169c2f281cf0e8a3f9420c8d6f27361e5c5e547319f7e2bf2286c9831382537c4cc40b38862388caa4401b8856006c39880b30f2214340a8903f13e91436398850d126102ce398801b08561e44059815113ea1c5c2d385e5032637842c740b3803610ac28680b30d621cc43c887170b4e234c48f83a71dd2237c0c987b48e63007c2f186b10b4e1cc43aa85431ede1e840e387352a8a28e48b48a348f431cc400f80b314411d5663787318036169c2f2842b03261cc43c88de120d11cc600d81930d62169c21593b48e4f0ebc816469f875e5532347c41f1acd1a362f7869e8893186c22443218e2e3fe20fcc32103f113261dd9034803b132400e4607867e50da302c5dd2699177e2d58ede833716840cd45b98b4a379a2dbc3b91bf5140626188f2899f177c26744b38b6248ea225c41b14d108be1d7822e88430ee48a943fd84a6181a17dc2b1089507e61278604836f0e64393417d880e1faa08fc5e31a99006e215817d036e054408f81f9003627d20fcc9f9278a507a00dcaeb023e05f400d81b782fa1434885417d816617942d3842b023e061c9f9817d0f4e223479b920d02c6056c210417d8a1a241c08f842b0f2212cc059850d15d623ec1fb85b711ed047e08f83932991047e08f817d15da02cc52b417d92ee047e059811f15d617942d38f15104e204c218411f95d635cc4cc40b3823e02cc0be907903163c9435885e50b4e10ac3d3888d0a86353c0a88bcd29b22f3c33787910e2e53cc9bc92530ca2125c6af8c611ae209144eb417d81663c94286842b02fa0e9c0db8151128506de469801f118905f60598f250856047c0a88a4701663c9408f87a7111a1ac42a1842b02a21e44a7986b31286106c3a585210bca169c2f190b523421d540e981d1032a22c491c95531c6e4a0c36b812b05aa10dc4118825104e406478b88651fb21d643ad95490cde16e42bd8fb10a024edc517411f8a1a31a448340b38a1a10ac0598393074e047c406815113f2507c9e2893c823f0e2435885a7085605f40c38c9d2286160408f890a82fb17940fc40b3885635543ea80b302fa05444fa417d8a1a1794489891911be3e1c0b1870d0fc60ff46e881810dae1f7c432880f29821c8c1b185a1049a24a49dd88ea816735543ea842b0166054450b93fb128902ce286891911be421c469401b8e1a530c446850d1f4e007c35885210bca169c51a8a39145a11942d0801b278a3e1c0b1913f0dae2a5c0db908502e21e84452401b803e28b42d0870d0bc610ac89e8a09113a228c45286e30fa2200c78b883d24da1d6c347868d0b7a1cc43d0817102fa060c6e78143066a077c00d84c901660bec24250e7800608d2634c50d0faa31a27d3c01f260e23726aac01f0faa4e844f24c6f8a1a31a600f88dc8fab10ac3ea90890f211f562f2842b03f307e43ea879083f31ac42d389710a921e447d381f8958320d44b88ac094af4fc45eb450d8a1a2ce23c0cc6918de041452b41f98e96073c7928f89083a07e4947819125a60fca2a2c5e50b4e0b4c165809d215d12ce0b183d30d6217942d3818721ce4fcc2c0849f077a02246fc80430f0212ca286d1791aaa10ac3c8854501fa143457e9547104a3e345754545a2f2355421587910a8a03f42f2926327724fb40c98717083e07ec76c947901e9498e07e86b127da064ca15841f24c607ea2a2c5a70a8a4fb64ba8aeb27e22bf29dac7910e2e1ed6a15912d083e163c0e687b503f535566aa842b0f2242248bcc01f13e544f65048a2d0b4246da6aacd5508561e4400f85e5227a1f544f9513d88561e4400f80fd1f4e27ca880c09f215d421e2f285a71e2a1f7c6e844bf88021c2c9f68c170862050c41384bf29a93be63a68ef89bd316940e1910108021b5c8bc8de893470e744d14bcb8bca169c946908b0ff2211c0e8818f037d13f627e86448ebf267c700875f01e921c62f283d329aa21c422a918d210d06fe0df87191795421e0e984bd227921c62f285a729aa28fc62787130d9e22c443849b7831652ea2bcc401073a55dc6ec93b50286209c2bc94d510ca26da6b9d547210d27e61c9839d13f1244e46f89131ae6) (q (ReplayFast.packedGroup 6 0xb6c4f781d70a6a1f745ac8143151652fc5df439d9f2a21d441681e31e4a42241ce8aee899719845f944279fa62cb21fec29f05420a8c66e8e5b18e507f638e8d988377034c2f592bc81db468c169405392ea061c00d842b04e6175c7ca886b0fa20ff416e842715fa10d420f81bb0fea0ec4772830511da47f402989070e7e434407681fc80a71fd40e38f170996240402985ab1d0644620ddc187083e175c7ca886b0fa23d4c0a1862d037653a40fd818d01d6131ea178a7683773e544358e07003610ac47b901103762402260d1590d1d10d625f8afc884f3e5443587d10bae061c00d842b01fa109c57e81c721aa546c21a841f0e2e0ec47728385060a131c39f90d103fa2acc076c3b10e2e107c7308187070a194c7728305041603b426044c7884e061c07e8afd21aa071ca8d8435003610ac0dd8b2d1f062ce221ac5d71f2a21ac3e88895015a3d4c0a18a3100362abc5288ae5077a082ca5f843515da401ca4b8361277e001c70f44359f2a21ac3e885d71ea6050c5188f170996420c21a8ae68983386434d82d1015a47a48aa41fd8ca60bc45599313047207f400485c50d861a6c3b7833f0595109e7ca886b1c0e006c2158afd097e06ec21344bf94622baa1e0cf9510d6381c48483c107ea2b746a29256892f248480d8a8e886b1b5c7dd4427965a10068088ad887fb25d484482dc87f717ac7c343c19e662b72076c73f22320ec48fe8653083e3b9418181870c021ae407694e52456003a199c62b0cd50c96002833285f7178c7e542dd80364c8a139c01b166507c68838ad683cb3d843e0417d9e8a1e4a08ac01b0ee24c8a085c5eb121d029600d86e6803f304449e401b885602940a88905014a0bec00d81e5003e036c08a8afc81b717742f08b1a803f007c08584970de2029417d84010ee2078c00d842b0e8a0c0459685dd078249d44ba80db0b5e0ec41d2934902f9079608580a503860bec200801f00362cb42ee9275022a0f0424b8afd0de210043b881e308561d1453a86d70dee25d426385af074a05f62138a5c822b05f47cc410b9f8a029617d89f302160794983801f0bb217a4710811500362cb42d7860303e202945df8bed17d2071c39d8b97274907c61c487bc814b042c0f29307003e17642f48e21022a006c59685dd0b2e16bc0528ad9278e2bf40e3873b274a0fec83588bd182a198442e84b71535079648281150036007c0858b2d0bba17a42d78603030e02940f28389074a06e48a1802715b2056457e8a5d038e0fec3d18ac683cb1cc408ac10b014a04549bb8ad8822b24140858f25003e3b6c1fa8c9d0bd2006c59685dd0b5e180c0c380a5085612fc0f88b132772079413993bd05e2401408a82dd14b904567928aeb0726327406c8edb07ea17a42cb85af0c06148421583251c4e10d46848ceb0dca20a43dd83fd022909ce4b693ca83e31d147928aeb07263b6c1fa8c9d0bd2165c2d7860308ee07c438581e50a9e29d436b94dd15b20b749de8a5c821725d4085897500362cb40a68497003e3d1413944bf95662b1c3df85bd28ee208a24bc0a515b10bee17d801e8863425c958417d8e1605f444487d10202225206dc5970802070c3858c171dd6131c790843102a6051c0bf86db0dca1ce441188270eee4f9443280db27921ca220cc52702610ffe2cb86e10abd0f060a683a70aed0c961c98324873b0e4c21889f707ea3b6a192ce252981007e59c801f06490cce25e8916864b2ce41999133064a27cc370801b08320e741d89218873b4224575870d072630ac57e43259cf225d2052c01b014a03cea7f8b2c814b02941ce801b064902961e085e9014a16bc079839d00361e1c3018b2d07fe152c88386e9260e2fe4a058b232832353c55443c180360f0418e84198e0234aa1e0c31d296503ce1ce801b064a03ca199c01b165903ce079801b165a17748088fd32aa221542de80b711662c8c7e48787180503ce1ce801b01e60c963859107165903ce07e839d063a006c0528b2d0b2e17740aa86e920223f4c91a88a110b221540e085bd05e620b44598fc901e60c943a283ed07ea3762079c701148e2f5c2d78c9d12e225b465f40a5873a0c7400d842b02d62cb42cb85dd02aa1ba44048fd3246a22840ff81c105e6029407983258f0e2f62079c31d0e8a52d41f683c108320f0a052c31d02d61c04192401b814a006c079900715b1029619994df014a2bf2243d24115d50ffe3c3893287831e1c4fb40a5866603cc00d80a5200e27cc2bc8ad8814b03cc2f2801b0e8a073c2e68c9d014a3b6c35881f10b4e061c792908927e60ffc1e084c087ff183c309871b0b1e013c24b91d0878303cc792801b0bca422476d87450d6232740f88c5307ea073c80385a708564c1c9a189ab078245bc0a18b3b2aee2b621c5d075266903ce4ba83a7066637a407989f284e70ffc57540f392ea0cccaba8afd04e60ccc4ba80f3003651d40b281430bca169c37c856b1bde3d148d18aeb1c423c543e988bf1e564bac2de85b503b109ce4ba83332aea006c079827315f90cce00d82fb8f0e2cea139c1cf21b106fe8fd83ee831f52443b7410baaea2bf2079cad9031e25d40a580f3021609cc2d283a714922c8c0e18f50831f25d400d8787167655d41c58aeb1e4a2bf2085c787003503ce4d1801b02161e1c0c780f315ba37a450440f381e6) (ReplayFast.packedGroup 6 0x16acab4405380a625d4139835f0652278a1afc011159909ce3c8832913ea4e8c0a186e32005014e1398f2513c63c940c58053081a0ed49d1843f05c220744fa85af13ee178c37183a11dc636ac459918d24f22194a8a8d59048e1c8a029cf2500a509ce792893882a305441398ae9166e2b5c82e8afa84e709cc0a88973274e27c2139c15104570044583415182a209cc1af839313ee48941158a171416417416e8a2287270bec5758391273a2b6c2f1872f03ea453c36b86e1117a2cb43e888191e2e53549c4875d02861a2c56581c707ae077c14580ad059e0b8473a82d08723417457e42fb95de2b7438681c5165a2cf40c385e527e6178c37183911602071c39a82fb16ee22b41fa885f2a4e063459184b701de2ca21c8c5e3071e1c3441a8b01299647b21afc15105b725e416d896685bb1b8c0fa42db92ca41744b44273802209cc16d8a0f143628ac82e89fc85b7108c00890a903822c345708af117c62b32139c011132625f44c4905d134108ae0fa86e3141107d62f18fae838b0e3c883417d80222c320a8c79113e602969d3897480a700444f4401b92d60046029842b002205d40e183a704e6175c7ca886b10da21d40a887d11e8620b40ee8ed5086e041c482401193e6071402983a704e6175c7ca886b10ea1f44416801b03ea3cd421b83f505aa10d40c980a50de2448c57e83af0e7a05ec0088699163d00460088053074e07dc0e081cd03ba0a540568c8482f71c64582401b9f2a21d4416886d00a60e9c0e7822b1e6a10dc1fa801b0e960f2424582db05aa448c575817b1209006e0e7801b085605f47ca8053074e3cd41fa886d1e860044899874507de46bc9d88b2d225e2baa115c1cf1f2a21b47a188650022014c115841d0e960f242458aaf0ab643941c880570cb60b54132845b149908ae1e5831d0022014c00d842b156e08ac0be8aae85af4ec4596417b839e1694432817b0726196c22d41f580222aca0e2c27313e62b6402983a723c63ccc0e2817107ea07040fb4177a01216a4851838a802309cc02985a5074e05dc35a82dd00222bf20bbc1f513e50046008871705ae029413981770de2014c1d3830129e646ac20d83e920e60a4435082bd267a050c7b6817117d50b5e21581f505ae0d7c0a889e286bf0b5c1398f9510da3d0c4348e3b00220b7438b80a500a616941d3835f03861ad40ba91bf207237b45658ed5165a0fd40a188f700b617b48d38acf1c5e3d2c56988b128350d7e16b81f513c50b5e1398f9510ea20b443587d110d240642eb801105ba1c5c052873f00a607d41d391e310c20e6c799814b25820714a0487dd0afa2cb41fa907103ae07042dd86d705aa17b43c28057020e02b446b8503297a04ac50e8a750a2907d600d80530022029416b827302ee0b7421590d106be07d43598193083e1cfc5338f9510d61f4443490190bae1bc49538ee71ea62c7c59681430d7639ec59284cd162507d616a8193083e1cfc53386f11e8a42648968ed903f607d4216876f075e1a8453b91a5066e03d4164800322b50d7e1398f9510ea20b402983a7086d0b5e00882dd04e644b40e08ad9038b3e5443587d10bae3e0402940b396024b0456e40418f8e2c52008c011097e006c0528ae90ea6004402985a5074e1c34020817924363e341fb80b31046209c40588651e860d7c1b1817b0c3243920bbc05302e71b5c37c8f0b16590046052801105ba09cc5758f9510da3d0c432873f00a616940cc842b26363bbc16b817b102243940a186d707ea196c596805727c239ec5338fdd0f82468c7ad8003078e4a5c14182d507210046029819908560f0c05283a705ba1dc439f82730bae3e5479a886b0fa20e7456491e30736052c0b98177081641c40ed81d7103e00440e2879c873b014c1d38f9510ea20b421b82d510da3d0c43285a503324c6c777817b237643940a18ad50dae196c02b90810bda299c4d38289149d0e4e039908c85af014c7ca886d1e86439402b85a510ca05ec32d81790e1a21a440583a7033210ac7d28363272e0b5411190c3078d05ee38683930e51024636b86e11f0e2cb2029c2d7073a0fe41398f9510d61f4402985d7073a0e948c082d70386077400c849710d238ec6e8831d10ea20b440b81e7237a10cc0bd817f01222bf455982a307a10e961ce82d7074a0fe61fc8afc874b125c05283a5041625d4803839d077a0b5c0e182731f2a21d4416886b0fa2175c029918103ba10cc0a180ad1b224ff21d2c39d05ae09cc2ce8afd0d6a0e9452e439d92ea125c1ce83b10316006c2158fb90f29125e56c82d7038625d41ce82731f2a21d4416886b0fa2175ca7f87dd23ca077416a8143015a029459685ab0bda3e841e0856d1cea1d9c891948c87830edc7e3439d84e63e5458882d780a627ca08ac6d50b99014e08a80528227056418190be80a725d402982730bae3e5416b886b0fa20e7408980fd09a2125c2688187053e0e740899407002603f47ca8875105a21ac3e885d707824324693912d07fa070421b81db0712050c26044d1830e0e740898f9510ea20b443587d105ae175c268850d077a4f040a18d111ea60e4c56f450da24629441c9843689a30a7ca0380131f2a21d441690c91a4e0ff421b87dd12dd125e3fa84971ea6050c9e08a6082270e744828f9510ea20b443587d105ae175c0c380b50226)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc8e686a885530a7c7ba85a70bca535475a94510d9a438495e932d25b5036e0088acd0332052c06d816b0e0208aea598cd281b7066414f85e50b4e3dd4115809505521ab40698c83087a14140cc814b053e3dd4356809501a60ffc4cf80db25b50aa60cc814b0456025414f8f750d620aa44cf9109084e0a7c7ba85a70bca4e2494683f8884f066414f899f2212514487092f3235e4b6a1ffccc119a20acc63643f9864e137c21e8c828553169c1e984df1982334462782af05660aa46638c6d094233121cdc99f22110e4614486291a910b7698f8219006606d20ebc6e91b69044696e86250431041e209843e81e70a7c1fc40dba8a20a6205bcb33016e014c1cd878d0722109c079810702222cb406d81d717aa0ffc5be41d796fa0a7c3568b6f12221a442804111853e025406981d71221041e079930716fa244408394b30869041e2d785e70c0614844b88835260e03cc0e18b7d16d224445b9872f0b4202d406f88071bba2bac3db9215241d03ce0798111053e025406981d7012a070c495893105ba02ec08384091d0a1ff457541d7816a31ca088c5af0bce180c2908971260e11c44988c0b016a133406f8aeb2746483c0a1805703ae40740884471a60e11c4482442792ca070c213809509a1141694683268a0706ec64144d1937e11c4468439192ea2b644f993a706520e4457544cf937e1a444d644cd83863e8c22687cf0b6a1cca260c13b256511c637184359f9e047a1fccc8324524734726439b87361e4217dce650d5505f62d385e9271606ec3b0908a816f014c05b817d166d07fe06088ab030a0624249417d82fa27045bf878d03fe1c0459681c302aa1ba417d8e0312664c1c60242fb853e03f405a8cbf18fa4e2c95941ff96fe02543c685af03fe24cc60f811f020e301408f87d9116e1f3c2f186b10a4202544b881e3181a4c6437191410eb507fe04a80b51265041e34884ce816f2cdc05b817d13822924194878d05f502de0be8979274e27da029cab3073a014c21a810703fe2b5c05b878d15b502de05b83f911322b2a1fcc1750386050c0a68b2d012a0fdca6a890d0dae21ec45688b51c763cbc3eb90df234e1dcc9d680d916aa1acc29d8b52816f070c2f180b703b61f6445b94d110f502de0e18f7d0bc61d4c0cc8143029a2cb404a94d50dae21ec45688b51c761f5c92681dd07ea2b2447b83f9016e2b420ffc47100a610d41ce810703fe13040a581e3190e0e8c26644c1966a052c0ba81c3289a4a6c36b87c514ea2212238c053165610d20ffcb2b098207fc3c6947e83ff1e3404a814b08e205d40cc81c30746513494d84cd0dae1f141fa87d1120e2bb49d68bcb1641041e56e8053086a0e7459b8b2b09821e3404a89350746041c0ff8d00820f070c2d28b0f0202041c6f544cd82ea070c7a682e90b6a417a260cb891659125e24b8d10897f02b463f4435886a2cca24bc4391a3d11c60e1844d1f461f3c80b4435873610d2226c4091bc510d63c88b3b12ea10d4226445b876a062c2d7840d070240dc1be444d8e022a621ffc72f0e160ffc2cb86e10286358ca889564886b2ce40298ab31a6e4e8c0a185af241e0ed42f185e50d6202540e183f703b61f6445b887b0dae1fec24f843523be10de206843e886b0b8440e866d1cea4ccc02390a0886717741ff43f98bc617942d38bcb0dae21ec45a87d703b6050c51f9285189e1b34365830f10e220141fc442d82c23a1a205c661115d0fe6238858e87ef3c04aa2405380a60e741d3c78d166507167bc926f0b0e42ac945414f89721132029c053074e053c0e28ad6837f384c0df43d1815a2e8a1e4c4ff27cd0ebe001820d253d07fe21e881d073e34420e2c053074e053c0d1c3a51669053e0a78a09029e0e944fa414f829e2b6c0d18f41038214147a081c10826063479f8f250326053c0cc908b0dae39142d385e315ba21ec45a87d703b6050c51f871307020e1c1d98eae8347053c5bf8ab30bc6068c596814d07fd068e0cc92d5034613fc2f2818d21161b5c9ce81f48347103c5c88d10829f06641d28ab503fe053c7a081c1084e104c79f93b91c42064c76c81fb01ea1d7ca3c8713147d053e0ff88350346052c0cc814f0bca02549dc83d107ed068e0a58bb7038a301c2d283a302f202dc96781a2866b103c9f341c5976e24d491781c5079107fe1d78f41038207fc2138095120d07fe1d78f410382109c59e83af0826063479f819303f63c940cc908b28a2555436b814b0b4a0e8c8d6889d114a1f4440187cb03ae0cd48ee80ad03fe2074aae43af983e0ebc0a7c199165a05ac38092d7029d0ebe0a58199075e0fde92d8aea87a3103c8b8875f19790f2604a8b2c878f2cb40b59196875f4a3c04a85a70bca103c0e791711ef249bc1d783ed197a012c84580570e9a059c019918d231e4a4c941823d05a63fb440e43af9866444c65e43a780a60d7c115c22b00222d7c5f383a58dc6052c349889d0f8a4432115c01121f62c2a029c05307360e9411589f1074e0ed45628413087e0b842df43a7874e48245968ad7038a2ba21d3c1870b5617b49f983a7113e483a1d3cad7166e0e9c9d38afa874f4174574422b80a60e6c11543a580a60e6c4b9439d80222c221cdc0110f1a2c22029c05315650e4e2d5818b16ce15bc38986cf070105465cb906480a70544029878e84e7) (ReplayFast.packedGroup 6 0x4f8223cc14d0c0a216c23c81a0912b05344a24889829a10ca29ec187172901ce18e80730a7903d607a804d1111221614f888490eb21d449c488d8f62232a43ac59310e922265fe8384910b501c0094875829a1c3a438c413105b132484647a988ae535a387d1670ac105fe0c387a882af2cb40c3858082a7071c39a870f1f265054434886b02ae38ec40b882d02a6051c8ce83d7109e025c496817f2075217e8e18e108837106c6c743b187622cb2423c0670511210e7c98827904e21a21d8c1c71ff9044e1d88717083e044c73088429023204484742258e1a0e5c1128362907b297c5cf8b148a2f2e4c5d08517173520b62ed885c9053058c10443fb8dae1b841fd47f58286058c3fa416f8286058c8b5816f16590fee1fd8b2c8f63178c3d88fc0904f46c457542cd82ca16a41664825a0a63a42085c1430dae042c59648239f062cb240fc0eb1e1a162c0fd48139bfe3f02228c5a908a108262f5820883373f04841853500b621b441d8f430335110e2218bf690233d3c5b2480d99162cb2404c735038e217a3dfd4730f7d20160088a288ffb021c02280491c391d1ea5187fc845716bc2f281630e8e08aa401c5af22e91ff64c2838f131d1fd67898b2c8fe716bc8a147eb8be6014a2cac05f0b291f8e6178d0704be33623eec4031a251e8e78b87a28faf17cc3c580528fab38fc93e47bf8f7e4e223e4c70d15d51f168d785cc8f7f0a2413f849d0c9a38e23ded18d0d7d1edea798fe50d66435a3dac70d21291e9e0a681de8d9330c43648d188f47176c8ea47a1987630b41598c208f3b004c61d47978bb61b842cb8fd08f2705d42cf90dc858b139c16247778cfe0af431a8d868893005c22442059a42081466e452397f62fcc600852318111d7e9c581d48eb7360466285591b111d56a1a86a8854f36141538d5e8e7319fc39c8eb88e7f00248e745098a124eca39ec40d052d1ce63a2932c8e6331841278da483671a6406941afa91e31ca023c047035e0ed40d994ae8af715ec6cc8d8d04ce3152365c6cb18651c4e3298eb68dd3000cab646e7853e0a6236dc09d05764712366c39913011b2e63980ff195d1aee01494248d730a7c06646b5a7aa3eca30bd1af0d823b3c71f86168d57086c10c860b1bbd1a4e2e1911c8c33004454a46178ca2146a18ad2e5062918063008c4b1ad9180630082451d4e3562300cc410486316a2f4cd59048a35b2282c7f30a0a232a1bcc3791abd178611b82350c12000c10e45d9846a08dc0048e4e8a5b2c6447f852d163916ee0048005011516d62f5862a83e70a7c14b41eb98320ee40f540fb814607cc07d4105820a32ba1fcc3f90511168e01493588b4300bc01b84f6821b043469144818902185a082c105186515ee2bd8c6104c236922bdc26504c6316a2bcc2af1b6115de66e82af1a4d14ce48285331665157e1f18e9c8a571204295455b8d0a14ee15b8e4a8a6f0aec76942c5824e0b14069452b802e186c29b92652641149e29994048a2b18d416193868a1b18cc89344d18e96536a02ec4d11282017449b450591fa017c47044d180b23bfa24acc6b18ea156463e4471a712137c358439fa7463e3c982439b8c1a184c35442fb8d0e1d420efc5dd1f56216442a87d9116642f40ef41c9a0ca10140e4417d8b5e05f2154d06710f508ae1e985a70bca12520bec1870371014e06d8053016f2b5c3c6835e80a7014c05b80db02fa0bec1cd839f033205ac2f6829f04561d8c3b382a9192e00b426d952d0b990aa61cd8053053e05f405b80db05f60e7c11594990332267c15443ff82ce54b4a33422b81b602dc0cc816b0bda267c029829f08e23c1c016952d045653d43a293df0787004c693422b853e35248a5822b27610e7e3ca829f087a0b9c83b839f099a1d9c7b8439f853e0b9c21e819919923c1c58b84928737014c05b80db02fa0bec0a583c3073e331c0a58b2d09a2334428282af05620a942f78cc10736547a1cfc053016e036c0a5817d05f60e7a1e1c29f0bda0e7c66383ff053e0abc1588cc118da42c473893e0873f1e5421e82e719960e7c52d42fb83320a7c2f4878d24a205ac4cf82fb078611c43d38f06878706640b583c3024e1ac21e1c29f033205ac7ba899f0a1a0a7c96d85e90296066400883a319360f0c14a8f251bde2f9451386d7289914360cc816b053e3dd42f480bb053e4b6c0b5899f00220a548d78e171bde4ec44e68b028a0b0a7c66882af05620a94660951f198a00bc738809d1bde4f7a0bec0b7033205f40b5925082fb014c05b819901b60a7c2f69251133e44240be847129320aa2280c2ad19b911c614f8c8f190653d4115c7452a9505f602980b701b605f40cc814b045610f41d18d1087ff33443b393e1148a42c463682ad198105f60a5819902fa05ac5968471198e0ffc66884d18ece1ba466943ff853e0abc15882a51982547c5a48cc482fb052c0cc829f1eea05f41ff82fb08e2320a266cd272596337217dc5a70bd21d8c3b391cd2712422c09c84d705f511c63c694e087ff53543b383fe884f0094ab743f9804a44d21cdcc451989036e02980b701b61e3a154c7ff245108ae14f8011124602d465e839b18e5036e0cc80db045602540b58b2d029a32f2115c199055205ac5968701029a08aa154c29f03320aa44cf91091eea169c2f2829f19ba31cc159948f1a4e)) (q (ReplayFast.packedGroup 6 0x1b4447680b3082e4b540c683130216287c07585c9039a07ec2c5851f0d862d6495d8cfa8217042c47686d10166105c0c6831301263ddc435859f0f122dcc1e78b5916de071c39a8a78879f4b542eb8b5b16e21d1c0e384b71a1a344c1e7885c82171b4405980931eee21b47a1886b1c0e23b43c48b7d15d63fa47778b6502164aa2112c5d30a0e11945b04093812623cc36880b30f12089444c93950a4a2bac4df92bb0a15089604988f30da202cc20b818d0f1218b440f8899039e3d947c4848b0b0e1a04596816b0e024b5c0aa8225199a2bac66a835b19851a062f586810f7a4a2a44cc09311e602cc3c48aeb137e2e144cc409391e61b4405984170f1218b42eb85f303261c5c896909928563c9497c8f9d11fa1494049889911fe16a452a90a32a0d23fe35985d71cd2163c2c885f710d24064a824899932a22644d74093965a024c70491b28a4b14944d648fd83262a4c97c80e70b923c940c68493255a39a42c785b308ae13dc7b4867927d64ada44fc86d1e86227a47ac1712395024e2eb85f3165a26d4112809291e71b444b2489fa3762b82059c0b307390b6e9608af081670b6c36888b911da23cc0598f7710da3d0c2cf889f258246ec56f42db8da222e447682db11e7073c2078745272a49bc53f8f2907da529c367883914ea4f9c9d993b125ad0b6e36882db11db1b44792897511bf2bf49608ad891573ddc4368f430b3e46ec96093cd1715227e5648f311595223e7bb886b0fa24b044478bd6913316745f04839ab0e29fa404cf7710da3d0c89747c19fe211648d240ed8f8203b2368c30307391a56182907c8763390c93842aba1ca015c82b865b0d2a27b205ec5d70e6a3ddc4358f170eba1f4443488170b3e1c3c0a18efb0dae429c0e383b1069e0bcc1ec82ab017a131626288088d2b420487243b18b3e175c0e3873521a650547bb870f214e1b5c434886b028602d4057834f102e3c5c179875d0d2a0f62183c73521da22f43e888191e2e0a2a181c1770f122ce40bb831d060e0c0c0e791ab0da24a641d88aea8da305dc18181cf23562bac18383b112ea073c8d58aeb11320b8427843b1876225d2181c307063a25d41819299075a2bac1d8cf7710da3d0c455430392ea0ec40bb8417113e0b841058f7710d613c47038aeb1fd21c5c0c983811cc20c0c182817b0da220e4596489f92ea0c1c7bb886d1e86227c57588ab9b42297244fc68f02ed0ec6183897501fa3ddc43587d10bae22aa183c1770762073c8d58aeb088e1d2c20b848b11be23b44828179245a0a3c148829f088e0c1c20b878927ce227c9ca8f651f1249f41c483371c32161c0258ff123b618249ed8b2d05a63ffc35348ed853e105c468940f27ce227cabe895291bf05dc1d88899882e1f521d8c89907620eb418e9299071205dc4ba8aeb02f2167c2eb8f7710d221ac43688170fa23c5c4328f43034e015c482829f15d6105c44f8a9111be2a2c82b92a9042a30f246fc3d12b06125a1d8c975120a0ec457e489982ee105c2eb8899281e247446881c70e6a167c77d8f77214e1c3c36b886910d6050c40b87d11e2e0d3c475875d05e6267447a489982ee237c57584171131237e0bb88df1209217e87c91d6907323b442f8839001d23b637d816506a523ae65587350eba02b45ce43d1838e32ac39a875d07a20f62470c43d1a0120e6708809905911b4630a8f672a521a1433c82ca89e33ddc2cf870d1dde1b5c41c43b182ee105c3ea941d031a237c7bb886b0fa240bc18d86cf0c1a1b449548a1f09e203ac2e285c903f63d8c2c38f9107611f567b287d52459237e1d691fd082e503caab48d395522244545483990da21941cc90570cb620e20bbc5f302ed20262f18808902717544094047877e011a3afc09b0ebd08962ab89b88307060c11247b587321ed2466c97b167d14ae132852a81f7012c07d48c594061ba2378c41f0de1181637a86048b4709b42d148b5a00e4922286c4eb0a1900060008b64916740040b348af863a2a0a456c00d1d4922a62e289cc91472634784486f9c1a4d3a2e9c5d310dd213e6118c248f8f329c6a146f18326356a1c5c21506a600b416441778f1e25d4454884f115a22a47a2841303260eb43788afd120a071c0bb8a5d02f6082c17088a30d3650fc1c541779eee21b47a185d70f8e4774589814d02ee2cb2456c8a9115a213e5758f7710da3d0c48292a516ca44bc4278b12915b3ddc43587d10bae3d14455cab315fa27bc48248a99eee21b47a188650bae22a46b58aeb1156415c8728b65225e196c02b8143165a4dd473d8aa90f8e2fe2455cd6b15d63ddc4368f4310ca3cc46b58aeb05ca13fc57e940f211a415c872889d14ba085496248a99eee21b47a18865063a22a44558aeb20ae43946e98b65225e0e6432d80570dae050c5968d1127c210f421c92991c862aa4548887691570eb42098d11281e510a454cf7710da3d0c43288ab15d63cc427f8afd281e415c87281cf0e8a22a452e865b00ae09941f6843d066e1f8a455c3ad0826503c454c8a114b9149629289b091473ddc43587d1165a1234056869b28d905de378817691430ea468842d7a35e0b5a427c1431cf62cb2145c72f038e0a2c427489f85ca2aca145cee329de0f5c17986d70d160a2c62b489da00a08d40c88fe291332a4442dcd111a3e0d6c677460588b2) (ReplayFast.packedGroup 6 0x457c2e5802b03b24bec42d41d980562baa0c7c029031d06fe3979512831f07ec0778af4811313fc00d90a90382061c76c818d01120efc90b818f037e01dc519801b215207040c381fb031a175c0ed87d110d617ec077950a837f006c0c385d7037a06d42c881431de50226044801b00560eec9d38ad915fa280459d408989fe00ac00d8187031a07ec76c8089008606fc21f8a9103b24284014800e83b3063c07e81d8837f06fc33640898112006c0c3818d031e03f401581bd036a382c2d5866d02da00cc21f8a912142076640e82ec8113006c0c381fb1db206340c780fd00564e9c0ec80430112009c00741d9803600ac0c3843f1522063c2c08b2d1b9a21ac3e885f30f1e42a40e093a70bae06d470581430cda224c0ec86d7016a41cc57588d321421b241619226837f425c95884b2831f006c015818f02164e9c994410b8056006c0c382db0036042c107843d041e0b9400d93a7031e00ac57581bf0625083e2f9801b274e063c0158aeb062622e410780e90cda13fc075c187215206340fd8a910b8a172407380eb05ae21da107c01b0056063c9d38aeb06260c6445c84392152063410785c50511083e8548a91041e21da18cc1871e6e42740da866d18920c3c11a431394da2aa482e8a8a85b70efc03e82e722b213fc16d430f8006002c45942db83f642340198eba85af39d49ed813324d21532144c1870cda41b42d8866d212e4884199871b25661294099420f8b96171496e92b50edd06fe0c7801b036a41dc0158187037a16ac84e866d041e05b400581be841f000c0dfc2352141063e0c78904811306e42d88089000e00a49df418f803613244d44113a4f239d401992b8821713fc07ac0712119020630890f325c900ae00d8187076a104c7a081fb005609cc59680811dfa4e9c03c8aca8103006c01583b502261a3a015c02b0036104c79f818701ea4fcc059402b8036061c20981fb1e7e06341da8f41274e00ac9fa804d01023f1c9f992fe8103175c00d802b0102104c9d383b5031a4fd40c3936903f63d040e08b2d1b9a21ac3e895610286076421f8e4705c202d45564081810223da015c5f300361e3c04080f5030e104c76c81fb1e82310c0af802a81eb02047a0818708263b640fd818d076a03bc07a402b8b920ed40dc9165036a160c2d883852802010c993827101ea0224176930100560d82040c413031a0ed49d38187213a21c49c98a930b7e4da40de81b500660b9ca2a828920460c6200dc01101020f3c00d8f7711da167c44f401b803602064ba808102161e242cf8f7710da3d0c8dd818f15da02049e68974810306fc368810b12ea3ddc0c7886d1e8621943c480810be60b5c5a582db02f2415c89790e50e1a0e6432d8b2d00ae46142d49137041e2dc216bc1bf12ea3ddc0c7886d1e8621944358e070da202042f98fe9165a2bac95d8179254a415c872870d16d2196c02b91850b5244dc5b7820f888220fa0c7cf2502161e244ba818f25824f345eb418f92ea1b440858789010224440c7820f05ae2cb216dd2a516d50b5e2cf8b7d16b22bac86981790e1a4a9495d8b6f230a2da215cd2850bd63d842b9858508ae1e1488a8c770a1e45fa107cf7710da3d0c785912f23dd063e368808112ea042c3c489111eee21ac78b87d110d2205c2eb818f041e0bcc15c8b7d07a22d6215cc43d05c21a3a107c7170326105c878838725321bc20c7cf7710d61f442eb8b5913de2aea085c9751eee21b47a1859f021646ec0c7410b92ea3ddc4368f4310ca0b6c20781cf11721d141f7810b0da2083c16b92d5225e415c6e98b65165a196c36b81430bda3c5453a93e11bde16a431982b92616559216bc10b0da22b22107c97505b6103c0e788b90e8a0fbc0c7880905ad063e575810b831e104c45c81cf0e8a0fb418783ef12ea0f3c0c986d11eee21ac703820f05220c4c1d9817b06be2cb40b58f0b0dae042a189c18f0826073c45c874507de0f3c4ba8f7710d6381c0a5820f05220fb41878fe5032602042eb8861165a17b41af85130e323a4c1d1850520e1083e20981cf0e8a0fbc4ba8745235e4ec4189418f882602044ba83cf1172175c368814b25823ddc436891d08a60ecc21782e1032605ec7a1886506b617b41d1910d240e41c436b865b00ae0a24107820d21c6269c0b3813b20ea063c1c044539eee21b47a1814b1d1e4b04545442f9eee21ac3e8814b085e4b0455f441f8bda18147a58c4f0c2a19b46cb43cf8da22b621afc5ed0d364f4c30a42db92ea1b4446f410b8216355a112c28f14fd06fe04086d111ed042e10781be81c716747ca86d7249e21b2059cefd1659024e0aa906e8103042c04986d10166004404088cd044a052c96091e324be05c47c48b828103024c36880b30c5a00440c9841f0e2e446416d81cf1fca038c075953900363ddc434901906be53f49d884b50d06020441587b717bd0d7e049810b00360d6e7bb886b1c0e0c4e0a58ef116590b6e085809300220b6c112c0930035042e368835f012702cc04988ed02161e2445588f51f11042e36888ed0166105c96a8093031a1e2431685f31eee21a4436901910ca3d0c08581cf1eca3e249ca927d219e122c359858702e2036495483130d020d6c82b83990b72114c291854d044a345c5b1435b9686174c5a24313965a05ac785814d23b632e41ad91ee8217))) (q (q (ReplayFast.packedGroup 6 0x2bf20ecc4150e2e4de46fe89b71c36195c849847482a719845df405d803203bc2f9805d03b2054c4cc8f77207205d4435886d07ea1f447a1811f206200ec1dc843f05c22ac20a9c05d03b217cc00c85d71d6225a42cf8f7702ea21ac86e87d101b2037c08f81531bea2bda0a9cabf29c6207202ec1731172006407e85d722da01740f482fd02a6167c7bb90a702ea21ac05690dd0fa23c5c06c88eb011a1b2a0a9c31d066616743ed815286673f8468f42fd85fa2cbc57542fd838e1f6c3d8895c83d305cc1d684150e2e25d4688916d0b3e1c3c2009415028606742c386d718660e1496f8fd480bb05cc00c916d01de03f42eb81e9039a3ddc43587d11e2e23ac02e8bc283d303bc0e690a7016a277a00cc2fd15fe114c17e8019123a16747c9886d10ca07a41998acb236e2baa199c1730b5617cc19941e98b3a3e4c436886510d238ec0b985df0b5620a41fd83bb02c607a44518f73043a467417283f52719114e0ec82fd82e600642d5859d0bae0bf48318f93080221a44358e3b0fa244ec22985eb126a246420a83b520f24f741c944538b3a3e4c4348e3b227605cc2d585f315d60cce222878e85fb03bc4fa8173003205162d581358b3a100200ccafd16720ccc2ce8f9310d238ec89d886b1e2e1f4440b81c71172130c0b985570e6a32ac200923d21061c3c409801902a61b6409a90df028a431c1ec82f305fa20043d9953f10860ac44709454826b006439a886b1e2e1f444348817038e431c09a83d8866703bc52381db0b3a05cc26180ef22da420c38786d70286114c179834f07720cca229c1c70bae3e5443587d103ba3c5c43488170e6a436c40943138626266a222c18b1bfa1c5c9e18eae885f03bc49f89fb23922832200d4151dba1c3a16bc999111e2d62144d0451eed05ce59685930bae17e44358e070802024c2178789165a164c2eb85f910d6381c0b982d7051110be57e82890126418c1e7c78916750b6e18989c0837f002ca994093965a024c9cf8b2d012644441af409395b2024c59c415595da46e459e409385120b6c0aa81bf20161d2c20883bb15d6024c59685930bae17e4435886d0fa2219408f88410dc242145598143079e29720dfcb3b037e2cb216dcb3910462bf20aacb2d0b26024c0aa8dcd05b611144b28b2d1b9a164c04982db12ee175c59685931b9a21ac703817310da21942178389165a1f2463d442f8bae2cb42c980931b9a0b6c4358e0702e61f4408f845310da2194370842f12f2104421f881d210a259a229cb2d0b26024c6e682db12b111165968593012605546e682db12ee2cb42c980931b9a0b6c7c189688627175c83191b9130d0b6e4368f4310d61f444348e3b038605340ba90df232612320aac15501de278c59685930bae17e44358e0702e60c4c2eb8b2d0b2603bc2fc886b1c0e3fa449c4155965a03bc16d89e6816717bc5f84093965a024c059815515b102ce59691870165050606280bf02824f6a1add3af159102ce04980b306b510be6e6886b1c0e164c9d78aed1fd2259a049c09312090f3e9bd85b682e70c0420683ad201a3d248fc902881270f3c0498b2d0b260a246e6886910da38ec4328173085e07a4575870d14ba2cec1cb878918f62ce20f4c1c303d110be04983cf02e62cb41448dcd10da21942c9842f07120ee493d89c112a62bac3c490850dc226fa217c093079e05cc21782e715d613c44ba442f82e62cb46e6886d1e862194575870d225e27044a98789072e31ec4df4173965a37344358e070b26175c2f9840d075a317c217841b0f1e27040b99042885f0eb4180869f2051106e1d6841a87a329244a187892166291a1e7c093079e0a220f4d511281e050c1fa9105097e07a21e7c3cf165a164c9d78aea862703bc18943cf8ee217cc20683ad18be1e3c821817312e90d862f9931c86332bac8dc893285af2bac8dc8b3a82df49e435d81b481270b5c3c48b2d012605bc0ec81c306322d7456543199dfa2d6a0b7c2d70f120b5c049831903b223ec5968dcd10da21942c9816f15fe2bac3708841210a050ca888a8a86330b5c3c48b2d012637344358e0713323fa45eb409385ae1e24596831901263e0c5be435b81de278a18cc2d7165a0c641ad8dcd10d238ec89d8aeb0f1205bc7c1893086b703bc46e835b0f122bac38680ef0be6291c3fa8c2b2a220e5c890416f8be610546fe8eb1281e0b941dd8b2d02de06d431b8ec721e646a21afc0ef13e90d6e07784150eea503c199c66f23b10c663c48b2d20f62cb47c18976862722544a28a170732497a16dc2db20f6251216dc0ef10e9054e1fa84152072054c4c742d795fa0a248318b3a851303bc4f941e1888a15720edc0ef0e6d076607789e6839b03bc49c41cb8bae371a0a3c14727ad03be00d839c8113006ca5c402ba08e0b4a00dc1db011200ac00d828903b20784596818722be17149f987890b56105c0fd81cd03964e9c2f9827301de003c1c483bf15ea013c2c787090e2a0ccc16b956b17ad0b5e29084b1201d07868278aea83b3076c00d93a716b2006c0c38089082e07ec8af85cb00560eec0ec853d0b0a1e140f083bb10b50a260ed801b0112105c0ec82890587413c1074289a74e20b45ac41db8036061c044841703f6076c1dd807922be17240e585c500562eac9b981d8841f351459641db8112006c0c3841703f6) (ReplayFast.packedGroup 6 0xa0c1df929907660e2400f8283077e4a641d9838924d60cbc2ce8318865f1b8c4bb4319a4d63e4c436886522f6259a00fc0ef003e167c07785d70bf221b4432801f0296478c92f857f1e06285a00fc01f12890a0e1df929905060c6436b832181de175c90e8938863310e4106cc190bda1d1417083bf25320ee41d9820c85fb4a34740928a850710e460c85ed0e8a1e2417083bf25320ee41d9838905fa08366f78a6705064b0c10642838bda37bc3a29203251a16a41418cc928d20ffc30880270c5248fa141c74514ce17b46f793e1234655640018007062e184411e8e3905050bf636b859d1f2621b4432951905e746b44bc42d7a15e0492166ce7524f250942b680071d523f0a15ac2b508b200c40ec42b5819e00ac31981d8843f16ac73a87fb0ae23f0c0b0821f1b81079694485ab0ff615bc73a8035224a0b240f282ca855717cc2d5878f051b062c38b8eaf1bf908e68ad8e66841b4a2410689a72a5a44920b2c019117210440b282e1087d081e6ab8ad882cb006445c874b082203fc0b985f3040e51bc40e828d19920ffc019802702ca08e44ba4165a9e639dc85093ab1ee20592146c81d0e9610440cd82ab244642840a2828c85571c5ca798857056a4634a2881450d7e0cac8508377264e506c15542b5865e0a3485083771d5e4c9c2d482abaaca0952146ce75056a4a242b942718e82293a103c019117210449f341659866259402c88f6828b0ad472a4105934a058c2d58f8706a60d3c2e1821502ca19046f840ff828a0eec0b981630b56006410388b9082203fc082828d055609c415cc85b15d50aae1dd8d52851b10449c6410582e6041436b8aeb0b3a3f044368865210a2972082c353020a0d3a103c145003222e4146881d1f8221b4432859d02e6058c208874b134a0eec1038b9f210a2c4c36b8641059a37c2146c145003217cc1dd946e840f05cc07f8aea833719b48c58609040d05164ba859f03360ee41c48145017a070c00c85d71d7e3c8c0f483f510da21947a1828d14ba016421e83b90e96488c15588f8851b175c0f4859f01de1e9402c8318833705140e1828d033622344ac419b8386175c75f8f2307ea21ac21f87d11e2e0bb415c805704ea066c0a1835315661b5c3ac81dd0566337215ccc3320260674688428d92ea051405e8239838600642f9946f103a0b8411c859f0032175c2f9878f1e461d2c911886d10ca0ea40f48ced00b2094c82c88f884730fd475f41e589d6456a0a2c0bd038600640a281e50712175c11c805703d225d2125cd3319e609346824239803202f40f283b9047204d43a5922311c233bc619824b129108e62eb8f230f2621ac06c87d10386175c0ee843d1eb1081e8c58e8d08a107a62cf81750f9a3c8a0f2c0bd038600640f2814587ea10440a241e5a81e006405e88b90e9652749118173051a0b9410381e514ba428478e85bb04724e1a0f2c2e50e96488c0b981e900ae04a40348075001e38bc9b685eb03c907a60b981e91e3a216c4a641e9857207a452642b987521b22103c2e50e96488c0b9866d231616a430586fb0c5e18ac2da9289053214ec756936d0c8e081c02b84a703cb07942928d22840f0c74103428d803217cca3742398c160a6494483b107d107962eb859f1e4621b47a181e483d3175c791886b1af2294476b8a5883cb05d40d383a921ca29420ecc2c905a60a44353419b8b3e05d47b58f2282cb0cf40f28570828b3afc09ad2e712f1041619e91f681bf3d24148828f06023be406f834b069a05940ae86fb1cc5037e7a4828f042a085c4589360817b00640b988b9045e106a057ceb10f1e4084170841a80332ce405e80af00323f0443587d1195621a439a8813098a03bc51a40bd81de279c057c0bd015e48f456c40bd815e02f406f8b58817b05cc05e85ab00322f1445c84450396247205ec0af03860b5a057c0af017a2bf2057c0af20f205ca07fc1630b5626dc0c583bb0e2e10546fe8e1b0d2a3b4411c8d4b105e0d4c37d81d8815f2bf405780bd8fb62baa057cafd12ea0eb405e405d927624f482e894680832bac82e8a488033006457f801900ba070c0208acb051202bc06fcc1115d502be02080af003201740b985eb082a25a41da8bb3072502be00c8aff003202bc7f58bd8815f00640208aca8033006402e804115b6121c02080af01be05cc2f585d7076a10541c9814323ce3d4a06fc041003222ea057c01901be017200cc173028a48f402081730032017479e80ff015e45b42eb8105104e3dea082c7db168102be0b985eb0c5a17cc07e916d0e6a070c2eb84152a522b3c7bd85350b3621a4435886d1bee17f43878401282a205c3e8883b02861b5c6558573015a02bc2208455026a0ecc21e808d11c20ae408241358b0e187c20a945506420bcc5dd865307b2185414686750d8e1fdc3cf84670cba121207fd23d16fd017607789e701de27d402e814502e50176020801902e617ac077916d247a27fc0cd893a808301745eb80ef00ba05cc0208a4720f204d206fd063183d010602e8aff00ba00640b9835f00824a140a181e914fa4fe42ce8f9501b2037c882886d1bea03fc7a18ba121ca26ca0f4c5f31d6216747ca910510da02d47a18ab5103a47744bb4041808204d64138f94808317cc2eb8eb11f2a21ac3e889ef156a2074020897680bb05cc02e85ab026a)) (q (ReplayFast.packedGroup 6 0x1e241e293a70f1a4caa025c01f00964e9c1e2404b803e04d407c9005002a114ca54804f00961e2421c878d078a06442d5821f0b1e06de2188876826b10e400a87450f12007c1c483c50f1a06dc1f48ecb0d9e079409a41b7803e00543a281c507da0f140db85ab2912074414881f10b561d1435086a50ece3e8433981ad036205847bf93cf1be107c600f80150f120f143c6874507da16aca448b3b043e07447e1907305a61b5c37a86ef250618546f88d6108e601540d881f123e62b5a0f8c3890b3a46b45a688a4838b007c20d83c5002a1d1412081b7043e07143b38fa128d206c484b8876838b17b42d582d30ede42bc2318eab250a06fc85241b7802a1e343c48191871204d65968173241207c2052d1ff15d5005600a81c51ef20644937840f0f164e9c792801f0712029440e83c5026a02549ed908d165a085416985dd0d1606dc52f944b1fe506de4aa83d912ad04d600a80a5274e007c4a48a5f103a04d45968f7902e20e247cf4135a74e0714792801f081e0f147bc8587039e1ac4940835f036e04d2052c43d167200549d38f25003e103c1e2889d0802029209ac5e5078d02960e280151ef202940b88389026a17942284135814a007c0e28015274e103c8b88f25113a3de42c38191078a04d40b881cf07120f1c228cf9f165902960528014878f0d7c7338544826b25c441a92d32a9e0fa419c8458802b071400f80150f1604d404a83c714be0e2422b43c7812a2cb41c483c712aa0eec1da944b220e29ba1e3c09508a20eb41da83c71295114604a8b2d0be60e243d282b50776036a09ac135038a00543c58095165a0e2422883ad08ae11940a685dd0e1652cc7f7446597022e2452544579e0a2cb2228c1c5002a025459681350f160e242288b3d13ea4ce474b4451a48e11448f58a1888a305d47cf4135838a1e2c2f98135075a036a09ac01f038a005404a813512720eec0748701140a19bc3368d3c826b071400a878b012a2cb409a8451077625da228c389245e441c56d4135838a00543c58095165a11441dd813488a307141728095003e0f1438080e90b5e19b4228956521f9114637591951b3a36cc0d89489049a099462842ff9656293a00ac015038a1e2c1d687ea856b255c8818954840727cc9758c88836f137c17f401588720052078c0f11b7e1e02042c9c51d2e252200ac43d08a20eec18e81c5003e0a7c3c581b706720d0c7e183e9051e021422b846510ee1e9461a8d0319be33c400a82030fce1fb415a4465846e08d474586551b5a014470e44578cda20d46df8742810b0d0c1dd81c5003e1b7c01388350b5a021416b8dac836f07143c5801f036e048215acc3526aa34b435e86c11ce63c6428241b788ae071422883bb003e06dc11b8235200a3a2c32a80511c3a2cb415a833707d20aec3c08904856b08dc11a80511d16195470e90f300061824802934f056a1e04788883508be083215ac8cb029a076465b41b788ae0714228801f08b206dc2d394d507a60d7c19d82b5051e0fa20dbc01f038a114422b84590f160eec1c48b2d036e0d148a491a8836f30f443b946505a602b44828465036e1c2c2cb8729114a1f2c49c814d23b906de4a38a4b036e2862232cc89026a25da22cc8350bce19b443b8345066e085410b94d50b8e0fa422f82bd057613da22bc1c508a20eec00f86df13a220d42d6845906be115a22cc01f08a20eec0e2878b0dbe048459689d1106a497422c834522924bac24a4459a65e274a22bc5e505ad114e07c80f0844b00341124451838a111e3c584458be6036a20dc237046a184400583168803423410a89d287b31c2c39786e10eae31ea1e8cdcb13c907160e2878e87271e943d643779fd6278a199c33316590d7e1a18345066e3f0c2b742cd8a9a148c1254257804e0ffa10fc5ab059a087a120c009000a368a0e2c1c5088e3c9400f93a7078a0cdc20881cf0e96122c21e824113a62a82120c0ef0389083667081d98fc6096412b8c38838b07640e281d9165a007c10683b504820cce0b9830994d6413c53d424188221d2c00f81d9041a0ed4911843d0e020c248c5862f02e62dd46858ce9048233e218cc17314b5071659683ad07761dc457581c507a22902184c701296634f4a018d0a841b05ac3808b2d296642dc65f41d988221d2c00f820d274e111c916828f1e4a0f14a4e830906760ce419b81d908223de493e8f650b0e06442b887c125a50766916829105ca4e547bc8f650d7e161c0c886091ec24f6c0ec420d841a0eb41da83191286290452393cd14110c6600f820d075a0ed418c833303472de40d189ba866725d49848ad886330ed41d6838906323b844a9431994d625441d28aa2841b2bac10683bb15b22ce46088b328507250c0bc8a4111ba275c92c8f76841b27cc00f83c5038b2ce407f8b32803f0a0c3c6820d003e071420789f0838b0a0c00f8c190bda1d1410689f1039e0fb41df83b9038a3062141c01f07720a0c3c580da85070c6400f81a32531083621c82830f1a0a0c3c4801f25320ecc1c483190296083436b832fa412514a18cc01f077e25ca141c439003e0ee406d801f077e4a6460c82830bca25cc5958b348507007c1df929907660e2414186d70f1625cc0a5817516563b0c3868bae85071d2c1df9299077230641c482fd0b22169c141847b18350a0e54f89bc803f) (q (ReplayFast.packedGroup 6 0x219409087930cde1c8a090c9430aea437208dd19f05221b5c1c482d3018a0ffc07c811b0b3e3ddc073886d00ae21947a18575034d046e0738f9510da21940a0806915c6164417940f9848219b4746864b1d3622c474940f1965a05cc07889ba81db012c0428f25009e0b9400a801f0d4a00e4064852905a50216076800b009e00543a28789003e0e241e286f906762cb493f87a5010903c67e689f081db002c00f83c5009e0d1402582e513a64cbc9a780e78fc60764616826519c9002e00a801f0016039c1da83bb0f1a10e410f833281cf10e400580150096007c074866d0f1a0ed41dd93a7009e0b943a287890ea60a7c99287a505221da43b382d3018a032424783330b561bbc37a953d214a15b40d694891be2185423980550b1e039408d864f0a4636e46de8c671b6e12046dd400b887200543c683b507761e2400f800b043e0642005c04f002a012c17287670ed20ed43c680e907761e2400f82d30192039c99d8235200a3a2c20d800b01da1062073c66d076a0eec43b953d0321013e21c804e819f146c28e846f1d9d013e00a804b05ca1d143c4801f0f1a033c79283ad076a039c527804f0bda0bf42d48def0cda03c41b383e9057a480a078c74514ce17b46f780f105fa161c2c285830ff20e1c18680f9025604cc94e86590d3503e60628167148903c617e85a904ae03c2073c0cf0ff20ed41d6804b1e4a0054172878d0e8a299c00f80e706da0d9c1b78fc307d20fb46f78291057e0af40e886a12682185475782331be201d42d980f924060b3207cc02701e355642b9407580ea04ac099854126c5039e06783b5075a005402582e50e8a299c00f80e70bda0bf46f785850b0e16a41c3866d061a03c40b3803304ae21da078c9a7024215ca073c0cf076a0eb4025801505ca1e341c48b2d02d605cc4dd814d197232ec1268fb515ad033e02582e5002a1d1453380f1293a033c0e7939524fa0fbc1f693b301ce0cdc2e693db0ed60b4a067c0150e8a03c41dd804b05ca1e343c4801f019e17b47ee81972a1e03e41c94197948a0afc19c83e881f300540788745019e3f7402582e514ce007c0cb80f907d1065e2f68337067239ec2b9866d0243556443b40cf802a1d14078949d0776012c172878d14ce1e2400f8319019e3f0c1f48def057e0af4a87835102d236b40138197026621dc3369097290d033e18c8b2d066e0ce44e98237265e4d3c11a8609019d03c600a804b05ca1e343c4801f078a03a4028819081db171c9c840518e8a299c2f687fb1f4237bc2868035806a03b2025c43d002a1e3421c801500a2012c1dd8789003e03c41818a5a81e30eb409040518872012c028833b002a1be436b83ad07761d143c483ed039e2cb41c4817312e6053419789f080a310e402580150e8a01440e783ed066e0eb400f889d13a5014600a87450482299c02583ad07761e2400f80f11fba07142e383e9057a0afc1a88fe7036e08dc99d932f269e40140288655260615440ec94790a46338a0dbd1990b5211b43398203295206dc0474203a332080c3c0849f0946451c28d820d8a6614b2101c8f9120624248ff88d6838b17b419c83371cf615cc522919921ce03b2078cb2d009600543a28a6701e237bc7e18339066e0b4c0158031235103c600a804b0e8a090453383ad003e1a8407883e915e60cdc0e240f1802a1a8402583bb0e8a52741208a67075a007c15e81c502d236b401380f102e6240a0e2cb2d13a64cbc9a78235019f1184106404b887a012a027cb2d02e627545358b8912a1012e06786d700960ed420680150e8a1e2400f83890f1a1da43b3919f009e293c0e28a5b10fa175c1b2857f0e1607c68f18956838b3c945278355038a0fb41e58eb31292296ca8c89c4809f033c00f80150ece467c148878900963c943c683b50ed21b5c3a2840d04820e24101804f27de07c437a86ef0c2a1c641af836d06ce4bf499886570b8e154428f8eaf1d26158c04685231a6a34cc6588d051a5e14ac61b435f86be52dc93c80290f023d2c336855504960f1e297890286bf0b4c8cc85a9215d07c6596817303e22c7482589728407033c00f80150ece467c148878900963c943b4878d081a0ed43a281350dea1bbc30a820306ce445c97e86570466171c1f6851f1d0e032c22742038dde467c14886f50c2a1c643a2824106be0fb41c381d10b0e22c4950820286bf1bbc8cf82910e8a0c341f28bb90d82080caa09279083d080e16991990196059c94241c587ca07141ff802d115107c66488a06838b171c8f98e75296e13da067c0150e8a299c02583b5081a007c3c68f25038a4fbc9c08167019e0c642f682fd0b5215cc8d18dee819f012c79281c527de007c00a874514ce103412080cf29f2114c026878d03e217b407c8dee83e3012c1da8f2507122cb40b98203137507160258f25002a1e343a28a67081a09041da801f038a0c642f682fd0b5237bc04681e50f0236fc52241e591ce231c471951911a9071600a804b0f1a0ed43fc840d003e07947e183e91bde071415e94910d360db49a08657240607c4749808d059b55940ec8ce483e305cc5bc41e5802a1e3402583b5081a007c1b381c50bda04d20e2c74514ce37bc07c83ef0b9204d417e85830b5219b42aa851b059904d60b98b3281f30af44e9404b887a012a027d5410055012e00f804b002a) (ReplayFast.packedGroup 6 0x302c4038930805300a44298a5e8053512c00a401f82861b0433680ad042e0cf415d8e150cb21c2400a88531671005659e85db0dc2427c7d5866f10b2070c9bf400b803e00a460c8095077e4a641dc83b300160e2400a803b01de01d201dc07500764b04020893d20c61e244c84041a5821e24920805c807701043c4803a808349ac217403b932e24fc2ce8312805300a43c6801f005200ec020804f012a2cb47cb8aa6809f1e3404a8b2d07121e2c0ed81b70776071201dc01f00520254596804100761e34027814d075a0eec17283890f1601e47cb80a515d605e4601859517ed02962a480c9025e04cc021808b042a40144e94079812a388441a85c1014a2bac7cb8079180502962a584a922e501e67cb81c7183e302c39d8150809f0eb41dd83890f16482c61589be8083007c0148095165a00ec3c683ad0776002c1c4899915d6053491b8bd680771f5c014c04114b6010401d801f00520294027807900a60eb490482e5071203ac4dd8aeb02f210147d49065117e203c1b184ff1aa2085484640eb808200ec59b404f87760ed427f804e814b010401d80a51482002c5e88c1d1fea25ca052c04100760eec0294079814a010600f803b005203f40858041001601e47ca88691c763cbc545812103220eb407589db20ca2722075c5d720c2521203cc3b5077606642eb859d00f203ac4e389db20ba2722075c5d720c2046c9208a7080f303b454791b91395010600f803b008203f4085800b071201e41d68141035a2dfc5248f39138101e603c8aeb0bae2244524936b138101e62eb8bd9255e21a471d8a2120562baa020c0fd0216002c1c483bb076a03a403c8aeb01d6010450440eba3fe03e203cc59d02a601e45ec93af144101e65c680f11419013e074866d05ca03d4075403b8f1200a6005801914b600a40058019003e0b941c4803b07760eb457d8973166e2ba469f804e8077002c014801900a500a60058019003e0b9403c8aa300764aa400280c502960854014414b882e0634544862d02964be47ce8193098d052e5358a7b078a499c107403b80760d541d6814b074a29aa03cc01f00f2069c1d6800b05ca4aa410a80c505921e644e941a78016006403c83ad15f60e2424b81a383b22ba203cc00b0032306c0058079076a00640d140798016006400f8389034e0f1407481e9003e002c20b818703f60e240f8807905ea47d410741f185862d5a0f4cb87168e2e3c371840a834f002c00c81a715f5076620189f0834f3c6c56b40298e92559a00fc0290f1a00a40ec801f00160e240d381e9075a1f0c24b41e98052069c3f541db8fd60eec1d6894c83b30ee422341c592ae101415a41b7a4ce06dc2028a70836f499c537870314e1069e3c5802882ef252c1da8a62829705dc1d983bf1315016600c8a5a8053002c014805902960ecc1dc9299034e01d496080ef2a3228320d3c14b25320ee402c80290712498403a414b80b200a400f814b03220eb4575419180161e2402980ef03224b04640419194ca54644e5414b80b20664014801f00160e241aa83c502962a840bc80ef02e6175c2cf85f524be17e40a188691cf638ec542913b139d052e47288e701de4dac46a4059803e01641dc83bb12a50166005802900b20ecc94c83bf00ea03bc0a5893d0b3a1e2416d414b81de25a4a8b92410f12251a02cc00b003e00a402c814b02ef25441da8a7a829703b4077811b0f120ed4090c95720c624da08dc9c920c61e2454040ed94e60ed44a740598052007c005805900eb1e24029405994a603bc536951724821e244ed4029803e002c00c802907722a82014c01900b201d41d9929900520e945d74029829606640148811183500a60148bd280eb00645358a8910422a8a02cc059003226ea02cc019077e296a00fc0150f1a01d41d683bb002a002c1c487890236064402c80ed0242169400f8ae882430eb409040ed925e03bc83188dc80b303b45e8805901de175c0f48a2081db03b40bb891a83230eec4cc89bb01de418c4a1411b802a01d43c483bb071227044998059183a03bc2eb81e9149102960058afa80eb00543c680750236029403a800b0322069c02981ad8bae41840ed41a780a62dfc0cbd2c1138106465e88141933228849848b58814b01d400a800b0f1a0ed4052811b81de014a052c0a50236014c090d51715d5046e5248aeb01f349045bf40a597b228840528bd081e303c438587290b3a014a078c89b114a3e8c7ab8d4681db246c490891523fe236a03ac7890029007e00f906480d3085400285a70bca3ffc16b404f880a41940bc8fa9009e364a00ac069002a01d41d6844480eb01a40058074810b4894580407595fa2bac1c48497080a2cea034c78b0029017ea6a8b2c809f22fc126958a8053265c1d28b56803f31c445f401596660064005c389003e02141d680150f1a00a40058789009e1b5c5278a5b009716747ca886d10ca46b42ba81f08053013c00a83890f12012c36b800b010a3c941d680ed01e21bd42f6840d05ca1d1400f8767233e046c03494b72a8200a49508075025604cc2c880d90a1225cc9d881c117e6290402f8dea80d3046c8cf82910dae0e2416980c507fe03e44b989f102ea039c02b814100d22b8c2c881a70f56229c8d68c1c82371b5c1c485d7023652dcaa08029254201d409581330b22036429085f710da))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc08580150416020406d85a705c201a4087903301ea1ac441a87bf084252b402290f881eb082c005834b277e4a1409e94ad0841036e2d380f481030054085820b00de00ec170800b0102036c9fb883526f603e400a820b05c2002c82a943328424b9208dc3271eaa355a087c5e50b4e046c00282d681b74fdc3348629287d01be01d80db0216005410582e10016043c03785a70bca01a421090150c9219343fe827e80df005410582e1001604849ba806f07f243e49b3946c8243082c9bd8dad10bd043e00a820b05c216b40878069106a046e2f2854504720492087c01500f7082c170800b021e4dd403d93f702271824879886726c9043e105800b05c21e2c9bd8dad23ae19942d6849900f6219c0b4952b026e163a015d4590055042e223803a81b7002c01d801505c21e2c2f985af010a036c10589a50f72475c041800f051e0b2c1648a8728b2515c9fb408580d640f201dc03b002a0b84042410586a604ec1a640f980064a1a07ac1631145032e2f48c5a814b0fdc40640a18b560a32020c1a315f500560058041014a207421b8015087e0fd4209841500322524078924d0fca230c0508aab21de2a32050c00b05fe29840508a528083010405280cb00162074395843e81970054052881d0082002c21f878b01960fd420788af14a2298452f914f209222fc9cb89c681970fd40058955129a255c2f1914f117a23043e888191e2e3bd48158937081e253c82e828b129502960058015114225d2042c00b28dd016659b840913e10106020804981de2cca020cb3915d60054599800b02ca0a0a00ac041103a021400a800b087e105402c85f32746297c0768a528083021402093a30286002c00a80cb082610540248b2d01ea3ef44fa85af014903d6065841507ea4e8c0a18aff009f214c5804049810a002c02088030b5e062c0248a9d0876013a065d3a3028616bc2f9878b175a2bf407689f5014b071c59e870b282222f43e8890722523f6c593897116410216052800b019620743c5843f07ea17cc042801509fe03c64e589d913b6178c18380da81db1fd406d40cb80162bac1cb8d10814b021400a80cb224200645448aa30bc6207400580ed07ea105c0528aa481db14f49c685ab06122cb2065c085002a002c00c80cb175e284c5c380ed07ea105c5d880530e06055a076c187170e063429e85910b562cb4789876d02862d1c0da818f277d032e00a8019010a002c06584ff13e1032e1cb870d00322bec0658187215207ec0768b2d18562cd2076c18704e5032e00c89f0810b005400581e3010a207406580eb80324542042c04100160054575878b072e078c21487dd03c610a40428d12819710fc3c58428814b0c1c02940a18bc60c1a020c015007700645994015801600542d5803b031641e477b8fc7086e45d4146881d0f1e17940248113153a428201dc041002a002c0508041002a16ac005878f00925224027843b00764282027c5e50b56013c3a0816f1421028640e946f088a013e2d58163045601a494284ac8093179435885ab212e19b4253849d0c56354c37f856a8083005400584110e960124911843f103a00ec850819b0cda056c0b0921280770514082821e805316d48c540158016005462f843700521e3c401845b27460c34609402998be53cc6fe93271cee4e0c0da4015805200ec00a8b2d0016013c020881d00160284052807915da0e5ca3840a588122baa050cb2315d60e5c55e890880f3440c02bc39715d5013e596843f07ea104402781c314c2297c7be8a50809f070c0278aeb1efa2ce2027c1c30b2e2cf43708aef210a46246e4403b965a002c01d881d008210ec57583971a26102459d4041801610443a5878b2446024c42d8ae880774e9c21f946f07ea104441a85af12e2165c59d81c3007601040a180a502e24c1200ac01500534e9c4f9401f8e963a1c1f74015803e002c00a82c11e2208d401480ad165a012440e800b0876074c12082250e5a013c0e1844d15d5013e59e8079028638b4850404988221d2c12040299b7e49740da401f802a0b0415b881d0016032c00f88350b5e10ec33684ad07d204ec5438189037a4cbc850401f8f1e005416082b7103a002c208874b24460fbc0e88a8700da028200ac00b087e10441fa8b2d274e00547888235003e29244fa8597220600a402789d6803f007c00a8b2d0092002c7888235274e525421f83f500ae03ac0da81431b7e214c6f9866d1892297a075c8871be6497202bc00b087e0fd405680570286214c31185dd03862bb40c0913103d9015e005843f1e2208d49d3949507ea02b40da930500ae05c405281c30c4607b43f087bb154e241c0878ca9049232b2052c1c30e161cbc6f24079838617747028faa8093002c21f84111675007e00593a7087e104400f804900ba1cbc1fa8b2d219a01d63d188bc8093002c21f8411002a007c2f883f5165a01d40a181b5110e00942d881b91ac21d341ef91b501b62cb42cb8bc1009101d6429859700922cd202ec1731485013e128826319d501262e8815480531c2c37087212199007e0498b36802b032c005843f08220fd40568b2d274e51bc41a85af0cda12b40a18029002a06f462481890469005605688350b5e25c406584ad028600a433693ff037e4ccc95980490e82007c0e08df90e120054020c8530b2e27d401dcbf715d6) (ReplayFast.packedGroup 6 0x1ea05dc00b0076013c3a98019010e0ecc1b0841500f60164556407b80f618b4a948753017601140e580ae817718b40dd807b0be602ec31681bb2a5217ac71782fd1c7a35d43d4844a817723c42aa905b015d01167af918d28a235d402286be815f277455c8b2b12c1021e027803b0016293403d808702224c7c79d85a91586257a043c04f001629341b0862d007601ec043843d011a16a40dd800b18e6238408089df0f26258a046c66d011a039a043c00b082a0dfa03dc8c9279a23ba027c5f30ea6013c037c0af0031014600582ec809f0d8420a85f30ea6006402783b300a201bc27c826928dd01be00590b1076617cc00c862d037651bc6908c7304d23a547fb80bb19de34944198c3280a3013c1d9875306c21054316952900a216442b0886b0fa20164504811f122101667b885650655014600581bb19ba06bc63986850566447c69385eb0d59013e1b084150c5a54a4005804f11c2014466e90b11a82044495a92dd1e7615cc2d48d271a4a17ac1a34051855a0abc6398d2701a613ac2768d7525a215ca027c753003217cc00582ed28dd009e005802706ee278201dc753003210341da818b007605ec2d583612a2a37f201dc753055500e646c8382804f070c556828912b1005602c8ae88017013c3c68b33001600541728039020e27cc01d8027010d00ee1e7804e8073013c013801505ca002c21f878901de10a2013c1730016009c20680df00762b62013c05102e6013c37c8a750bda002c85d81430072009c8f289391eee21b47a18b6513c9014601d8051007216741ad89e280a3013c3c4802702e617b401d800b16fe1be453a90bb02863e544368f4312f22d945774039802a002c19a4027809e0054172800b087e03a40b985ed200e16ac02892430ece1bbc01c8027241a056c71580bf001d00ee01d807b018603bc0e692c113cd00ee01d801505ca01ba061d51900f625d201dcf9510da3d0c01d807b01de030c1e88938818747fca8c8966817f074c14783f0807700ec03d804f0f12065c077899b2a32289201dc04f02e601ec3c480ef0016030c2f68f9510d61f4405f803b028645ac52440c394ea02fe36b80ab864254644e0407b809e05cc2f680ef063a0054172800b0b5610fc3c480e90156030c03d80c5006a1fec3b380be818b16ac00a800b0dba483203dc5ab018a48340ad807a81870054005878905ca10fc2d585ed01921a9405fc2d301024f0c214407b817e22ca01cc01500160b9421f80c9007201ec167942701f64842055c0ab002a002c1728437009e03a418e951100fa0ebc06180510b56056c23192431d0e3ec445980a307e1030e00a95110286002c1728437075e01f418e8b2d270605b48eb81d102760fc415d81330a424302055c01500160b9421b88af087d01ee06486a514ea05bc16940798d9a2d1a027c01500160f2406d80c3002a0b94005810b0be6025421f8b2d07ea01e4206804f01ea01ec07280ab12ee3e2c52340f5802a0b9400580f480f701ec078c70310a605344cc407b80f6255c7cb8a8e80f701ec4bc404f802a0b94005810b087e01e42068095165a17742cb83f501b617cc07493072746050c0278a47183e2f5ca0888bd1c0e15742218c02809f050c076804e81572a340788ff512a901ee7cb8f8b144901e605580150216025459682e5001610fc1fa80db018601ec03c89f514be3e2c4bb40e59496270c7c58aaa80f32cb4072807910a605344a9407b802a0b940058095041601cc03d811327ee43d4433937a81cb2cb409280e514910496a258a8112ae043e1cc8ff281cb2cb47c58978815700540858095165a0b94005843f0186036c2148015001616bc92180950d46132498380e905ca10fc1fa89a51d0e003c9ed828f05920b3c10b942128ae1a9c70a867d067a02ac98280d901ca05c4a8089f5038607b43ef87e110ca212c41e851681eb082c07a944926fa4d9ca1092e3019230fa085c78f01b7036c3c58b3281b71e2c005801505ca51bc00c40c38fae1e3c061801505ca002c20a843e8187030c06d8019168e54ec50340db8186006406d955f00162ba41c78d9f05ea2bf206dc01900162ba41c78dab0dc62cd2061c01500160b94a37402b80560f1a040c5ab1cea4a84a1287fa80d31e2459d808713e5009e950928305a5005600a83a70036009a022c539029d009e4f98015074e00540228069120a009c0408087a0c62bf2040c0451675009e01381c317dd009e59d870b00161034013859d14ea1b5c7ca886d10ca05cc39280df07422b62034c0150f1a01145758b3323fe2cea022c789002900ae293802a8077269c6ab402b97e614c4600402780164ba200ac03b0056002c00a82e1008a042c10580270b4e043c03486b1106a40cc89a80870f7d009e022810b00160054170843f010200ac01d820b004d00ae005801505c200ec022810b04164e8c0c585af024a058c0af8159242e021406d8281001e43d401580c3069a51b418292210d39049600589a5081a0c047a4900d266e50b2090c40f087d03e60498b7a810f021c0ca94ac81eb082c170800b06a60414971886723220e2c714946c804f009ca24937d26ce50846d6883521f251ca013c353069a219c1ba837306e2009c84840db801610fc0c585af06f60dc41a6944926fa2b04a104081808a0054170806f801610da022c00b0076)) (q (ReplayFast.packedGroup 6 0x13e45a86090bda3e843fd815b03623dfc43b8a4d009e13ac39c9566809f320c24980de806b1c643088609031616ac80385ed006a013c6f78fa10ff6056c43c858f21463b442398f7f07062a1c1db949f05a5013e01385ab03161c642c78473006a183c02782d3059602740078ef725e1013e2d5818b0e32163c2398ed12442184480385ed01020edc1c1828700fa013c028815b10f22a1c3a2910080a3062c2d587190b1e11cc85180270bda15b490684d9150e04fc955404f8b56062c76883b70e320e0c0bd80350c22183c80382cf07b6397c14e40358d4a009c0c585ab0bda00d415f87670ff6428ca6640358ece1a940c585ab0bda3e843fd90a30069012e2d5818b12fe4ecc38c90a30b1e17349068473014e3f5a022c60f05a20a74a798794804f17b40c593f28037040400d802700d100a62f692291a9203043b3876309b604545224027804e002c2f9840d0052012c3c4902129e61d2c55a8045076a0ecc21e808d00a203a4027839b25262cb407c816b0175014698f8219256a3cec0178050809f10f400580e90d5a414c74885eb01ce095c0374045809653cc00580270f122ad48108029081a17cc02c82e70126455c02285870b52515404386ad00f642c40278537298a2b6c1d189be8127012c3c4809280b3012c3c480930016009c025878920421034050808d00b2390c355804e80b3002c55a8d1100560ea44c2404b8052012c1d9840d05ce10fa025c40d1172002c0258059075a317c7968f49201a478405f90430dee394410e40598096103445c800b25ba4ad46f786ab2511012e45c804b075a0c041a5834d02861b5c37c88931659012e005804b1576012c02c843d076a002c1c480ab149a1b5c901836713a5012e0258172817747cc1b4836b06ce080405d849119c1012e02c843d076a22e4206804b01f502ee1008cd919ca093466b404b8e8a002c02580e90ece044433f905080970e2401588e119ba0ab47ca804b10d60cc4966405982e6036c45c8745081a002c02c8a4d0176033455640abaaf621b443280aa80b322e420685ed01b61d14014800b00b2293c68881110b520bf43b38b99235e4cb49d8860f07ca12bc746837d1b063b2437982670f410446336810baaca349202cc5ed1ee21d9c191832b00b21334186928302cd03ee2f683e92452352418687671d3e291206dc17311721034014818b0e8a002c2d585ed25ee490c74387c507dd0146647812b26de27b442782b11a4d00ae1008cdc80531034013800b00561e24810810b00a20ecc04980fb01b609a427c802881b7024c0058ab51a22036c56d40fb876610da028c02b0216009c3c4800b156a40840468051087a03ec680402b881a00ac1d683011e92002c8068ba7087e1b5c729834b0286224c596822f05d902f68d48b2c811b03bc53789d92a322552015c173081a009c00585f3021602f455a808d076610fc556802b1cd609a427c402b956a01647b88767156a1d142f682fd06560ffc016832b0ad208fc2ab802b08ee0812015d4d70aaa00ac691408d801655ec436886502e617b43a28a4d110602ec55d80cd01561b5c17e843d0b520232055c59d235a02aa066ccdb06563dc412b8c3104be091468c8a3719d902f6085840d001622e405e838907660bb400581730bda220c3a281110b2216a407785f30bae17e443688650bda02340f280b518e63bb406692d1006215cc36b91ad009629c2088c5ed0e8a044417e87670a0502f60b988b91ade17b43a2840d0be6042c005843f00a2044c2c385a928aa13e40bd8269017a2e640d986990e7215540158ca0822717b43a28e6b05fa1d9c0dd84cc81b73dc41958cdd133e159c18f91091a1e036c0d7410b82e604042f6800b0e8a10341da8ef70b56062c9f9810b010a3a1c00783ef05264cb2085c3b500a31034028843e8203009c59c40fb85b224c2013c0270ea6024a01dc0bf07625152014d0b10052170c01d404f87d24a24186804e81eb17ac063884881d315dc47040e5816a529206fcc831d82352206dc3e7017b0f943e240278036009c3a980bc818b4b24a9a95288187222c6a440bf9c860d22057d2ed1d3a4bba043c30d081a05ec173800b0bd6021c03d90b1009f181c02740878c5201bc4cf9499108d01be33c8754809f4a8c9184045881a0b9c005806f0f1e18b4a79807b216200a401dcfc30c0e15c431283fe804f013c01382e707661d4c21b8018805342c464c40278016011401385a90cda2b0c69240278ea6006420680870076002c0228027087a293405d806f005202bc05f8d268053002c088862d0e2e10342f5802901ce095c70d8e37250a022a05fd3b7157649ac4b140bb8742256a043c00b008a29340058d1107422aea03dd1831a9101be35685eb0736414c94991cd251a4a2c30a8e1303a219fc1f9404580761d4c00c840d0baa002c2f9804511c21e3c316806f0b2216a42b0866d10d634943e8866f03860774158934b218a349a037c11119ba0ab41578c731a4e1ab41cd84ed25260bf2022c03b0ea6006420685d500160d84a7980450b2213e42b0871310d6004c3e88f170eba16f40ee80ad035e4ad41e14045801604443a98d1119ba01bc02286ad1732349c76992ca80df19b4692956504ba0cb43828952809f1d4c2f9806f010e0ecc1b0804f082a00ec3a9800b003202ec21f826909f2) (q (ReplayFast.packedGroup 6 0xc943ff82a680b308fc0058fdf1d223b1c028cda500a2357a020c02b023a01fc0948123047e002c55980410f1619b402c86f3270e182435e8ec71a7236bc69d8cb319ea038463c40599a4e010411f807f0f1a4c1c0058ab3068e2ce2025c173099501060058ab30056048c266823f0056002c9c386091d8e18e47218ff7178e048c3058047087601c4846811d00fe0194094804100961e3c2f8911e8097002c8d78789019e148c691404180162acc64f80410f12012c9448dee8097012c64340418f1e016400f804b0081015e76390a0808f048c8b0402b847e002c015866d00fe011c06f93d90a8e04ca023c00b015e015c1dd823f00563cec5598c83013a528414c402b815e015c1dd823f00161aac02b83bb047e002c559802b0176039c03f8047019255941008d7f1a8503266af85791b3100ae0578057077608fc0058ab325da00ac43b936f025500ae11f807f0056559205dc0af00ae0ed40058ebd013a02ec03280711f663a1c06483e7115902ee11f800b10ee4dbc09884e71fbe5422057c23f00ae002c55980bb076a02ba05dc00b156608fc02b83bb017648a404680db01bf3a449ec866d08d613ac2738c9281b708fc02b83bb001602ec55987c71afe4bba02bc00b1566036c11f82dd0992087431a83c301be036c11f800b05ba132410e86350c162acc14c809d00ae531206fc0db047e002c16e843f081a006c599878d27462bf43fa8b3881b710fc11f800b1566036c0468c83013a0a64305860f0cd61d0411b840d0185036e11f800b01b6414c3569307104a1d04a35823681b71dac3b38763087e002c06d803509920d3474c843f047e002c55992291ac23edc336874106e202be99780ae81b71d9c21f800b15660c741938d57215a38ac914924503fe1302066c1df166903260d886b48187002c0618ab2817f0c7402940b9863a111a05bc6270046097423e92730c3902ae2f592930ae5028693e85cd03de375a049d3e3178902361658fac806b02dc0058035011a1d1404980ab077e028405c80bba56a0864017806a8173006c0058ab31a9210e41f78ecb02e63a1c2ef92448143002c559800304323524914876b0ece0284a8140af846a543c2f0804d2a06352427381308157002c5598035012602e40468745016e006c04080af015502e603f807d263e559433692ee815f021c11a40ab836a002c559807b05ba3524914876b0ece4bd4050c4eb0ff605ca049c08d0e8a00d405b843b07de074c0e8843d1f6602040da842d02e5020603280810369023605b808d00360b540778acb238e2ea2046c08d0b5600d405b85ed00162acc735922925063524077876300522d42046c173016d00d605b800b235e50c401a806500e202340498294811b002ca1891af1d0e023201ac035016e02840b990a5087a2cc40da40a1801602dca1891af0127029c046d3b102e500d600580b70036021c3558ab3006a02340498c832a3a04aa049c00b0036176435581991d3a02743c493a70532182c307866b10ee29c40bb91ff138d02360058ab3016e006c04386ab235e01fc032866d2aca4bb4057809d2402508c3a282990bde03d4a55403580162acc05b801b010e1764355843f006a01fc3368270806b06d401a808d0ffe4804234408da35e320c74e809d07c20a64762860f221d00d63058299257e02742f685ab239a00d4079408780160efc173951100fa020403d91d7281a370a040c009061d01ee14394f704fd01be26180b90d221ab40698ca480d7323c1678ab28027004c6938cfd07fa3402034c4bb1cca13ba02ccdfd0f1d01461218d70809f0e34935404b8032401c0b94045a3a61ed482b81430446196c9f481a480730a946c28d890e3a35ea01ac5ed0dea18ac22a863c804f009c025804505e200d2013c04b008a1c643088027031616ac80383b500a2013c9078039095901461da85ab03161c647688384809f38ac256404b8e3218440c59007076e08c40bd8383009638ac7e3404b8316401c30883b70e3208c41c1804b009e01ac01383c110f214443ca404f876e16ac8ba404b806a0edc02582751005012e01386090b56062c4bf8045009601bc38c8e1d08e60edc118838302f61844803804f00a221e40be8787084901461db8719031608c41c1817b1dee0f6c54382d0809f153c358404b808a0bbc01a4045806a1c643088027031616ac803804505c60b9c1db823102f64c446a7838310f242b42258794808b01143c6801b1665011680385ed010200d42d58027008a3e84906804b0ece0164239804f00a2303c0078ef705d651ec1684059a60e4de43ca404b82464092022c15b200e17b404087190c12009c0c585ab00d201bc02593070192163c02c86510ad227ac022404b804e182403790070bda020438c818b0b5611743fd87610096163c168847327b501be2f687670d4a11743fd406985d600d202cd0e90edd014606084bd181d013e094901e806b1c64308860f004e062c2d59007006a22d40278ed1070a0e0c85192210b1e35dc239805107b63972028c5ab0bda48a46a4850d0ff615b43b2815b1f09013e0c585ab1da200d445a80511036009c01a83b70b56062c85192210e32163c239804f0ec2014401380350b56062c38c858f08e622d430785ed013e003c77b829b1f5901460138035076e16ac0c590a324421c642c784730ece) (ReplayFast.packedGroup 6 0x3012032c02b1209015e27f8b330016015c57583cb283a2cec1e681c880af002c559802b03261cd41e585e3120a27bc3ec8885262d01262e5809b25a206a40da4011802201244f940118022015c4f980650f1642245de4065961217cc0058ab3004e1e349d38bd7123a014c05a83bb02fe05f4596814303bd015e2f9801100ae289c0058ab3004e1e343c588dd088e291c524806f01da28d49d183fb05522baa02bc0570f162c2202bc5f300a6061c2f9805717ca1e341dd8c1f01da4c1202bc05706522c2202bc0570e76071c1e585af15d6101483288bd117e20647038865101e0f5c1ea82f905ee21443c89007165a177442e80970cee019430c83bd084614f2032c5dd0b2e060c5cf908520b22f6c372865f106a42e40a381e117b9015e2d787530f220eec27f853c80a309ec13c826b0772306414f90b11a4a30cc2ab8d21089220c43f6887319dd007698a88e8800f002c559807b000e39b431c92dd0df2249c9a29351063a1e343b38065298a015c00e82b119a20144631401d80162acca628e4308562ea46c58cc71b2a31541ab819d003a20c441b81f9102a35a41d58a150af500766cd9525003a366423b866c80af01ec0038767001618e49a88ab300ca53143c692dd268a39b464a8c6d184e01460ce826100ae0142032c0070ece002c31c9351268a4b7437c89271cda01ec559843b2a5e394c1be8039836a30cc65e8d1119de216c0ce824f1299001e0058e43000e18d410e803300e9001e0059073000e4d44304860b0c1a00e421d80650e8a02cc62283ee80cb002c5598f9b078500e60058ab3000e4d4430586090c1a01947cd935300f601cc6da80391b4e1c746d8406580162acc3a280b3188a0f0a003c00700d61e343c4807b0016390c21f807500660874305862f1c920a6439e80a301520194346935d081e1af49818551265608341254007a0e6001c0058e43087601d419e925500162acc9ae952e800f002c55992b525b2001ca1d952e800f002c10c8007000a086c306860b256a41cc3a2807f062e10349c7407f8e8a002c9ad407d98524f4424a82a3198a15646c0407b8016350472192c700eb4f8405e40739b6a07f46c640718e8a17bc3b784f71cae171a032c00d004e04ac0b490090b75016620683ad1e9247e48064057a00e0c62028c951003603bc4a689370f1247fc4ab404d80162acc022cd2719ba0abc68040358f1e00ae01582e7008a2aa401a8bf9012a2cb40138975029a19b442887530dc20ea43308db3199e1c1c6d24045812a2cb40138975029a10cc4284035812a009c710878d01722cb456c803512ea05342198b38806b012c4e08c1f23c20142015c78d167200d404a8b2d0056009c22383ad009500ae04a803500562cb201ac095165a009c21f878d07ea00d4026805700961cbc0228aea80af10fc1fa878d004e2a9c4df8f8b09fe291a026c43f07ea1e34013804c806b17cc029843f07ea1e3404a8b2d004e00d4026c107081a0134078897715fe322c4fa404d809a2704028cf9717b101364e18863149500d604a8b2d006a009c3c6804b93822bac8e08c1e806b0254596843f07ea1e340138aeb006a1cbc022c075229d00d64df814d0b320e6401a82e9117e291c877812117ad00d60bc880f1e8621941cc8044804f009c1df807d2a22050c173800b009610fc01a805700a2021c2648059278a1e2c3bf8b2d00ca0134056801901990136099812b00d6151c829957f009a38c2032c6ad0be22d44035405980fa10a43f9878e80a300d401383bf05ce014202bce9d275204aa025c057006b012c01a90070f1a04d202bc027077e01f4173800b1566015c2d793071a9e10fc04292110d5a021c0398185001e21142a185ff0c420f0a02bc027077e0b9ca3740519a9e51aa025c31d0096021c013404b804e0efc173843f063a01f4a88800b00f62acc3ba823122ae103495f804b052a0e42025c00b1cda0c7464694991566075c596404186463dc4231832a804f009c52e402b87121e5a013c027047e002c02084c9077600ac43793570c0100ae02083bb004e0144015804b18b6097c66d404b80560144013826704ba30b2015c051005610ec0138041077606d45da823f00160cf4025837d00ae099c1288c47189a0d5c575405786fa35b41298c5d18b20d74575405180820eec01380510e6235c2028c02b0876009c02083bb036a2ed411f800b04aa012e19e8c650bc10106015843d0096009c11f800b15660b740208379040201446d2825b18c10146005823f05ba015cab2404b8056009c21e81b500ca2ed421d800b047e4b64040805903fe124c260818507023edc11a866d0096014202cc02b004e10f404081b5005a002c11f92d915660354a23809d0b56483c11a80590196014475380df0f3901960059307012a511a02bc027036a4e1444b85471c1e3dc456c4041847e19b43ba8bd52942425c015800b1d2a009c559843d087606d46e0804125b63ab48d78297053204b487581d31f860fb42a384d128621e3a020c02b087a002c74a8f5d0ece3dc401a4027805610f4015823f0016010428a8065004e3f7c02b40278056048c094807f008201940138515047e4c1c26590a100364cba02cc05904ba091a02cd0411a85009e28a802700b1019603f823f0cd9009e28a823f194642840058ab3265e3b1c82985ef004e)))) (q (q (ReplayFast.packedGroup 6 0x341be819c801b019400681f30c26183c069831b067e03146ea878e80e32cb4005843b0db60344038818502d6036427b85ef1f8614fc8d44071801601ac21d821100e20cf49718dad1d0e0332038c43b001601ac895821304222cb40ab86db04ea034472980711cfe023c052853f07ce173426e91a8814b10ec005815f0339023e00580d10b8a13dc22f853901ee0672038c43b001601ac895821102ae1b6c13a80d11ca610f43c485ef02da4e641f28e87022205441a7860f00e2387ca95819d0936023a04bc00b0d0a025c2f7816d0221025e005843b0db639bc0538005014a025c0ab806b04ea394c21e8e7f02d21b0435e853900ea117c895869326be06d40ce4169801a001413a843b087a1df41f68169036a0cf495f41698c0e2cb40b481a30c7646a20d1c00b04ea10ec03a912b033b10ec21e82d510b61b2c0cc88ce82af002c21d86db00d609d413b8e53087a06742e285ef0bd639fc279863b006e036422f81a302ae02948d582b88347170c0d184b10b121e1400041a38b0a558a0cec0d109ea19fc73f87630221066e68d8cf70336067412180af19cd0626005878d03110686267839515d5066e0cd8d1a833b346c67b824f1875066e67b82511a710666ac48164832f2e640054023a8b654ba008c02304ba004204fd45b0d7213b404d809f0ec604ba0cac635006601ca0c9c5e50323034406980d700c9063e0ad8628831320d4a3141878cfe06020c2c12b000a548a089c113030702fc266402b8f1600aa08dc105023500ee305803a80bb017440241418282002a0b2c8e11a21058e0b1816482f31b4c0bc414f829e002a0c0c6e70015016e914805a82ff08a443f417d867a03220bdcd57064e05ac09d929082f30f9c17d417781a239bcaa1411ba1ee046c188832682cf34042808c7282bf028c06680948293005c008412581a2173208fc279024903fe20e815e81c71b4c3a840b189c6134a02fce650c66017a044c0d909ed014631a8056809f18d40b3404b809600ac02780070f1d013e02584ff05ce002c028843e80971e542f9804a8077183c25d910e8023186c23e863f110100061ce803b0bae006c575800b009e070c0c0801123fe270479190390f2621a4435886d10161f444328f4322d607740a480b108060002008c04f00222b641ce803b02e6006c575900701fe47fc60f404f873a00ec04489f280230e7401d808900362bac02780112392250a027c177073a00ec0b9801b15d6002c02780e302f2307c4e080270b5624cc08f81cb0fa2301443592850ef22fe20bcc04f0386175c0058fa320921f3c4df8733004e24c2071c39d0076006c575817723fe0e7401d817300362bac02789c101c63e820bbc39d0076050c8f2839d0076006c5758143169e0224008894280930a7c0244171853e4b1a038c29f00e105be14f8f9a82db0a7ca184167853e3a22062c29f0189059614f888282c70a7c1d8400b80162aca0b0c29f1071057e14f87d482b70a7c8294159853e06a20abc29f0c2d055614f86aa82a70a7c3744151853e1ce20a7c29f0e79053614f935082970a7c3af4147853e17620a2c29f0735050614f81ea827b0a7c8844137853e157a099c29f037504be14f8f0e82570a7c3ff4129853e2d42092c29f263d048614f88c4823b0a7c9684115853e4712089c29f1919044614f932c820f0a7c9c54101853e22b207dc29f283903e614f8e4081eb0a7c7ae40f3853e3a72078c29f1ae903be14f915c81db0a7c7fd40e1853e1a5a06fc29f15f1036e14f941281b30a7c85840d5853e4132069c29f2a69034614f91ae819f0a7c87040cd853e4812065c29f1cb1032614f9498817f0a7c75c40bb853e034205ac29f27bd02be14f934681530a7c9ae40a5853e4b2204bc29f1c7d025614f93a881270a7c7364091853e3b12043c29f1c85020614f8e1680f70a7c6e24075853e0882039c29f043901be14f821880d70a7c1764065853e0a5202fc29f0d5d016e1648ab280af0a7c354404b873a00ee599885100162acc05f8ad9166600ac3a980570076012c48e8bd900de2f1400885e7012210d2025c5af00162acc3a9802b18be2bac025806f0022070c08f818120921f3c6028e3b12e2469c606404b98be2bac9d3800b156600ac49988dd0e5e3c9c45e8f17246621ec1fd892a807701940058ab30bc61d4c015804b00b627cc0e1811f086a41243e787d915d638ec79788b7219653bc1fa803b0126266486f943d0ee603643768bc880770eb436b800b0e4e0c0480691e100be409c1a6862f0076394c2d1857b1c65017e2068f4880b7012c015897500162acc05a8c7301a620d42138c3300b62efc44491711ef22cb48be85871ffd012e015800b15661d4c03780b5138230145ec85e700be2924207874f039e45c40fb8c730b0e012c8be92831659017e015800b15661d4c0378c05016a078c0ba811f0f9e1f4c71d8f4321be036498c8df517f21e9c818924b165a2aa41178aea80af002c5598753166600ac02b805f00d601bc59d800b156602d40e385e31e8e250c51a89ef0fd21f4c36b883b1e863e5c2d28b2d1ebe53549c48a2d0286110402d81a120fe15f438e848880d700ac4688933014a237202fc057017e2b64599802b00d624cc46e84070ea607d407687030dae017a035c00b15661d4c01580b500de00447a387e907f6) (ReplayFast.packedGroup 6 0x518c2738d5d09d6033c33d815b003e03c408e801301aa0f4c942856d0f1e376c2c1858522c61e1421c8b3319fe0fe400e40138006002c02d876728c613ac00f8da901a9001e001800b000e065c02d801f004610fc014811d0b961dfc3b1803129260f7c1a680128063007c732812f14761d8c751402986a6004a00cc1970046002c001805b003e1e34a3184e7109a13ac9c4810723220062003c00b032e000c02d801f0046041c00383bb00521d8c08e8a45002100a6011800300b6001c1dd800b02a60ee484d83ad032e516c27381070872007c0ad823b1d2221dc00886b1148a3f9c3c78e2f01d5004602d91910021008e001805b032e002c011801f0031008e003803108720d34001805b005a002c0cb802300520f7c1ee8ea28053009c001805b005a00c421c88670016065c0118007005600a40a28eb125c900c6001805b005a001c015800b032e10fca0783ad06720fa400f802301821b54751876302b603ac06f92ef1a02039c12c824d267e335a011c01f28c61d8c0944007800e2b6200fc76b09da518a00cc05b148a004602d800b165a39f49e8875b05423382003c00300160c740094005863a0c9c7508d5680070004001802b05ce001c21d843d00161e240088005294214ec07a84cc800b3494005800501e6060a002c78905ce009c005874b00321334095930d28c6002400280a700ae022c058812c80331d2c0688123024e04642ad8d230a3a0064a7985850b1a16240a38041096201542919565293a124a008c003000e002c0088127035d00463c4800305ce001c16a800b003e00c401184c3032e056c27586b71d223494691816519ba34a40088d208063001c036401f800e002c0d7800b087a10ec003800305ce04640908789173250e40ad94c71bea031c2498e9101e2007c08d81050215008ea1c8b98800700c40118007087610f4005945b02a612e401b809d0ab603cc29d808102b24514305860f000652540bb914d09ca162c2c4806b0b9a0f941c094b10cd20a12001c0f3001a49f42728002806f000401880230016516c25c8037058a13b427580390a36531c2c180f10efa04cc08e80bc8073008c005945b09d610ec3c48153020e001c21e8099292a04f407f8063007202f201bc00b000e2e62018c023000e10ec21e800b000200c45cc800b087a10ec003802300021e240768031006e516c0ad82c509da13ac35b80590f0a172c31680df063a130c6918d211a22337405b8d2480b3516c2c6877b1d4607ec0a5403782a6041ca2d83e9003e00b45cc815b0d6e45dc2c28711189e4d9a018c00b28b61e2404e855b0a76128409e80190c1600c42c28c4f165a4d9493b91a8804700dc011878d0016016433f80cf087a001c3c594630bce02e4032834d15b1016601180590b5e00dc005878d02b60624a318971028a1e2c21e843b000e01ac038871b233602140c7823d050a01dc0078475175a03dc2f994e703a6014c2c781ab114501c600585af28c6179c0ad818b2a2a0df40d780658cfe05e40884059806e008c005878d000e10f402c806500da19fc0678ba702f62b62036c1af001501960038037001602fc0d74059806e002c011878d0312063c0358007087a0194142873f00b101960ad823d0012016609581ae804700dc005806b000e10ec21e805900462ccc00d807100ae056c0a2806d01060192038cb330046016401b87671ebe05ca032cbb5047a0a1406d866728be1e3a02bc00b035e19fc0958057019e00143198f5f165a219c8d440238016001c01181ae80c703c406780d528a250ac7f393be8047016401b843d001619fc98680630ed613a42f580f5019e2cb40328d252352050c596802308fa01c40b98bf480e32104370892518fa040c65a4065806e016403184e31a45018e01b800b017e00cc2e780370cfe002c068803301de154c09580a700b22ee409a4059806e002ca3187630ed6001c023c00b035e034406b812a806f002c00384cc80331e148bb80d2801b034407d94a701020282001c0d1012a028c11680651bae000c2c5851925a5001e003800b001a0f0a003c019000e09a413a827705ce08fc00580371a4a31cc6198cef098620cc01e8d2110e6137c3f88d230f5e120c08440378c6a00bc04f40338f120002011cd150e3a34c200cc00704ee0b9c006843d003251043b3876b0ec6008c0198037254602f2011c00b28c243fc0314019800e0b9c00680230015001e006843b000e002c035802b004e003416a83c30a2a06540cc8972800f001c005817300324a240b183e8807347c42b9400d801600e417380a902aa016421e8027000e00349618e531a22011c1738a5c808f06840cd4039801a53b463980e50015003600580d11ca600343c6802b106a179c73f806b0db602242d084f70426117c0c9822f00e1003600580d11ca610ec00682e7010e1c7c3bb80a902aa13dc34980590b8a4d7c02382e7087610f401c400d80161b6c00685eb0112023c0c8408981a20614044408f801601ac1178e5300e310ec21e82b880cb375ca538ff0801b002c21d806b087a025c0328071001a06346eb94a7039e3c947f8821102c101c613a81b5176a024c8bb878f0bde05b40a8876e80cb025c005843b00d609d421e81f301a6019407d80a7001a2ed401d9562801b002c21d86db00d609d4729843d00e20194089809525c6)) (q (ReplayFast.packedGroup 5 0x2cb40a9802b004e019c00c801d03aa0f7400f817312e612343e78e3b13e205d400a81e6803f2cb40058789009e1e142c285890e1212ac0b989b512e6007c0ba848d0f9e1f4c7a1885508f2067c3708bf4803f01740878a12803b4aa40254019827e0c0454981d48027002400580010c6a00c2004c033003a002c0008019010e001c2748013067a0cdc0018051028a056c33d8039027e0f74766831b03aa3ac41b8800900560e7c0c4911b1c6100760008013066e000c21f40198026000419e800b000e001400c800300162cb473f807c803317ac9384013800e00040058005019655c406480d90006004c0c2800a800b024c367833f0ece53ec06c80aa8003000c00580050002016ca75867f0ece033a000c0050d9e000c00580190ece007421f92010002105c2078ecd0052040200ec76706764a5200cc0030099004625d860b0b9a00ec2f586fc801b48040224005805a001c00285eb0082000c005800d000219fc00c8011087e011c1ed86d301f100662758166802317ac2b9813b06723a7c0b3400d800e17ac0058011003e0032008c0070bd6016c5228ea106722e92002c041003200b4001800b003a004421f8005240200046b284130092014c185919106a500460168007003a136c276800b0022008c0004011887200b4003801d09b613b4020800300160634008802380463af41f385cc80a705cc03c4049881e104c18a4047887e0f6c0a78314808300b4003804109da0072020c0030016010402d804707ce034a023c02d008e01060169201000e139c2758041000201a49d3915f1d461d8c0714041804e000c00585c50b9204fc011800100b601241da83bb1755008e2e585c50045006601680070006002c3c5878d0bce006442684e700b605e4058802387ca03e200cc78b0be6014c011810506a600b43c6800b028a001c001843f08e23b3497181870031008e1d6801d005a1e340058145000e179c015878b09ce041c301831b0b0e3de40118018805b002c0748003011a01041f283e729d602740058055005a04f4048802710ce17ac092405586a6081a020c003018500e626b805e806f05ac04e80910bd600b4a96862d024900a633d8750804705e451e401b805e006a00ec0030039007e005840f017d00760b3800a8037002c03a83b900e5004e03e8b2c800f002c01994628003065c00386310ece000c005805b28c6056c01880130002376c25780d48003000c02d8197000e1d9c009802b0016518c3188031013613ac067867b02b6007c0788b330002006ca2880d5003a1e142c2856d0daa0d041f4401d800610e42088cff27ee03aa009c0030016016c0cb80070ece) (q (ReplayFast.packedGroup 4 0x10fc0c080090c1e184c3438689016600448c8813909aa04c404a8411006900462f5815d07c64b82007c00b013a0454013802b005e0d0ca96807b016a3a8401b807f0f1d003600280010006002c0228c45005e00340a0801b010e01bc0b88209017900360058005000202740018045005e10fc0c0860b00ea00341a783db01e50036005800500060114000809d087e060434486870c26311400885c5026d00260058187030201ec022400780020014001800b001a000400280030016480400384390036047c19b860b0c7605bc2e38fc3188a038427740078016027421f81810c160534136823f015e1a1401280750ce210ac6928d111a5233bc27f8007195e0b7c6be803f09fa191406e871d01fa1fbc6918d2b01761384049833f1a4232f468780210f35001e08b8043261d0006002800300160f0c003800109d6139c2618d0129a633746918d0f1a420b1c71a823f087e34440048c3304fa09b46928cef0c3611f4321835902fe198a004c23f1a46043400b847f001233bc01e8359044e0182004c47f002e08fc1378d250c3605241f587831a5213ec36240058006002ca3e800b000600140b38e7f00161dac0a840059a4e34041588c728003004c09f8001001200bc04d800f0016172c0e08007000a05f42768a4509ce13ac90f82c7015a) (ReplayFast.packedGroup 1 0x73a000c680800500024804003800500020274001800b008a00bc6228115004e00740068093001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33383 : (runProg 6 (evenMask 217) (s33383,get4 s33383 0) p33383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h78 h80 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4405 u23 23) u56 56) u87 87) u120 120)
  have u81 := (R (R (R (R Z4406 u23 23) u56 56) u87 87) u120 120)
  have u33 := (R (R (R (R Z4407 u23 23) u56 56) u87 87) u120 120)
  have u97 := (R (R (R (R Z4408 u23 23) u56 56) u87 87) u120 120)
  have u14 := (R (R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87) u120 120)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s33383 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3560,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z894,Z5239,Z894,Z894⟩,⟨Z1582,(R (R Z5828 u56 56) u120 120),Z1582,Z1582⟩,(R u128 Z2478 128)⟩,⟨⟨Z186,Z3794,Z186,Z186⟩,⟨Z1037,Z5362,Z1037,Z1037⟩,⟨Z1853,Z6934,Z1853,Z1853⟩,(R u113 Z2718 113)⟩,⟨⟨Z356,(R (R Z4820 u23 23) u87 87),Z356,Z356⟩,⟨Z1281,(R (R Z5541 u23 23) u87 87),Z1281,Z1281⟩,⟨(R Z2017 u47 47),(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u43 Z531 43),Z4986,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1409,Z5652,Z1409,Z1409⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7598 u30 30) u94 94),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u81 81),(R (R Z5264 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1619 u87 87),(R (R Z6715 u16 16) u80 80),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1096,(R (R Z5408 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1877,(R (R Z7003 u30 30) u94 94),Z1877,Z1877⟩,Z2778⟩,⟨⟨Z389,Z4858,Z389,Z389⟩,⟨Z1310,(R (R Z5564 u23 23) u87 87),Z1310,Z1310⟩,⟨Z2049,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z2049,Z2049⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z587 u16 16),Z5020,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1428 60),Z5691,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7697 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z990,(R (R Z5303 u56 56) u120 120),Z990,Z990⟩,⟨Z1731,(R (R Z6784 u30 30) u94 94),Z1731,Z1731⟩,(R u49 Z2578 49)⟩,⟨⟨Z277,Z3885,Z277,Z277⟩,⟨Z1133,Z5473,Z1133,Z1133⟩,⟨(R Z1939 u97 97),(R (R Z7193 u30 30) u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R Z455 u105 105),Z4928,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1343,Z5589,Z1343,Z1343⟩,⟨Z2082,Z7401,Z2082,Z2082⟩,(R u109 Z3137 109)⟩,⟨⟨Z618,(R (R Z5053 u56 56) u120 120),Z618,Z618⟩,⟨(R Z1461 u124 124),Z5726,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2315 109),Z3418⟩⟩,⟨⟨⟨Z164,Z3733,Z164,Z164⟩,⟨Z1006,(R (R Z5339 u23 23) u87 87),Z1006,Z1006⟩,⟨(R Z1782 u97 97),(R (R Z6851 u30 30) u94 94),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z323 u23 23),(R (R Z4785 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1238,(R (R Z5522 u23 23) u87 87),Z1238,Z1238⟩,⟨Z1982,(R (R Z7300 u16 16) u80 80),Z1982,Z1982⟩,(R u60 Z2958 60)⟩,⟨⟨Z500,Z4958,Z500,Z500⟩,⟨Z1384,Z5617,Z1384,Z1384⟩,⟨(R Z2179 u41 41),(R (R Z7457 u30 30) u94 94),(R Z2179 u41 41),(R Z2179 u41 41)⟩,(R u128 Z3185 128)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5221,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1506,Z5777,Z1506,Z1506⟩,(R u45 (R u14 Z2338 14) 45),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z908 u17 17),(R (R Z5243 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1591,(R (R Z5843 u56 56) u120 120),Z1591,Z1591⟩,(R u113 Z2506 113)⟩,⟨⟨Z190,Z3811,Z190,Z190⟩,⟨Z1041,Z5368,Z1041,Z1041⟩,⟨Z1861,Z6954,Z1861,Z1861⟩,(R u113 Z2726 113)⟩,⟨⟨Z366,(R (R Z4825 u23 23) u87 87),Z366,Z366⟩,⟨Z1287,(R (R (R (R Z5547 u23 23) u56 56) u87 87) u120 120),Z1287,Z1287⟩,⟨Z2026,(R (R Z7340 u16 16) u80 80),Z2026,Z2026⟩,Z2999⟩,⟨⟨(R u107 Z547 107),Z4992,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1413,(R (R Z5659 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R (R Z7603 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z5275,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R Z1624 u87 87),Z6726,(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,(R (R Z5414 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1884,(R (R Z7054 u16 16) u80 80),Z1884,Z1884⟩,(R Z2782 u120 120)⟩,⟨⟨Z398,Z4874,Z398,Z398⟩,⟨Z1317,(R (R Z5571 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2054,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z2054,Z2054⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z5025 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1433 60),Z5696,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2270 107),(R (R Z7738 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z994,(R (R Z5309 u56 56) u120 120),Z994,Z994⟩,⟨(R Z1755 u33 33),Z6796,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2603 113)⟩,⟨⟨Z289,Z4736,Z289,Z289⟩,⟨(R Z1142 u94 94),(R (R Z5509 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1962,(R (R Z7239 u30 30) u94 94),Z1962,Z1962⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z470 14),(R (R Z4938 u23 23) u87 87),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1353,(R (R Z5594 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2090,(R (R Z7414 u30 30) u94 94),Z2090,Z2090⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z634 45),Z5196,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1465 u124 124),(R (R Z5734 u56 56) u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2326 109),Z3436⟩⟩,⟨⟨⟨Z174,Z3758,Z174,Z174⟩,⟨Z1016,Z5343,Z1016,Z1016⟩,⟨(R u107 Z1815 107),(R (R Z6885 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z333,(R (R Z4795 u56 56) u120 120),Z333,Z333⟩,⟨(R Z1248 u87 87),(R (R Z5527 u23 23) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1986,(R (R Z7305 u16 16) u80 80),Z1986,Z1986⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z507 u78 78),(R (R Z4968 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1389,(R (R Z5621 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2201,(R (R Z7503 u30 30) u94 94),Z2201,Z2201⟩,(R u128 Z3196 128)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5225 u23 23) u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1513 u94 94),(R (R Z5792 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2358 109),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z5252,Z923,Z923⟩,⟨Z1602,Z5855,Z1602,Z1602⟩,(R u113 Z2512 113)⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,Z5373,Z1077,Z1077⟩,⟨Z1866,Z6967,Z1866,Z1866⟩,Z2754⟩,⟨⟨(R Z375 u16 16),(R (R Z4834 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1296,(R (R Z5554 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2034,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),Z2034,Z2034⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z556 107),Z5001,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1419,(R (R Z5676 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2242,Z7648,Z2242,Z2242⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5286,Z971,Z971⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6769 u16 16) u80 80),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u14 Z255 14),Z3875,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1111,(R (R Z5420 u23 23) u87 87),Z1111,Z1111⟩,⟨Z1888,(R (R Z7062 u16 16) u80 80),Z1888,Z1888⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z404 u80 80),(R (R Z4899 u56 56) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,(R (R Z5576 u23 23) u87 87),Z1327,Z1327⟩,⟨Z2062,(R (R Z7381 u16 16) u80 80),Z2062,Z2062⟩,(R u45 Z3111 45)⟩,⟨⟨Z605,(R (R Z5038 u56 56) u120 120),Z605,Z605⟩,⟨Z1442,Z5701,Z1442,Z1442⟩,⟨(R u107 Z2277 107),(R (R Z7787 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,(R (R Z5328 u23 23) u87 87),Z998,Z998⟩,⟨Z1771,Z6804,Z1771,Z1771⟩,(R u113 Z2613 113)⟩,⟨⟨Z296,(R (R Z4747 u56 56) u120 120),Z296,Z296⟩,⟨(R Z1146 u94 94),(R (R Z5513 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1970,(R (R Z7261 u30 30) u94 94),Z1970,Z1970⟩,(R u113 Z2934 113)⟩,⟨⟨(R u14 Z476 14),Z4947,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1358 u94 94),Z5599,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2099 u120 120),Z7426,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3153⟩,⟨⟨(R u109 Z663 109),Z5200,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1487 u30 30),(R (R Z5743 u56 56) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 Z2330 45),Z3452⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z1021,Z5351,Z1021,Z1021⟩,⟨(R u107 Z1828 107),(R (R Z6922 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2681⟩,⟨⟨(R Z347 u87 87),Z4804,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5532 u23 23) u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z1991,(R (R Z7312 u16 16) u80 80),Z1991,Z1991⟩,Z2979⟩,⟨⟨Z512,(R (R Z4973 u23 23) u87 87),Z512,Z512⟩,⟨Z1397,Z5630,Z1397,Z1397⟩,⟨(R Z2205 u105 105),(R (R Z7534 u30 30) u94 94),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z3211⟩,⟨⟨Z764,(R (R Z5230 u23 23) u87 87),Z764,Z764⟩,⟨(R Z1517 u94 94),Z5806,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2381 u78 78),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z930 u81 81),Z5257,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1610,Z5862,Z1610,Z1610⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5393 u56 56) u120 120),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1873,Z6978,Z1873,Z1873⟩,Z2768⟩,⟨⟨Z382,Z4847,Z382,Z382⟩,⟨(R Z1305 u81 81),(R (R Z5559 u23 23) u87 87),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2043 u111 111),(R (R Z7357 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u107 Z3045 107)⟩,⟨⟨Z565,(R (R Z5008 u56 56) u120 120),Z565,Z565⟩,⟨(R u60 Z1423 60),(R (R Z5683 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2246 43),(R (R Z7655 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3318⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5294 u56 56) u120 120),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u128 Z1658 128),(R (R Z6774 u16 16) u80 80),(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2557 113)⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1125,Z5435,Z1125,Z1125⟩,⟨(R u109 Z1918 109),(R (R Z7174 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2827⟩,⟨⟨(R u65 Z437 65),(R (R Z4923 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,(R (R (R (R Z5582 u23 23) u56 56) u87 87) u120 120),Z1336,Z1336⟩,⟨Z2076,(R (R Z7388 u16 16) u80 80),Z2076,Z2076⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z614 u80 80),Z5045,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1450,Z5711,Z1450,Z1450⟩,⟨(R u45 Z2309 45),Z7803,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3394⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,⟨Z1002,(R (R Z5332 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1777,Z6829,Z1777,Z1777⟩,Z2626⟩,⟨⟨Z300,Z4772,Z300,Z300⟩,⟨Z1213,(R (R (R (R Z5517 u23 23) u56 56) u87 87) u120 120),Z1213,Z1213⟩,⟨Z1976,(R (R Z7295 u16 16) u80 80),Z1976,Z1976⟩,(R u60 Z2947 60)⟩,⟨⟨Z488,(R (R Z4952 u23 23) u87 87),Z488,Z488⟩,⟨Z1362,(R (R Z5604 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2175,(R (R Z7444 u30 30) u94 94),Z2175,Z2175⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5206,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1491 u30 30),(R (R Z5749 u56 56) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2334 45),Z3458⟩⟩,⟨⟨⟨Z182,Z3769,Z182,Z182⟩,⟨Z1029,Z5357,Z1029,Z1029⟩,⟨Z1841,(R (R Z6927 u16 16) u80 80),Z1841,Z1841⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z351 u87 87),(R (R Z4814 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1267,(R (R Z5536 u23 23) u87 87),Z1267,Z1267⟩,⟨Z1995,(R (R Z7318 u16 16) u80 80),Z1995,Z1995⟩,Z2991⟩,⟨⟨(R u43 Z522 43),(R (R Z4978 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1403,(R (R Z5643 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u43 Z2214 43),Z7574,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5235,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1575,(R (R Z5813 u56 56) u120 120),Z1575,Z1575⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u17 17),Z5240,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1584,(R (R Z5833 u56 56) u120 120),Z1584,Z1584⟩,(R (R Z2483 u80 80) u111 111)⟩,⟨⟨Z187,Z3799,Z187,Z187⟩,⟨Z1038,Z5363,Z1038,Z1038⟩,⟨Z1856,(R (R Z6937 u30 30) u94 94),Z1856,Z1856⟩,(R u113 Z2719 113)⟩,⟨⟨Z357,(R (R Z4821 u23 23) u87 87),Z357,Z357⟩,⟨Z1283,(R (R Z5543 u23 23) u87 87),Z1283,Z1283⟩,⟨(R Z2018 u47 47),(R (R Z7335 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u43 Z532 43),(R (R Z4987 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1410,Z5653,Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R (R Z7599 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z5266,Z936,Z936⟩,⟨(R Z1620 u87 87),Z6717,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,Z5410,Z1098,Z1098⟩,⟨Z1879,(R (R Z7004 u30 30) u94 94),Z1879,Z1879⟩,Z2779⟩,⟨⟨Z391,Z4863,Z391,Z391⟩,⟨Z1311,(R (R Z5565 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2050,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z2050,Z2050⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z588 u16 16),Z5022,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1429 60),Z5692,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2251 43),(R (R Z7703 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,Z5305,Z991,Z991⟩,⟨Z1742,Z6788,Z1742,Z1742⟩,(R u49 Z2579 49)⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨Z1134,(R (R Z5477 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1943,Z7213,Z1943,Z1943⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z459,(R (R Z4933 u56 56) u120 120),Z459,Z459⟩,⟨Z1347,Z5590,Z1347,Z1347⟩,⟨Z2084,(R (R Z7402 u30 30) u94 94),Z2084,Z2084⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5056,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1462 u124 124),Z5727,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2316 109),Z3432⟩⟩,⟨⟨⟨Z165,Z3735,Z165,Z165⟩,⟨Z1007,Z5340,Z1007,Z1007⟩,⟨Z1784,(R (R Z6852 u30 30) u94 94),Z1784,Z1784⟩,(R Z2651 u56 56)⟩,⟨⟨Z328,Z4786,Z328,Z328⟩,⟨Z1239,(R (R Z5523 u23 23) u87 87),Z1239,Z1239⟩,⟨Z1983,(R (R Z7301 u16 16) u80 80),Z1983,Z1983⟩,(R u60 Z2959 60)⟩,⟨⟨Z501,(R (R Z4962 u56 56) u120 120),Z501,Z501⟩,⟨Z1385,Z5618,Z1385,Z1385⟩,⟨Z2195,(R (R Z7459 u30 30) u94 94),Z2195,Z2195⟩,(R u128 Z3186 128)⟩,⟨⟨Z724,(R (R Z5222 u23 23) u87 87),Z724,Z724⟩,⟨Z1507,Z5782,Z1507,Z1507⟩,(R u45 (R u14 Z2339 14) 45),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5245,Z920,Z920⟩,⟨(R Z1598 u23 23),(R (R Z5848 u56 56) u120 120),(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u113 Z2507 113)⟩,⟨⟨Z191,Z3813,Z191,Z191⟩,⟨Z1042,(R (R Z5369 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1862,Z6959,Z1862,Z1862⟩,Z2734⟩,⟨⟨Z369,Z4826,Z369,Z369⟩,⟨Z1290,(R (R Z5549 u23 23) u87 87),Z1290,Z1290⟩,⟨Z2028,(R (R Z7341 u16 16) u80 80),Z2028,Z2028⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 Z548 107),Z4997,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1414,Z5661,Z1414,Z1414⟩,⟨(R u107 Z2239 107),(R (R Z7634 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z5276,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1625,(R (R Z6732 u16 16) u80 80),Z1625,Z1625⟩,(R u113 Z2550 113)⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1105,Z5417,Z1105,Z1105⟩,⟨Z1885,(R (R Z7056 u16 16) u80 80),Z1885,Z1885⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z400 u80 80),(R (R Z4879 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,(R (R Z5572 u23 23) u87 87),Z1321,Z1321⟩,⟨Z2056,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z2056,Z2056⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z593,Z5029,Z593,Z593⟩,⟨Z1434,Z5697,Z1434,Z1434⟩,⟨(R u107 Z2272 107),(R (R Z7739 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,Z5312,Z995,Z995⟩,⟨(R Z1756 u33 33),(R (R Z6797 u30 30) u94 94),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2604 113)⟩,⟨⟨Z292,(R (R Z4737 u23 23) u87 87),Z292,Z292⟩,⟨(R Z1143 u94 94),(R (R Z5510 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,(R (R Z7248 u30 30) u94 94),Z1964,Z1964⟩,(R u113 Z2921 113)⟩,⟨⟨(R u14 Z471 14),Z4939,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1354 u94 94),Z5596,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2093,Z7419,Z2093,Z2093⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z657 109),Z5197,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,Z5738,Z1466,Z1466⟩,(R u109 Z2327 109),Z3437⟩⟩,⟨⟨⟨Z175,Z3759,Z175,Z175⟩,⟨Z1017,Z5347,Z1017,Z1017⟩,⟨(R u107 Z1818 107),(R (R Z6901 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z335,Z4797,Z335,Z335⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R (R Z5528 u23 23) u56 56) u87 87) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z1988,(R (R Z7308 u16 16) u80 80),Z1988,Z1988⟩,Z2965⟩,⟨⟨(R Z508 u78 78),(R (R Z4969 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1390,Z5623,Z1390,Z1390⟩,⟨(R Z2202 u105 105),Z7507,(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R u128 Z3198 128)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5227 u23 23) u87 87),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1514 u94 94),Z5795,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2360 109),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3579,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z5253,Z924,Z924⟩,⟨Z1604,Z5856,Z1604,Z1604⟩,(R u113 Z2515 113)⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨Z1867,Z6972,Z1867,Z1867⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z377 u16 16),Z4836,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1301 u81 81),(R (R (R (R Z5555 u23 23) u56 56) u87 87) u120 120),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2035,(R (R Z7354 u16 16) u80 80),Z2035,Z2035⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z557 107),Z5002,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 Z1420 60),Z5678,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u43 Z2243 43),(R (R Z7652 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z5287,Z982,Z982⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u14 Z256 14),Z3876,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1114,(R (R (R (R Z5427 u23 23) u56 56) u87 87) u120 120),Z1114,Z1114⟩,⟨Z1889,(R (R Z7063 u16 16) u80 80),Z1889,Z1889⟩,Z2787⟩,⟨⟨(R Z405 u80 80),(R (R Z4900 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1330 u30 30),(R (R (R (R Z5577 u23 23) u56 56) u87 87) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2064,(R (R Z7383 u16 16) u80 80),Z2064,Z2064⟩,(R u45 Z3113 45)⟩,⟨⟨Z611,Z5040,Z611,Z611⟩,⟨Z1444,(R (R Z5703 u56 56) u120 120),Z1444,Z1444⟩,⟨(R Z2294 u124 124),(R (R Z7789 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,(R (R Z5329 u23 23) u87 87),Z999,Z999⟩,⟨Z1772,Z6819,Z1772,Z1772⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z297 u78 78),Z4749,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1147 u94 94),(R (R Z5514 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1972,(R (R Z7263 u30 30) u94 94),Z1972,Z1972⟩,(R u113 Z2937 113)⟩,⟨⟨(R u14 Z477 14),(R (R Z4948 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1359 u94 94),Z5600,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2100 u120 120),Z7429,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3158⟩,⟨⟨(R u109 Z664 109),Z5202,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1488 u30 30),Z5745,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u45 Z2331 45),Z3454⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z1026,Z5352,Z1026,Z1026⟩,⟨(R u107 Z1830 107),(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z348,Z4805,Z348,Z348⟩,⟨Z1254,(R (R Z5533 u23 23) u87 87),Z1254,Z1254⟩,⟨Z1992,(R (R Z7314 u16 16) u80 80),Z1992,Z1992⟩,Z2982⟩,⟨⟨(R u43 Z516 43),(R (R Z4974 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1398,(R (R Z5634 u56 56) u120 120),Z1398,Z1398⟩,⟨(R Z2206 u105 105),(R (R Z7537 u30 30) u94 94),(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z767,(R (R (R (R Z5231 u23 23) u56 56) u87 87) u120 120),Z767,Z767⟩,⟨Z1518,(R (R Z5807 u56 56) u120 120),Z1518,Z1518⟩,Z2435,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3593,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z931 u81 81),Z5258,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1611,(R (R Z5864 u56 56) u120 120),Z1611,Z1611⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1093 u81 81),(R (R Z5399 u56 56) u120 120),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1874,(R (R Z6992 u30 30) u94 94),Z1874,Z1874⟩,Z2769⟩,⟨⟨Z383,Z4854,Z383,Z383⟩,⟨(R Z1306 u81 81),(R (R Z5560 u23 23) u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2044 u111 111),(R (R Z7358 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z3047 u124 124)⟩,⟨⟨Z573,Z5011,Z573,Z573⟩,⟨Z1425,Z5685,Z1425,Z1425⟩,⟨(R u43 Z2247 43),(R (R Z7656 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u81 81),Z5298,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u128 Z1660 128),(R (R Z6775 u16 16) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u14 Z267 14),Z3881,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1127,(R (R Z5439 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u109 Z1924 109),(R (R Z7176 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2830⟩,⟨⟨(R u65 Z440 65),Z4924,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R (R (R (R Z5583 u23 23) u56 56) u87 87) u120 120),Z1337,Z1337⟩,⟨Z2077,(R (R Z7389 u16 16) u80 80),Z2077,Z2077⟩,(R u45 Z3121 45)⟩,⟨⟨Z615,(R (R Z5047 u56 56) u120 120),Z615,Z615⟩,⟨Z1451,Z5712,Z1451,Z1451⟩,⟨(R u45 Z2310 45),Z7804,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3395⟩⟩,⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z1003,(R (R Z5335 u23 23) u87 87),Z1003,Z1003⟩,⟨(R Z1779 u97 97),(R (R Z6839 u30 30) u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2628⟩,⟨⟨Z302,Z4773,Z302,Z302⟩,⟨Z1215,(R (R Z5519 u23 23) u87 87),Z1215,Z1215⟩,⟨Z1979,(R (R Z7297 u16 16) u80 80),Z1979,Z1979⟩,(R u60 Z2949 60)⟩,⟨⟨Z489,Z4953,Z489,Z489⟩,⟨Z1365,Z5606,Z1365,Z1365⟩,⟨(R Z2176 u41 41),Z7448,(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z5207,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1503,(R (R Z5757 u56 56) u120 120),Z1503,Z1503⟩,(R u45 Z2335 45),Z3460⟩⟩,⟨⟨⟨Z183,Z3773,Z183,Z183⟩,⟨Z1030,Z5358,Z1030,Z1030⟩,⟨Z1847,(R (R Z6928 u16 16) u80 80),Z1847,Z1847⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z352 u87 87),(R (R Z4815 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1275 u17 17),(R (R Z5537 u23 23) u87 87),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1996,(R (R Z7322 u16 16) u80 80),Z1996,Z1996⟩,Z2992⟩,⟨⟨(R u43 Z525 43),Z4979,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1404,Z5645,Z1404,Z1404⟩,⟨(R u43 Z2222 43),(R (R Z7588 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3238 128)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5236,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1576,(R (R Z5819 u56 56) u120 120),Z1576,Z1576⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u17 17),Z5241,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1585,(R (R Z5834 u56 56) u120 120),Z1585,Z1585⟩,(R u49 Z2496 49)⟩,⟨⟨Z188,Z3800,Z188,Z188⟩,⟨Z1039,Z5364,Z1039,Z1039⟩,⟨Z1858,Z6942,Z1858,Z1858⟩,(R u113 Z2720 113)⟩,⟨⟨Z359,(R (R (R (R Z4822 u23 23) u56 56) u87 87) u120 120),Z359,Z359⟩,⟨Z1284,(R (R Z5545 u23 23) u87 87),Z1284,Z1284⟩,⟨(R Z2020 u47 47),(R (R Z7337 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2997⟩,⟨⟨(R u107 Z542 107),Z4989,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1411,Z5655,Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R (R Z7600 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z944,Z5267,Z944,Z944⟩,⟨(R Z1622 u87 87),Z6719,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1099,Z5411,Z1099,Z1099⟩,⟨Z1880,(R (R Z7005 u30 30) u94 94),Z1880,Z1880⟩,Z2780⟩,⟨⟨Z392,Z4871,Z392,Z392⟩,⟨Z1315,(R (R (R (R Z5568 u23 23) u56 56) u87 87) u120 120),Z1315,Z1315⟩,⟨Z2051,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z2051,Z2051⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z589,Z5023,Z589,Z589⟩,⟨(R u60 Z1431 60),Z5693,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7736 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,Z5306,Z992,Z992⟩,⟨Z1749,Z6794,Z1749,Z1749⟩,(R u49 Z2588 49)⟩,⟨⟨Z285,Z4734,Z285,Z285⟩,⟨Z1137,(R (R Z5499 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1953,(R (R Z7218 u30 30) u94 94),Z1953,Z1953⟩,(R Z2839 u87 87)⟩,⟨⟨(R u14 Z460 14),Z4935,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1348,Z5591,Z1348,Z1348⟩,⟨Z2086,Z7406,Z2086,Z2086⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5194 u23 23) u87 87),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1463 u124 124),(R (R Z5728 u56 56) u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2317 109),Z3433⟩⟩,⟨⟨⟨Z172,Z3739,Z172,Z172⟩,⟨Z1008,Z5341,Z1008,Z1008⟩,⟨(R u43 Z1789 43),(R (R Z6854 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2664⟩,⟨⟨Z330,Z4788,Z330,Z330⟩,⟨Z1241,(R (R Z5524 u23 23) u87 87),Z1241,Z1241⟩,⟨Z1984,(R (R Z7302 u16 16) u80 80),Z1984,Z1984⟩,(R u60 Z2960 60)⟩,⟨⟨Z505,(R (R Z4966 u23 23) u87 87),Z505,Z505⟩,⟨Z1387,Z5619,Z1387,Z1387⟩,⟨Z2197,(R (R Z7492 u30 30) u94 94),Z2197,Z2197⟩,Z3189⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5223 u23 23) u87 87),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1509,(R (R Z5785 u56 56) u120 120),Z1509,Z1509⟩,(R u109 Z2356 109),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z5247,Z921,Z921⟩,⟨Z1599,(R (R Z5849 u56 56) u120 120),Z1599,Z1599⟩,(R u113 Z2508 113)⟩,⟨⟨Z192,Z3821,Z192,Z192⟩,⟨(R (R Z1065 u17 17) u23 23),Z5371,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1863,Z6961,Z1863,Z1863⟩,Z2742⟩,⟨⟨Z372,Z4827,Z372,Z372⟩,⟨Z1292,(R (R Z5550 u23 23) u87 87),Z1292,Z1292⟩,⟨Z2029,(R (R Z7343 u16 16) u80 80),Z2029,Z2029⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u107 Z551 107),(R (R Z4998 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,Z5662,Z1416,Z1416⟩,⟨(R u107 Z2240 107),(R (R Z7643 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u17 17),(R (R Z5281 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1630,(R (R Z6764 u16 16) u80 80),Z1630,Z1630⟩,(R u113 Z2551 113)⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1107,(R (R Z5418 u23 23) u87 87),Z1107,Z1107⟩,⟨Z1886,(R (R Z7058 u16 16) u80 80),Z1886,Z1886⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z401 u80 80),(R (R Z4885 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,(R (R (R (R Z5573 u23 23) u56 56) u87 87) u120 120),Z1322,Z1322⟩,⟨Z2058,(R (R Z7374 u16 16) u80 80),Z2058,Z2058⟩,Z3105⟩,⟨⟨Z594,(R (R Z5032 u56 56) u120 120),Z594,Z594⟩,⟨Z1440,(R (R Z5698 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u107 Z2273 107),(R (R Z7772 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,(R (R Z5313 u23 23) u87 87),Z996,Z996⟩,⟨Z1768,Z6798,Z1768,Z1768⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z294 u78 78),Z4738,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,(R (R Z5511 u23 23) u87 87),Z1144,Z1144⟩,⟨Z1965,Z7255,Z1965,Z1965⟩,(R u113 Z2924 113)⟩,⟨⟨(R u14 Z472 14),Z4940,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1355 u94 94),Z5597,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2096 u120 120),Z7424,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z659 109),Z5198,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,Z5741,Z1477,Z1477⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3439⟩⟩,⟨⟨⟨Z176,Z3760,Z176,Z176⟩,⟨Z1018,(R (R Z5348 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R (R Z6908 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z341,(R (R Z4799 u23 23) u87 87),Z341,Z341⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5530 u23 23) u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1989,(R (R Z7310 u16 16) u80 80),Z1989,Z1989⟩,Z2971⟩,⟨⟨(R Z510 u78 78),(R (R Z4970 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,Z5624,Z1394,Z1394⟩,⟨(R Z2203 u105 105),(R (R Z7522 u30 30) u94 94),(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z3201⟩,⟨⟨(R Z750 u47 47),(R (R Z5228 u23 23) u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1515 u94 94),(R (R Z5798 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2361 109),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5254 u56 56) u120 120),Z926,Z926⟩,⟨Z1605,(R (R Z5858 u56 56) u120 120),Z1605,Z1605⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u1 Z207 1),Z3842,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5378 u56 56) u120 120),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1869,(R (R Z6973 u30 30) u94 94),Z1869,Z1869⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z378 u16 16),Z4838,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1302 u81 81),(R (R Z5557 u23 23) u87 87),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2038,(R (R Z7355 u16 16) u80 80),Z2038,Z2038⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z558 107),Z5004,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1421,Z5681,Z1421,Z1421⟩,⟨(R u43 Z2244 43),(R (R Z7653 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5288 u56 56) u120 120),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6771 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u14 Z261 14),Z3878,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1122,(R (R Z5429 u23 23) u87 87),Z1122,Z1122⟩,⟨Z1890,(R (R Z7066 u16 16) u80 80),Z1890,Z1890⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u1 Z414 1),Z4903,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1333 u30 30),(R (R Z5579 u23 23) u87 87),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2067,(R (R Z7385 u16 16) u80 80),Z2067,Z2067⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z612 u80 80),Z5042,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1445,(R (R Z5704 u56 56) u120 120),Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R (R Z7792 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1000,(R (R Z5330 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1774,(R (R Z6820 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z298 u78 78),Z4768,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1201,(R (R Z5515 u23 23) u87 87),Z1201,Z1201⟩,⟨Z1973,Z7270,Z1973,Z1973⟩,(R Z2942 u105 105)⟩,⟨⟨(R u14 Z478 14),Z4950,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨(R Z2101 u120 120),Z7430,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3163⟩,⟨⟨(R Z665 u78 78),Z5203,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1489 u30 30),Z5746,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2332 45),Z3455⟩⟩,⟨⟨⟨Z180,Z3764,Z180,Z180⟩,⟨Z1027,Z5353,Z1027,Z1027⟩,⟨(R Z1833 u97 97),(R (R Z6925 u16 16) u80 80),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z349 u87 87),(R (R Z4809 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1255,(R (R Z5534 u23 23) u87 87),Z1255,Z1255⟩,⟨Z1993,(R (R Z7315 u16 16) u80 80),Z1993,Z1993⟩,Z2989⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z4975 u23 23) u56 56) u87 87) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1399,Z5638,Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z7568,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5233 u23 23) u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1572,Z5809,Z1572,Z1572⟩,(R (R Z2456 u47 47) u64 64),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u81 81),Z5261,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1614,(R (R Z5865 u56 56) u120 120),Z1614,Z1614⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1094 u81 81) u87 87),Z5403,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1875,Z6997,Z1875,Z1875⟩,Z2770⟩,⟨⟨Z385,(R (R Z4855 u56 56) u120 120),Z385,Z385⟩,⟨Z1307,(R (R Z5561 u23 23) u87 87),Z1307,Z1307⟩,⟨(R Z2046 u111 111),(R (R Z7360 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u60 Z3067 60)⟩,⟨⟨Z579,Z5015,Z579,Z579⟩,⟨(R u60 Z1426 60),Z5686,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7658 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5299 u56 56) u120 120),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u128 Z1669 128),Z6779,(R u128 Z1669 128),(R u128 Z1669 128)⟩,Z2574⟩,⟨⟨Z270,Z3882,Z270,Z270⟩,⟨Z1128,(R (R Z5450 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u109 Z1925 109),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u65 Z446 65),Z4925,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5586 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2079,(R (R Z7390 u16 16) u80 80),Z2079,Z2079⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z616 u80 80),Z5049,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1453,(R (R Z5713 u56 56) u120 120),Z1453,Z1453⟩,⟨(R u45 Z2311 45),Z7805,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3399⟩⟩,⟨⟨⟨Z160,Z3719,Z160,Z160⟩,⟨Z1004,(R (R (R (R Z5336 u23 23) u56 56) u87 87) u120 120),Z1004,Z1004⟩,⟨(R Z1780 u97 97),Z6840,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u60 Z2636 60)⟩,⟨⟨Z304,(R (R Z4780 u56 56) u120 120),Z304,Z304⟩,⟨Z1218,(R (R Z5520 u23 23) u87 87),Z1218,Z1218⟩,⟨Z1980,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z1980,Z1980⟩,(R u60 Z2950 60)⟩,⟨⟨Z495,Z4954,Z495,Z495⟩,⟨Z1371,(R (R Z5613 u56 56) u120 120),Z1371,Z1371⟩,⟨(R Z2177 u41 41),(R (R Z7455 u30 30) u94 94),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5214,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1504,(R (R Z5764 u56 56) u120 120),Z1504,Z1504⟩,(R u45 (R u14 Z2336 14) 45),Z3462⟩⟩,⟨⟨⟨Z184,Z3774,Z184,Z184⟩,⟨Z1031,(R (R Z5359 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1849,(R (R Z6930 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2713 113)⟩,⟨⟨Z353,(R (R Z4817 u23 23) u87 87),Z353,Z353⟩,⟨(R Z1278 u17 17),(R (R (R (R Z5538 u23 23) u56 56) u87 87) u120 120),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2006,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z2006,Z2006⟩,(R Z2993 u124 124)⟩,⟨⟨(R u43 Z528 43),Z4981,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1407,(R (R Z5648 u56 56) u120 120),Z1407,Z1407⟩,⟨(R u43 Z2223 43),Z7593,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z776 u111 111),Z5237,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1578,Z5823,Z1578,Z1578⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u17 17),Z5242,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1588,Z5837,Z1588,Z1588⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z189,Z3810,Z189,Z189⟩,⟨Z1040,Z5367,Z1040,Z1040⟩,⟨Z1859,Z6947,Z1859,Z1859⟩,(R u113 Z2725 113)⟩,⟨⟨Z365,(R (R Z4824 u23 23) u87 87),Z365,Z365⟩,⟨Z1286,(R (R Z5546 u23 23) u87 87),Z1286,Z1286⟩,⟨(R Z2021 u47 47),(R (R Z7338 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z545 107),Z4991,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z5658,Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z957 u17 17) u23 23),(R (R Z5273 u56 56) u120 120),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1623 u87 87),(R (R Z6722 u30 30) u94 94),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,(R (R Z5413 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1882,(R (R Z7007 u30 30) u94 94),Z1882,Z1882⟩,(R Z2781 u120 120)⟩,⟨⟨Z395,(R (R Z4872 u56 56) u120 120),Z395,Z395⟩,⟨Z1316,(R (R Z5570 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2053,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2053,Z2053⟩,(R u60 Z3076 60)⟩,⟨⟨(R Z590 u16 16),Z5024,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1432 60),(R (R Z5694 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2269 107),(R (R Z7737 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R (R Z5308 u56 56) u120 120),Z993,Z993⟩,⟨(R Z1754 u33 33),Z6795,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2602 113)⟩,⟨⟨Z286,Z4735,Z286,Z286⟩,⟨Z1140,(R (R Z5505 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1955,(R (R Z7229 u30 30) u94 94),Z1955,Z1955⟩,Z2893⟩,⟨⟨(R u14 Z466 14),Z4936,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1349,Z5593,Z1349,Z1349⟩,⟨Z2088,Z7411,Z2088,Z2088⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5195,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1464 u124 124),Z5730,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 Z2325 109),Z3434⟩⟩,⟨⟨⟨Z173,Z3756,Z173,Z173⟩,⟨Z1009,Z5342,Z1009,Z1009⟩,⟨(R u43 Z1792 43),Z6857,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2670⟩,⟨⟨Z331,Z4794,Z331,Z331⟩,⟨Z1244,(R (R Z5526 u23 23) u87 87),Z1244,Z1244⟩,⟨Z1985,(R (R Z7303 u16 16) u80 80),Z1985,Z1985⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z4967 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1388,Z5620,Z1388,Z1388⟩,⟨Z2200,Z7502,Z2200,Z2200⟩,(R u128 Z3195 128)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5224 u23 23) u87 87),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1510,Z5788,Z1510,Z1510⟩,(R u109 Z2357 109),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3575,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z922,Z5248,Z922,Z922⟩,⟨Z1601,(R (R Z5853 u56 56) u120 120),Z1601,Z1601⟩,(R u113 Z2511 113)⟩,⟨⟨Z193,Z3823,Z193,Z193⟩,⟨Z1076,Z5372,Z1076,Z1076⟩,⟨Z1864,(R (R Z6962 u30 30) u94 94),Z1864,Z1864⟩,Z2751⟩,⟨⟨(R Z374 u16 16),Z4829,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1293,(R (R Z5553 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2032,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z2032,Z2032⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z554 107),Z5000,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 Z1417 60),Z5675,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7647,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z5285,Z970,Z970⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z6767 u16 16) u80 80),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u14 Z249 14),Z3874,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1108,(R (R Z5419 u23 23) u87 87),Z1108,Z1108⟩,⟨Z1887,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z1887,Z1887⟩,Z2785⟩,⟨⟨(R Z403 u80 80),(R (R Z4894 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1323,(R (R Z5575 u23 23) u87 87),Z1323,Z1323⟩,⟨Z2060,(R (R Z7377 u16 16) u80 80),Z2060,Z2060⟩,(R u45 Z3108 45)⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨Z1441,Z5700,Z1441,Z1441⟩,⟨(R u107 Z2275 107),(R (R Z7782 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R (R Z5327 u23 23) u87 87),Z997,Z997⟩,⟨Z1770,Z6801,Z1770,Z1770⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z295 u78 78),Z4739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1145 u94 94),(R (R Z5512 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1968,(R (R Z7260 u30 30) u94 94),Z1968,Z1968⟩,(R u113 Z2928 113)⟩,⟨⟨Z475,Z4941,Z475,Z475⟩,⟨(R Z1356 u94 94),Z5598,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2098 u120 120),(R (R Z7425 u30 30) u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z660 109),Z5199,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1479,Z5742,Z1479,Z1479⟩,Z2329,Z3451⟩⟩,⟨⟨⟨Z177,Z3761,Z177,Z177⟩,⟨Z1019,Z5350,Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R (R Z6920 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z344,Z4800,Z344,Z344⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5531 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1990,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z1990,Z1990⟩,Z2978⟩,⟨⟨(R Z511 u78 78),(R (R Z4971 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1395,(R (R Z5628 u56 56) u120 120),Z1395,Z1395⟩,⟨(R Z2204 u105 105),Z7526,(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R Z3209 u94 94)⟩,⟨⟨Z761,(R (R Z5229 u23 23) u87 87),Z761,Z761⟩,⟨(R Z1516 u94 94),(R (R Z5803 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2363 109),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5256,Z927,Z927⟩,⟨Z1608,(R (R Z5859 u56 56) u120 120),Z1608,Z1608⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1090 u81 81) u87 87),Z5392,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1870,Z6977,Z1870,Z1870⟩,(R Z2760 u56 56)⟩,⟨⟨Z380,(R (R Z4845 u56 56) u120 120),Z380,Z380⟩,⟨(R Z1304 u81 81),(R (R Z5558 u23 23) u87 87),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2041,(R (R Z7356 u16 16) u80 80),Z2041,Z2041⟩,(R u107 Z3044 107)⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨(R u60 Z1422 60),Z5682,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7654 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z984 u81 81) u87 87),Z5290,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6773 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u14 Z262 14),Z3879,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1124,(R (R Z5430 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u45 Z1892 45),(R (R Z7173 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u65 Z434 65),Z4921,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R (R Z5580 u23 23) u87 87),Z1335,Z1335⟩,⟨(R Z2072 u56 56),(R (R Z7386 u16 16) u80 80),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z613 u80 80),(R (R Z5043 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1447,Z5707,Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z7797,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3393⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z1001,(R (R Z5331 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1775,Z6824,Z1775,Z1775⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z4770 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1212,(R (R Z5516 u23 23) u87 87),Z1212,Z1212⟩,⟨Z1975,(R (R Z7293 u16 16) u80 80),Z1975,Z1975⟩,Z2946⟩,⟨⟨Z483,Z4951,Z483,Z483⟩,⟨Z1361,Z5603,Z1361,Z1361⟩,⟨Z2155,(R (R Z7435 u30 30) u94 94),Z2155,Z2155⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5204 u56 56) u120 120),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R Z1490 u30 30),(R (R Z5748 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 (R u14 Z2333 14) 45),Z3456⟩⟩,⟨⟨⟨Z181,Z3765,Z181,Z181⟩,⟨Z1028,Z5356,Z1028,Z1028⟩,⟨Z1837,(R (R Z6926 u16 16) u80 80),Z1837,Z1837⟩,(R u49 Z2700 49)⟩,⟨⟨(R Z350 u87 87),(R (R Z4813 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1266,(R (R Z5535 u23 23) u87 87),Z1266,Z1266⟩,⟨Z1994,(R (R Z7316 u16 16) u80 80),Z1994,Z1994⟩,Z2990⟩,⟨⟨(R u43 Z521 43),(R (R Z4977 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1400,(R (R Z5639 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u43 Z2213 43),(R (R Z7569 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5234 u23 23) u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1573,(R (R Z5812 u56 56) u120 120),Z1573,Z1573⟩,(R (R Z2457 u16 16) u47 47),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3609,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u81 81),Z5263,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1617,(R (R Z5871 u56 56) u120 120),Z1617,Z1617⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,(R (R Z5404 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1876,(R (R Z7001 u30 30) u94 94),Z1876,Z1876⟩,Z2777⟩,⟨⟨Z386,Z4857,Z386,Z386⟩,⟨Z1309,(R (R (R (R Z5562 u23 23) u56 56) u87 87) u120 120),Z1309,Z1309⟩,⟨(R Z2048 u111 111),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z586 u16 16),Z5016,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,(R (R Z5689 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u43 Z2249 43),(R (R Z7688 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z989,Z5301,Z989,Z989⟩,⟨(R (R Z1672 u80 80) u94 94),Z6781,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u49 Z2576 49)⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨Z1131,(R (R Z5460 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R (R Z7186 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u65 Z449 65),Z4926,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1342,Z5588,Z1342,Z1342⟩,⟨Z2080,Z7399,Z2080,Z2080⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z617 u80 80),(R (R Z5052 u56 56) u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1456,(R (R Z5721 u56 56) u120 120),Z1456,Z1456⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3412⟩⟩,⟨⟨⟨Z161,Z3722,Z161,Z161⟩,⟨Z1005,(R (R Z5338 u23 23) u87 87),Z1005,Z1005⟩,⟨(R Z1781 u97 97),Z6843,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u60 Z2637 60)⟩,⟨⟨Z309,Z4782,Z309,Z309⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5521 u23 23) u87 87),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z1981,(R (R Z7299 u16 16) u80 80),Z1981,Z1981⟩,(R u60 Z2957 60)⟩,⟨⟨Z499,Z4957,Z499,Z499⟩,⟨Z1383,Z5616,Z1383,Z1383⟩,⟨(R Z2178 u41 41),(R (R Z7456 u30 30) u94 94),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5218 u56 56) u120 120),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1505,(R (R Z5770 u56 56) u120 120),Z1505,Z1505⟩,(R u45 Z2337 45),Z3463⟩⟩,⟨⟨⟨Z185,Z3793,Z185,Z185⟩,⟨Z1036,Z5361,Z1036,Z1036⟩,⟨Z1850,Z6933,Z1850,Z1850⟩,(R u113 Z2714 113)⟩,⟨⟨Z354,(R (R Z4818 u23 23) u87 87),Z354,Z354⟩,⟨(R Z1279 u17 17),(R (R Z5540 u23 23) u87 87),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2008,(R (R Z7333 u16 16) u80 80),Z2008,Z2008⟩,(R Z2994 u124 124)⟩,⟨⟨(R u43 Z530 43),Z4982,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1408,(R (R Z5649 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u43 Z2224 43),(R (R Z7597 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z3241 128)⟩,⟨⟨Z883,Z5238,Z883,Z883⟩,⟨Z1579,(R (R Z5824 u56 56) u120 120),Z1579,Z1579⟩,(R u128 Z2475 128),Z3559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33383 ok33383)
