import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s30213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204578889919) (lf 57349) (lf 57349)) (node (lf 127554691580068) (lf 92368641196048) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107668906181) (lf 116554675683386) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 91263223595046) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325701) (lf 3244331) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071952929991475342) (lf 918817893310365720) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 9298276037806919712880) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 140753863868464) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 3375457) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 139646432919582) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974919) (lf 7010501413119470108680) (lf 974919) (lf 974919)) (node (lf 141303419363561) (lf 1153049060707205182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403070090) (lf 109964249595934) (lf 10403070090) (lf 10403070090)) (node (lf 4362575929) (lf 1144024267790205000) (lf 4362575929) (lf 4362575929)) (node (lf 8389369933) (lf 9002812830075578630164) (lf 8389369933) (lf 8389369933)) (lf 13872496543862660726840))) (node (node (node (lf 872488965) (lf 141304224686273) (lf 872488965) (lf 872488965)) (node (lf 128654404575370) (lf 7600959357463881646096) (lf 128654404575370) (lf 128654404575370)) (node (lf 13758980235) (lf 8855365002464456196160) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 9002857875967457067046) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 3522871) (lf 9597722763) (lf 9597722763)) (node (lf 16241836211) (lf 116559507521566) (lf 16241836211) (lf 16241836211)) (node (lf 62127843418129) (lf 140752454975524) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298226494919463764140) (lf 8781505960878864318514) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114358941221000) (lf 3178861) (lf 114358941221000) (lf 114358941221000)) (node (lf 4362575931) (lf 1144024264971190302) (lf 4362575931) (lf 4362575931)) (node (lf 2023575) (lf 738667308461096972) (lf 2023575) (lf 2023575)) (node (lf 16443662515) (lf 1153052362329145452) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362330129) (lf 107214061436974) (lf 4362330129) (lf 4362330129)) (node (lf 42336097181701) (lf 109962706288712) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 1153055654958497812) (lf 876647) (lf 876647)) (lf 8389615723))) (node (node (node (lf 13221798021) (lf 3326217) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 819738698689265688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323595) (lf 1080973869248675912) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052578913616040) (lf 1153024870108856362) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95117487743109) (lf 3342661) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852236857) (lf 139649520484382) (lf 7852236857) (lf 7852236857)) (node (lf 1080978823360118984) (lf 1099000916571226162) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203907735759) (lf 1062953972912341048) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83572884127876) (lf 3408249) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356244511) (lf 1135023662652096542) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564270233) (lf 1153051256375050252) (lf 14564270233) (lf 14564270233)) (lf 139104933028053)) (node (node (lf 1351717) (lf 113262784675918) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 1144009971319914542) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 7674647265562168016932) (lf 7047258181) (lf 7047258181)) (lf 114852565098911132447113276))) (node (node (node (lf 13356032135) (lf 3473695) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 1116985076766146584) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1144027563506270286) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 140750105313328) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 3342673) (lf 96216999387271) (lf 96216999387271)) (node (lf 65425170178103) (lf 927841584031383582) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771093) (lf 140750105600060) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946257) (lf 1153029269363392572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3825410057) (lf 3441023) (lf 3825410057) (lf 3825410057)) (node (lf 69823216672799) (lf 1080959579355742254) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 1098956382189060110) (lf 1827019) (lf 1827019)) (lf 17114800375)) (node (node (lf 96218610196615) (lf 92368640655376) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 9371810780636921724982) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9002857874867945439268) (lf 15369543845) (lf 15369543845)) (lf 9445872513900345131196)))) (node (node (node (node (lf 1106053) (lf 9445881521099733975230) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 94567664451600) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 139646433230906) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642341) (lf 801731996895559718) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110512261177481) (lf 3211569) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688721) (lf 1080947480969609240) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523155985) (lf 140752454778892) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823917) (lf 936846584397103154) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473609) (lf 3490145) (lf 3288473609) (lf 3288473609)) (node (lf 66524816023607) (lf 954868679756480542) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827033) (lf 1071931485487235080) (lf 1827033) (lf 1827033)) (node (lf 132507057856721) (lf 1153055657777070142) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 499725) (lf 6442737694) (lf 499725) (lf 499725)) (node (lf 141300197744829) (lf 1144027566325088334) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980353237) (lf 1098959680723943444) (lf 16980353237) (lf 16980353237)) (lf 141303956283625))) (node (node (node (lf 4630618117) (lf 1157564759124345024) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 918813495263854608) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 1135012667535917120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 1153049059096592422) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403045515) (lf 3440955) (lf 10403045515) (lf 10403045515)) (node (lf 4094107699) (lf 138549740404766) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192721) (lf 140748897640490) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 9002947954557074407474) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 3342701) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 1117004865827602462) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 1153014972490792972) (lf 5973385289) (lf 5973385289)) (lf 2007157)) (node (node (lf 532505) (lf 13087014970) (lf 532505) (lf 532505)) (node (lf 117111747322053) (lf 131952938975328) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 765702100364902436) (lf 1990885) (lf 1990885)) (lf 8255332411))) (node (node (node (lf 2617319431) (lf 3293453) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 918817891967811608) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960662733) (lf 8855365009061525962828) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960491) (lf 846774590507466800) (lf 7449960491) (lf 7449960491))) (node (node (lf 774698310208405636) (lf 3457353) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4093943829) (lf 900815587817930782) (lf 4093943829) (lf 4093943829)) (node (lf 1080978823225868432) (lf 122608297689144) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 140203773485231) (lf 140750642249784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 138546787385374) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007709) (lf 738668407972724750) (lf 1007709) (lf 1007709)) (lf 1135043461982863572)) (node (node (lf 94569275629700) (lf 1144030866671910996) (lf 94569275629700) (lf 94569275629700)) (node (lf 15503794375) (lf 954858784957300782) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 9002812838871671652388) (lf 7315693605) (lf 7315693605)) (lf 139105067245805))) (node (node (node (lf 79791760533807327459983364) (lf 3178789) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015105904807) (lf 7084333434206809341976) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 1117009263874277460) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792478797) (lf 1098982770468175920) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 927820697673220230) (lf 3473749) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93694038668630720082395158) (lf 1116992771199516702) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 1099000917376532542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 8707908141265799938108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84122707067016) (lf 107212047630352) (lf 84122707067016) (lf 84122707067016)) (node (lf 140200686117039) (lf 1116992774421282870) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056395) (lf 1153052356020912142) (lf 2056395) (lf 2056395)) (lf 16577880247)) (node (node (lf 127005875364007) (lf 79168729759760) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 954863183003811894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 9002866882067200196644) (lf 7047274535) (lf 7047274535)) (lf 9445872510601273245884)))) (node (node (node (node (lf 1138823) (lf 141304359002361) (lf 1138823) (lf 1138823)) (node (lf 10994736881380318601250) (lf 79171280125968) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443769480) (lf 7600959383852160712768) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 846767993437749286) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379454317793297612932) (lf 3375413) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11216124835161333678096) (lf 11544100894) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192783) (lf 950357388916310052) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 140749434191922) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059469) (lf 3228003) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 1135012667535654942) (lf 8120639513) (lf 8120639513)) (node (lf 1728711) (lf 9002812823478508863496) (lf 1728711) (lf 1728711)) (node (lf 1085498367919587536) (lf 8781695128555888640080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 136352529055774) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17181450430) (lf 138549740404832) (lf 17181450430) (lf 17181450430)) (node (lf 778319) (lf 8707709960891962720276) (lf 778319) (lf 778319)) (lf 1153058410315284712))) (node (node (node (lf 10000343173) (lf 3293443) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 954842292282884112) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 7600977402648716738632) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803241) (lf 140748897255466) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 3375425) (lf 13624500363) (lf 13624500363)) (node (lf 4094058533) (lf 11543199774) (lf 4094058533) (lf 4094058533)) (node (lf 114912858316945) (lf 122609505796144) (lf 114912858316945) (lf 114912858316945)) (node (lf 110621361578709332567834670) (lf 9003083062545895768114) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704425491) (lf 3375473) (lf 5704425491) (lf 5704425491)) (node (lf 1024061) (lf 113256140750878) (lf 1024061) (lf 1024061)) (node (lf 8120967257) (lf 9002812825677532119052) (lf 8120967257) (lf 8120967257)) (lf 8389599349)) (node (node (lf 794689) (lf 1080969471201902627) (lf 794689) (lf 794689)) (node (lf 125908377247941) (lf 819750793585803310) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 90163711967268) (lf 1892547) (lf 1892547)) (lf 16980599019))) (node (node (node (lf 4765048839) (lf 3293455) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1080947480969068568) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 1135019264605683788) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 103358120001584) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3440973) (lf 1171471) (lf 1171471)) (node (lf 11363464596172407341076) (lf 1080959575597105182) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1728707) (lf 936852082156765244) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 140753058463800) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691175943) (lf 3416479) (lf 3691175943) (lf 3691175943)) (node (lf 34638576148527) (lf 1144046255204073502) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007643) (lf 6936741461720796839950) (lf 1007643) (lf 1007643)) (lf 2023543)) (node (node (lf 125355869642884) (lf 139651063988320) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503777927) (lf 9298276001523035996206) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 882795691481956388) (lf 16443580645) (lf 16443580645)) (lf 141304224719069))) (node (node (node (lf 9740205143287027277828) (lf 3326245) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 131404458746027) (lf 819738701508034584) (lf 131404458746027) (lf 131404458746027)) (node (lf 113813078204559) (lf 9298276022413756923988) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792429645) (lf 1071971067906097200) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 927837190347636870) (lf 3408215) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730989123407757334) (lf 109955995090974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1062963868517163088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 8781713131959281877052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118757524684936) (lf 107212585041944) (lf 118757524684936) (lf 118757524684936)) (node (lf 139650863194286) (lf 918839888374759488) (lf 139650863194286) (lf 139650863194286)) (node (lf 1810525) (lf 7010501419716539875348) (lf 1810525) (lf 1810525)) (lf 2039929)) (node (node (lf 1035923583082487942) (lf 927820693310259216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147973) (lf 1144014369366736950) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 9002947946860493013028) (lf 16040927463) (lf 16040927463)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597579) (lf 141304358969537) (lf 1597579) (lf 1597579)) (node (lf 129204227498123) (lf 864770299735310352) (lf 129204227498123) (lf 129204227498123)) (node (lf 5167996939) (lf 7600977398250670227520) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 7010609516003201613862) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885787659) (lf 3359031) (lf 2885787659) (lf 2885787659)) (node (lf 3959873587) (lf 105564391079966) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 950363985986175012) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 8781496953679609561138) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 936828446616682632) (lf 3211625) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550665754) (lf 109957605818398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023647) (lf 1153029265873731592) (lf 2023647) (lf 2023647)) (node (lf 1990771) (lf 1153055658985029712) (lf 1990771) (lf 1990771))) (node (node (lf 794655) (lf 112163273637964) (lf 794655) (lf 794655)) (node (lf 1630403) (lf 100067101638710) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 9002866873271107174420) (lf 2089183) (lf 2089183)) (lf 1153058410180968664))) (node (node (node (lf 11074117765) (lf 3178761) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1143993478645809168) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 8855365006862502707272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063144) (lf 1153019372550635562) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797105876965343236) (lf 3547567) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852154917) (lf 11543511070) (lf 7852154917) (lf 7852154917)) (node (lf 132505178579145) (lf 846774592051052594) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 1062952873400696888) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704425477) (lf 3506545) (lf 5704425477) (lf 5704425477)) (node (lf 16912982188) (lf 1144027563506122782) (lf 16912982188) (lf 16912982188)) (node (lf 14564368585) (lf 8707709956493916209164) (lf 14564368585) (lf 14564368585)) (lf 139104933028083)) (node (node (lf 10625756967207314849808) (lf 109964249792584) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8412634141899923931268) (lf 864786790262194222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1089999768121016514) (lf 801730897383931940) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 14020088513050675347548))) (node (node (node (lf 13355786375) (lf 3522845) (lf 13355786375) (lf 13355786375)) (node (lf 34637770743847) (lf 864783497632940056) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898083468) (lf 954876377143345230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 17180327984) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723245044590043146) (lf 3408207) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1499191) (lf 100059450884126) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1062972120223285308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762097385646) (lf 8707718990081450033212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159251) (lf 3539325) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705583) (lf 11544100960) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810635) (lf 6936777490517815869454) (lf 1810635) (lf 1810635)) (lf 7986896951)) (node (node (lf 10847144912193109418018) (lf 684626310210977808) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 1144014369366425654) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1098968476816965668) (lf 15906676933) (lf 15906676933)) (lf 139104664527037))) (node (node (node (lf 110511187370119) (lf 3309863) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 864774697781821464) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 1144046255204073568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 140753058463792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 26939175854089) (lf 3391835) (lf 26939175854089) (lf 26939175854089)) (node (lf 855784546461073558) (lf 6442926110) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974937) (lf 140753462091886) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 1153052359107919932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 221195) (lf 13086703646) (lf 221195) (lf 221195)) (node (lf 4362592317) (lf 1116998271979421760) (lf 4362592317) (lf 4362592317)) (node (lf 794717) (lf 140747420860436) (lf 794717) (lf 794717)) (lf 13872496543863466164312)) (node (node (lf 128104447402149) (lf 1116971880478392336) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1144019866924613690) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1153051257985663012) (lf 16577847527) (lf 16577847527)) (lf 141304358985967))))) (node (node (node (node (node (lf 90117) (lf 140204578824383) (lf 90117) (lf 90117)) (node (lf 1044928033423917192) (lf 1116985076229275664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 131948912312378) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 846767993437683750) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261111941) (lf 3309867) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664260750) (lf 927825092565123096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 140752454746120) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 846774590507515954) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361882121) (lf 3408225) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543159) (lf 900825483422728222) (lf 4362543159) (lf 4362543159)) (node (lf 974871) (lf 9002749773083725561864) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 9003074061943710777406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4093861901) (lf 112163272884254) (lf 4093861901) (lf 4093861901)) (node (lf 4362575921) (lf 112161461108812) (lf 4362575921) (lf 4362575921)) (node (lf 761933) (lf 1153019371074240532) (lf 761933) (lf 761933)) (lf 13872496542763149099064))) (node (node (node (lf 2483101701) (lf 141303956250817) (lf 2483101701) (lf 2483101701)) (node (lf 128654538793098) (lf 900799096754339856) (lf 128654538793098) (lf 128654538793098)) (node (lf 15772278987) (lf 954868680561950784) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 1153024869840420902) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403029131) (lf 3227961) (lf 10403029131) (lf 10403029131)) (node (lf 133053122240658) (lf 11275075614) (lf 133053122240658) (lf 133053122240658)) (node (lf 62128917192777) (lf 1004417077253636134) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 9002866889763781591090) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 4362575931) (lf 954875276826345502) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002143725928598) (lf 9002749775282748817420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880243)) (node (node (lf 6509813777) (lf 900827140072210486) (lf 6509813777) (lf 6509813777)) (node (lf 97926681079912863791333380) (lf 112161729544268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 6567788577942053109796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8389615675))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 83566776270872) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1117002666804510792) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 1153049059365027882) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 3342663) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825508373) (lf 819750793317302302) (lf 3825508373) (lf 3825508373)) (node (lf 941365585509941392) (lf 140751649783858) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203907735727) (lf 1071961172301299768) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558434312338) (lf 3424633) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956091) (lf 1144030862041055262) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711884953) (lf 1153055654421626892) (lf 16711884953) (lf 16711884953)) (lf 136905641205973)) (node (node (lf 1315106069256880132) (lf 116561319559252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4899528711) (lf 864786792409727022) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 8560090981101837107236) (lf 7047258149) (lf 7047258149)) (lf 14020088509751603462204))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 94568201011224) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 9150666037728258162766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 1044939574134423600) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 3375445) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339772698647) (lf 954863182198259742) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 140752455172156) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 8707800054874742849596) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84628054252196339615170568) (lf 3473791) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216607263) (lf 1144009974139043886) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056415) (lf 8707709957593427836942) (lf 2056415) (lf 2056415)) (lf 16712130791)) (node (node (lf 100616656707719) (lf 94567663910928) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 900819987475267638) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1153024869706203172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 9445872513900345000124)))) (node (node (node (node (lf 1138821) (lf 9445881521099197104318) (lf 1138821) (lf 1138821)) (node (lf 32438747488267) (lf 783705506442493968) (lf 32438747488267) (lf 32438747488267)) (node (lf 7969930299079227113608) (lf 1117024657037197370) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227529) (lf 7010564480006927826982) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381430800) (lf 1116976278525444120) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750412361) (lf 140752454795278) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091597) (lf 1062947375842525234) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398537) (lf 3514795) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136281) (lf 105559559241758) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777863) (lf 140746615554056) (lf 1777863) (lf 1777863)) (node (lf 141303419314385) (lf 1153049061109858372) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4093812749) (lf 6442999838) (lf 4093812749) (lf 4093812749)) (node (lf 12953567420) (lf 116559507619924) (lf 12953567420) (lf 12953567420)) (node (lf 16980353229) (lf 140747420925972) (lf 16980353229) (lf 16980353229)) (lf 136905641238745))) (node (node (node (lf 2483200005) (lf 1157564758855909568) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 8855355968876922372112) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 1144019866924875840) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 1153051258119880742) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 3506491) (lf 11476787339) (lf 11476787339)) (node (lf 3825623077) (lf 139649252048926) (lf 3825623077) (lf 3825623077)) (node (lf 101553901350691461298454544) (lf 140752455024682) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856700463) (lf 9003056040948131495986) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013756563) (lf 3162479) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1135019264605519902) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 855760899175481356) (lf 8120901717) (lf 8120901717)) (lf 8121131123)) (node (node (lf 794649) (lf 105559559241763) (lf 794649) (lf 794649)) (node (lf 125907840344261) (lf 136350985551968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 9002776810074652622884) (lf 1876163) (lf 1876163)) (lf 8255266875))) (node (node (node (lf 2617368583) (lf 3162383) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 927825091356770328) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323533) (lf 954875277631717452) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255266859) (lf 855781789896425520) (lf 8255266859) (lf 8255266859))) (node (node (lf 918813498284261508) (lf 3490121) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852236837) (lf 918829986595848222) (lf 7852236837) (lf 7852236837)) (node (lf 696403) (lf 134154579509304) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 1098992666072973368) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (node (lf 35738356146207) (lf 139646433230878) (lf 35738356146207) (lf 35738356146207)) (node (lf 761883) (lf 9002749776382260445198) (lf 761883) (lf 761883)) (lf 1117027414004498644)) (node (node (lf 125355869667493) (lf 131954482479200) (lf 125355869667493) (lf 125355869667493)) (node (lf 13490512007) (lf 1116988373153349678) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 1153019372147982372) (lf 7852564517) (lf 7852564517)) (lf 139105067245757))) (node (node (node (lf 9740205138888510980100) (lf 3195173) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 783709904489005080) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 1135023662652194900) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930661) (lf 140750642249776) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7600842263877932630150) (lf 3490133) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 1135007169977434142) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 140751649882174) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 8781695117560772362300) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972861642219094152) (lf 878307490117713936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551833775) (lf 105564391079994) (lf 140200551833775) (lf 140200551833775)) (node (lf 1663131) (lf 6567779561946705330196) (lf 1663131) (lf 1663131)) (lf 17114783975)) (node (node (lf 127005875298439) (lf 864770297587548176) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 1080963973644025910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 1153025969217847332) (lf 7449927719) (lf 7449927719)) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304359002353) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1143993478645497872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262142083443753096) (lf 900825485033406528) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196226605860044872) (lf 855775192826708006) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7379454317793767399558) (lf 3391797) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11216124835161333678096) (lf 95668786282526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750412305) (lf 1004400584444756004) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590573) (lf 7010609522600271380530) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 11511308769138242404376) (lf 1144019866924613662) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2023635) (lf 855758700152291336) (lf 2023635) (lf 2023635)) (node (lf 1153054011731837136) (lf 1153049061915164752) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 253977) (lf 138551552344094) (lf 253977) (lf 253977)) (node (lf 17181450428) (lf 139649252048992) (lf 17181450428) (lf 17181450428)) (node (lf 1040479) (lf 9002857866071852417044) (lf 1040479) (lf 1040479)) (lf 1153058410315284696))) (node (node (node (lf 11074084997) (lf 3326211) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 1080943082923098128) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 918844281589432392) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 801734195918815274) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094058517) (lf 105564659515422) (lf 4094058517) (lf 4094058517)) (node (lf 132505178595529) (lf 17181696048) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 1153055656971763762) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 204821) (lf 3441009) (lf 204821) (lf 204821)) (node (lf 139101174472877) (lf 1080977167783411742) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510288921) (lf 1098955282677432332) (lf 6510288921) (lf 6510288921)) (lf 8121131109)) (node (node (lf 6509764625) (lf 1080969471201927232) (lf 6509764625) (lf 6509764625)) (node (lf 117111747289221) (lf 7084369475098456277038) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 855774093315014692) (lf 1990891) (lf 1990891)) (lf 17114816755))) (node (node (node (lf 9597689991) (lf 3490073) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 1116976278524903448) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 1144026463994642508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 104457765847088) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 3457357) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966112276) (lf 1116988373152940062) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1990867) (lf 1062952873400885308) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017710) (lf 1099008059235991608) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 34638576148511) (lf 1135043453861691422) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 846754799298150414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523817079)) (node (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 864791188308705334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 936838887815708708) (lf 15638241477) (lf 15638241477)) (lf 141304224719037))) (node (node (node (lf 84122371432583) (lf 3162407) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384971407) (lf 9150404799263056248856) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 9372081013107238862932) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314408036) (lf 140751447654448) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 112155286781982) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 1071979320820219984) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 9003074060844199149628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118757524668552) (lf 13087604766) (lf 118757524668552) (lf 118757524668552)) (node (lf 1144019871287656622) (lf 954868685393788992) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321749) (lf 9002749779680795328532) (lf 6510321749) (lf 6510321749)) (lf 66528440295481)) (node (node (lf 1035927981128999046) (lf 954842291477135376) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 105559559241786) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1153035864822644772) (lf 16577798375) (lf 16577798375)) (lf 14093884494345342271550)))) (node (node (node (node (lf 1597587) (lf 141304358904001) (lf 1597587) (lf 1597587)) (node (lf 95669055742090) (lf 8855301925681393827856) (lf 95669055742090) (lf 95669055742090)) (node (lf 7181295691) (lf 918839883542921280) (lf 7181295691) (lf 7181295691)) (node (lf 132506789404841) (lf 7231970444888118886438) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885804043) (lf 3408183) (lf 2885804043) (lf 2885804043)) (node (lf 7717969971) (lf 109962437656606) (lf 7717969971) (lf 7717969971)) (node (lf 44535388905489) (lf 1004407181514620964) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167084) (lf 9002857882564526833714) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 936828446616682632) (lf 3228009) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550600218) (lf 1080973869248479262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826967) (lf 6936615359831718608908) (lf 1826967) (lf 1826967)) (node (lf 111830139851395719213236274) (lf 8781713156148537688168) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080579601) (lf 13087604832) (lf 2080579601) (lf 2080579601)) (node (lf 1663171) (lf 11543511098) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1153025968144105492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2056315))) (node (node (node (lf 13221601413) (lf 3211529) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674276) (lf 92369177526296) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344237589254090412032012) (lf 954873078608461896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 1098971775351849002) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 3195205) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852154901) (lf 131952938975262) (lf 7852154901) (lf 7852154901)) (node (lf 114912724066449) (lf 950363986925699122) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735783) (lf 1071960072789655608) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 696341) (lf 3359091) (lf 696341) (lf 696341)) (node (lf 1564735) (lf 116554675683358) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 1153024868095590412) (lf 16711885013) (lf 16711885013)) (lf 136905641320661)) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 95663954542638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 6936777502612443775012) (lf 1876069) (lf 1876069)) (lf 14020088513050675347516))) (node (node (node (lf 11208351879) (lf 3359007) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 918826693161484312) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 1080977167783559246) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1044938474622779440) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723245044590043142) (lf 3457359) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 31339772796967) (lf 864791188308672542) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1098994320172548156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372022478413690945710) (lf 9002866895261339729980) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282159239) (lf 3359103) (lf 12282159239) (lf 12282159239)) (node (lf 69823216705567) (lf 864786797241565230) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056413) (lf 9002812826777043746830) (lf 2056413) (lf 2056413)) (lf 8523800679)) (node (node (lf 10847144907794593103878) (lf 756688309945827344) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 864791190456238134) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 140748494667812) (lf 15906676901) (lf 15906676901)) (lf 139104664395965))) (node (node (node (lf 84122371432581) (lf 3326247) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458745999) (lf 8855301930079440338968) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297806) (lf 1135043453861691488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 1071986461069115440) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473615) (lf 3440987) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974220161190) (lf 131948912001054) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729111) (lf 140753864745076) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 1153055657642852412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 483355) (lf 105557411520542) (lf 483355) (lf 483355)) (node (lf 35738356228145) (lf 1144019869743693888) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 801722101290909716) (lf 6241820749) (lf 6241820749)) (lf 13872496543863466164280)) (node (node (lf 128104447402121) (lf 1134986279256309776) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 109957605818426) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 1153055656032239652) (lf 16040911047) (lf 16040911047)) (lf 141304358985919))))) (node (node (node (node (node (lf 90119) (lf 140204310388927) (lf 90119) (lf 90119)) (node (lf 127554691580040) (lf 900814493138354192) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107668971721) (lf 136347495694394) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 936839987327270950) (lf 1908841) (lf 1908841))) (node (node (lf 92919001391241) (lf 3326251) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 954846690329395224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412365) (lf 140746884276236) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091621) (lf 855781789896474674) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288473613) (lf 3440993) (lf 3288473613) (lf 3288473613)) (node (lf 3825655833) (lf 918839882200645662) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038938879508502) (lf 1153011673687425032) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363537) (lf 1153051259730493502) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 172045) (lf 113262784528414) (lf 172045) (lf 172045)) (node (lf 4362543153) (lf 113260972736590) (lf 4362543153) (lf 4362543153)) (node (lf 1024093) (lf 846758097833099284) (lf 1024093) (lf 1024093)) (lf 136905775554793))) (node (node (node (lf 4630585349) (lf 1157564759124410608) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 8855337954478412857360) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 1080969471202164800) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388489) (lf 1153029267886997542) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3359035) (lf 11476770955) (lf 11476770955)) (node (lf 16241811602) (lf 131952670539806) (lf 16241811602) (lf 16241811602)) (node (lf 53331750363153) (lf 140752454991910) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 1153025970157371442) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 112156629106718) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777753) (lf 7010510422517748121612) (lf 1777753) (lf 1777753)) (lf 16846315699)) (node (node (lf 6510092319) (lf 918841538581725238) (lf 6510092319) (lf 6510092319)) (node (lf 97926681115941660810297348) (lf 113261241172046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7010510435711887654948) (lf 1892581) (lf 1892581)) (lf 8523833459))) (node (node (node (lf 1105927) (lf 3195149) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 864774695634059288) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 1144024264971386952) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1153051258388316202) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3375433) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852204069) (lf 95661404307486) (lf 7852204069) (lf 7852204069)) (node (lf 1080978823360118928) (lf 140752455090226) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507191861423) (lf 1098982770468175928) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 116558232961156) (lf 3449251) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211759) (lf 131948912312350) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117012018828214424) (lf 9002677718788222386190) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 139104664461525)) (node (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 8855301942174068244526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 8707664933691781955620) (lf 7852630117) (lf 7852630117)) (lf 141304224768245))) (node (node (node (lf 1122313) (lf 3522847) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 94568201322520) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 9298276019115222040654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 1062953972912341040) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113811198713999) (lf 3391829) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424767508519) (lf 100062001020958) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206549) (lf 1004417078864248894) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856913489) (lf 8781587031169715273788) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372719) (lf 864791195288076342) (lf 106115691372719) (lf 106115691372719)) (node (lf 1728715) (lf 1153024868229808142) (lf 1728715) (lf 1728715)) (lf 16712130743)) (node (node (lf 127005875314855) (lf 783705503086919696) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745161) (lf 918834385984782390) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 8707718976887310499876) (lf 1892455) (lf 1892455)) (lf 9445872513899808129212)))) (node (node (node (node (lf 1204357) (lf 9445881518900173848766) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 819734303461523472) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560226109437932765320) (lf 1144046255204073530) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 9002812839971183280166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1369155863667154990) (lf 1134990677303361560) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 62127843434569) (lf 140752454844436) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 1071954575231483954) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5436219409) (lf 3162467) (lf 5436219409) (lf 5436219409)) (node (lf 4362543129) (lf 1080969471201902622) (lf 4362543129) (lf 4362543129)) (node (lf 2023641) (lf 801715504221143048) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014928) (lf 1153051260133146692) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10478164998019837231116) (lf 13087014942) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 140750441922748) (lf 131952670539872) (lf 140750441922748) (lf 140750441922748)) (node (lf 138553297895628) (lf 7010609506107596963860) (lf 138553297895628) (lf 138553297895628)) (lf 141303956185305))) (node (node (node (lf 4630814725) (lf 1157563659344281792) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884139) (lf 927820694518611984) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551710789) (lf 9150666030031676768320) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 846770192460939306) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 3522875) (lf 13624270987) (lf 13624270987)) (node (lf 3825623061) (lf 95669054717982) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 116010422517808) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438291535) (lf 9003074055346641010738) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532541) (lf 1144026463994478622) (lf 532541) (lf 532541)) (node (lf 5973385241) (lf 140746883989516) (lf 5973385241) (lf 5973385241)) (lf 8389566579)) (node (node (lf 532497) (lf 105559559266368) (lf 532497) (lf 532497)) (node (lf 125908377215173) (lf 138550008840288) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1153014974101405732) (lf 1925351) (lf 1925351)) (lf 17114833147))) (node (node (node (lf 4764852231) (lf 3244303) (lf 4764852231) (lf 4764852231)) (node (lf 34637904994343) (lf 954846689523646488) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 1080976068271931468) (lf 130305886822541) (lf 130305886822541)) (node (lf 7181262891) (lf 1098976173398310960) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852236821) (lf 954858784151683102) (lf 7852236821) (lf 7852236821)) (node (lf 942163) (lf 134155384815672) (lf 942163) (lf 942163)) (node (lf 140203773452463) (lf 140751447654456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691175955) (lf 3375485) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956079) (lf 1117024657037197342) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007699) (lf 1153011674090078222) (lf 1007699) (lf 1007699)) (lf 1135041812513980628)) (node (node (lf 1026915284316102788) (lf 136352529055840) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15503843527) (lf 1135002771931267118) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 846766893926121508) (lf 6778560549) (lf 6778560549)) (lf 139105067180221))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 7084369463003828371480) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 1144030862041153620) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722662989) (lf 1044949469739221040) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 927837190414786698) (lf 3539285) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93696104730989123407855638) (lf 1144014369366392862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 140752455188542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 9003056046445689634876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118757524684948) (lf 107212048171024) (lf 118757524684948) (lf 118757524684948)) (node (lf 105565935550638) (lf 11275075642) (lf 105565935550638) (lf 105565935550638)) (node (lf 2056347) (lf 738671706507608084) (lf 2056347) (lf 2056347)) (lf 17114783927)) (node (node (lf 819750800968704134) (lf 900799095143383056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485861384) (lf 1116992771199860790) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 9002893903664964468772) (lf 7986798631) (lf 7986798631)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1597575) (lf 141304359002305) (lf 1597575) (lf 1597575)) (node (lf 96218878664843) (lf 7379562399781945344016) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 8855337980866691924032) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1044926379994841126) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7379454317793767399556) (lf 3424565) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369155863667154960) (lf 100066832859166) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843434513) (lf 116009483042852) (lf 62127843434513) (lf 62127843434513)) (node (lf 130307497500845) (lf 7674692309255023198258) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697043081) (lf 3342691) (lf 114908697043081) (lf 114908697043081)) (node (lf 94902964506261946789871642) (lf 918844280247222302) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728663) (lf 8707709954294892953608) (lf 1728663) (lf 1728663)) (node (lf 1153054011731804368) (lf 8781713142954398154832) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 253969) (lf 139651063988254) (lf 253969) (lf 253969)) (node (lf 565315) (lf 1144046258022760560) (lf 565315) (lf 565315)) (node (lf 778271) (lf 1153024868632461332) (lf 778271) (lf 778271)) (lf 1121531563521933528))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1116971880478933008) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 8855355999663247949896) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835670185) (lf 6936777505910978658346) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155085) (lf 3440961) (lf 1155085) (lf 1155085)) (node (lf 7852236851) (lf 109962706092062) (lf 7852236851) (lf 7852236851)) (node (lf 114912858284177) (lf 116010422566962) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 855787287454646328) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704458261) (lf 3457393) (lf 5704458261) (lf 5704458261)) (node (lf 12886450348) (lf 1117005965339246622) (lf 12886450348) (lf 12886450348)) (node (lf 8120901705) (lf 140746884055052) (lf 8120901705) (lf 8120901705)) (lf 8121131093)) (node (node (lf 6510092313) (lf 1080971125838446656) (lf 6510092313) (lf 6510092313)) (node (lf 8412670172896167502018) (lf 819750796135940142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1098968476816900132) (lf 1925315) (lf 1925315)) (lf 17114816747))) (node (node (node (lf 10134560903) (lf 3391773) (lf 10134560903) (lf 10134560903)) (node (lf 61027123601455) (lf 1134990677302820888) (lf 61027123601455) (lf 61027123601455)) (node (lf 8707854109071898132620) (lf 9150666036628746534988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 129749620293680) (lf 15906726059) (lf 15906726059))) (node (node (lf 81604190059559036492267526) (lf 3490125) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11363716799950563344404) (lf 1135002771930857502) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1728659) (lf 1062965523153518652) (lf 1728659) (lf 1728659)) (node (lf 8855513644349823500462) (lf 140753326932024) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893319) (lf 3473789) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705591) (lf 1144050653250650142) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 140747018207246) (lf 1827037) (lf 1827037)) (lf 8121147447)) (node (node (lf 56628540203047) (lf 1135043458626453624) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 100062001053750) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1062939679261130788) (lf 15638241445) (lf 15638241445)) (lf 141304224653501))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 92918464454791) (lf 92918464454791)) (node (lf 105015105872015) (lf 83569326637080) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 1117024657037197408) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144652) (lf 1062977062656868400) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 113254932627486) (lf 100617327796375) (lf 100617327796375)) (node (lf 778329) (lf 140752455336016) (lf 778329) (lf 778329)) (node (lf 13577312605488510992432) (lf 1153051259596275772) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 253979) (lf 107214061027358) (lf 253979) (lf 253979)) (node (lf 139650796011694) (lf 105564391342144) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321741) (lf 1153011674492731412) (lf 6510321741) (lf 6510321741)) (lf 66528306077753)) (node (node (lf 1035927981531652230) (lf 79171279896592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 1080969471201902650) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 9003056033251550101540) (lf 15638257863) (lf 15638257863)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 873778601320824964) (lf 141304224751857) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128654538801323) (lf 9371810759746200797200) (lf 128654538801323) (lf 128654538801323)) (node (lf 13893214411) (lf 8855355995265201438784) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 8560136018197622521894) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2885902347) (lf 3424567) (lf 2885902347) (lf 2885902347)) (node (lf 133602945163411) (lf 112161460944926) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192781) (lf 1098994318561935396) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1153024870645727282) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114358941237388) (lf 3309929) (lf 114358941237388) (lf 114358941237388)) (node (lf 94905178115550791936065562) (lf 1117002666804314142) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2023623) (lf 8559955859918876213260) (lf 2023623) (lf 2023623)) (node (lf 16577896691) (lf 1153051262549065832) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362330137) (lf 131954482937968) (lf 4362330137) (lf 4362330137)) (node (lf 1613893) (lf 105564659777600) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 9002947938064399990804) (lf 843877) (lf 843877)) (lf 8523849851))) (node (node (node (lf 11074183301) (lf 3227913) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 94568200781848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 9150539933640156676168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 140748897321002) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112709673787531) (lf 3227973) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094107685) (lf 136350985551902) (lf 4094107685) (lf 4094107685)) (node (lf 132505178579089) (lf 1004407182454145074) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058063) (lf 1098981670956531768) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 1080980466318344222) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 8781587004781436207116) (lf 14564368537) (lf 14564368537)) (lf 139104664576213)) (node (node (lf 319523) (lf 112163273048140) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 1080959575597203502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 7010564478907416199204) (lf 7315726437) (lf 7315726437)) (lf 14020088513050675216444))) (node (node (node (lf 13355835527) (lf 3408159) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 954855490180513816) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 1117005965339394126) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1062952873400696880) (lf 16846250155) (lf 16846250155))) (node (node (lf 96216999387275) (lf 3490127) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638441930791) (lf 900819985864507422) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 140750105501756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1153025970828460092) (lf 1974385) (lf 1974385))) (node (node (lf 819738705199775878) (lf 3383707) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307647519) (lf 927837192024866862) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810587) (lf 1153019370671587342) (lf 1810587) (lf 1810587)) (lf 8523800631)) (node (node (lf 10847144912192639614982) (lf 7084234350616960499728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 7010609514903689986084) (lf 16443547845) (lf 16443547845)) (lf 139104127525053))) (node (node (node (lf 92918464454789) (lf 3162411) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 9150449835259330035736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125265038) (lf 1144050653250650208) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 140753326932016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398543) (lf 3490139) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974220161174) (lf 136347495383070) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680007) (lf 7010393326728413020168) (lf 680007) (lf 680007)) (node (lf 132507192107241) (lf 8781587032269226901566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959676955) (lf 105557613084702) (lf 3959676955) (lf 3959676955)) (node (lf 4362592313) (lf 109962437853256) (lf 4362592313) (lf 4362592313)) (node (lf 8389369941) (lf 6936777493816350752788) (lf 8389369941) (lf 8389369941)) (lf 13872496543863466033208)) (node (node (lf 128104447385737) (lf 1143993478645268496) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 112156629106746) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 6936741474914936373286) (lf 16040911015) (lf 16040911015)) (lf 141304358953151))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099734106334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691563656) (lf 927836090902626320) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107132035209) (lf 138546787385402) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 140748628820006) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110511187435657) (lf 3178801) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446959) (lf 9150539907251877609496) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 140746884374540) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 882803388063350834) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398541) (lf 3473761) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639543) (lf 927847081589604382) (lf 8120639543) (lf 8120639543)) (node (lf 1777875) (lf 855758700152225800) (lf 1777875) (lf 1777875)) (node (lf 141303419347177) (lf 1153052359242137662) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 499733) (lf 116561319460894) (lf 499733) (lf 499733)) (node (lf 11806208975238779568176) (lf 1080977171541786702) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 855765297222058004) (lf 14832804045) (lf 14832804045)) (lf 141303956300009))) (node (node (node (lf 2483134469) (lf 1157564759124410560) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7600977371862391160848) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 1116998268757999680) (lf 15772246155) (lf 15772246155)) (node (lf 132506789388457) (lf 1153035864956862502) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3391803) (lf 13624254603) (lf 13624254603)) (node (lf 133053122240658) (lf 136350717116446) (lf 133053122240658) (lf 133053122240658)) (node (lf 62127843385361) (lf 140748897542186) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574799) (lf 9002893911361545863218) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 499771) (lf 1080976068271767582) (lf 499771) (lf 499771)) (node (lf 6510288981) (lf 1153012773467504652) (lf 6510288981) (lf 6510288981)) (lf 9224480056519836713138)) (node (node (lf 204817) (lf 107214598307894) (lf 204817) (lf 204817)) (node (lf 97926681115943859833552900) (lf 116559776055380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 6567806592340562624548) (lf 1925349) (lf 1925349)) (lf 8523833403))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994347) (lf 900803493189894168) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724033677) (lf 927853679867445324) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 97860293378096) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 3424585) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852204053) (lf 864786790262095902) (lf 7852204053) (lf 7852204053)) (node (lf 1080978823360086160) (lf 116011227922488) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140203773485263) (lf 1098986069003108408) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558434312324) (lf 3506553) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356211743) (lf 136347495694366) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 6567779558648170446862) (lf 761931) (lf 761931)) (lf 1135043461982863588)) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 9371810776238875213870) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 8781451909986754379812) (lf 7315693637) (lf 7315693637)) (lf 141304224768189))) (node (node (node (lf 9739988966106397196292) (lf 3277089) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61027123585039) (lf 6715398552731947221016) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929432590) (lf 1080980466318442580) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722712141) (lf 1071961172301299760) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 783705509597364358) (lf 3424597) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638307581975) (lf 1080963973643681822) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 1062953972912513086) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 1153035866433257532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 3539327) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200686117047) (lf 100066833203254) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 1153051256509267982) (lf 2056403) (lf 2056403)) (lf 17114783987)) (node (node (lf 100617059360903) (lf 819734300642754576) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 927841585239539766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 8781505953182282924068) (lf 7449944167) (lf 7449944167)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1597573) (lf 9408965512754617893054) (lf 1597573) (lf 1597573)) (node (lf 10994520702000933650442) (lf 9371765723749927010320) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560262138234951729288) (lf 7527172407557188288576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196226605860044900) (lf 1153019372282200102) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7379454313395251101828) (lf 3326257) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369155862660497424) (lf 1143997876692320280) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 44535523123217) (lf 116009482977316) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057627309) (lf 1098976173398360114) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 3195235) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120705081) (lf 1116998268757737502) (lf 8120705081) (lf 8120705081)) (node (lf 1777815) (lf 7010564463514253410312) (lf 1777815) (lf 1777815)) (node (lf 1153054011731837160) (lf 8707908152260916215888) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 4228112399) (lf 131954482479134) (lf 4228112399) (lf 4228112399)) (node (lf 140750441922748) (lf 136350717116512) (lf 140750441922748) (lf 140750441922748)) (node (lf 794719) (lf 8560136008302017871892) (lf 794719) (lf 794719)) (lf 9445854497302812360920))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 8855364976076177129488) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710733) (lf 9372026958916594040896) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803273) (lf 936842186350526506) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3350935) (lf 11476885643) (lf 11476885643)) (node (lf 7852204083) (lf 100067101294622) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595533) (lf 14160429104) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438094895) (lf 1153051258925187122) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 954876376337989662) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 801717703244398604) (lf 6510288969) (lf 6510288969)) (lf 68727597867093)) (node (node (lf 794641) (lf 107215269396544) (lf 794641) (lf 794641)) (node (lf 117111478853765) (lf 139649520484448) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 801730896981262372) (lf 1990887) (lf 1990887)) (lf 16980599027))) (node (node (node (lf 2617434119) (lf 3260687) (lf 2617434119) (lf 2617434119)) (node (lf 26941189316623) (lf 83569326407704) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1117004865827766348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 140749434142768) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3391821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852040213) (lf 95663954444318) (lf 7852040213) (lf 7852040213)) (node (lf 1745107) (lf 17181696056) (lf 1745107) (lf 1745107)) (node (lf 140203773255855) (lf 1099005860212703288) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691241495) (lf 3391869) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 1135039055815114782) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 6936723447322287325198) (lf 1007691) (lf 1007691)) (lf 1135043461982748884)) (node (node (lf 125355601207428) (lf 138551552344160) (lf 125355601207428) (lf 125355601207428)) (node (lf 13893165191) (lf 1144009971320225838) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 855774093315080228) (lf 15906709733) (lf 15906709733)) (lf 141304224719085))) (node (node (node (lf 9740205143287027277830) (lf 3309861) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015105904783) (lf 7822239225953552613400) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 9150666041026793046100) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 1062963868517138480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837190414786694) (lf 3359063) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93696104703966975552176150) (lf 105557411708958) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 140752455237700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 1153049060572987452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972861642219094152) (lf 107212584501272) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139650863194294) (lf 900825489865244736) (lf 139650863194294) (lf 139650863194294)) (node (lf 9224371956932425629850) (lf 6936714443421567451156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16577781943)) (node (node (lf 1035927981531660455) (lf 918813493921300496) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1135007169977778230) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1153029267752779812) (lf 6912794663) (lf 6912794663)) (lf 14093884496544902398014)))) (node (node (node (node (lf 1204363) (lf 141304358969585) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 7527136352371890192400) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302231115) (lf 9150485886046581620800) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 140748628885542) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1006739467) (lf 3506485) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 11274764318) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 122606552809508) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 8707709977384637136946) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724123619464) (lf 3178857) (lf 79724123619464) (lf 79724123619464)) (node (lf 94905178124558541550665770) (lf 954873077803057182) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827015) (lf 1153024867827154952) (lf 1827015) (lf 1827015)) (node (lf 1153054011597586640) (lf 1153051260938453072) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 532511) (lf 107214062026798) (lf 532511) (lf 532511)) (node (lf 1614019) (lf 95669055127598) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 7231979442191768993812) (lf 1827023) (lf 1827023)) (lf 1153058410315186392))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 1134986279256850448) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 927851480844189768) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063176) (lf 9002812842170206535722) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5167521805) (lf 3522881) (lf 5167521805) (lf 5167521805)) (node (lf 3422855189) (lf 116559775957022) (lf 3422855189) (lf 3422855189)) (node (lf 132505178595473) (lf 122607492333618) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 1044938474622779448) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 16913006781) (lf 1135020364117164062) (lf 16913006781) (lf 16913006781)) (node (lf 8120901657) (lf 8560136003903971360780) (lf 8120901657) (lf 8120901657)) (lf 8389566549)) (node (node (lf 6510092305) (lf 1116999922857476160) (lf 6510092305) (lf 6510092305)) (node (lf 7822338331541218279556) (lf 9150404811357684154414) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 140748494602276) (lf 1990851) (lf 1990851)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3490077) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 1143997876691779608) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 9298276018015710412876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 134148203675696) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723237347941498886) (lf 3359055) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11363716799950965997588) (lf 1144009971319816222) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1744981) (lf 1062952873400983612) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 140753863868472) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282175639) (lf 3506557) (lf 12282175639) (lf 12282175639)) (node (lf 34638576082975) (lf 1144052852273938462) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810643) (lf 801718802756026382) (lf 1810643) (lf 1810643)) (lf 8523800691)) (node (node (lf 10846928735012479320070) (lf 1144052856904466556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 1116992771199549494) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1071946878650089508) (lf 16443613413) (lf 16443613413)) (lf 141304224522429))) (node (node (node (lf 92919001325703) (lf 3227943) (lf 92919001325703) (lf 92919001325703)) (node (lf 131404458746023) (lf 7822284261949826400280) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 1135039055815114848) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 1071984262045827120) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 26939175854093) (lf 3359067) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 116553870163998) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 140753059438696) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 9003083068043453907004) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 221203) (lf 107214597963806) (lf 221203) (lf 221203)) (node (lf 1581121) (lf 1080969474960392256) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 855765297221992468) (lf 8389402717) (lf 8389402717)) (lf 66527500640313)) (node (node (lf 92919941079177) (lf 1080943082922557456) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1135012667535654970) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 9003074047650059616292) (lf 15638257831) (lf 15638257831)) (lf 141304358985975)))) (node (node (node (node (lf 1089541) (lf 141304224751809) (lf 1089541) (lf 1089541)) (node (lf 1053937981860438154) (lf 7527172381168909221904) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 927847082797678656) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 8707709970787567370278) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5033517067) (lf 3506487) (lf 5033517067) (lf 5033517067)) (node (lf 12215279762) (lf 113260972589086) (lf 12215279762) (lf 12215279762)) (node (lf 53331750395921) (lf 1099000915631702052) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368015970476) (lf 8707718984583891894322) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114358941237384) (lf 3342697) (lf 114358941237384) (lf 114358941237384)) (node (lf 1548349) (lf 1135017065582231582) (lf 1548349) (lf 1548349)) (node (lf 1630359) (lf 6567779557548658819084) (lf 1630359) (lf 1630359)) (node (lf 16846332147) (lf 1153052362060709992) (lf 16846332147) (lf 16846332147))) (node (node (lf 6509813785) (lf 13087637600) (lf 6509813785) (lf 6509813785)) (node (lf 46734412161093) (lf 927851485944463432) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 9003056024455457079316) (lf 876645) (lf 876645)) (lf 8389615731))) (node (node (node (lf 13221666949) (lf 3293449) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674252) (lf 783709901133430808) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114897932) (lf 9371900862525073948744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 8707709972986590625834) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112711552835723) (lf 3293509) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094107669) (lf 138550008840222) (lf 4094107669) (lf 4094107669)) (node (lf 132505178546321) (lf 1098994319501459506) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058031) (lf 140750105313336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 3375481) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244527) (lf 1117009263874179102) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885001) (lf 1153049057351761932) (lf 16711885001) (lf 16711885001)) (lf 139104933028069)) (node (node (lf 352291) (lf 1144026468625399884) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1116988373153038382) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 7231925407792333471780) (lf 7852597349) (lf 7852597349)) (lf 14020088513050138345532))) (node (node (node (lf 11208417415) (lf 3440927) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743823) (lf 92369178066968) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197556295) (lf 1135020364117311566) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 1098981670956531760) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 3539279) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638441930775) (lf 918834384642424862) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726246480931749908) (lf 140751649865788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946281) (lf 8707746011679214305340) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 69823216672815) (lf 95668786692142) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827027) (lf 1044913185855307790) (lf 1827027) (lf 1827027)) (lf 16712130803)) (node (node (lf 100617059377319) (lf 684626314640162832) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745221) (lf 9150449851752004452406) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 8707709969688055742500) (lf 16443547813) (lf 16443547813)) (lf 9445872513900345131228))) (node (node (node (lf 110510650499205) (lf 3195179) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 900803494800850968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092016033906830) (lf 1144052852273938528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 140753461166128) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140957193) (lf 3318163) (lf 1140957193) (lf 1140957193)) (node (lf 1107986125593821334) (lf 138546787074078) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974931) (lf 6567779555349635563528) (lf 974931) (lf 974931)) (node (lf 132507192107217) (lf 1153035866567475262) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959644171) (lf 107215269134366) (lf 3959644171) (lf 3959644171)) (node (lf 4362592305) (lf 1080973873006903368) (lf 4362592305) (lf 4362592305)) (node (lf 761941) (lf 7010564470111323176980) (lf 761941) (lf 761941)) (lf 113643491687329514818043960)) (node (node (lf 92919873962120) (lf 864783497096069136) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912455598217) (lf 113256140750906) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 1153014974235623462) (lf 16577781927) (lf 16577781927)) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p30213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409626790249fbb133c7ee4935926e24d2843c50f0a421e4a842c58b0d161f7a841c7630c2e1e3a840c58b0fbd13a61d684e8a0ff06c455c50358e8240d283ec81d0e25253e3be82fb85f6253a83dcffd116541e6831877ca0ef10742b75075827a0072839c6c3105941c639e85b885f725444a042f985f2148417d506f90ae242c4ab506d8f461cc4835c3290f79412e3b6904aa0d3055c29e816ca097166440a904aa0cf132c39784dca03f034480f5065810e3d12831c6151281418603d80730039417e41083929fe71d4c7f9505d85da416e18c90599136415e4a888a6a0ab1e74800489992ba2262829c6c920a123be4ae88ef0a0941463b3876b0b7113b629e84ec916f22e445b504f92c6236e49b88daa09b12f422a504b8f5a2022824c7310ef93cbe3aa83071e5d411e295858509961cbc3de818709b9411614c8172a08714d4820c60d0f0140462c98363202140fe29784a30b3540f6053801ca07712dc23e50398eca1e4a81bc6230b7219e43d887de839717540e550358b1213b2819c0e50959219645c8864a063021c31d489d928a2272817c7630ebe16e2816c7b50f6616e2815c4d30f661c9a814c4cf0b0e13b2813c4cf09d940961d484e8a04712c420e8450a043105422b501f816a045a80ec4cf09d1242648589089fa3193c37e8fd0812b049c14f40938126002404a4fed8c463fb280dc6c90d9a16e280bc8170ec2166439c873f0f5a405a80cc2991d25405e40390158d6a1aec2dc50138a8605b2808c6a90fe1403e2a18fea914322e4450500d8a7e18bc3cb48e596b22392805c655043d4026480900792ba256a802c62f0e2d400e2c5868b0fc940062c9875d06c21fba752c3511d493ffe1e384109ffb25444a74ffb92a63fd426e4ff991ce1ef44a289529fef0a641694ff5928a239a7f9c5930f3a3f843f78ff1929e2d664a8895e95232a440cc8b589fdf17c44034f419e82253a7f6c7610b32185c2dc87b50d6a201a7f5c15702d93fa626787430cae16e27f3c7390e7e16e2431c90b10c521564a888549fcb242448589469fc7055c3b682fc9fc31e743de4fdf8a761e4a0e1c02d03853f762c383a909d521ce035860190e6252441c45ff8c0217fc2914fdb8cb61b4a7d1c6011f453f662d9812b05493f5e02b81f090a7242c4294fd58a3e102a7e9c5cf0c713f462e7869c9f9f1954052822f04413f3602d80e69efb3df44354fc78bee3f1a350c7d90bae1a827e5c53f0a453f262a1816e88b317f432d845903e93f1e02d81f49f8b150c3b087949f8717743a34fc18c92098404d82129f7f049c7ad4fbd8136096c1094fbb8eca3ee629f86350f293ede1ca8437074d22fe47f88be9f6b3ddc4344fb3824e00dc0a04fb18c8e19da7d7c5f30b713eb61e5801c854f16b42d981f500260a9a7d5c011002e07d42d782a69f5314e42914fa78ba218ea7d2c03f09ce05127d1c06103e53d2601f8f489f431c841504f9f84ee07d23ccc38505191e463c8850d0f31246e49e891a9e6717f402d8f328d47171c3514845929621127cec58b0fc53e6e440882f1eb13e6632d821c9f2f03dc1454f878be21c047c34f9590e625247c9c88705153e462f38f8f8dce183a7c6cf7105250ef61cb844d07791fa62b484548fc31f842ad87e89f170e5c1de4f8980c2148a7c3c7ff0da53e162f8863a9f073df449146a38c8e06fc04c84370d453e0602d81f09eff21147bec94b11113dee05586d88d471a8c1094f7980260512494c7311e6920d641a89289eef25244394877808217840e7482f905e21da48ac5a3106a2452496c03903a1219e49688668bf7177c0e8405d8732017423a85fb07a53dd632382108ca71944329856e9ec73d8c0a24f73851a3dc64398949110d3dbe0ad83009edb1f4c3c487469ed721d443fc94b10fd210e43e88429ed30e5c02085e107713d9e3ff882a9ecb0e5c02085e1077521f64a4887c9ec7055c29e817088b3004410f445388b215642294f6188421152424c8ff109122f649e88bc9ebf00e40644f5d924a21b649e886c9eb71c841524911905e24442d146a38cea21f44a48920846f08dc34fc69f0b4e1a8a7acc1bf0096096c0ed485b92ba216a077c5d90fbd03b6076801101dd28865108f5b1eb212642418a2e94433d747ac8a25090e28827aecf5d186a122461c4f5d894212546184f5b894e126c2478c489eb3289c515848d143d3d5e02485e903b53d5610281ff0baa18da7a9c0b10add3d46055865504453d3e4a1894511693d367a68a9a919324dc4644f4d954e183455246418e1618fe32085a50c7d10061368f4a87e310041f885229e97196c36a441387920f2c0fa440d8826142c2064f49872e139c2ee83bc8caf196432b856e9e8f15040b74f458a8205c27a1c9030c2b254447246138c2a16743094f4192a2240a79fcbeb0cde2fba46ec417087520de41b88dc895b165c1e3841d095a11e279ec72505491b6632d82228daf1b642d686d69e771db41b84f398a8605c279bc863121625920b9c17b064e0c620b4c1730a1e05a279ac6470ce53cce13c81f48d23174431b467f8cfe1a442dc4f3186060cf4797c29905d93cb628e850d0116103a5efc29906420b4a53eca7d061a0c145ef4a7d94fa0c0c53940a78146029c2b74f2b8b4e3ca601e81d09e4f049c1514f258376070a791c0370195) (ReplayFast.packedGroup 6 0x9cc7a54fc980ee05547e4516f810e05a28b6c6c1100d42ee34290baa2d7105c45751698ebe1c9a8b3c68b097a1c5a8b2c03b076d40de2a19036a2c70f047de51618a86457e3188796a2bb021410350e78ae6149c24b839f21cd456e071801ca2b318c43c851578776176422a5037903a40da893d1270fcd455640b91538ec21e5a8a8c08502d1453e40887ad229b1d84403514b80ca05a28a4c08502e1451e23380f90df1423e285908ea28b1d7487151438c5616e28a0c633097e1034103803f227f17847c5513d8a822074806913b8a4205c289cc8db120d44de30287788d931b343648fe6a26b0e74394901ca267236c4b187f2a26341e426e512f80760ee2896d0b90f7144ae230904f0fd944a62be81350e6e1372893c56908ad44960f2876f0c05448e3ce91158ea64452890c0130281447e46d8860a23b42a42b7511b8d521fc288cc79d0fd9445e281877ca22b1a9c3f65113883e16e2888c67f083e113a887c54f0fd9443604183af0815442e29b83112159442632285bd0c2219d44868918a20f1e74882c7530fd9440e2658411081a0efc1ce88330c2a1362880c017028120de41b8956a1ff1e9c87ec7530fdd11ce32b8473085143ee1e38478a1f342a43f150f78842114287ac3c108c543ce47b8918a1e3175c34d493782b624da85fd025075242fa7a1cf4309b143be3e6856ea1db413c23050eb91323cba868c5730e6a4342874c467209e1fc2873d09b0c2a240c2cd501f88c6407c21e50e58ea6438e3ce87eea1c301941f450df8bba0ee286ec7290cc61f0286dc0d10231436620e8476a1af03441e084668e9f1aac23347498e9e16a43a44f7d9e4a3df414a50d58b863c92869c5730e5e43462cd8f4309b920c641888f8a19f1db440450cd8ba60ee2865c58520d71e8c83550bd83be0c027b7c1e31edd40ee81d8778a16301042f081d0a07714041f34fed8f5a201a7f4d0bd100d3ef620b84609f6f1e541ce860507cd3dd680e8bdf807e0ee25cec6a906be1fca4aec1df05f11106220856e92a31a9c230494b8f3a40424a4c7650f292516018803509d5250e0ad893d80b2148a49dc3b1203924de0ac801c925f16445ce492b8e763fa2468c53d11a1248e2a090b0923f205c7f648e786062f7a166c2cd11cd244e2cb903a838717340e1490f837a3ef2485c5c71f6d22e60df8f7483af06f40eb41db837a076a0ecc1bd03b1084e0df8212841f06fc1074211837e08421d1c39507450e961ca83a4874f0e541d344638b22118a26ec4cb09b9136626584d889bf132c26f459b8b1e166a3f7c5930fdd06462ca81908fe3164c3f847ed8b261fb23fac5930fe9119e2c8846688c3164423044658b221192456c8b9115923d648588f49187242c46148579216215a465c90b119520f649e883c914724f445148f7929623da45dc94b117521ae4a5886a921b252c49148d3926e234a282c9450a0923ce4a28942912b251444a48f192a223c2467c951119d224e4a888928e37257438d48af92ba23ca452c95d11490f1645783c491ff22bc49748fd915e247a470c8af11c1230645788c090a323fc428483f91fe20fa2d1c9490b4523ee4a4892a90972524425471b92761c6a2d1c90d0b4523e648985a291ef243c2d1455391f6154a47ac8fd0aa523ce47b855291e323e42a9450591e61412461c8f50a0920ce4788504878b230c1e240079066001a864c5e903bb06f40ee503f8b1e40fa7b6c5d11ed9409629c858720491fce2c987f289d316242744fef8b323fba850c54321413f060df8fc0880317f420043b5872e0ed21ddc39707751c9e2698726825b135409644f1899e13c2275c4cf09d513be26784ee88530e6c21443b7872e0eda1dcc397077111e62cb847887a70e641e9447b8b2e11ea23bc59708ed11f62cb847c88ff165c23f480f8b32203a403c599100d202e2cc880aa18f055c79c48098b322022406c5991019412e1b3904aa0571d9c815508382a605aa81bc7930f22420c3af9036a18b0f2429150c3878e12d42084439882e10e2860c62f0f1d42fe3e7845289d3133c3a284e89fdf1dac7f750bd8e8a1cf480a50bb8cf241427fdc52102d923ae2cb83c70a450fb603287950c0a0fb2473c2c7059e3732468c16d02e204f483044db8e6e3fea21fc52909961614337839f2176136c47588e7121625144ab88d10f7e062421f50bb8b0a061c0c287bf087e255c46ac90b11a93fee265858506623fea85cd08d12ad42de2ea863a9ff71ef409d8ffaa16b103420585d10bea18e2859c087081542c625f808702d642be28f8410a15b1d4c3ce858506621cc44a787bca15725043bc4f4f9e9e0e1a854c7b10f5e16e2463c945118d429634290a490b322e442c50a7a0fe2aca852c6790b7141fe0cb907ea1471e0449f895b92ba164c4ad87ee96b31e9c2c983550eba1fba453cb59114d42863b28796a0431e9c1aa9044973b1bcc230866320412ace5ce81991565427e2cc86c1100e202c28e876d06da039481d509d8186007284dc4cb09b542661e083ea9267250c4a28932a06b14ec81a50978f2e17d429150959022424e3b087929063001c47f883089db133c2c484eca12315040438121023e0284067803b006e102c847c51f02d5423648588ea91af257446b5035899e40d2845c4fb09f20bc2844c4cb0a5604ec39a857f09b9)) (q (ReplayFast.packedGroup 6 0x4bde0cc8a96a5eb026c12492e5a5ca0a2a979cb7503322a62978c5fd1f014bbe2a18796a5db0afc1618de0a42f066455d42eb8276485a174c2eb0a060ba2904c1652411467e0118f248dff193c2fe86ff08da467a975c0271e494ba61ff8f68a5cf1924125828f25cb478410952e380964b8a7bfc28f1efe02e2971c5e925c3093c1478f7103b54b7e2ce85a10ce94b7603588c19182210296dc099048a084a159c2b31af60b246dc42b385660ac46b65059860a416296cc6af0fe14b5e1e0848b08c50bde2908807101217f413b82f703e9499639082a2a34316d493291a10da14b56017810f24dd30e661c8c3509163122618c49d18614b4e243848d186530c624884a3186130e6242849718714b463278698a54701540b292a2a59f14ec2c4874120394b362c3841d095e1a1c965c3b1089d44762c5911ca593100c2e9803507754b1e2e785d70f1d4b16297848b0b354b0e09280a900394b0629785770b354afe25b8710a2371e9c88d526180b6498295ec4910d4e13dc3f684f90a02166c89c846089ef258c4b288db1212118427b859aa2671a9c4a8875d22654aee29784a312b54ae610e8223014a090295bc0350ba6100c1dc52b58caa176c114869ca56718345be40cf844e00e406752b18356295a957c1ab14a148ae956922b168d4ab60cc92ab8356294a483c935120d4aa62c4858b1f154a9e2ec85dd0fc1087e32d821ea54b0f541d152a380620242950c531093a47b294fc019001e033a94ec9cd0c1a26e294dc44b09894a660c0856ea52f00548285295939626e424689c0a527066457b529184da3e62077c5890e8a03bc80e51eba3d61e02947c199035e27a291ad23515d14a36602829917d94a060be921506a64a02945c01702894a2640a8390a50f4a1c9448dc9058e35aa944c2c505863602943ce8f1af60b3c6dc528583322af2941c03702894a0644d9057062949fe01f801ca4fb162434287450fbd49ee405880d0ed640b28efc63323bd49e62ba859aa4ef1f142b752758aea12742cd52738aea125c2cd5271807649be05080caa4db0294065526b898649a638b846d0e1d43ce8798610a4cf00f402084eaa4cb16c42da86d4a4c7169c36a526183ea1dac2fe880e9fd31f947f487e2a4bf153c230525d8bae1d1a92bd01d24ae409a92dc2a10e4a1c8c4045259a04e40740939257807e050292ac4bf0c661042929c42500393f7629c8fdca4a314e4208524f806e00ec27550ed8d5e0f0420b90ed0fe93fa63d690bb1fd149362e78202a4974144406524981ba038400e52478f461ef2922c44d0241490e81690539012414c405524191fa21c291fc7a712b548f6287851f081d48ee25d840ca4730f3c0718478a3c716cc3a548a196b222848f152378eaa253a176c2b505d948d614c8afca467465c1d15231897e0482917c17d06521e8c6cc489f86a6053c90a817d113e218c0c8522d8efa0bec3e1522b83262a2a914c58b0d2e1f928f2d08902760c9c14c91e4a44f18440359021907e2472453d021114e2d62912c46d0989416e20b846492a3126420b83c112a110fe24c843e9b330a641a9905b2429351609d8d45031e3662461c8c30f01488e46283e8a4431b0c387521f8f4619bc3df5215829e485290ec5b30d39486e14c835306523a4a90cc0d3237b46f40c852178e6e3662533c35714cd48561a98f2ea42715dc4a748f591ea255a908c7b5101d483e26e91e5a3ca0b4a906c2730435211e4368846a41747947fb494f8e62253a904c12302b9481e903836306b22b62903cac306b62ec2902d20306aa0d84562520386ba0d441af8b00880b14c42025201807e3e2a8ffc0e5023d47f63f990090b351016295853715090fd620283f50a4547ee2fa85f30a4547e62b984dc8a672a1c2998c68a38717448e151f7853228320dfc1bf0385256e4ad859aa3eb16641ba51f38ae644c28f8c7350af644c28f7c39f213547b63be91eb9fca166a8f4c7530eaa2fc28f3c22f201522864508966a3cb423444b51e386aa3cba7fbc3291fed253e4a7906ca0b3052c14c83550eba408482c82eca3c321fc44451df878e12cc20851dd8116055c7a251db906a19d28ecc6c31019475e3ce835b21963fc43f751d58d8243628e9c6c3101547463b291b492b7256c48041478b161a2c2274143828e00340a151cf80ca081a8e6d13908cd472e2fb81f4a3930d941c651c79ffa1ef28e2c0ab0039470e2e787e0a38311b426351bf8f3a136a8ded11f08cd46ee3d383590fdd087e052821ea37300d47c551b7873615ba8dac823201946ce3608476a3631cdc83551af8be240b28d6c1e7003946ae404880d21261e5c3da87b3235317c42e885b8a2370d6488d51a7a05a201a8d2c1df04010f16310862d0b71001e1e28006a34707840ff51a186d22022849c819212523e647c88bf0745467e13c86d4a33b1b3c407519b8c6a1e5a8ccc367205a20228cbc8c110e11b2e36586c70b714656813901d0fbe04fc8c9c5d9077146461e98522a31f04ec6ca518d929a1ee28c5c4d92313418c3bc49478f4622ba461c8c3128d461e0a790550eba46162828960a307174434891818b5e1d1a8bfc31912b322b44ac517d8842115a38fc71f0e8d45ee2c48741206d032605080c8a2f30c1c3be51778a3a10428bac3c708ed45ce0ab81708cff19fc85487dea2e3) (ReplayFast.packedGroup 6 0x4c9e1c083851cb92f661a3834117b106de99381b716014f5619787310f794f4e1c3907b0f7523de355905a8cdb1cc433787ba8ccf19b433388f6a7a314d42bd839f0e6a462a9e7c77905f61ee29e6c61b0c4e40b29e5c39909a2148a9e4c575207d4f1e2cc84cf0b121eb405353c58176030400e50838a7a04f484153c39d923b5421b8d34a783169c2d6863c825b054c0964ffb8a1a3fea9b6c0e107964db29dbc157276e05c29dfd3bf07020e1473053bf9cb20e0c75f53b3810e4ecc9cb41b7868206da9dec053005e023a9cfc7ad0d86204c4034a2d894212742438a2ca693257c82b831880e3132c2bd88f080df01bc00080708ef71dec27c8782a09f1a9c3f9904f20b5251e0be8946a647055c8a452ed8a564e7a85ec36b0eda055c85e52d392ee0072940c0e521f712d487d477f8b020e7c3bf51ef8af647ba0dbc33d06862bb20d0c1b7034206944ef41b7949e06dc4ec525f85324a0290fc581243d36660be8d98a08314bc820513d811644f2868c53121a10c2e29b830aa413065c9a44b8786924c8a5aecb5d170d30e66188c38a40f12449694b9d8eba2e72902c2c725d914ce2028532a21b481c3f592048e3714e488644cd899a1c6a894c5992779434e2b990d2862f177418b42f780be0bda02ac0552411033e05280ce838714b489441bb8376070a485c02912151166136845889d314e427452538d4e497c3f8447d88fa11ec1e79252a0f31dac3b3902d202a202a7d4c4cf1f511dfe397907909b111ce24583c108c10fce2b780ad08e5016602c83f307a50c2e3aa830b0efd4ef626883990a861d8429153bb8f4e4af29dcc82307254ed69da93b905820b2c6ea53b99d723bcc1628ddea76f143417f53b59da637dc15e8ef2a76716c42d5863d273618e24e3c7350e62271a9d8c0850c753fe639b8ff8a75f149c2be872f1ff33fe426e53ad92be3ff43dc53ab9ffa3f829d4c33b07214e9e3b0881925dd4e9640c836907214e8e25d938aa7430e5c2db85ab0a7a1d1c80e539f8e5e15428d0c5b10ec220648d0539d8a86424a9ccc1650a453c3e7878e6d0dc63c429c8c753247d4a669438d89055635ca8d0d1a1100d1f1690693930f8a02149cc47c5a73e1f149069399272645449c885b10b560ccc9c7905f0c6e15042849298a54315d49505299801e006c00c8181028a49de1cb839b09a2162493b901c8f8b48349cc939322a20e5c007839b09a2006c00c8207273a05142c4853d02e2407428d87c525314e7e0cc899ea53b4a744e5539d801e16ac9c781d0a73712fc9c553998332266a9cbc397073215042075395a47a3d129c8c81f241a4e441c95393833206544b653918a86207c1cb92cf001e006c00c8181272205140b653918736134428d85210f261f2c3ed856ea41b0664906538f86660e4a9c6c85903194ae695c823aa7031db49c04147895e0e5c1cd8146a7170e5c1cc80870a82102a9c4c4b707360e648d95387833226529c2c53b09d54e0e2a184d107321d949c0c1570a454dfe1b38fe29d4314fc8cd4de79d86379c1558ea0a41b064c4b8514381be109423c512d902e4532328d2d10d32194440350d38a4e166a2a8c57d225a137218bc4e707750c5618b855106291f0e30f91428f771eec2a487c2973f14c486945098a3614240448170940f02ac9064a058b2e28145038ba5091e2e82503c493094a2e7a502c5971412281c2458a04a6fb06644f1529b8b2e045494d49dd93ba28f40d58ab893bb06640c98a64877b00ec2ec83bc8347068c4ee537b8d7e1ae42dc537986e2077c17f5377984a066458653758012002c0785373835e27629b8c16114b1479e05291e6a6df19842dc52e180964b827abc1bd1ead4db60f08062a6d7065c5a55369835206c452753678bee07ba9b2c26f04394d8e7da81d6a6c31a9438841cd8baa07f401981cca67b07ec99e535f90de20fc033535d80d620fc437535b835629529acc19915194d5e2fe81f2a6ab064c54647078e0e3f4a9a9c407011d4d460cc8bd4a69f066457e534d86ca0e2a2b0c5630ac21ae4330534b935e06644bf53498326066453c53478bee07ca8d6c21523594d1658581ab14894d0e0cc8bf2a6832c241cf8b02a6374c6c589533f86b62f4a99ec5f700ae07ca99dc64704254ce65e18199158d4cde614819916214cd62fe81ee97f30d8c5fc53338c8a19d2998c031011d2e268f0829096c717dc0f84b5d8b2e16645ae8b8916c52e56552819917192e262cb859916ba1aac5c44b5d8d521a9c5ae4b878b2e16645ca8b610d5e2e1a997c1050529193602380668c97192c32688f50f814cb67b88f96a65710ac2605329836206b44fa5327869e0d241a18ad8a64b06c4551532386c20d545775321961e4c7e0cc8c26a63b0124983531b86a62fe298ad31501714c662fe81f0a62f21ac444828ea62b06540d69313835e2c2a0eec04903b903a62cb80a101d14c46324821281d3043c074530f8dce179c308426580960994983530d8be2165c2cc864f0dfa1b42985c0f305154c260b08066a60f17ac0ed530581364b9a981c19918554c0632492e4a5ff1a0c2dc4a9384ae2a4a97ec83d1115276e47e887a81d3014c07441b39722067e0cc8aa88337066c5518a3b036627820cdc19b033e068c4ed419b94be066c50052fb8326066452f4a93952606645af52f996da))) (q (q (ReplayFast.packedGroup 6 0x136c3d18bf2827317649044007832e482400381318332308a003c007032e1dc42ca8587135a04c42c29103027214d40cc8bdb184a1cc41988307029e1d548bc860d245a25043318ffd15661ef4062854d11860f04a408c1ea2071dc40038131135a20b429e8197264618fc0cc8c2525660cc4a3d4131897604c24d6c007032e1dc42ca84bd135604c42c281390a6a06645ed873106620c1c856814f0eaa45e4615893f12823ff43de854d11de0efc1e091d5183d04c67ee813f026126ae29e8197264615460cc8b7489b31a3c120442d832e04e60cc8c12826314f42c384cf1fba0ea40439475027a102c28b8fad014e1084a4b404d8782120c1f440078326065ca59819914f226ac4d68c1b18461364612910317b62fcc3aa814f0e5e15ec337852b099616140ba85950f4610b41a9918d0aa24f3c42e88330322106420b81310272181c0268006a2071cbc612857b0eff304c2ecc15720c91366a5981970332308c295872f0996161460d819314f2165426c8bdb029e1d542ec84bf010e150488186050ef2462c49f839d11de0efc20545d98eaa308c2958c1b18260c1c3bf44d9832e064c53c815709b2419460944d98a561cbc2c28197073e13647fa89530bb152ce0cb819929662f6c9178bf2a96b038c9e254b3832e064c53c853d29634c8c5ba45d9a1962fca2ebc5d90bae4072a57c73122f146f624683c101a646f2a56c0c5156552ae246909887430e8441854a98d4a458aa53c809100e1b0c1b6544b8a3a1434319944a978f0d5c5e354a581a20472a51c14f032152861b393f8a93f23cc3bc549d810a0482a4dc3670721526648492c4a37b0d5c35591bc8e9f0f043a754518afa5142a4bc4bb292b0ea4228549392ae5246484903e80f701ec0b4548f897a0482a46c0dd022d455e8ab8450a91702140b8820703fe05548e55489888e4592a43c08503fd521603993c502394de69bc82fca0e71db41b5907297630d2c5d85483897a0472a40c41d096211521d7c0890241010e1d78945249e499c02151638906458aa3fd01b28b551f60ef876d06d60c02833c57d20cd48ee1d48087247551ee19b8eeea8f3031409054778a7a4c8aa39c0a102411c7e3a485690ab61c7c1d89472a8eb15a42ad902507521c7ca39c5d7089d51c62bb91ed8a6247b2a37c6c328b5445e27d91169f8713ac7e19026a8db24d44aa546b897e1c5aa2ec52120c94cfe27d945c8f07183429a88f30f061404821457b893215ea464c361267d15ee2bd839f0c1a23225eec30717b951a6197866ca8cf0554a14443b91c623a480388d308761fbaa32c1491e8d518e04591dea18b1dbc86253fb844e4fea464c5351191427e409909ea73f1eb4409939f06da202283dd07b070d51860ab808b1e8d50d6398873518d5462e295918aa26b1d4c0be835b0f4e50d487e895f12c2415c479877905820abc18c503b9ed244d41dc48c989b223a430a88c9128240eaa2fc65f0851517647991169f5b0e647d651358bb208ea3c1c8f3118e1e0c89a83e6a8b71db41b5880ea8b31db41b591d8a8af077c0ff545589fa23c2a29c76d100d514609a8ff88efb1d54184877ca89f173c31b4071882e01c2a26c34f068e2fc2031c063003942ee3d6881321764e7a839c80920e6203a0f1c745204d01d624380d311ed018e49b81e300ea038c1e78062a23f121c0698191223e23daa25c089082124ce3bd89330de5512620b88d7115e511e27e8fbca7df1b049f75445824211b408b544380724fd28c0c5a523010b2675e82c91bb10ace1598dcd1d060adc6c25441a2fe41aa3a3c5ab0b6e1d1aa0dc5a5283550fe2d585b10c6d50f68fd8636a87707fc7e38206a26314ac898443b8a9e10ea216c59502fa1e8c2165439a45e2fa2a1bc36923b14a9e18082f90ed20a92918c08724610ffe1ff83fd040e44fe020913e8aa714142a943b5a54e0ed2a1ac7530f4e0d6c8515433807a073a8ffc4b523fd50c61378f5083a300f40e8542f8142039a0f7c127054907b60f681ef00be17faa16c26f06e950ae0588222a8530f2c7d4521d8b524872a13cb5d19f1509603a91a2a84701d40f181fea84350841ad835317e15086604836117a94fb640a93eca83f081c0ff85f70d2143361fe90cca0cf14ac83347078b9e506c38352eda5da2fa2a0ec5db039d4f6e2b7865727b5506e2d68698a833143c17e54178b4e16cc3a35415a80e4972a05c79d2815504e1b390cea8230c4452f540f85f20c040ac82a49f17177401d8f8aa81b1db4406518d8f46251c8c6540ba75a4392a04c5d70bb213c2a03c5a90b661a62a02c3670715251e2ca8946a80714ac29a8c3aa80348bc5b653ff882e121435784f70fe54ff62429278a28302248a041d18bb607429fdc0a50199456e06f915aa7f3206c1c853f78cc608fa9fac5df039d4fce0688116a7e34fc41ad836317754fc66048357179d4fbe25b847aa7db1eb43f253eb8b2e0f1c7d4516d903645b29f4c35912b54f9e33e85b8a35b0d6c87f4285850a46b414150bba1761f929f2c75323754f8e2428c20a7c307a43015143878e450a8bcc75522f110b67fe86150b0214ac39784d9085a01c27a1c497073e3d0c2cd53df86d20e2a9eec5d724234b449088698a7b71b3c214442d885a1ee28f1c5a723c5289624b8a24a7b30da494453d7928a05aa17dc2fb0ef5) (ReplayFast.packedGroup 6 0xcc46fe54ffa9fe06640ba8c5d189e31d488f8bcaa9ff2cd45a98b4d246a2b4c35583311d3153f64128375072153ee043811721060ccc2c4804324923d141c5839302ae20541ba54f983322ba27b5c2070402015c0fa420f841e3dac0ec54f7a83a08fc0e44fe58a62183481f8fe50ef153d601994f38baa073a1c7c339071d53c6055821aa9df45440428f2903fd53b626a84cf028943be3ee90eea86339e43ba8e80a7af45440428f29040d49f629e813f27ad41c60be814f06a60642747c58924fa41c43ef40f5808e008407a806a917717047ab83a3117621d26f0cde1048250c411c4de1807a50740e7823f0b4e02ac137822299872e5c0cc8aac85630ac46e48e9b057a3a3a158c2b11bc20aac75e42b185520ac46ec42a38546330a8d5c3670eda206429d91aaa95b1d8c3af85b91fce52b2a75c6c10f5a44b2a74c47708f60f3c07354e78a861e4aa72c0970171538e025824f03b5538602b81f7012135b66b682bb1bb1537e2ff9190a9bb0ddc1878a7c8cbb197410e54dba6f61c3a8b5c5910aea45aa6d0cda11dae0b0c6fd44678eda203a232c46708ca140488754d98d8a41daa6bc3e1074553561798f32a93f0a7c15080130b5e07d2a05cd851b120b2c6b652138ec2205c8b050e58a62484a80bc5770a621d4c872895b28162584375949e9227405c489544b8c5218748164bd9903a403249dc7430a7624ea47bc48711ed06de5ec81b6a3a70da48e951f98a4e47e2a15c4bf2895500e2989402a3df14a48f753bd821e4ef27d5c65f28550a9e17982691f560a9c1115147892a451a325c6470c9546562c49194a1db120c87651f38a5647ca8c3c593230d46663b69198a86f1d8440c9436a9a7077ca0754d1883e1982a66c53b2999533e390874ca99b207c3a09038879318741e48408a9971b0c89653aba7564b12a64c23f283a08e2a63c7630f2d4eae9d58902a97b0e6c1cb8456a9771ee416087bea7a31e743df42a389aa134c1514fd58d9e41da638cc7127a23052638c4a31fa915ce2bb857318e1474e40d91d2a97314ec814436386c64b62a56c6230f211cce399883094db0c441838a6ca8cb022ca325143896a450a30cc6250c312f4e1ab8bd2a95315dc83646198c3216e28dbc4d1236d46ce43692ea9823124c6084a15a36628542548c14a853183437953ff88ae114c20e84c6a7e7055c9bc51b3894a128c50d51898aee3f8283bc0e50962107423d50638d2e1f9a824cf410f7d40f61879048895f107425784549beb165c83b4bc3876613aa474c72f0ef1230e3b683671019154625790d8885b12dc8d94317878e230a003c1972412154400341398e6a4224831877a800f10b429a819703324fcc6118735000e40f45ed4007a3e2065c904813903324fcc6118735085a4624612860d0a6a0f54003858b22a204bc2bf90890efe238c47486150a021d4c46b8935128230ac3bd90bd178652b49ff803f0776051418b85d30bc2049c6fa82ab1d554ffe9ff9023183d4ffe24686ab125d4fce2169209032e06648c48c250a7a47c49918bdb0eaa0c1c9f99042a7a3128ca5d45058a0a4b122a8c0850aa14afe9248116a31304e40cb94ad291d440ea5e895e8eff462426e442d832e10b43bf819917b6308c85ac7350a5640f68bc89410c2a42227eac4911821228619a9002885b482409c80070ee214f4450842d010e4e8c25d90250752444485a48a1a41214f409c84bd085a021c1d48fd520c904e60cb8199183604e40cc88a1032e2f6c61183070eaa440a09cd03d027222840cc8197184a308c2bdc7350af540f60cc8139114248240cb80071846422447188d7200e2acc5ba868d010a4c8c8a8850d2972077c5e194a918561d4c1b193d10fe6181435286af257e307a4d5c51502aa40f2450c8a1033204e429a89ab032e30945ed860d0eaa0c1c9f98780914306644d5819717b6053c9ff88a118554ffe0cb8199000e26ac5ed81390a6a0f54904853d0b121eb440991950e5245e49f9c93f113248545f95297879a148a4d5c9ab241147c60cb85508273065c0cc813918561dfc5ed814f114322845f951d582aa419279bcf3703211dfe904819703321dfa87dc57527fd04e60cb81991836304c09c8bdb0eaa0c1c87d8c23220714ac8f850fb832e001c9048c1b0272440c6128bdb02ea021c4d78589210613a402194c721f600749e38bf327e6227a87dc14f0b3247545e1835d223e307c07190fb02aa50a42119296a98f065c5ba51f1827647c2a62d1390b35530e8159014a9531eb4409909f100e52a460f50038f5a204c801518d816a463284fc7ad213d41e63d6881324fa41e2a60c089135944462c584bb011240941d4873d081a188488883c48a0b14144825079a0f22022a5fc4a3093a303aa5ed057063552ee2458c2094b30c4452c54b9a76e07fc093803d028952de240811ca9674f1408b547f807e0c5a5d8c347176144ee286913aa8f70a3c7b881d691ff23fc43d547582ae0dbaa2ec4eb21be409a851c75321454f3e2c580c50d2e52029cfc0dd014e045a9b6c117024212d407851d5810e4752021c541027e010a8eac15526d9463608b812101a21204231518b8d1a0cd2881d45d273d2f661a78bd8a10b1cf4a3f49ad897651e2489c8130f5a4212461c0e50d8a244a003c197000e15360cc8c28800f065c0cc80070a56)) (q (ReplayFast.packedGroup 6 0x4f544a7894d09f643aa573c7550632417499f88a8938f2bec14c8ae6938b271c4e24e679cce2d4c39b8b3e9ccf1cc439a8b4093ab27547338ad9067e2b0a733c33d068a2b12731ce631cce1b7c7324bb18b324e0249ec155127927561a08bb0938b271439b89d497672ee456383531765419e0ab836c9357054c4d5465d8b321fe49ed45f38cba3e6440343f18be647ec1f883bb0a7618fa7e5c63b0c721d947e542cd8e5e432c85c90668593502c16682c885970b2c6dc42b5856a0ac26e6cdcd055e0b146dd4dcd9b9a0ae4741550986ce1db47f18f3d101145d635b9174aa0f4bbc2e8939ca337150c8cd4fb5804607747da8f24aa0b1724975550391ae401c7de95018a021fb2a7fc7531fc953f63b282fca9f7055c17e54c5a01e431c0188144a8e316942fb874d0f2951067f8921ea4330f0490c4f419e8249e2a0dc819101a424c40487970d9a1744816539786ca0e429c6c7a706aa4d2614c934916b14dbe3d1832b02f60c629b6ce590712394a9a8c6af082e13dc96c532980c207c2989c91f0f6644b2976c75521c928c63d1944093e71e8c14c8329288125164f98199146101e60aa80791e891a1e34385b8818f2514a2e40bf817e031c00e5277890a49e48b5890091f30e5447c5215851a222c41782649f373e6c48752118ec220328fbc7ff04f61b5a213c26b0bee3e02059c4270cc215b405951eb89a2134c2b2856726dd47562e983baa28310c41ee83a29f4717dc7d151338d1e114a7d1cfa303e6017c2914c8188063202247cc13091e307a87bd0f7032e06540cc8a18a1ef4ca498989eaa0b70044005808ea09f1b8c9994fd38dc24cca79fc87b110a076c00282129e431b0482891a69bc315cc8484c818ba618f263bc5411f5a007403c840a98df0d848994c65971e06645534951920213fe803911a830719bc20b85850d4e1e742c983c112a244ac46c84ff119e3ff4478843d03061efa021c0870a82161c1d48fdd0976010c205813d1f5a02f487b4c63890e413a62fcc5f05860adc7484c5f9b160aac6c141a3a3ee28420d0c1a1148a068c53c4c579a2e0f847704c558bba44ba47bc6e70dda3c8246fc00b18ad1c1e9c688ec8de70a7c04a812902d51426092818087ff15cc2848087135a3d140b4913b02a605540ab812f07fe4ecc9e29231022e23dc924803d007e48f4379826f1bc208f4199941b1fa51bce30280d107160e4418f83330e0e209411e8273101e1e6c3798c55154650d443088df1b32300262acbef17ca3cfc97646f3968e31ec5f686f3180923de0438f4502a605541ff93b3278a05a42848c5e87ff021c0b48f4502ae054c284854107fe23dca4548df8a5613743bf8ff50eaa254c5f7906b17a90ffe0438169135a14248a08f4502ae05540a9913b0ae6318c08b812118aa03741ff923d0c5a237c0e28bbf0039318e04381690a123d140a98c628ae714240438f4502d2054c2b98c63818205122b9c573010e26b4284816922823d140aa81532276045c09083ff247a18b462a8c6311ee237e0ff827504d60e4446f823c98c7021c62f4c55810e045c7a2815502a605a4199838b18aa317e9b6800b0289315613a81ff11ef07140a245738a12021c4d693b320ca054c0aa93c52462045c09080d1090212d42bc8c550ae606645a68b29166a2cfc293859b1202235c47b905b15a61a9c9ec8b5498ab14c40438509276641940aa8153278a15e409084810b36240c30a908918170664550457397a215cc605934f0f46163c0bd832b03322ca459a8b3f243e105c26588f4981731bc6058c6318aa2d3426590d3082e251c4804c5781565322628caa9154a19bc54e4be783322b9a5ebc199167d2f460cc8b5291bf484441246fb83322a522b8c19925a5142604390830a8215c49c5939727661814284932311be1bec5dfc9a9134e27344e7922f13191bee2408199132625dc4c883070df52ede0cc898e91bf00641998393030249da2b8c087210615c48ea93c490c3160c2c28c50906f14c48f546fb8a6215dc2cd890511e61cc43bd466d8156088a2b8d4fb010e048425a8481022e03449189083099e26b47a281690292146c0aa8157027e4b0c00e9249015a02ac2b8831f0cda20dc43086fa915b1cc4a38486182ea0664456835d0322218446d88df176e48bc5fe807517fd2ede44f8c0291bf31dc62f911f18a122b65dd922f17991bee37d819917691bee37d835726a120de41b8bb717ae0d5c37d4837906e2efc5e886f386a61bca41bc35d106e319462b8c8102ea447a41bc6f303323012379c7a302fa41c442e905706320664946466d8cda2ba45948b3516a62d3457e923515a623dc3d1817b06a20c6445688de8cdb19b449988370de62d3a499c755159e2b54562830721c920de3798b3716922cac2988579298a23da379c3070eaa1cc4a388af90f4605ec14c835120b919b656f8ae115ce2b0c57588f7106e19b22b8c09529fa03441c58393047e0cec3fd8de10ffe198ca0d94150ade07d42b882050c0a53fc37986fb15c22b9c5618aeb0d560cc43988ef68df705d40cc8bb517ce2f9488f8bea8de71d5437985310b36241447983070f011bce3798b31168a2b3c5a486ab060e1cc449946f382ea064442e885f10c23ff444e8935242a1bcc63b906d18051bce37995010df5485690a8bbaaa031aac128824b18be) (ReplayFast.packedGroup 6 0x2ec289cd2752272458a855c599215526de3d18591082e537a4bfc97f036226da8d0c99f226712f40629132a2d7161c9d049b7936e25fa8a3c4d1073214f45d849b7832e26324cec4b90d1e54424bfc055136e26744b5800712fd42ae3d691b6a06305f48de4f438d5648626ecc7bd1ffa42aa6bdc4950a6a18341e091469adb09e40754be78a4e3d0a0aec00f003605040ae49d7860a0a646bd415d8ec220642cc83970a7613ac2ad880906ce05724e9cdd9250e0abc15c8d6c80ab274c02a920d12dd274e02a81ab139348344c6405580aa26fe9c9898d035e25a2165c2b113760b2c6e649bb85620b046e649af86a60d544ca499d835e26ba4ccc2330e1d25ce411916080eb20649084055aaf64d2c02a899900ea21845db85b1132e15c2430c543264621845f3407593320154abd934b114e01d4430819912e501d64e98075274e18d44ce4999aaf64d2c02a89cb10c2266a4cbc8230a861d94807955b2ac240e2430c8230a864584290914880ab21842bc805490c3265c43089d080ab265c02a894d12021b74abd934b207e26649d19031130706644c18993134b0cac90f4571801e006c00c80150ae1266603a89ba932f01544808985132e15e481f93bb114e105c4cc815720ca268e0cc89809333268c9d189a4932f265c45389a6932f150c991899a80ab2614803805510c22744abc835b13192186abd934b02f61b742a184d107324e745d891a100ea1ca44c689a70f5a4e8c1a989cf10c227ca02ac98500aa401c2db801b0f4e2d64abc86a706760d6c3f68751132e055caa84997801e006c00c801525a5015636e957b269601549d1938700eb150c2688399003216c42d5801510324e9c5d891a10c761eb4042839107260da407891cb067208c408b405591ae1b744c2957b2696150c1cb84d10732006400a9031139226fc40c9129176246842ad938500aa0e441c98369067203c408b8231291625cc4cc8075132d26fe24889bf13ae55f40bd832b22d6487c2798f4093932614abd934b0dba40c4ab78819137e2724abe84cb02f645aaab7c6dd2af64d2c818800f0b6e16ac3a6956f210f421c8095031872e003c2d885ab259e207cab791511ff605a481892eeaaf7065cabd557d8f4e1e8c4eb557b83622632abcc7a70d4e1fc29e5c299067a3a1294cc53b0eca4f2a6ecd28725320ab415b8dd8a9eb07f4a7a49c18a4e136a4c2c9850332270203fc0c300fe04827aec6450b9219cc7ae919e981b06645aa434186823032abbc58920394f9e34493e6aaeb1d943b6882aaae700f40e450af9e8a150485755719dc210dc69d51998dde041c14a4e018c8e4b6a12cd19904b2091c70048e98a5218344745147a28e426286ec79121ba1c3aab7c01b028955b63478712812300cc04851cb83fe472c1034d1d8312061c68e556b8b1637d2a4fce17293e3a428e6d2c507824732ab4c6310e2d559e1af90faa7b70aec18c515f826615fc9ed4bad8eca457a2b5c56b089d2afe55f8199175947ce39a8755060e47caab2c03f219944ae1b28b969c2b1e743a98487082e448c3538e152255537e47a921ea8ab253490f4e15a8aa257a3f9c75d0fe5357e12282491c2a3ccc6af45fba4ce17ea8dccf8929bd10460d78944881318bc2a192ef0a3a1e4420484110e821cfc8dc55638afa4c4aab0c1572abf3efc17f555d8e423c9aaadc15702e24e5c7eb555982aa05c2aabc7630c2e1e5aaaac3651fad3cb62908f2d01163d247a3521d83322b027cec7af1f3a4872aa9c5af0ede554615282fcaa9f028479151e58e6a0c1c8f2527f810e419403c816902a649faaa6c0d12a49552e2e88f78aa93066455755478ece0a82a6bc02529ad482e35a8660a333394c1228e1283870d9ca0686bb2331057600a801b02ba4f2a09ac737026a070c182920aaa8b0d9c180541b8ec214fca258796a62714a426e51af832a28227bcc761242246bc4044e2d8ec24c4c9774e038ec2506a6a9c0371ef1096e7018d5304b638b2aa1c03f076d550622291929bc312fc6f0553f83322ada8dbc019003606048db553d8b5e18f280cc33d203154ee43681baaa7304bc7fb4fe98b121eb47f455378e76405234dc5cf0dfa1a6a7acc25b00963d6406a885110f154d622390ccaa67174c897553191f61acaa97c53d203954b62cc882aaa5700d48c95529810a3ce2266c7550e560a6c26651539022454a1d2c5cd074a465e8cb81baaa4354848f7552790460e427d3c7650a8642847d38792a31b1db418048dd8782105c8c688dcaa4b021408b552386d24fe2874c6af21d10d1e1a3835317e9443e96286af1202235c803910f08e5548647188d722c5547e31a9516aa3b16242b7506fa0de06325f5cbe717d5506e1b4854328351b26364914e9ff315f42948ff8aa371964214551986760e1a9a8c575090a4d42893c58b0d2e449a228c41d095a0f1c228810f0815545e29f8410a4e3111c938551588da1b5aa19c5df28650fe629183f902e1535e2e094d6921f3ddc43e8f590b42243aa89c3f90c75276e0ed89db0c1d54462c383a9089d543e989870caa1b3be4720825d1c4544c639a9130a99f1d942a190a10f261744a67550b81163d12a05c23915654f6e39a831122614e0640f8392a67f0cf45184ead85563ab2875c6471f3542e61cf8ec695cf1e8c398832f061e0a643aa8ae70a96)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac57253858036003c1cb814127094ece7998e22a74700f4a79539b8f66150c9c9c1571fc607bc0b6538b93262d4c52a87c325dd4e263d6924d8362065c5a44e358bb649326accd590cda38d29c3c8a5116138b63d987b50ace16640ab85432142506c71687c323f63e9a192c303064a4da614c8e82a31f050c8c7536384d653c294fc251253d3d461358f50a68b03dc97053118b8e4c02320c4070c814c063718645086e19d2978c5fd04da07c48d4c0110db1134626984d123514bb61008a90a3ef11b438291f6a5a704149724f8f8bce16fc3ba8f8e9f3f17f47cf52bd83ee3f5a94fc5eb03b1210e42180b8a53b092c980529584964c42152c4d309aa0a92943d15704a23e52283c5150a0e05c2938c3d51ec949562f494e2a4a3170c2f48610a467045411e52198e064892902c10900d5455e128931c91770f8445d4fff808e03e403549a1a5be183a2b2c03729d9155e12789a0876f1594267855722ae0eda756c58708a923fe2f582650d6723fc3594d9390f2214406b4c35858a3ab2369c5a50b4e1b4a073c4a5095230d200cc0150032039a6b9c12f23dd30ce2a0808b1ffd128661984a1093a288a619ca1f095230ca402c51d100a11da164c5970a2211c42b742c186da514c1b842b585920b049028d6f058a364a158c2b51b9a0ac2165c15705fd0ad615a82ca85830b2490282bd058235ca79dcf3b06d9040e010810300d53ebe3b48faea423484453c81a7143148460d481a0a4171b2c8a74d6d81420444236805b1ad92ece4ea8bb29177009445d48df8142237a80bc79d202d2ede0168bb680ff12ec03f52098f6a482a1d2c02d074946360ab918ca3eb0ddc00345f38eda17ca489c147122545062e39140a3631d84a835195860e4bb27d8c5c91f612f9e2ba8be69ccb1734732469b8c9e1a6a8bac11124e1452e2119174a24700cca7050ab84e21b62058c0b128bd24ee2c3893aa1334e2402a4147828e0152823d3232915228682588a08eff14ac3bf4fd98b2251227c4c53d2329136606284d89ef715f48d84f718112495252cc30f14b13d1e2c3949691930d3c4644f11807a0502732c02d074d241e37c890721a538568fa81f500be3e226cec5f703f6555499e4d7b8ec617dc9774d6990464012673c1e906012f0e01780c8976f173491981ba945f150c41649cd800a000c9b18f24877b00ec1de844d24a2464a4e4c27925e127162e48f249387092404d933a937f3f6432b49bd8b0e2f0a4dcc485145d26be7548d9d055a3b2a041c1ff0402020c31b49a38b92467a4d0c0fb0516222c436882f1e4a1674a71499f84e63dea4c2c28d1ee207624c1cb1116121cbc5874981a4124da49a2480b8f5a204c405497f93822b8a4b6c145003a055446845ab800e43da02ac0550b5624be0cc89a886fb24bc1be83851cc924be72a837f1d8120ce2a790468e8f1d540a588ee8d331d1c0a084f08b6b021c7a345ab80aa25e2207c087081d13de2ba841709ee540c3f6890109f2166a2b9c575082e1e7495e45718d4e1d743f6445f872e003c00d81410b0e4e1202ac05508be27340cc899088bf117c4c0857108be26142d580550ae615e429884910b36240c7fe89828ae715e429884910b36240c7fe916b0332264c4e290ca8ae326fc4c2897f08be16ac2bc85310922166c48090070b6a015400c80150ae24e8c2b993b3253e5494078819927b226522b8c6990ae213042c590ab08be26142bc85310b5612442cd8901200e16d49c3469992fe26142b8845f0b5615e429884910b36240480385b500aa4e2ca1f86990c1a3c4c40a93868d334e2c4d145b58f4e44522d5c571176e117e2b8897f00aa26142c889cb02f6272449789cf0f461614195896d13a2267c35589a106d216ac4e184cb0a561cbc16690cb025e25347fe88af08be16d44d387551bb220cc4cd9465253916d685e899a8b57273c4e585b50b56451c8b589a7137a1a644db866f19ce0d4c4c6499f925e273c19585850f4627240bd8571139601544c28591133e270c8b589bd090e5124a2a499f925e273c1958585139205ec2b889cb00aa2614265852b0e5e0b344db90cb025e26f44ab88cb135e4a7494a89b9229642624b6c9cf0b22448c70a895f137a3ff48b587bd0e5e270a497c9c90ae2272c4bf8985133e274449787a70d4e44544e1896112c614f446388db126a229c4d3899b264625b46bd91dd1371267e4e589850b6a00642d88015102a4f644c686d5134203c435580d31ad124be2bf84cb139205ec2da8571139601544c28591072e16c436889d10f4e1a9c88a895f12c623c446d8935082e26f42c589af287e4a7494a89b91e220f04263899f125d26be9d1896d032a26324cfc0c5133d15c62b889af139143b67f887be935f15c44c0c1ab033225ba4bac75321c915c687689bf12fe26142b889750ea64e1a4bad39b12ea48449c385790a62003c00d8019002a1e9c0cc898125a6122c4d7895aa42315e49cd8365072220840cc898113264b148d0c9031ffa52a24bad3870af206644c0910f12e9439629887a727d115c6a5085990ae21d540cc91e5060e261c87289930f5a16248db50ed92fe0154876898d0f8a2efa876c98512fe26fc4c6939b13720e5c908833b06ce0d944e889a10f4e1d4c87691a1137948469fc839113a220843a989cf241b1cc48eb51bd8a82) (ReplayFast.packedGroup 6 0x28345b39149010a54940a492bf01a22ed41ab81909b3f1d244e5873702760b345ffc32b02f64a345f68b471d360d4c0ca8339063228d41ff88a918863fd4ab147fb8f36149429e87fb09b6272e634943916751fee29e85250a1e1434195817b0b0a0d9c17e829709b631a459d873114620d5c3fd8bc8931f1e6c4c78bff2716149429e84db18cd263e4e587b30f6a4e9c3e18b8c8d3f15b4178854d0f661ed40cc869f131e367c5a693a70f862a926cfc1990f3646542988beb09b64e2c29e8b3c8d3f1534178856d03321ecc3d6879b13823d0434f876d06ce055c9c5954505fa150429e81ef0e922c5c59f8169299e367a34fc79b1382156c150921b232a2cfc9fc812f027a04fc0d789f9053214f44c8832b02f6161434f8b1d207e240448188a510aa3ff49b7831d031a491c3df8351041202d455e87290cc62b4c80e9249047a549443b469f80860ffc59483390d3e19bc74b521b86561614574897f0a6241b40d78e4912ae279c56f8909008640fc56e4f418a9a0bc42b681990b0a1e6c40c939d274e150c394938b219625344ab88a5121240fc7a09101a75241127a0c97728962b7274cc12f02d2317ca7a8e959bb60ab46e54e49893a3d0490f4bff98ea2fac9178b448ff742f45c5456d8a9a0bc419787b30f5a0cdc5ff89810ada1fec88082d90542486c58587fb06560a6490d87f91d3232e440b817b0b0a1ed43d685690f3627040d789eb161a2c249a18e9527362c0c81f89031ffa1efc3718e48a737010c25a8b05136e2c1a9a1cb0d0902128c24e8b031e8e2c12880cbff0ada1fec4c0832f27364d0a2b6cbff13020cbc880856d26872f6c0cc8adaa2031eb419b854d05e20cac3d982d9053238b61508e9c8adb16649c1856d1c5a200c7f1504d8cde30925ffcbff130129de09d813314ed3b3e005910097ff2ffc29e854d05e20cbc87b93211d9e001c5854ecf8332465456d932315312ffe2a682f106560cbc3cd90f72642001c5848b0b02764eba497c199161d0bc619782f12aa9217e0cc8aee85e324bc1788c0303322bea178c2f10ec23b3c40d87b31352247c977951085e33b3c2a682f110bb064c57c42f1980a29d439883310b0a15a43cd855b15f216540ba82f11802132c09d908911c623b47fa88af10b2254c0ca818d0f82284405a842f0cc641345fe42f18ab62be40ba89a910361ecc3d6853d27f204bc09e950917aa1d54183814f032a28448e38bbb06ba2ffc0c8885d10be224c44e82d705e207045b681d3290d2ffe2b480d101a64fbc5ff51c790361ed42ad83692ab53b3e2a691c726864d3c19885850f361cc4a8387bd0a7a4e2c767555b8d86200492540198732015484c80190d8211fa9a1c19903564d0a8e3c54d0332471a9a1c7b312f24e4c52151c78f36270457b492f865e556c9a1955b125e556c0cc91c72ab61ecc3da819314ea4e9c3e18b6caab72be42a683310a9a471c2c2879b0356556c4bc8a43273a4e9c394944b0f7a524c578555b865e2bba8e3c32f238e55569a18aeea38f15342c287b30f5a1e6c2ad8331238e555460289a915f21cc40ba87bd12ae254c42b908d112a42246008b6d0a7a4fe4097813d027e06340ca80b527162844a928bd512da021492483070022472c0e082d6aaab471ca88caf9032629d28e3d1c72a0f06ac0cc8a42a38f1ecc3d6855b238e255c767908d06ce3f8c0f793f9269e422494951c7866216143cd87bd0e624d3a767c95311e64d3c29894af03322b626cfc7310aee183481f8ecf1b3e240c15f91c6a99f07ec31f5393923e4e9a86ec94d21b94126824859aa7171ecc1b39392a6d34c8c87b5359923e45522b6c7610f661eb42cc82a1299e15b471650f1860a4da2752c2991d493a3640c87611fbd152e19483110a6e052c14c875506a2253c2a5905c922b245479f49cf90364882400c5d72a0d1fde14c83071d0915369ac854d065e1eb44008e8d18521ecc3d6879b139e1fdc3fd881921e2055c17e81ef032a05a451b80851721273e3d987b50f5a1e6c46190f1139e4e9c3e18b909d1b1eb45a44801a6b20cbc3d987ad03322c4474687fb06ce20041508aeb0f5a2bfc14c815f0f661ed4a88938b155154461838e909ab33a64724824b04ae3562a78c1af13f53a363d6819915fe0cbc588857926b215343d9807516a653c41508aeb05320c1c7468e90aa0f1c3ca81c5d30ba24072746c7ad15d61d543d982a110362d3c7468e470dce1ba441b54f18f5a1ecc3b6815705fa07bc0d78aa922a227eaa70c6890e1d4d669ac81ab26b21eb4a6fc1931691525e14c875520b94d663d68a550f5a4d62a45c19914a915b62b6855b0a763f7c3cb85f1125551961618dbca4af066457f454d900615343fc8390a1e3301c5a48c7b17de0c9c6cc454d865e1eb4588832f0f5a15321d6c5a50ace156c92b901d0026048c1d691909e8f3d1ca889025018a43c2a2fc5391f854e262ff8e1493b7012c2f4824f13b540661568d94865f4e243d68377066e1e6c2c281b1032e40649ea8957211a42244c090f715f20cbc59d853d28ab4c8c5515019a03251260cb81b1168d40660d8819715f24e243d68377066e26040d8898d065e4e6c3fd88031c590cbe19787b305422b9480c82990ff63a72a1fc5b903d2503aa0dc37713014fe629e8fc2a0df16140bd906f21954fa643b901ca777)) (q (ReplayFast.packedGroup 6 0x1542b6800f06d21ecc3da943f001e13c43d687b3118649743b6856d06d20e3c2cc87c1028650641d647c18bb6003c2e791a50cc6156c3e044f18cc6015400787b30ab63cf40f7812928fa13c480d87c1a812230c1c7854d05e20cac2c2879b24561cc43e08957211a24ca278c00f1e7a04a4a3e800d0f6607bc3d688c324ba198c3b6805500560e3c2a682f1065616143da879b0ace156c2cc87bf12ae42344999259281213c428585b907e24f82499c76d118615b40078369071e0bc42a687b32456422442b81930599247e2b4855b2595230e00793a50ad9215e5438a4d245e215ca698a5c90af064c53742eb8f661ed480d924a801f0bac007838f0a9a1e6c4e085d7833206ac52642eb871e003c0a1802b0ada0bc42a685d705d6064c5428a7102761cdc3cd82d515110bae0c983670f5a29ac542835702760bac3a488191b35175e1c78a4f001e1534178832b16761e6c2a54135826a2b922a5c52d28a1003e1c7854b10ae293c42b854b071e15b42a682f1065605ec2c287b30f5a1e6c2ad891f0eda0d9c461800f14d62a2c1ab873120da253451888a5052e065418d89df14ca082452f8f6f281e0bf40f2850f02b240b49e285d7038e08f248fc8570a960e3c2b6854d05e20cac0bd858514e20a641a9922f15163a343948a3090af152c1c7856d0a9a0bc4195817b0b0a215c1978e8d0e5206645208a3f05320d4451848578a9600ac1c7856d0a9a0bc419585850f6a1eb42b4855b118606645288a530a6252a40d78e4912ae27645248909207e166c52384811e8d152e0d5838f0ada156c2a5885711874e148d548578a9a0bc40c981330656161442b8731062214dc836895712a60bec4a78853112a1814281816305ae01940e082070599215e0c98b468a970bc42a6879b10ae064c5728acf0a962d1a42bc56d0a9a0bc4746872910ae064c572485782660cac14c830505a622544a990ca90070ce41c543fb87f615123fdc857149d056e3d9876d281e230c2fe81f10026056caa8469986a22b3a185c2b503de0ac2166c1ab154500ae2b682cd00564ee2166c02b0ff60e3c178854d0f660cbc0c9832f27760cbc150832b21e100ae3fd856d10360e3c178854d0f5a156c19c802b059a003c1978193277604cc195817b0f6a1eb43cd82990356052c1828b470e621d54169905d11260cec1a8894112660c2c361860512fd0cbe1978a4f14a616ee8ca8a40865f48ac0cc922f14e1003e00d800f072e1a62166c02b0f660e3c2ad93850a764d62015c56d0f5a0ce43d987fb0542206c1c7854d05e20cac2c2832f0ad21e6c0a182cd286e006401585bb149a290451f891f02760a641a890451afe229440190dc8b7704cc4eb93ba8057064ca1b891f00560d4c533402b8f660a8440d86dd0f5a1e443a685bb0d1217742ef870f100600ac537813b032a35dc6cb8d71131f00b47be402b853206546de8e4b1afe00ac7be491f8f66247a166c7b305421eb43a4898f032626649178a6f02760b324ccca73150e0a6409d87371b01263e3a48e67131e294c52691e51481263e0998d811b120c4491a497780124482448c19310af06640ca89de908f1cdc6a247fba94215b234fc1a713e90e3e44882f102f61e6c2a6832b0ada1a7c423885705321ecc15081990ff646541c78ad306a20c64452894d0b0a25dc40d87b50f5a156c4c788030e1e356433183390f821a2434782330e52399c4e9853d027e40741dc81af1bc227e24c7c2f10a9a15b434f884710ae1ecc15081990ff646541c78ad310363a924bfd4e124950e3e2a682f10ada1a7c423819910ae46543fd89771322206c3da87ad06d21b0c4e7924b0d120e3a4bbc991279a2a9a4a3c13b241d215e0cc87b30f5a1e6c2ad897727260cac0bd858515d214c4a5481af12fe255c4f393f91212215c097859b031a120405a949d152922462b694a10d3d211e2b6869f0ab60bc42a687b30f5a211c097813b0ff64fe4a5089ca908f1a7c2b682f10a9a1ecc423898d2726206c5a3889129362b92448c731131a1eb43cd91e5060e2cec7fb853d112222948228351238e24ca423c69f0ada1534178832b0f5a15a43cd884705b236641a98195208a22ac431907101a2251c29e87fb177e28d49f791c718ba034c5e5494785e2153442387b305b20a843cd832b1b3215b434f881b0f5a251c9ce91b10e99251e3a489cb0e6e2ffa423c56d0d3e206ca4d856d0d3e1fec40d854d05e21eb43cd8bbf17da211c4a38be90a7a2d9c8e3869f0ada206c3d6819507260e4450683391006266482349478e620cac0bd8585099642240ca88e311da3fd4506894710b2254c0c687c10cc610bc38b84bd17c9211e3fd87ad177e4f345b342fb85f6432a3fdc7b30ad250dc9d38019123d1a7e2b6854d05e21ecc3da879b0d3e263c3fd8819273a4e9c2a1872927160a844238e9905aa269c3e18b66908f4e9c3d987b5131a1f0c55142d5865605ec2c2829906a6065418c88a91156229444a885710c6253416a818d20e21f0401380970cde541442380b88ff71534178856d0d3e156c3d987ad0f361fec9c582a1177e367c9fc813d027e04bc195817b0b0a3a6c9468bed168e0d4c0ca8319146a22ac42b8863031a41c405a80d12a4a2e3a74dc32b0b0a1cc4836906f129a254c05a885b112a3a6c57283071fed3a6e0bd8195245e) (ReplayFast.packedGroup 6 0x342c2e489a31eba21c473f883525223cd471841d18fba1f3476d867906661a846da84091042376c0e88685072236042f1809503de363417985af0c7a4bb22f1c5e31d22372c1628eb29bb736d419991511521365e2d4953c881336d404381691b6a48c420480c3008605140a99064881336d425f8d97104210226cbcdb507fe365a6c1cd83055240626c1ce9d057e360a2f1c5e31bb60ae476b4edb80aa165c8db4ed3849e3e3492a4ead809217a49134e9b921e221a74ac0d71d2721444464e8d87320e6c23b80549cd30c9c5cd4e57a6ea045a729c7130be21c5a725c5890f5e1cf43f14e039c2e091471e4d458d8a01549bd45919a8a4fc45678359169501c62c880709bfb046c4cf87129bf7093c6fe4ddd94be064c5514db593ba36c6410938e9b5f133ca8e429d8ed20a7400e4da19676064c542429d853a1c9a6cfc1992561365e25f90909b1b1a143e687d90666021440193d70c3644ec17987272149362e6ce82fe9b13150caab8fe7295a539a6c0c7dd0fb240da6bfc29729f9354e0b394ed27310bde94493d920961eb42cc833322a20214401913b05ee3fb49c48f331f3e14f46a995249aef004c00481449aeb150c81c8157201e3efca7e4707827615fc38390889ae3128c41b4d598356290a6a2d3f115f100de01b803913a5324629e85fa98bf055c4ae81df254e0c040938ffa98a32ecc28441c9839255cc03d4bffa05e1e4a2fdc589216217ecabb4be59d3e3b041578f02952b45643ec8a9497a7317c74a8d749767002c9454b8f855e32425c2c03102812d9e6d08b67058a0b1c6ba4b679b160b3c6ed4b5f8baa3ca2539ca731ca52a5639c873f0c62536a543ca8728ca35fa543c2ab055a35c2539ce69055e392a537c72314cf150c81c422185420a7c2d980170441297674582b91da5294e8e58a4d842a08f2510c5d50c71277e40c880893ab17dc7eb89d493af0d9c8c649d582ae431c7a2863e939f50cca7a87909383162c83149af935e27044f049cb9d6a37744e582c505863b6c7df8d8c93973ad46ee82ab1d25056e0ad90ce918705ec51841b3833e06ca404c761118620224e0c1af154526be0ca81991401266e2c3853b203925fe5ac86fb8656510216ac3072159067e16a8aa3035e27840d58a3b03622a6454b832b02f615dc54a87b70df625fc555819f18ca26662a1909310320e44394833b13e525fe55285770f461edc3ae835521c64aec4af8a9b1ffa021c3df8c51135a2a4237dc2d5154606c454c8a97152a1bec4a688a5200e2d64555881b05aa2a8c0d88a99152e1e8c8808a948df70b5455181b1153206ac51d8a95152e1edc8658729033e31942a19093114e2aaa16ac7b705aa06640cf8b8e85ab1bec97c91f125f60b540cc88a717250b560cc939d0e5220648d883530f46266c7018b5f001e41148a688ab10c641c40698b850d961b0439d8b8d171604ec16a46fb8df62d9a0cfc97f25ee1bec8ca819e92ff2d9c5c89401154524ce2c3917c923f0ee427748578a82430a401c08529de07fc2ea82048feb1a3c89980c5097a136411f8f651f563ab23e0c47708f21a940688f370fe91c8e1508fa10e46539a38fc17b13e5180618193ca8bc70aac1578dfa881f43dc4c0851d0a1a103a2eec9d5176617741a8835d15dd17765e98ada8a9b15342ee8e4d055636d22eec2c5055e36ba2a6ce571b620ae472341e38b12078a2a2c53f0ec2205c8604533902e40120d0c1a103564842075c27300a611b408980ea8a5b1b7c99944f18b8e00a41d1444f8dbe4422075c0ab01d51016033860126390fee0d58066875b0664581438f8b32165c36b432f8e721c9a178c0550daa490c36842cd83f227220cdc0f9012709244e191e1051d00ae2fe933503e201847e5400f8f661534178856d071e00ac007836901260eb41fd832f0326066c3b694d305990cbe2a682f1071e00ac0078093075a0fec461856d06d21ecc197876d29a6297a1fdc32b035614c40d7819913b229447ea8e4914910eb6461838f2455024e461838f05e21534049832f05eb06ac915819b8b0a14dc0c98311246e2b92049c7b30ada003c1b4876d29a624cc46187ad0ab6024ca2f855b0f5a1ecc1c788c3033615b400783690eda534c178854d0f361d24915873105ea50446c481330276215a17ac1ab09b6215a0cdc5251f8614cc20285270a5a2a2a049c055001e1db42b683690f66503c0f4902d03ce534c49983ad118600ac1c7854d0f5a159c2ad859924561cc404988030a8a113c29282f481270154007876d0ada0da43d9940f03d240b4a698933075a230c015838f0ad2159c2ad85990126130422b85dd076217841fd897e81271eb43d9856d071e003c1b4876d075a534ca07819b2246024c1c584f10f8115162a6838f11861eb43d982f10ada00ac00783690eda0eb4a69893300aa503c0f4902d24561cc419585850b3202d4401844f219641bc4ab81331212297c61c859a85eb18fc02a8fc323721d248b2815905ea178c4d7803903924f14510444f8ad2159c2ad891f089e1c7c2a285e112ff46e417a89d29007131c26080c5100524ce1c78ecf02861ecc0f783ad0eda01542b6800f06d200ac2b4855b281e0bf40f4850f126e40b40188037007e540c91e84570982066a3e0c23d0671066e090819a8f6b2d140c98a8889e309ac08e43ad8eda))) (q (q (ReplayFast.packedGroup 6 0xa0c03a8209243e25344ab88a512120c6c18e82971fc6316472493c90a6230f262ccb3b06a62fa261fcc6d187e2c8ea49921e91ab127424c8c3a846f08dc62c8199165d08de11b846396be31aa11bcaf710ae08dc0438c011646160c1958963082e19bc90f89b7129a255c27e88d711aa407a11bcaf70982300442b8b230b060cac4b184170cde487c4db894d09fa334467888d7046e52942314c01a5263002591c485090e319a4b1cb2318cd060e243818291b7257c4b188f111b6511a328c761258e194257bc17502f62bda37bc75d2acd099e12982670ded175e2eb8da097170cac7244999a4262e2a342c58506621cc46ec45338a6610ac1af8c008a672664342842b06be319c636853316760e4c4118c690ea62084685453388560d7c4cc8c6d0d0a319c2998821104631a459d8d198ea6342a299c42b06be266463685330d0a319c68c8c69132e229c5f44d1988560d7c59d842b06be26646368753174e0ccc685cc6b150b50d48eb453388560d7c542899918da1a1463385331042208c635910b18d114ce215835f1a1610ac1af868518ce14cc5d349998d0a10ac1af8c6710362e9c2998e648d0b1a14215835f02f634646fc8be9174e0ccc6358585114e31b4733899918d1399e7338be89bf3346434281571bf21d9480790c7298a049c76dd4fd05fe0e246ce90a09bf310ac1af8685174e0ccc63585851a3231a4836894d200e2e2c76d8df918d93b6e452842b06be0ccc63583671fc642f414b8bc926de0d5c59d4df9a35a2cea342c68508560d7c5d34df586ca53f26bac35506b62b8a342c42b06be1a145f48d7518d237d46fc8e6798d648bc59d4e659b1625126facbe9114e31b26bac42b06be1a145f488a718da20641c9468588560d7c68c86dd1aea4d345e48d8b128a176461d838b07260cec1b3882518da2cec9e787a718b212341e086849b17065459d4d758a862cec0ca894526462e2a6b4c20927ed3466215835f1b41342e4a281a715090b1e75f8d951b060b1c7ad8efa865315dc3d1832920912a863a985310f4e256c872833b159a317c5504b3d82ae150c8638765201e207c97787931f7e362c6ba49879cca2b3244ec33d06420a6444e83869143204c29988a09227208c4cb489da70e0c621afc35f082115460058222882306c40cc8b0886bf215c94985d706be10442a8904b1bb615e40d78199128a2cf459f8b410bb22c5c81f868792063ff483645518d0e10440cc8b3d167e2b8c2a88d0b16811a1e9ce93a70ba21ca440c817b0af206644c38ae31ef20cec34389f316811a1e0cc85519bf22ada208d4a1082114ce0628f2b291d104620881af0332251459f8ae3018646545a044119226206c0d7853312890d7e42b92930bae2274208835e88a30ccc6fa435f90ae0d7c2bc81af0332251459e8b3f168617643a98b17207e128c48090e5200e3b6c566435f8af206bc0cc8451128a2cf459f8b4315c6162c298875306be1e9c1aa92bb159a1a1c4ad44118822215c94985d7113a35a40cc80c316822d0c19580c316822cfc2bc85511cce34645664d69a526066457188a71685227644e841098e753d4120489d8a86066444e9323154122766b4889d08a306646398579167a2d0c57183550eba4aec2284d69903e4e3ca9f489d882206649dc831f2a4e208c4cb889d18e615e46b44f2b897a1a3c89992c90e2d35a619d84bd06ea2d0c5a08ae329b24514597895f12ca3ff448487bf258a198c6b48b169e53021c9d84533a77214cc19c4f0d83de0bfa4cbd0a10c62150caab89969e070dd4a934edb8f4e066459f8b3d220a44543529077165d3b5e40f939698e71e9c3d18c729ccb2d0c88d8b3c9ca70a5c9b74df98b160ccc34b93ec8a6712f43479133018a14cc38b8f65259237f411e4df5904a0e426f7c00f22591d3e069874e9bb70d9c4ef4687962e12448198b2e8cf719ec3434db5810207fa6d6c4b90116547a6c6c0c50d2a08f26c0c1f11fae00240a2816e9a9b44cc43b84d89a33176458b94a129b22d0c9d58b2e88ff11fc02a455186621cc48c48aa1129a4c8c803850b0aa2441a685c7550af21cc47f284519a162c5a1afc5310eba261c1af86a923fa12042518491162e2cbc2a08451228649fa685cab7035e2514682c4bb010e51e2625c19916852d7e0cc8b409647066459e4a618d5e441a341c683042e08fa2a8c6a50d521abc59e8551165d148605e909c8a1f148428786310f29215e42b8b22913b030c208483786b605f43d3883690af0664625483786524d223dcc08710ad1a86a4c89648d1709d47c042ed8f3a1d740a783612002257c4b08ffd113a1ee43df94bb05d91a1606990e88cf30d6cabc4565827e25b2204d1971cc90bde01c94f2856f3f9c3f041d19b0e373c15b8e84839329641868a60828f1d5441b40c3a0be20846da83331bb607242c58147097a459c34587131ca60e44548808510065274313811f04ee030c05e85652152016c9618df501e107266ed8333081220846da87b703a219e44108db5072207446ed833316be3ca40e4803d1e561c5c38785a5100653b425b827705ee1b6a33cc39102be0ddc36e80f31522021440182070c4e2f7c33c8def1bf236dc68285c7052a00944458889107a24340338f350ce6011c6d6864326ca353233cc679052a222c43681bb1a32268c78646799cfa) (ReplayFast.packedGroup 6 0x2f5e20b8bd6991f1db47f686bb0d6a1eb47f48c6da3163a3a635cb3507822c72634c8131fd111fe1cc839b08fd1d0e3d6858903c6421481342eb85d6414a192c8170ec21d0c39d90151bdd00ae015832498cf25649b74325832e06c41bb941b0a862cec87b94550362065c5728325123f2d2c4538af8864b06c40cb8aa30362065c59f8b4915ca0ddc87b9151027e2be4192854305423e8437980950b52021ca5c891e864b0cdc1924c59801e532a461c5851185312e0e091ce987f398c47b8f0098773b146e782b91d0915163b088171bde15143a19536981712049b047438a761d0c311878e98031984a6885591eea409a5f4c0550b2e4a625ebc48321e92ade3178ab6937b04fc4de4bc984ea516a36dc26d0db52e9e4538c0696bf1b048964b438c6a46e230ec61d0f2904b609e812c968311e402a4b3f8a761d0484a43c989760f22597d00721c52c8e02a9248805700aca244b1782ea05ec57e4ae38a82518a566caf9114e2b9255bc087097e545a287c0850a1e3ce2550c7630ebe4f9a542c51d0c6236b479649cb8c2640840374999941a229c50849978eca53ea4c3c8d505fd19fe2c5867e841706c4105402ba83600ac0d88377032e43dc2a18af91696229ca2a8ae492c70194a5548f982aa01cc0b846958b16408a1d5c69508a611541d5911291ab148c2ff9328805700aca2446958d2a4bfa44ec5a50c4e3daa418cedd06f63afa3a7c48d0e9d203640688d5101d19ae7f6868120a11996017905b019500ae01584d189a2506a2b6c23b05ee08fa268c8170ec20ddc2b6912d0d761ad436186c11012484c2cc906725de1bf480694e700aa150c6c484d115220cdc29184df23520f4a2e5c01302a6464226fc23b288608fa00cc39b00310b4e1fa91b8853716bc2e542758d9e015480d402b80560ddc87b402b836200ac105c197168900ae0d8802a83ab1244570402b84ea506c2a187610b320ddc26b81d50ada20248a690672252082c1b690a114ce3fbc39c873f1e52482c0b78fbf10620bfc143829b005613546c0429b8a86466c0fc91b9195e32b41558c8e841709d40ea8377066e0cb444e8e6083ab09d4a0d881112c60cb40cb81d502ae403c8328af9169204bc58c87a31ff107560cb8811249a2044105832d0afe2624572813b03a9082e196857f179a2ed45dd820b053205ec99f41d58e6e0d14181838727a622c4459866f0cd6199444c88930c2a0b4c16b84dd2ac6137c14d802d2116075447c496384ea22761438831832e2b3a13ad41b04ea22740d8819710622be457283030532258a4bfcd79012a393a4b1c7231c8d22760d882752836135c44e836b1fc6256e807812729892276408924d032e2b9457c817b0f460c0c44e48e79faa46e213ad41b06ee09d44738337277d239e8a788db8d9e01542a187610d921e4a418c59921424e0c1b5954b14cd09d6a0d8377102206c40cb837f070641fc4c68aa3010a3ce40a98155278a4afc08b81c51b6a09d419b89ca8f53067c5c84733833e2aa22e5c5b30da9152634b908080fb00240e2807d23950c56355847285d35114078420b8e6e2f320a8c6890c4e1c5a0a6c417090e160c354859302f6446c3d388da826f152417483150f521eac0a68151222e04dc0ea820b0e651526191817b068a0a64798904505a2239c1748315029a05442a487a90f56172c0ea820b031a009c418441192b610424a2c411128a256e0d88b3a928b065c20848d58f5a20b242bc1df0baf0214102441180ea1044611453388461982231d26d047508dea39811e80eb01d423180c3046d118e600823711aa118c03a85d70a66208c4cb885703322a8242bcb3b106e2fa2299c5d70a66215c4a281991bc22f5c58b849723424b024a2cb3b18d21d4c54248d5846e25142eb807511aa484c605899891ab175c299885711aa37844ad8bd70a6249e44818ffd29522d7a4adc49703322c5a46ad4a1167631ac5f4922f18d101d611b89631802175c4bf80750fd614cc42b85830f4e235459d849d12b62b344c3835926a22594597890924ea4f242988b1717ae176425a881f06ea3bfa4adcb3b12b62f5c76b8aa1914e2b8a4adcb3b0f4e14c43a9895b154235d246ac5d712fe01d40cc8ab7103e235255bc19918d22e9c1ff8c3b2806183489a497f92c6300403a853310ae160c3d3897f156e2d04566832b0cde1efc57bcff122352ade299885703321e9c2c18bc918d6252c195866f21d925fe2eb80750a66215c2c18ab716820cac4bf8ae30bb22c5c5918b3a956f01d42eb853310ae06641ad87a70b0631ac195866f0f7e25fc4a68be9114a055c1b28d1926de35fc634407580ea2bdc5a18815271e2ada57bcaf700ea066440a88d5a71e2e9a03ac237180201d446a894495ef066463648d592c62bdc2eb853310ae30fc40c88d516762d0459f832b0a62392246acc4b033231ac5e48c5917d231a419587a30cde26944a68955174e216c452893507fe41c418d88d518760984a144c4b86ce3f8c14b819918d62f2419587a306ae45fc90f4c3fa93614cc42b8c4b03322d045718acd06561e8c1a88c3e989731ac62c8be906561e8c61fd21f129a2294822407580ea4f644a2cc4b18d901d603a8237928a06bc6c5407588c6175c2998237187a039457b88571802160c195807512c530f604391fe80eb1e8c61f83690d9e)) (q (ReplayFast.packedGroup 6 0x1814068913509f606423bec0ad1b5d152e0158a791856152c2a190f717e6229ca588bda8a9700ac04185ab184d0976062948283070c1c3c140b7872e102a041c0b7030622740af8ab906661df40418387299a2d1c1888ebe81072d2c40f8b47191e01d4188853710421df4199898d0266057c6c28ecf12ee2be43d3869f1ca2097475a85911546077c4ae81ef1f7e16a42d787af053a00f4041425d968a2d2c19d83652146181430686e715462c6475d85390112430c36b41839692360405b889d15722d2c5668af903060e2c3ce854b00ea14ec099833b06ca2b3c55181a712be446c5a288231759069e0bd858510aa415c7fe818d06361efc05a8d6883072be40bd8b4b159a1d940d389f50f3a152c03a853b02be0974a938b4515461e844ae81df29a60a5c39d8fbb24b22c642c38b25134a060c4a68b31114a039418e820904f91e8657c853b16962b3c2c8911b12be415c7fe936f116e487c14b8729055e2c948148159a9fa3a140ac82b91e22373a12ec17b0f3a0cec1b28389159e40e439488b7129a2294803831b22361fc45a2826104960974aab8bad0f41367604a8e909b0302dc5a48b4b22162d1a647c75322bd02de05b8c8f113a2ae4678c81f271d32b60158a7914ca207c1998387299a1dea647c0b7149e227455c8b4b159a0ccc9a68b4b159a2d1c3a98acf15f216443d391bb12be258482b88f302e636c45a288a11632477455148b1975e2e6c0bd88b0927f24fc63e4ba79c9638b259dc13b0e6a18343bf499d8ea646ec4adc8e52111228629a90430c1a0abc3bc40b79572228444e80b7149e2d2c57c88a715ca0a160ab83650eca53f418081df03d2256c152876502ae150c14285550a46431c80789131f7e07bc3ca85a92a250a163b28543218e403c4898fbf03de40743ca85a9080618ea05bc89d149e2d245a58af9168e229c3cf8ae512ae4234844807520d22d1c57c8b490f3e255c846908900ea14f45a5894d200e441c35288a715ca055c2b2833b0e622634097813d027e41bc953828503be079c924839122e600744fa8825266202b405b899d16492cbe60489478f46136a49fcbed114e301248fcc0917e2479463e48b78b0a3f82459cadb114e2c4a450c77d149e055c44e8b4916962b3c57c85910b0a1e742b28b470a861d948638913168a446c4af90571ffa05cc7f082970e520bfc3ca8d9d29f922760158b0a89f346fc7bd84f9165e25323d0ce071f0235523bec91f15c91dee5478a71114e29d22b2c73106890e1e8c78074868b16147f941a9860e3a92015c1a900550cfe49b93ea867b1d148424323838e22720d8cef927663592015c1b10055065e20e84b1247233c2015c197005506b6284856e805706b47968aa3005632b43a98377061e3a9459d853d26d106b6566802b832e00ac1918af88057065c0154137a79e3182015cf2d026e00ac0d68b4b13ea0cf45678aa3067e2d141438cad1e5a1db40ab830f068a2cec3d09089052e23b417e88b72a310d1655194771e590cfe3d6898d06ee204c6478e8f1142514c59d8b31164a1a94796813b2a42477458c4137832e00ac5a581ad13ea04dc3d6859915ca26347968cad1546021457c91e51676133c2c4939f06130214841856522a104de5678cad15ca0c243aa8377026e0a1c5a2833f1d4a2cea19fc98d06da41e209bcae5159e0d1465683091316262409b8af8867b42f4551402b835a4dac0cb8cad0056003c1bb833f20e60cf4572433f832e0e1c7968cad005627d45a48acf061e1cc419f8287168a2ae45518085264645448ee8f2b0a7a550c58c8b2516761d2485c433f959e2d2457c8cad061e1e7c19f907a870f16647968cad061e065c4c689f516922b3c57285850eaa3a9459d8387050e2d1455c8aa3010a420c7958b250ef62cc43be8b19246250aca3393c48efb14d481e893f11ae36023bdc4b7293a52d47804387868a1cc44c58989070e1df445985351ffa2c640218b2528d21dea19ecb49067a2be245acba717dd22c65cc938d17351eae8c98240826f0e1c45888b3116a22644528855112623cc09b47a18afe32b4295830f128d08363d5820d06351e7e2c2906c8ef722d447988b31ffa22c444c873127aa52bc3dd877b0f421e7c29a908b0b7a17a487949478e6a251a796c1b1195a3cb48fa8a4e9e5b0ddc9084137995a0c3c19f83230eaa0a647978137208936066c091629e570314a474f01a90a047a3bec3091e9e1df276bcaab26462bb2762c9e123ba279a47ac7a311ea41b2752c57f027644c2746d1dd13c113de24284f69b5b205c6d6447d9d1a11f2657c0bd195d07261bb81c88a5b16f42964e8f8186427a733c02321a913c621b84f0865f1d7c1974bc3821e2f0a732c0252281398e40c91b09c9f170c97549bd8a7a26f26fcc03b2a6912ce259914a80571dc40154dd9a29e1ad435d94eb00aa3f9a46ec48311b90fe62a083f89b6b16bca3843f18b4a0fc21cbc39724fd36b6746950e9357146c4d54da1849e48523a3c5370e8d363e29791389b17026c7ac4ae79f3a1f820e1c81b0385113e2f3844e867b0cf45734d8184ae2f5a69bcd8f030a34da6bfc8eb0da935d62438fd89a331d9ca534d0b86da3a92678c521023533461e98011030132be25e8f60991f204c6474cad8056512263bc5970ede4a5a210c4211fba0ea425c813d18ed) (q (ReplayFast.packedGroup 6 0x12c6c948378226023a410c03300a649a40fe808e8ff717c40fe90b68f8b1f1424e8a248f8b28ac2518a1e8ea33b9c77a871708621d423bdc3e307ba3bbc3a8d5331dc117ee05a8ef5048210dc2fd469f8b263bba33cc5f7216d17ee7b48ee08bdf388c32288fe80a317bc02881da8b274954711459188da45c21b0d44d18560d845ed45658b824c3a2a5cc571ddd13e69038c370932311a1a2c499145106c61228249049606c2184c30918510d06582866f16210c661a28319068230ba1a2cb0d16a20d0c57d4319869e0d6c5fa42ed85da2afa184d04d18350bb65d4866f1745096612c87fa8577123487a4285a6822c12038c7a700e2257c33c42838b2623c446c895f2a021182130c5f1040909660c9869e83db35ec7d341cb832a28da0d4c76f19cd069e8df8a5482b3377c1558e96829b049c94140bd903e150c3a085fb14de178a044c0bd11a2054c0aa85208107020c0c98088818f070416840898106152c04480c7175e29940a68b3d067205649a68b9682b32e6c4898ba9167a0ce455f835b0f4e1d942a18175035206544a587291412257c3ca932320ae072c18c82971b99053645880c78112152c04180c702b20a140a68591167a150c0d38195146e4c8c5c841a783da0964489900f218e00c4097879d0b0a055c2a1876502ea13e403a8be9027a069c9918073278a5324104831b114a253483587bf0e52198c6398794834f06543ce8a0b1466252c0d3895e84b3150c0ca8a1126462db20f6c1570eca07b480790c71f7e3b6a0f6c1570a861d9481c879510460e240f6830103f6431a0f6c1570a861d9481c87950712275418041598106152c04480c7029a05d46568a75151a1e9c1ad81ed14d606a40ac93b91512252c4af905727b6069a0f6ca8d14ea0d6c27c80750a761d941b295271512297c4ae94d3052e1cec9b79259114a161c4a6921f150105661ad84f900ea14ec3d3817503521ca481c882307122a244a5895f20ae0c6414b82af057605646c341a986b61e9c0ba88b723ae2534281885b114a401c0c8831b04c21fc20a6ca8f0a860532063c0890a96020c3bd8259270206a4a1088b503da065406393b902ea208417689a717aa13e403a8309068a04f409f896d01760a0a1a2d01300f605a40a9815520c24f14141c21529910966041854b01121dec0d49421066607b40ca80c7066622d40ba825910460e2441082ed134e2f5427c807506120a0c09e813f12da4924008827c8507404c03d816902a60554924906104fb0854141935704f90bb63ce85850a8605d40a7883720020bb44d4895f12ca198c3378ffd10c62ff445b8191018a1ca439b80d10aca01d212cc8b502ea1c8c12c8821068a269c5ea84f900ea0c240d943458f3a16142a18175029e20dc80082ed12be25943378ffd10c62ff445b8191018a1ca406887930bc6549408b89cf1ff509661a28729116e253480390e30ea225cc0d941ed835222d4a1083750f8a05d4a9388210a8616143ce88a117aa2ed488d86a912be415c7fe8319063641ac3df8297055e0ae412c872914e633247618dcf0dda357c66381f903d922863ce814f106e400417689650cde218c5fe81b303220314aa6482198064e345f547c5832a031a0d4cc0917e20a640d48c7f0666207c3918e9c83532fc4604829913a2150ca1081750b0a1e8c4f9936f032a1ca439b88ab114a031c03a8863129a41c43df80d10cc606a41a28c79243e314c0628565927626f48149525039e04f4526896c868b150c411872322b21e4c2f18ffb139e44ea0d4cc0906ea2f3ca9380d318f2318490f8c53026f03142c394808113152c0418089175e29945d58b9b116246b40ab895f0c2a422403a853d032a28248a48a908113152c0418175011201d42bf81a9026e2a2c63e8c0502761e9c1ad84f9032a31ec51a833307fe030c9a68c4318ea2f2c294901112be215430a818d213613748f780b5073a1ca48938c4e826f14ac2bf813b21121cd40ca88e3200e0d1409b8753237e46b43bf8a75180e0ffc0618bfb0c1a300a09bd08911c6235c2958a8f165e0ffc63f8c450666030c9a68c79179e15ec3a7813718a50d1650891ad147106a62a5808900ea020c3bd9421123e24fc3a9856507fe47a42bf813b03521cd43bf8bf117c60d143068bef01862faa3cdc195146915960d48195141902262a580890105031e4cc8a3881130224063853d104215942c483330f36031c0ab853d02ea1f148b99069269a49f409e859111424c8c0398b6d0f4e46b44af9057063608249e294c8914306543a9817514221e9c8d6895f12c2415c47983191b6228cc4508a2323ba26ba2b2c0c70a7a1594410c195146a4c8c63247a1a54e554c0f845658f36031c29e81950f424c8c5b6835b0aca2e423d0c753146e4834508479b818e14f40a6c19522e628e40428b92818f0534199893f018e06543e2899907fe030c1c583750f360c261848085017652323cdc79b17aa2f8c5f58535256644d23cdc8a716d9031e2c483330a7a30245f88299032a0c1c6cc8e8314721e6c3798fa1012a0ffc4e080c6829b24fca10814d18122fc49178c7e829b159445a4089951e2a2c53a877b235a258447987a706b605d44af905706321d4c2b28a8d1122030c54488a114fe14e4199896510c625c49a68a6b14be44440448a81029a2a0c25a90c3023e) (ReplayFast.packedGroup 6 0x3f63778b8d01fa0f54201895d1dc103f63778b7f277a125c07e8d64819b03247308ef5005603340d88ee702063be44e783d507fa3b8417b8d3b02021ac446084f083bb03e497a41b180561bbc0858b8d089e0a5477c888b139e20f41ea81ab00dd033677a8e61152200ac6f1823b019a268c1ea886910de21ac7bb88bf1112455c77c85f11f0a174c7708e651dce16446b280f9049e0a2a081c6e3089d03360248e611dea378c11d8023134621a44378f77107e455c0358fff1df2042c6b285f10b223b9a064ce611dea1b740648771019a3bbc38b870f0bd216f44ed860f1aca245c47e8f7710fa223c081844701d602347208e011a75040e73085e90056345c2b581dd1eae0b6412181b11c82087c69d8101052903367308ef5005618bc54880cd1a2e17b43818ee7020634ec11f843501fa0b92081cee71cc23bd49de8d6501fa10ac3a840cd8dba113c77c87031dce042c14a888b10da22f44d18e651bc621dc77040c98dba39840818eef0e2e1c3c2f480c9088e023469d8a91047e03ac9a28d64811b023406644479cc200ac548823b01d635941f5c24f1ee64952064c1031dde3bd42de85e90e2e1b7468b856b019203cca3584bd1ed23b8462b8a2a81931b740818eef0e2e17a4730856b1a2e01242408ef50b7a3374670802b019234ec08080211406280475682950af214c41ec888b0b3620bc41e890121921d1c03340c99cc23bbc77a85bd0bd21c5c36e80c907aa12e430880cf11fa390412289c0819300e47308eef1dea16f42f484471aca032446c822708560faa223c8b5049e10ac22387fb91763b822b5cd171dea16f4730802b1bc6008c7338a911efa21c412080f911fa3594308917518ad040e7308ef500562a440818d170bda17c43818c811dce3b8421880fd1aca20c43fd856b2266021c5c181ab14b520c65488ef51bc609044ae83d5277917b67308a910dba00ac3898ef9080e36846b285ed277a00cc120410395221b74024844f1df21c0c773810b052a222c443886d107a21f44d18de30ff60f54081806b1a76000c1138e41048a4cea12dc83104b528e601993f49457009475649d587262dda2b5c39313a915762ae856a8d63012435847e98ab61fa2512c1691301287e0158b7693ff00ac61249d580562dd40d789fe93a3017c7e549cf8baa3e124e2d2a5098d128625384a09383191c79f42ad931a36ec1568d6e931b0aac1618d7c91f717a42e1860f24824baa462c27105d522e62f4860e8aa34fd42a884de906f196c7a5914304451e5e367805504e23de22fcc73b1fbd17ce2f885f90f2d087e113821e88b317cc22c4831906235441228d4e906309246fd47fb8be2175431e47a587c23ffa36dc65b0bfa1b6a3acc93705fd1ace01c804108ad159e2898567100d1ac6010806a8b470daca06452d81f2040468d43f7905e0fda227d15704a23dca1efc3df124224947bb886d0376271470d800107ef094498343df8b92413a07dc3e101f50f5e134838c872b17ac359931c86930a4c4458319907a4c220dec1091ef9040e1ea88bd107a13c40818ee107fa3b9a04fc2dd03ad023e07b92e2811b3bd4777842b088e06f408a85bd1cc21bb4215808d1c4617a41738e41044e087c138809e811b00cc66f805703ee4d5c2fe808f011a3f5c25c83f7237a09dc76e91c9063106f67708ef51dde398466e8ce11df21fec7118251037a179c32283950b7a1bb4227852d07be0f5c4908925106a3ddc47d85a31236223c94f81db0d621d643d2860f051a0d24027918521f91fee08a80331dea015c0fb808f07aa113a2f6c053106d102620387fa87d73904173c647048a476c79f40fd8dde03f412792e1051e3e0c96f409d8b923f4c1288921124a3ddc436930700022712028cde3005a3bd473085c919ba338430285531c4627145db840910d221c42948f7710fa20d48278ef905ce3904122933b00a2001404e8ebe85cf12040328cdd19c202940758d65049e012ca71805103ae17b41f588c511de0b9c8558edc8aa7015c0fd898c874f1b5413b82f085cb267c6b242e3a09e455c29685c70b8a388c7778ee11df607e402093f4813f3984418838d1565027632385c710d221bc4388f7710fa22fc41a81d7267622e41d3867705ca0b8c04e809f0afa1e8c2a949b9888e3b842e3842b209e24844928f77117a455ca6b8e231dde07e417b49a79e9236524ccc4371dc222c61fe8f688ff71c0c3fd4821a15e252a2f7c0f30c8e04446b280471386026c124888310a203540d292f48b271bc476941cd9a2e3b8462b80fb804a17047ff9021261d0336730802f1dea04549fd8e41039a0f5420380cd1dde3594376809b01f622c20e6c02f022a4fec7208e611dea1324261845b104235940e689c31dde1c3c44086bd0d8a20bc95e8592839b1b740fe81cd131a1c0c11380571df254342f7498d805e04549a9495d88622eda3e2c7c501cf127c073494b9d7e0e4c9df816114f51dee7b4877b1dc2009496e8e64927f26e451540cd9dea3bbc2de8e610dda00e40508111019a089c7208647123e388c6b68ef90e1e4c3c2f3824b098a245c22d9530923f09142f4861111ff23f479f48d9822249ac26448b58072132436e819b27f63902458d2e71df222c4147888b110e246c43e82130b3e168430848b1849209146b28e2303ee2722450c09724aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2a1cccc3109f10e3629d873b0f1d0c161cc839b16810b8e0158c1e859b100c01a863b076e4a8c1f84255860a019a0dec477100a0f348d340cd8e722b9a04fc6930cd501a67f390f880a3014477a802b00d2027c73081bd03f207dc7778d170dda0334136821f1a76040414a888b111220f4422899f1aca4a440108e61020203d4a7283d5074503361c9809f00a206f40fc8eef1df2179c77a864500d21c3c2de8e610dda3afc0fb8d17005626d44d989b1019a3594135805b01562f1412a8edd054e3a749b181c7038a089c00e8d3b055e360c0808efb0246286c14a888b1222252c38c952911a21d2a066c02b136a07e47778ef903ee398412b81cd019a17840ef826924f62fac76e8c2f06aa2fd20dec05100d24bc4028809f00d206f477a8ef905c60b346b2826b1f0216b433642cd9cc21b8c12b82cc8633171c12b86e301ee4c047c1829085c73bd47308ef90dc600ac3878713084e53d46b28d1704ae03e4148888b111220bc48682e30856033c4589570837b4bc4730802b1dea3be43718b771dea398477c86e300561c3c38984271aca2acc12b82271a7603dc148888b111220bc48694f51a2e0b8c2158998813f0e4c034802b00a22acc12080a5063200ac6f18ef51cc22acc120809f0b9201a40288ef90dc606f46128347178a095c6b281af1efa286c011810f1a2d0d1e01581df04d22fac76e8347161906f677a8e611df21b8c04f8de30b9200ac028870f03f6345c01181bc813f01a40288393013d0b361eb8b60813f378c978802b1566090477a8e610b9200ac77c86e316ee1c3c38984271bf2154c6b28ee11a2e03e44c740699dea338c66f80511c820f7c36e809f1cc21bbc37686e31dce3bbc77c840903f2273c04682cd1a2e0f541fe82431aca011c770809b138603e40128881110620f442880690326035204fc3df0dba00ac77a80511cc208ec37786ed0dc62acc7738eef1df22a440fd838d1a2e09dc04f8d651f8e0d9ca8a43df87260f7a1fdc88b10da467a046c5d5011a4d9a1efce41005601441fd83df03f207dc7778d171d7e2acc04f823f1aca113c6b687171dce0f8c4108c14889f3bd477785bd1cc200ac77c870f0496179c14680cd1116077c48d8bdd0c1d0fee720802b1dea014473083fb1392359412489c310fa221c14643fb87be00ac559823f1c8200ac5bb8ef9007239840158ef500a21c3c38985531a2e26e45ba819b0bde49bc6b243df805608ec559431984da1b62172c5fd04da3f6a04ecd771f9102362fb8b6300c22742028c3930056388c77a8051013a3bbc2f485bd1cc21bb40468d3b011e2acc6b2823f05ca0e5475f8105052a03244458085123629ec188860e85cb023c6b2802b1a2e113c4cf8ef8811b02747778ef51cc21bb40158e2306320b9404687171dce27fc1ef82270ad62f0c0798ed31ac90f7e77a8e610dda16f42f48e410c8e0b9c24b891e85cb0c6404e8eef1dea3984376802b1c462acc11d83eb1aca043c17283958e2e03ac387431989e202760158e231dea014418c86310c3e18d4730809d0dc61bbc77c8ee7072a34ec5598241047e07f42c88d171aca14b4010824f0516222442294e5074710ac2fd43959dea398404e86ef1dce1b8c77c8051063218d4315861f0c6212e40fe8d17072a027c6b2811123810e562b580cf0cb6087c25887970da1027e730802b1dea390432381dc813b398402883190c6200ac71189ff013a34ec559824103fa345c024810100420a54445883d07f5027631a802b0c6230547308e231dea1ac404e8d6503fa3afc68b809f044e15ac50381111df23b9c128864509160e5204fc0491cc200ac7208245089e0a340668ef9111609ec417809f1db90c660158e231dea014473083a31a762acc120823f03fa345c08081031df217c418c888b23320a541458ee70dba093c2c88d64863300ac7308e23074634ec0288ab3048207f468b80210202012418c8ebe874739840158e231dea01441ef86dd0dc61bbc77c8ee70be237e477085c7097207f468b8f55004a0f543bd8d65022216449128e41085609141d188bf111a0424145477b804a093c07c8fff0ea320fc3a3c88d051512e66fc8ee10be239840158e231bc600b4559823b0b22155c6b243df8056388c04e81fd0baa345c75f804907be30b425c8227125912e6730802b1c820914146888b105e0c1c0eb43df83fa345c77a8e610d62359431983df044e15ac50381110e250f7e0248e6100563bd4720824502060a3477c888b11121c0c417890d1dce076c08584b90ef5027677a8e231cc21ac46b2802b1bc62acc11d87471a2e4b54215899f1df20f7c04e8df91dcd1d1e2e4802b0046040c7be8ef9021609cc773870303611ac6015804b049e1ac46f181fd1a2e3afc0cd80f91c820a4c445882f22ae075c77c82dd043e09c476e46b1849e00ac2e4828d11162224436882f121a467c0dd94e31a2e3b8496f842b256d19967c691568bdb243c7c9456b814a089c7af44f1840a014225cc42b25bd111e3d6922885cb03240d789fe836317c42368f4a81fb008c9af89a2819b00ac5e240c98056286a028ce23019201447778e6100563bd437689d480a3388c0648e611dea00ac0668d1700a2275437786e31dce102477c4051819a345c77a8e6101922a446f1824101fa3b9c20381151bf21994770842b00a1) (ReplayFast.packedGroup 6 0x27ec59e89e68e3301d42938719128e2d5c40f938f15811c6638c881f167a4e3c45395488e3301d42938719237e236205bc3c7228602da46cc8a715d51c662a188f92646055ca628765201e005c006801b024e37d43ac871903e123260d589d8900306644008d9e918b06ac4538a40900301d40d3881f118a06ac9c78801070d23160d388c3866606ac51e41a78a4e06ac0d348c18356066452548bba3362a148ac48b5892e4b02458c76517b1118e24e849100863062009c4630481002600480130f3522860c48d3c91071b7c7384831a162081a410c7291fbd1af635e86b7056d202e241880589e63922401c32717ed0b5629882d490030c9c53147fb897e18bc1c693e70e2d1eae7b487aa81f303e45ce444583123492210cd350eea350a1e6c585088902360fc808c81ef03dc450439b87361082178d4dd05e10e661cc83cc894303cc25041b184e606c215ec2bd13191f061c48e50879314fc1e4438d8ebe0e322fcc75f0bf10cbe3d7832e8f3725b40a047978022294a3c7c81d1529172e2d38c00884326f421044d589aa172a3bdc0311aa51d8e40e8d888ea31d8c84b415b86ce056a38cc7631b691c5619588c28e270a944df429d8b6e0a7237fc32b20dd1ac63068d708583204c3d682c11015148620e84b1290248e4290469d92263c0a34dc79b168d1a560158bda8d2700ac5894691878215aa33dc199035e27f2335cb5921fe53e21a1c4bd0e261c5430b867a839b0d0c0e64665805614b62968c268cab2b940c98a708bf700ac5f945ef92a240fa2f6d3a9202d17ae0cc92ae8bcf200c54845db835e4df2225c4910d56241a0dbc1b7089601522d1c1ab26e516860d5948a8ad714ec7db899a8ab7267c11e4553897a55b2296c02b0a1716ac58544f9833253c225cd1d305d6156c9d044838b0226da22cc6c10e250bae40d86c323a60da48ec82eb0ab6120a225c6cf0b4511163d1817b115d0ff66b9816887f702c46d742d382ae0b4c17f43d78eca0b2a0dbc36b05d502ae0db80aa877f0efc3e0427d84fa00721dec02b13d50e9e0158b0280e305f403843479f7218d47a49394867f148422942f194da29f2153cb79000e2a6210ec17515dd07361ad8359158d03fe07f8105021233f207fcd2b01fe341a085c7a7220503e67f893d0815702ac98d8be08157232405540cda2860cfa055cb8715b501a61f1935d1ccd01461c983f11cc2345c084806901563b9c7308eef0de20e4c0158d1707c630542068a1b184a01440668c21090a491460e40cd9dce398477786f100560f8c60a8c33129501a60348051019a07e475f8f511bc639841c9802b1c82502c07c886b11120a2c12582471df23b74a6a821c81f301440dd82c51dc20b0c77d844d134d03360558ee700d239841c98d170056388c0858ef9156603344cf8e40819b01240158051048a0a2c0ed888b110e16742d0886d10fa467c96d8de3046a34ea055c0691cc20e4c015805101561bfc77c80cd1dde1b9c9bb40cd80d201440558f51015607e403480510dfe3be473083931a2e00ac720940b04964a74145811108960014445883d07f902ae0348e611a2e01447118049019a3bbc10185e901f202ac95a8229201610ac22282430ff503e60158e41048a076a066cd171c4601240288e3500d2398401580cd1df217ac12881da819b193c2f8846d05e21b52034ce610726345c01580511aca03e40348eef019a3b9c37883e3184a286c60a811b081a11341de8c1d078e4f8a066c0691dde398468b8d6501f2011c1c9802b00a2033477c86e704ae07346128293088a222c443886d1096179c720809b03320352066c0cd00d2345c6b28051054e09b417284b908b10a9e2fe80510c9e398407c80471c820a9c12485db0aa6116c1d340cd80d23bbc7308d171aca03e4023802b1c46093c2f481da80d3359473083931a2e00ac0348ef904ae03340fc82a707ae3b9c374834717890f5e02882a70caa173c1eb844b045e1a721ebcde30046398407c8047005634ec04b8f970ad6222c444845b107a2114285932b017103367308d651df2095c68b80f9008e00ac71185eb03b501a67308d171aca03e40238393005601440348e2303f2033477382a704da10048f3811b1436286450a849d095a285a153cde31cc203e40158e4104924bd4145859f07f5033675f8de300a2398401580cd04da10048f3845b1a7615ac1298edd054e08761558e9c819b378c730802b1c82502c1248df905163b84a9d888a80d317c4028864f0b9e398468b8d6501f2011c1278069060a13e42f685b90d363f4457380cd0d22087425683d70da101a6730824f0be2014432785cf1a2e03e40238393005614b431b84f90bda1a6c7e8858b0896111403480550d2a25aa2f6c02b00a208bc11481db051634ec6f1859d2366222a27cc4f91cc1179e02892b51cce378a2b5c0971d2a3e5a2a9ce610056390404d80d710963e4a0edcf9503b514b612780f900561d44285410b8216094429643fd89920f541fe8ee1004a4812296c6e90cc9142e1ea83fd1ffe009477044f9849e00ac2f68e4089e341944c044b98452081a241c50d100111de49f8a32836b06d45b7444f8a161474963440983ee045a1f8c02b25e50bc613d82f087bf00ac61643d78d9e015446243cd98723104626848318b50ede094829e87473f9c5ff436186c2)) (q (ReplayFast.packedGroup 6 0x2af4331952f018a0e74a408b3518d60fa41f380650dbe435c08b427b84ba4ab40c0c59901da161c40c800f229a09ec8db939d274e3fbc0c08199137a24ec29d858713d23ca447c8043125602240b48f85258654920c0c0ed13be206400794130ec209ec9d38fef273a161c2cc91b7229a066439480ed1276161c0cf89fb1e52010c495808921063e140c080a92a49067e0bd833b0af20cac51890cb138e255c484903f04fa466c0cf427d93e62b7213dd50703324d6c0bd80ed13be0cec40c800f28261d842bc81ab148220844f9425d84fa0974606827d04ba4d3c076827d04ba09ec8b589bd0b0e06645a989f9008612f458e852f114e2ba40ab90690112234409e811d195e456c3318b3509160ca213dc27d255a097613d834304ba19ea1a1cd9f04f70d0c12e928f0332229c48989e684bb208c34e93b906720e4412e827b0aa50d0e0cc950726b6232446280ed08be208c49d853b0af2474481c85f92aae1ca48658957121206ac52383430b724b1435b88c084fb09f4606827d104a0eac0cc80ed0af22bf44fc80430bde4e5c1aa43aba55a09f62bc80ed0e0609f41d581990b0e2d445808b5713fa03140218b210a5e40fc2518329120624143318ffd118e52048358b390e520f044cd856b073a438489d43ab9b3e09f60cc870301da14ec2c3857904fa27a457f8afb018a1e74a83804315e20cc4297903f094624044818905200e3ff4463918927a21ca4331899b29020e7457a83ed0ae22b6213ec70301da14ec1d5827d13f60754348d323155109f6076827d204a1ca4865894d200e2d6442b8691008627da348d11b0d7617644f2427d84fa27dc4538861154909f619580ed0b0e05ec29d8579114e09f44f689e70a5e40fc251906912062414194812f10aa3ff44638663031a41ac05a872927fe0e741f6427d937a14ec2c380c511f21a44297903f0946240448189050652401c7fe88c70cc6446c8359481297a1ca4814899b027a0e741f68ac315c24924abc9525067609f21f6c76507da45ca348c53b15ba0f269918a9a87574d6c38192af11920314076845f0b0e06ac46287650d22291c1d49025079212ec39d83aa8d23161c2bc852f207e128c481890506523ff4463866320d65204394869111811c0e90e819915620ce42bc89e3242e06ac4539549147a176455a934d207e402438148579fba3efc3e0804313cd1f060ab8df48e9b290c51f8a5722362942381cabb15822ac488d8aac8d771e7488686ba81db06bc07646bb8fe245143548ac28cd70c7c0c680b5023a048404289c88ab72d3c81f8b1e834f1a9c8fe40ed80ea03b40d381990a4e27a44bc80c315fe19ac580881b001e04ec39b941323f22b6430a89410356290c2ad94af15f9156e007859901861d846f78543273a4e9c90991b522da1aec37e870309aa156a335c0c315fe16de29391be834f0664076866b034e03b403a85b71036003ca0985270e9a251c85a8aea8b6f149c2db874d0f82251c0ea47c18a4e215c1b28c5f0f822aa242bc94716ae267456a474d928e2d4a335c0c31b62278a0d3c19901da069c03a455b8a864ee447c83390bce4f142ad8f00834f208c0d3800f282616dc90989e1018606ca2f3d433147205a22dbc8c90f82030c9ad41a7834e244c3e081d5018627f41c3c8a713cd075646c8b56834f367c46480c3034d03b603a80ed03aa541c0cc8afb13d22bf409d90b521a22b64251866a83ab075400780ed00ea2064a83939d0a86398c9d38fef251e1ca429385791e5205a40b8812f0a3e054c8fc8fa50332185457d89030b3640fc240840b15e103b60cc838703aa003c03a852701da27dc4a38b4f102a412c9448beb216a2d342a185e7229903b61c381d501da16dc40a8075271e1d3485a8abc8e9b412c55745b782f601d43e089fb16a604ec193870721a22aa405a844b89025272076c38703aa003c03a802b10324e742a18e63274e376c4ef914d0e4618147f787c10b6e179c39c8369103225a44f389e51fce1b2c14c86430cb627c40768e3908964bd46ae45e7a71e23e47cf85e68b6f07541b4800f1fde1d342d985b70daa27ec794832711f201440b8833902a64f14a22438783aa0e1c0cc8075255a1f049ad904b035642d452043878332206403a87c126b6230c19383868f83149c4a3477f902a0e4a39ac7c11d7d1c668a8873283ab06640ea871900ea15e457d8afd160227a43a98735216a457ca7f8ad9148619ae2ec8af083ab1c6403a8199129625440ea89fd16a204ec85a90d115da128c228c5d9164107564a8894b0af21d4c0ea89f7211204ec39a90b511c61dfc5f590070c0a2a948dd885715a107564a8894b125a19ac0ea90b51d8907562288c3d027642d40ea90d08cd719ac47289e48cd71764886895b0cd524b64a8894b12ba24b4228c36512d611449a6492d8af224b485a8adc92d70d9462f8a9092bb15e44968ac911cb4224472911a92a3252c293857913f22d541aa91bf0bb22d4c2f7934d06662af24a5c1991b3e232495792ad129605ec0d5813b064e1c1c86880b5147612041d7494b8af206ac523892d8e6a53fa1aac7a70af22d34574875d06aa4aec483cb1d07fe2af22f7cb4d15a617bc58e48018922127446093cf14911c660cc871900ea149c58091bf15fe207c9c78ab08e33066440080750a4e1c644fe91bf114e) (ReplayFast.packedGroup 6 0x2d4c193819f0a7a06a457583070532075425c8ad509f206cc44d889315524544823812f018d06ce1a88f2f02924524554407f8302022403f8579035206645958aeb16a62d3c3aa853124ea24144798aa9033e0c1c0d787810d6227ec3028b1f010a0ffc418939483530604076819926b614f40d7869113f5067e0c085a082bb0d9c007815d08cd063692b8181811201fc0cc8181035606bc0cf81a9036609740c6827b035e06ac0d481b304ba06342bc8de103861a1c45a418d831a09f474689ec84fb03b429e8de1079106363d1832b0af222d44808903120a21547fe88c7031a1efa12ec0ed035606bc0d4853d13de465456f9323153906ce0d581af035214c41958579036639244fb906d232a255c5f589090bb222d458d41b381da06ac0d781a90a7a15e459389ef20da46544ab8adf12124c8c2ec903f153506a6298832b0af20b544648e4920da4654528894d12ae29048038909294209749fe8a5714961d4c18b91bb147d067e0768089245606bc0cc89f9132201fc59481810f460cac0cf8b4d1bc22c7429788b5092e240448189050652229442a88c7031a2ba4453904516aa0d441758ad2831b125c29780ed0a7a0cac0bd85790b1e45cc8348065025e063421b842f03520fa20cfce490a5e241a0c0c199011201fc5798afd0e6206ac52181af13d2060456c8755060e22b4950849715f6378457841818356290c076853d035e06cc4f4415d93ae1db42cc81570bb24c8c8dc86cf11a9033625a83c70e360332044c07f01da03e400788190ec24534352815d03322cac4c9935b1cc602242fc86cb169e2cdc554919b1b1e2c7a0aec0f900fe0604076800f10322024a098761274a06640ae939d0e52067c00c808882bb06643d180ed001e2064404833b2826057413e81ab148241142a288ab1212097216ac1ab149109f63d192af03562904524904512b226920c0c0f9103203b400794130ec24e94404853b00fe133c0cc8af312f22b646ac93a70e4602247f7865115f638543378ed51d5e0b6c71540f98302495c0c080ed0a7601fc13e950701f2208caab819915e62c044bc8ad90f3a1d740d789e927720e4419c833b0ff61fbc5788965121222d207cc57903322bcc5808ad915f606bc3ce866f0ae60cc44f487bf01f22bd44ab8ac5121230f481f8af084fb06040cc80ed0a7606bc4f4827d1ab106a627e83cc830306640c084f903022d5c03f80ed0af216840ea85d91226156c5a781a9120213fc56a4181833206bc03f818105aa0cac411817b0af20d54576952705320cec518872922b22aaa1aac07f03020b541a186dd114e279c4308732868706ac4628a5685ab208c076853b23a240e439490cb12ae24240d5891304bb292445a8a46830309741a181ab05aa06021a1cbeb114e2d4216ac32b02f60b541a18b2d13fa202c7248b390a5e30f459043438656229c56f89e70ae63924570852f187a2b7216ac2d5165a2bb456b89a50532480c63342d5914e1aec37d8ade84bb1d940d587a301da14ec267818102ae06a412e89f716a22c9c56893230bb20d6458d9351116a2ccc4808597114a394c4c341a982ae14ec8b990690eca133c1b281a90f82317c7df81ef0f2a16a495b863b07f21554a97425d865615e412e852f207e39244808b2d09fe2b2a12ec25d08a227f212ec15701da133c12e85d911d627bc2b989f084bb2c545648af713490606195858f11924abc6cf8a491c9226942b984f30a5e253452583cd148e401c20a92810e9901fe0d7807e81130c949ce407f83320224076818100fe14f4298857913d22bfc0218af104ba2bec25e83310e6209f456c82d50eaa0c1c58088ad245a206c245866308b22bd213ed323152d0976076804315e214f42988579207e241447994af15b206ce99192f681130664076818100fe15e404489fb036609740ea8aeb10360c1c14c8d9d0e31097629e86908367010c58f853d0b0e2d3c2ad84a3120a1e0c183869115d5022603f81810366097413d80ed0ee245ac25e80890e6509760d980ed00fe060429885870af241a4097825d0e62432c37f8957016a24242cd848104fa27b41cd949484fb4b144f884af0d1e278a12ec0ed0a7a41a409e812f0ee245ac4de8579097a4c8c2ec8a9b20da1cc44ab86ff121202d4962811d22b62a7a0d9c07f030206cc12e827ba32a279a12ec0ed0af2010c0e1906d232a255ca488bea8387465456e41b381da01fc29e81810f4615e48b981b313ee41b44ab8909207e27b404589e0836703b416c853d0a621dc426793230bb23d341a18ed70ea61a1203fd507035616840cc807f030203b44ec81b30b76291c4ec896f01da15e4836894d12ae401c48492c5118253649668a3f03864f9452b41b3875244cc51e407faa0e06642d081b30b32060407685871192003c8db92af0a6203b42bc81ab20da46544ab8a4112121db481f859b148e124403f80cd118106ce0cc81810b424abc3b888251b3e1cc42f64181833203b40c0825d036609ec8b589f9097a2a9c044c089293909ee076825d030248ac0d9c81b286e0064007941304f6484c0d9427b9276161c6f7853b064a4964a61418184ba060413d934f17a2066413e43438b32055c4eb876d2646239c46a427d8f460cac07685870af22d344fc8043163a14bc81f84a31202240c48288d71ffa231c86587bf0e52))) (q (q (ReplayFast.packedGroup 6 0x524991942d2a4901ee29e807900f65172031c53d0182517409e8062819b01e49c7881506660e2c29e8589018a1a5c4de94bd048205248a88085264604f495f837480c702ec0cc89950f3501563b2815703da557c533401580fe005418e8196802b065c02a801500fe2d249aa8b4902ea0d9c4ef8c7b001e119c3b6831f00f24dfc4eb82a502ba14f403a8707016a2e440ef820480ab00540cb8079065201fc5a48bef180e064c1a98299151a454402a809518f61fdc18383891d2101563b088191d42003c8a693a500f24544042939d274e51fc0314015832e015400a80f100fe0c7c1b389df2a22033491581330b0a1e7c39883110a6e255c4a982fb129e214c44a86050a06058c62582d6819b0d9c4ef95110f4605ec2c2800f08ce1a943b6807915122a2c3cf8731129a255c4a9895510b6229446b88cb211a23cc49a908900ea033453f85350c1a1de428181370d9a1b3c0ef8a8312c63d5209bca89149e1e8c0bd831f00f203cc1bb8a6b026e0d5c37a8191041a070a066c971298203345408d75150503c600a807f1bb9015600a805510321d844ef833b01e104de3318079149e2a2453f8a6b0e9e19bc0d98a83150204dc03a40f180fe1614a88817b01e227cc32a40f18e521cdc1cd4055802a01fc13d819305e900560cb800f00f2005440c93a5229a150c731939d274e23e42f98f2902d205c428f81531f4a018c7c2832b135a20dc2058651096a08f402a93c480c7150c0b8815302d223e431a9047046608c40e294450242045c0a284c1126603c200ac00f0b3201e400a836729364dfc4eb8467054a057429e82610182031405d858d236e26fc03181e70cba04ac00e40638bfa01e436a82e922a2049c03142e98bfa4c647eb830484c301e400a937f054a057429e80750a4a003c1b3846713ae1db41028279022e059c03f8749128e211c57c420580f208148a880851ede54945d982e8840b17f44e48fd7022d005603c83ff001e098400a83690652021489d880f0d9e1b342608f551e66047a00ac079032e0ca48a88085040a08c405d91cb002a0022130c07907fe003c062826106d20ca404295252276203c36682791ea9098603c80c5032e0ca4102c07907fe003c0429525227609841c488071e663d547f7820484c3203c93082611ea90a0e35382828037003400d81270eb10afe03c838b2a4a0afc08b42eb81ca2c8a14bc1752945031e08a810f018d065e0cb829707250afea64821504de09c423f9060857b2a0c0698a6a832f0e4c4129405032d070e97a831a832f065c03f8bbe832f01fc0cb82eb05e9065e03f81c3104a166403c83ff07164f7c19d87ff0ffa065c39491810e923e848c184cf0a7a385415e8c7b162e2fb4602858513e50af615e8beb176a2f8c3068e5b1dd6094470e42bd860e1cd475d8e831d6e384414c86e704a22ef20cbc07907160cec1ff807f03860a2415e8c7b162e4a3463a8bcb168e2fb46218c050b0a27cc9b7814f0e6e22ac452903100ea218c4a68c5d032226940688c4f18ca01e48a88085027a065a15ec2bd17de2fac5da8be30e62183466d8e5f1dee3bb4128808d1c410af61838ebd0e6a3aec3988c0716922f34125925e81cf039c3e28a23068a28ca154c2b3057a0afc1548d6a86ab0974602435182a6499218bc25d14e9096612e8c08835f15fc59d8bfa829314f418b407982920ccc9c081af0fd601e412c825d15f106be03c825902920ccc3bf8b4a80f306bc03c825913e901e61a8825902920ccc03c934d070e27a203cc14906660e4c1a88259029236c44fc89f713ca27a43a980ed0af20d643d389752576168c2408491093a27b44f889ef00f242fa1a8c35113fa09660ca835104b2066412e435182920b6e40a938e81cf039c2508c41093631320e5c1c306a905260a481ca852f206416d42898562025415a41a38c3e531a03bc0772ab105260a481a31bb601fc0cf41a380fe0cc40a481a3274a020a0d1c181029201fc1448375273a1ca413e85850346065457c817b13e62b920d1c1a307910a264ef835082930b6c0a489af294201fc0c08367001e1db440786a5217a3f8c8ee82970d36161439883c9032a2be45a28acf163241b414484a70c1a0eaa1e4c9f51422282c1ab87148293052416d41b38b0a04ec39b9312829301fc1e481810366003c8e9827d032a0cc45a38af915ca1cc4183875523ca05ec3d190450532417403a88a9029214f444a953902d90f2603f81b3032a09ee1988585168e2be44c58989168a2b941e4873102f61e8c8368299060e1d5413d43c98b0a2d1c57c8ae50e621c7a1d5d46d0df10e6e7ef80748723154495c435580fe020a13ec27d15f209f45dd835d17a90d4618e838a839713e40e5432b8a86179c3c8879329ea44ea0e5c1cb16910ca603f87a8863b0c7c04143178bce4fa2182cd7702d101e603c942f095906ce0d98a3485eb29d45468a4f14e248bc54542ef902a367a175c07f2a220bd4a6f42db80fe075216ac6b115e109f613e8ae506ae2ed213ec3530d3109ee17d894f129a0d44303860909ea13ec2798899114a1334177831d0c96245212ec327010509669478a1083ab020c0e1c331064e301a0d9ca11146e27d49178a0c835300fc3d5419f8662020a0c0c891030106362f587b48303168c12c40c7860a4f1203fc0ed011206040c6807f0332) (ReplayFast.packedGroup 6 0x4fac09b833d09d2119c13a829d278e133c29e8bb10b1254bc1f780590e86412c961815a826f1eb423380630b12166436a87131fc50336077853d0f5a412c03c8589099e2ec42cc813703161ffc234846f0ade3f8c066812b02c503362cc84cf0f5a16242b7813d0a124f1c7ad81ef2a5e16a45ef858908aa0ec406690a6831703bc09b9147099e14f45d8807900c60f3c0c587ad0b121664834813d003a11f49e384250ade02bc059952f2a8216248a3806301de04dc267853d176201e482583cf031641a409e801d278e16643d684250ade02bc059952f08fa065c2d48bdf096243da0cbd04b00f2133c29e8bb1026e0f3c8a3806301de062c834813d003a4f1c2cc87ad0b1210942b780af01661f9c19a85cb2a5e16e42f0823c81671d1439e87cf016616e20c5c079099e14f45d883cf0f5a018c2c4914708ea11ac23882c9258602a4a2d94e909da078ca2e873d0f9e4f3c2dc821b0cc1058e7ad84ec82b7046487b4137899e14f45d8806307a616643b6894322e503be8a38063026a1eb48258589099e14f45d8876d0b3203bc7f681b7026e195c363815b09aa33420adc7ad0b121db47f69147099e14f45d88063209604d407781b7026e16644df815723ba261a0a5c05902d104de36a83c70a7a03bc2dc8e4b0e7a0cd42a48f88826b1eb4825881328de0b0463486b518d903362c487cf0d2e0ee4a97407b8ede16bc786406da64a2a62031c06d02ae14f4267807b0bfe17f40f481eb03ca17dc2cc80cd09da04f403140f180562d6a031c06306e21e82066c7d30fb21c3ca13407b82ae1dbc2d782ff03de41a2036c1570a7a133c0368c9100f603348fd92ec819b1dbc0ab84cf0a7a01ec1808c770b322a4497681ff0c3e186c2f88621010a28142638cf519e632c4651882b04a20064895407b83ca2a42036c76f0b5e055c29e8589099e01b403d84ed0fce07bc2b185ff05fd01ee0668599002a1dbc0ab807b05fa0bfc0f4837081d3021487b40cd8a7a055c26785ff0ede0bfc7df8fea819303247368e750dc239da064c0c90dd61b9473d40c9910639ba063cf0f0dd21bbc78d40c38dce1bc478a406d82ae1dbc2c4806d029208d40f280c705fe01ee7df906880db1a5c34680150ede01e40ab853d0b12133c03d822f00da54bc061903a80db01ec34b868d0ede16c403c81570a7a057c2c484cf0f9e1f2403680a7218a148ca2e83d1027a4f14791406d845e179416c8ce3194232cc65580c919f2092c32480cd0bee32940ec8f9b10ea21e4645886b10fe20fc07481bb0426320c6778003000a40ec1ea806c819b33e428b876f224a180c0f48b5c819332cc65085e5071e4c342fe824319ee32942e18fb5139a320c10780e92536322c67a832101631bc41f5407b8d2e1a343b785b10b5e16b42d280790b1208e406387c900f602c41c78271287d02c62c480790d2e08e406387c900f61f3c34680150a7a133c0ab8c7702be135c05884c5098203cc04383d519423224641806f074a20ec677886b219a393c67b40c78d2e1a3400a876f02ae14f42c484cf09da54bc0d480c3a18a158c3f1861d2a5902c629e84cf02ae31dc03c85890f9e1f2403d8517196633e467a8ce319121ba41cc81070162062c64640b18a7a139c85980c880f714f4267815718ee02c43b785b1218a148c2b7945d07a202bc83a40798b12055c93e401980c603b400a80190bb5018e00a8a90803351dc4ee401580f601e400a80c300c62d2403d8079002a030c0e5807b00f20054061806300324d52031c0c701e2033403d806300f2005440d95232132528413e813722b20c9403a8193026a544209bc331032654445a38ae50f4605ec188814b292d03c6066807b14ea1e8c0cf807b14ea293c03c80150186548ca50800f04fa29c417a912d208a1b0445582bd10c60a5a066c019018f01ec0cf4019802a018c03c8085227625cc795915101861664a91881b003252840078807064601f404a94ed29861d2427284e1027a23e4a5992c307e5018e03d80c700c6033403c40c780f601e406380cd802a030c0ea40c780f20054061881b02b60ca203dc079002a030c03f4063aa46005600a8cf1018e005403d904b00c6097442e8316818f01e400a807b2096018c1ff80c700ea03c41aa40c780f20ffc00a938f0666162429e9069019a23e49919173027a052406381a904821f3cabb40f184b21d4c12e81af180501ee03d8063026e0c5c12c816300c64164a88407b802a018c9c7881500f6065c1aa407b80f20ffc03c853d11f200542c4806306664e3c40a808307160dd4066807b027e04f41938079002a018c19989a9278a03c20cbc063002a4e3c40a8163216a01d20b1c25d17a904de16d801481e3492415f4063802a03b403187eb01e204dc0cc8133299a4aaa09bc0f100c61fac00a833300f20664099934d035615e45218a3f14a220044ba413386863562078c063002a0ccc03c938f0716207c1ff80f1033215e457e88a729f20d942f740f1833203b400a858900f24e3c40f83ff019a01ec09e833307160cec29e88f900c615e4078813322e64c8c0a480c7048206a43e7952e826714c43a98ad917d62b74251923e81e31d4c2bc88a7060e0b5457d4063802a4e3c03182ef0029018e00a80ed0b120ccc03c938f0a7a0e2c40f881507fe0334031807b035254bc3e7823f0482)) (q (ReplayFast.packedGroup 6 0x4aca0387250fba1f5404f836f08c10d3611980cd066e1f643e687d5069a2d9c09790f713020fb40ab9065045e22741d38f8921ce10421a6ca671301027e2cc809f0d9e0d32230c0951f42496c0558f091bd60b3c6cd445f9d12374c22cc2b91d9511560668193066d11460cc822e888f064c1a5442f86a6052a212cb0b160e1244586441f805608821ffc02b05150fce56d90b5161d0fb60158007263d0fae1ef85ab06850b4e0c98765103a150c458832329ce4bbcaab85a70f62085c35c85330ac247ac83e84d51eb60b4a04ec09d03e90fa631885d687cf04f400e43d1810e150c25a80b6879f150c04283af9e7201dc03e815305f60ca2064c57d1fc1031e25f83ae80c7032403186ed018d0b5e2d6841f05ad0f262e083e11d59058e117819902c507a63b2832f05fe07a413d4391812a3efc5334075872201d203ec07d00e90f166828074835306a403a40bf817e01d2009c01300e90ec63d580748757111c03a43a59e5601d2194c32900e90c961928074813f027c03a43a38ada01d21cdc4df00e905460a8807487271a0c03a438f9a9a01d21c5cd8d00e90e263cb807487074f3c03a43818fea01d21bad23300e90da646f807486cf136403a42e985d201d21b2c68100e908ce1198074846b08d403a41c5838a01d2118c23100e9089e1138074845708ac03a422d845a01d2114c22900e908961128074842f085c03a4215842a01d210cc21900e90d6e33e807486af1a3c03a423d847a01d20e3c1c700e90d563448074847308e403a40bb817601d2060c0c100e90d4e34b8074818b031403a40558a86055c807932320ca01521a6c56f0ca610a21a5c0cd068b27fc0cc834380560334586433f819a27fa19ec3210f2906de2fb8a2082fb06dc6d38dab055e36a2056c17d015903be32d827a817f03bc05f433981de1af219ac0ef0a4106f607781bc866703bc1d1432b81de49ea194c0ef29650c960778aa0813f03bc04f42b781de0ada191c0ef0ec50c86077902e863703bc3c7431781de3eba184c0ef0f350c1607790a4860303bc33f42fb81de456a17ac0ef13550bbe0778f2085db03bc30c42eb81de42ea174c0ef27890b8e077893685b703bc3e142d781de447216ac0ef25850b2607783c4857f03bc36442bd81de45ea156c0ef11a10aa607790a8854703bc7f3429d81de24aa14bc0ef20a109f6077902c84f703bc2dc401d81de007213ac1611d7109860a98f3884bb03bc19f425984d207c2120c141028600fcabb423f96de2dcc2bd8b708477090403a422f80562c1200ac2ed002a00ac18441cd839a2f1c589422198e2304c60f848d1849052e0a58336843705040188207039329640e48b7883db07b4667420f841a325466582b9196908361068b8f1939083615582c5197d08166678ca1055633120f6cca1058a33ea0f5cdf3058a3c620f3cdb71cb20b1474041e582ae26020f1c5430f29072e0e58d33057234ba0e5c2ab058a34c20e1cfdf29ce050a0dbc1b71c760aac71b41b7858a0ae471941af8056304a0cbcdc11be20abc6e94195832e06540d78489092631320d7c477032f28b40cb8491092a28a20cbca2d144e12a4623419598b624fc24f8c4883271a3403a418b85520ab20aec23b00e9052e00a8338826f1694931413581de4712085c07302d200260778011001103e607c8383070a3ae207cce5d07023952077c0cd00564d2a076c52f24e5033600a8074818708fc03a40bd831e362a059c0b3158a2f041a78bb8816702cc1a58bf881672c041a68aee81130bac08b407f8a624e4203ac07500fe02ca03ac02b156603b403a808901f2006405e8199026502260768b3f011101fe03a802b15662e6c40c8761001e526c4ef93a5229a2e645cb8f9915720a640c982a314ca150c9d387230be638e470a8e0f1d3209144bf407580fe033455f819f001e033455f8585018605d403f802b15662eac3988331032629940778075211242d4295813b11c623b430a8ff51732065426d88d710b225044a983672942275c504854f0f76119c5d485d905da1a941c58ba10cd623a424084b10a0211845d240ef80fe030c066819314ca00ac55984cf0a7a03bc5cc815d235d03be55f8bab245e2e6a066c0c300fe00ac5598bab019a4a24825881527b20cec5cc8b9b1cd2330c18390b50532227c92f807504924db45d340cd80fe02ca061c07f157102ce734808280ff00ac55980ed00324a140cc8aaf060e01fc0598ac1114e2ac2059caaf00562acc944881527b20cec5588cc3064e0a645d3936d1d22527c12282211c7901fe015807f156502b61ad810b21fd01d60158075156501e63aa904080c7030c063405980c61624267853d17621db40ab80cd27d601e402c8509029613aa02cd04b21ee133c29e8bb1019a16248a3806301de01e405781350ffe02a49e380b32a5e0fbc3b6815727d6016408c407981de04d43ff836b0eda055c06693eb0a7a451c03187ad00f216242678bb10b3236bc7d581371f5a4f1c05680b32a5e01648b9415b82b6058c24382e282c700ac60d415b8056118a09bc0630b12055c29e813d09d601640b741358f5a119c3b68599019a519c0ab93eb09d214f48a38063026a412c03c8589099e2ec409b833d04ea54bc812829d00b20fbc9e3816307e6056a0b1c0790eda166406694670f5a451c031813502ae) (ReplayFast.packedGroup 6 0x371c6e18df91b7e028467f80250212222c44388bd10fa270c6a38111243211b421589c4821333fc3718dc71b96191c1c2810903ba0a2c6a3824723ee36f2050c0cd06ea43da049c9bb00a60594115817d0a9a274c0138dc90126370c4dd822b02fa15346e4809f1b8a17140508da302a2092c1248dc71a8e35b44e48f33032e07ec16c8cff070a04340b0829511162224451890d12520c4a0a8c1bf106a223c3cc40a1813e37143238245037e248441a8f7710fa223c109828d000a0c0c0eb4093813e371432385c50eea05446e380931b46091445c85e911fd024e302809f1b8a028407981c30126351a0e1c10f040e2722050c09f1b8a06fc490887d1386351c05082791f9906fe04f8dc5019a3cd43db833682a3191c2e2824b1f1e245c48c88fd10fa243444789c30cea0a3c6a3842b01e6553a029c9bb013e02d4029823c8197174c1664053804e26ec04f8dc51b92153402980cb1b8e05446e181bf038620d4447932e838719146e485c513a619d4988842b086a36fcab28196837f0e142a641519f1e23f4083c88f01d70e1499740cb80a626ec2a680271b92027c6e285c5019a032c6e187750bc6041c0cb870500562ddc103820101d60b941368d470ffe2f141298dbc820f10d40838151036300ac14a41519116222448d890d1341032e2f180530e020d2a029c9bb0a9a009c04f8dc50dba1bbc37186ed1b96065c6e38dc30cb606c46a38053019a032c138826d1b7a368c1bd804b05ba4cb40eb40cb8cb606c46a380531f0e36f41bd933880a7090c1298f871b79009e4dd82c50556027c61a85c900a6059401386dd019638dc2a686ef0dc61bb49758eb31d523ac40e1886b0cb606c44448d5b00563e5c12182531f0e3a8a065c9bb013e082411e402780a605944dd809f186a0aac1628e4d020a172401380ca80a726ec0668053066d032e1c28f7c80a70b1415589bb013e30d42a6822b02fa014c0a88647006e172410687b70ce61bbc3768eb31d52070c3e387d71bf2029c75380cb005a06fc0798375022221bc6888d5b107e058432641518b922484492887d10da270c8cf8d5b25aa3442029c9bb013e30d4115817d0c8e153401b89d30b92033415582c5041a10ac19b87b70b163ec4490892510fa21b44e18f250376467c6ad80031d4e34448ba805304264a542218ea905aa091475886ef0ade383432b87c70f5e27242fe834b02a209ea0b7c16f058a0aac660416f993e0abc649416583960732081cccd0572325a07ec6ef1c8d015602a80fd02ca4cf4081416581fa02742f380cd066e1cfc3e587d30fb61d0402a8543013e4bbc8a985130a323fec190836f0156314432b82d70ade3d2487b865f0846103c1ba870d083e3bfa081c0fd013a179c06683370f961f4c3ed874100aa3e842a1809f0f0a040c1b685dd03d207440b28c5121ee41940f3893d02dd079e64d8cbd055633220b7c1650a861dec3a8856f07a60a8c7d5846f0a65040e07e809d0bce033419b873f0fa61f6c3a0873900aa3e842a182bf06de02ac0f481d102ca314410d821703cd03f604e85e7019a0cdc3e587d30fb61d0402a8fa10a86057c04f913b0a0e05c40b492ef0a36054c0aa8c51268e4a0c2b78233057e0dbc05590f701e607ac0b780fd1bce00ac6d98d011bca040c6d24233813e08b67d5823c84370afc1b780ab02de09fa07ec09f0556382c68780fd1d3d07ae6e78ec11a26384c07ec04901f9074654381d083d332ec66382ab1931079e13d8ced23f505be2f882a319da195a02ac543013a03340ab816f066e1ce43a087d30f961cfc85080cd066e055c3b2809f201e07bc6bb8bb305960bf45b1826903d209dca68823d05a60154791416fa86628e40b7409d83ce03344c08543019a43dc99183e9013a0cda0f3c1e7013e03344c090f70a8601dc8a89529010a4c8c8ae81eb02a608c40e2947f028a0074044812112660f3c26041ebaa16022c0a98fa52729079e06681e713021e241c8878b20263fac1a841e7819a0a7c0f3915121ed079e14f8635019a51fc0f38233259e0cda0f3c29f019a0cdc10d86310c3e1e143c587890c5603343a087db0f960ccc628822d06964fcc1b780ab21ee07ac0f34233838a53d40a281231e7108b62cc86572299086e3c280cd1302157c288851520261dec79c41eb813e33ac6768217010a150c116865702a6086c0f5823c845b33b432b8c3f0a6609fc3c28b42843730fc0fc827e83d708c48d182e8813b150c40e82bd0636555c04e41e7819a260482390f6839b347c1578d2283870aac1628eaa832b284c50786011439027e22a809e82b7033487b40b3816600ac0e6409f813e052a0a0c499182503c6152820e813f027c1168233019a1f643e683530faa0d945b385e303da0a940f780950b5e1da40e1814102ae086c29180f12aee3e2422388eb07de07ac0ad819481e31f643ea8b670bc607bc2d780950ed2070c10d8157054a049c0f681e71766051401880f111d610a428490ee8437079c5b385410a7a059c078d44f040e319450f80f1050e08fa0a0c7d50fb2178c5b3812703ce09040a18977028214e4018944f040e086c07881f11c050d7e015835f1845027e217809e869b1124220409f88aa027a0f5c1eb1d99027e04f814a853f03344c0409f813e08cc3ec87d50bc5027e11980cd054a0d3414f82a1002e)))) (q (q (q (ReplayFast.packedGroup 6 0x43dc094810b278200dc17184f082170c5c17182ff0e4e17dc13d40ff829602ac40987010e161f1c00b87d3041e040c3eb807b0faa08f405389d3019a019c319861b01fe3c8ca68827b0e4e147418b90d9059608cc013802b0556092c13c8df081ff02ac0a588130fa601ec00b87d50f8e1f5c066823d041e040c053803713a60c240918981010a44ec0f240ab82961f1c00b87d3041e040c3eb807b0faa08f44e980a3019a019c055829f038a542ca1e863702ce17dc0ff40ab8206274c04981c51301024e31c863f015e03fa03dc01702961f4c3e387d7014603340338093105602ac393807b02de042c13d416f8c3617dc17c812984fe0b2a03dc0ab0e4e274c1b7812904f617dc03d9475130104a610b8370815702ac1b78317042e3cea055c10302160c5c055410b8206083c09489d28127052c3e980170206083c4e987c70fae028c06680671026024c0948296812740ac049822b0206083c4e9880f021604a632f82190359042e8158103041e274c13d85f50bee26043bd81ff0c7e15048fd82a920cd03f608582e8815f150429c814281470334051881d066d028e3c68789002e03340ca80a3029604a407e83b702ae0902051c0cd066e06540b8878d0f12005c06680670faa1f5c3e388110396049c04a824102de142405180af047905be078861f21ee3ca4a2b942302de0ba4116856e832b05c43c38789002e03340ca833710220796081937906de02aa0cac171019a0cdc3c4801713a6048c3c680cd0faa0cbc12082db02aa065487b41c5806e0bd20cad04705d2085c11e40ab859602ac1198027055637a20b8c0cd07e105be1b880b3193633241628ce881ff16bc8fd81ef041d03f607e89d2807b227424e822e802f53d400b94f3007a07d200bc0ff038a005ca7a82b9024e3d8c78840ff802e53d40668095144903f60f283b68033203c2339546802f033419b82b9007a53cc0fc80cd0fa61f5c3e380fd0f1a1e1c40e881100320f5c00b8f1080330d2c01e94f322d20b6c31a809f044a53d41b780ab17ca29cc37186ef00320af477e4019813e00f41b780ab13022f941a58a730dde53b4118865900323d9462884570cae165c2608ce4803302ac1b7813d02e201dc07f851b003a36bc05483290032065207ec0cd13020ae401e94f303f208c411294f5019a18140f880fd02ae55d417f40fd80564c84015809f01fa17ec34a830705323a2c7238d0d1a5e38cc70481010c8e02640b740fd805615e40cc8adb15de0d0c1838299028e03f474541f1857200f4a7981f929ea033440993b700560c74143819915b607c457742bd8c6a0b6ca688533098106de0fc81b6857353d40fac0cd144907c616c830705320dbc0558e8482df0914972410382de040a033c0cd00ce174c2e785d50b5216940fa862b0c520ae4015812f063e052c0f792cf1022050c6bb8083132e0f5c0f8819904d22c24581823d21ce43dc0628b048573403c4c0406da1ee0fb48a8806c83eb260418f81f50c4e0cdc4098083033201b20fac02b00ce20ac4168059128a15fc0fa90890c2a240c15a8343161601b481f862d074d0ad62d581f580564c820bed0f707da00ac1f94165867e2fac1ef91f31289019e06680670c560fc2081c103196d019e16685d50ba20ad42e985cf0c0a54b441687b70fae0fc4316806721ed04e626480e708bd019e2d48f270b4a019c0fa82b9037621bc45f8a5d057a05f41158165121600ac09c9320857b29742a68209057a08f215ccec705723a1a15ec1bb10d221c443e883513863ec421882d302220af2169cd610572355a0fac0f30b523c9c2a685a71ba237540fa817d047a0e2c323802b25ea3524088810f032e50ec072839883eb153411581650056375407981f5010a050c76784d70446242c12188bf0e8d07d66ea81ff0712088c135826d1a920c646eb406781e6153411982f1004e00ac0af80852a5e0aac0ff8d031aee37dc6f6802503ea090c145888b110e20f443e8067000a011c99d8d4b04d605f2166c5d50ba216a415a8f270c46189c066827f066e204c165c36f015630ea15ac5d10baa16a415a42bf819a20b215ec4591d110ad615089d28213030408442b393062c145818b0917ce2c2a157c02b054d08ce16282af0465018e031834a856302bc7a942a9855209be137827310190aa608b90f6854b06643494287805624ba0d1c543034509f613e9209052e201a13fc27f061e0c0c5b4427f96f20c1c5b24279891e129460840ad96f22dec54c80ad16d5092e00c8a1c8317062c15942478cb6193c0ae4019848e00641258386848f4a3c123401980320ef4125c199048d006600c82478fd60c7211fc65b0e1d068604581a08397404c4c0416582ca072c6904239856a049c15842339b72324c013421b82ae0fe2106c4211a7d07ae2428438837f16b42d981be83d3064c318881d0e1d06f65af8569102e1b0425b842d1b5a113c0de41e790220eaa0f1c9311272235c48483150a8e40fa0eec5a705ad006e0159338802f005c00d41d7a9ee08e20e8c025079103de12780f6839b033400341c38e4209ea0dec1bd065506fe18282a90fc9054602d811e821b00ac60b4109838a08ea077c35308a50286024887322ad024e2f880ee80a71d940f14027804e37244dd809f1b8a17140298165045615340be80930dba1bbc37186ed032e) (ReplayFast.packedGroup 6 0x2c0818e0729ea39e42f480cd013e39f407390eb0dd63554739811308da06842634103816a02b4a7a800b019a027c0818245020e0e1408586ed0de23c5c082828b110e243c6b3811321ed042e122809f0132002c78e864725a5041e0818245013e026405a80ad29ea002c0838f1d0bd20434109859f02150436440887d105e221c0ec83030519042e2f4802b051a26144458307123622e2083c103048a02d405681f729ea002c0748e011102221443e882f106a221c146830303b2167407892de8207027c05a80ad03ee53d40058e291c561bb42de864701d203c433a8835020d03ae00580ea81e3191c21584351ed24ba41ea8f131c4e247c73940eb924a20d448d888f01d639e4a1888b91c0d03a6a7a800b03ee03a47358f0b1c4a16f47008245110221f448d888711720c3c14640e9819a191c04c85c7005210dc33a892710924c52056c0190016396471e809f047a3b5401994f51da21bb405681cf10ee169476486a3048a090c7eb8e16815b3b542de86ed0c8e07dc70b85e9123e0b9c1ea842b1ed24f0a00cc019053e009c112822b019a43dc0428117133e0024081401980320a7c01380cd04120c7c01580ac803305c400c810b053e089406680f08033042c00c826d0db2004498c829f044a0334074820682170a7c013822500110066005814b0f5a514c403876705421dac2b38599053e009c112809f019a00242f18bd30e1e039c3ed812f143e00640b282011ed607840334103813e002c387834b01cf039c78f8f1d0dc639e207fc253031e0dfc56340f1a1ee021410140e791ee39f436f86ed1cfd0366198880280d3008c03440c18a1a45da058c23f0185027640987e08103033487b898122a20fc202ac981004f015401340639a821bb469f4027804e002c53394e70f221d7c7fd93a31e4e178a013c00b004e02748434027816244ec0a580b10ebe1d9479385190016068c042808b0102018c8ac87910c5607f418081390992009a031c5190a26002c3c287410fb60a8c3ec8145024a195c0ee870f0992018a059c08502b502c60058543013a1e4a057c18f161902ae06c800501b5029e32d8f86814739747748d630162387a03fce5d1dd21b9c77840538dd61bc472e401780ce14f403b400b829600ac03f822b019a1f4c00b831f130243dc005808303322bbc34988a715b6014c58780a300da14f499182a6814700ac09d90d108962a62005c0cd21ee2604015807f04561f1c2cc88111026002c1f68b0f161615e4053805908ce2514051899f296e4342053c0cd21ee0fb4585898107d62c3c03f82250faa1f1c3eb87d3002e2b6c1f980ab060e1d5403686b1099e2c0c00c90250f7214241fd407f80fe00ac14f80b5019a1f1c3eb87d3002e01ec87b80bb01820bd405980a7102202ba053c0170fa6033403f80b500560a7c03d90f701761f5c3e380c105ea02cc1f683f3014d02ce87b831f00a60fb45878707014f0ab4036407f8056029c3ea823d038203343eb87d3053e01fc40888130a5a0c7c2bc885f01660a1c298819907e62c3456d8411060e0a643aa952f0d620b441d388970752242493a8b048167055c02c9321128a0ad48688b0d21ee128c83283a680ff03343ea87d70fa6005c18f8083015e014c41582a5063e020c42f807f063e020c2bc81990f4e2c3c29887530166240c4af859b18161fb2059c0b3067602bc30a908900da317c0a4407f8af206649908aef00fe43dc240949d055d02be18f8083033222cc57740ab8fa613b44a240a78fa604bc14f84ed0147033409d806c8017033440888130015025624e814080db10440158130806f043400383a68063025c06a400b905a1f5c3e9800b2a5e0e74415805901e63d9c0af801700564c840038343113a25f44bd8adb0af214c418387550d620e9c3dc923b010e1094583822f028e47b42cd86070e56240c46781eb0dbe1bb43338d09107601ba005c02b26ee4c844a282b5027622741f990d109460a9c8ee83a68013005c066803700623efc87b800b00da260410285d100120fb403384110e9605f4269871d0436365a005c14b00621f2c04f8017006e3efc10287db001653b400c406d802e00dc0a58031019a3efc4c082050f961f6c04f90f707da002404285072276006428480670ade10440be945702ae4de48ee8fab283e01b411e4093813e08f2018c0cd21ee00dc00b85e3024e052c04f81ef0e4a1f7c2c48145006202540a18157029a2ecc2d985af0b5207b411e822328ae024c31e84bf1bf901ee0bd821c80db033474780c50852546c8f182c1284a2604033c13f07cd00de00b8b67019a00dc2e8872105421d2c8348980806f005c5e9402781ce009c1558196802f00dc00b87211ed9005e0668337006e005c04a815b006e005c05180cd00ce0a841db85af00da18dc2da898080db204c1f6831d00da04ca00cc0a70031005e06690f7002e01ec14f4017819a005c4c04019856208f200bc0cd002e03c43e387d70faa00dc051806701561c2c00c882a81574544a11812703de02ac17485b3010a08f408d94570cd902ae0938fb303de3b3c5c2823d0b66515c11140198eda16640428157217a07fc2fb82f30c6e0064a3080af137e35fa03dc037014603342ec8d9703de01b201bc0a3002e0334033814b0faa1f4c3eb87c7041e040c03d823d006e029c055881301fe)) (q (ReplayFast.packedGroup 6 0x18fc0fe823a800b000472e8001005234540088edf008a3b8c1ee8031004a001402a80f300ae358c02f805b1de9017e0008d15008e3b7c77183dd004a1b74206871126323ffc121827704da1b0c41c8ed91c7e2e04425809b01460d3c06a405b8002011c36e870116c63bc4121845d1ffe20e4420883f1096238444680db09560694149405780020114014800500aa2724388806b084e0bdc0ae40458002004476f80291a2a015407984bf01123bd4774870507c2170472e8ef116fa4c3c48e883f019a06d403740318002004476f80291a2a001402d8d6300ae022477a8ee90e0a02e472e4011800200a468a80911dd200c40028055012603cc66a8cd91d72027c008804500c2017c0508ee3015601a46ef40ab9ed244fc0608fa88143000475c80310052345402a84bf29120334156932726e1027e01d809f26ae07cc38885a5097e0ee204fc001007621dc0ae80a5003a0b8c11c8f4918aa3e2c0c585b5097e14e427180cd0256072438885ff0539024600280550bee02b431780910d1603341be82a6812300a4044811e80af00a40a8800480630004014800500aa015c0188ee900d7000406184270235015e0008093097e3da411d40318002181400280550062358c4e487108063436c014c00100d639740188ef10226358c12b80cd00360004002806b00aa12fc02b811504760244019809300523b7c0898d63019a030c72e8269042a3b6400e837f031e054c156828480d70004018871100d653d411d406b8002001402b805500621c445b182430bee3b8c7788e5d0dba03cc0878d6308ba01ac12c8ed906fe063c1488e93015501ae0008d6304863bc472e8e3f1f8203e45c4403180023974002805700aa024c4e493191ac609dc13686c51db2030c08a8ee3031e0dfc0668b07160a121444e40058002024c36e80f31c3e01ac68a80051dbe4adc7748e5d0062043c06740318002024c70f806b1a2a001476f92b700521c447748e5d0bd21b7407980c325c2267c6b1402980020454974823a800b000470f800500023ba40358d1500aa024c72e80291ac6043c0898d391dc610cc066802b16e100a600085c10bd201ac68a86dd01e6012c12792551da6276c43c887b06ee214447e861107b63b8c08a8d39000e00c2002c0011c3e01ac68a86dd01e600146ef8e5d0476043c6b1824f262e06ea002c0010112387c0358d150dba03cc72e80051a72043c1138d6304b638fc07c8e9b051900160008ee30dba10cc01480810e023bc41288f7f051e00141fb888a80d7000402a80930dba03cc04f806b07aa028476f8f69015a3ba41f18ee31cba08ec08880cfa5c6358a056c00101263da4a99823a8143000436e80f303a20f7477480891dc5027e000802500463b7c43b8dde80d7000402480550dba03cc035884111fa027c77481d124a23ab476f8ddf0b7e01049fa8ef2813f00040798ef500021c0477880a11cb90156000805501f202b2044c0010e163bd202ac00100aa030c69c8e5d0dba03340448d1503ee07f470f8ee9011e358c1ca80f9013d022600081c70212397404986dd01e6033c14a888b123620f475c80d91dd2022477a40d9818e01bc1888612819f00040848e5d012603cc75c8001038e1b74186830f1dea022477480c71395015600080f900a9028e12480a280ab000404980ad019e38fc72e86dd01e60a54445883d00aa18cc0fe81f92a66345470f8eb91dbe0914024802504aa51ea02ac0011cba1b740798295111620f448d80ad038e00e40498ee900aa3454063861300de0c4475c40c780020f541f083b91dbd01560008115021e07dc02a40ad8002397436e80f31bbe02b477485c31efa008c68a8085053d02e607d8ef0815b000411d8ddf1cba024c36e80f30c4e18cc8978edf0b9a263a051c29325fa3ffa04fc0011cba1b7407982951116246c0848093018e0ec476f809f0e161c140898ee91de234541f08564813f000469c8ee3024210cc0fe8c0f07b63ba2049c00106ce000472e829f0002057c25e8ee31dea1b74079838f010a34540448ee907c601bc41f888d0361022600086dd0e0207e47788eb91c3e4a1c1288049060651ea040c0011de901b619680d880c70e141a4405581463b8a027c03f23a900be000823a8017000406140098a7a493c17a4001819a0154066802b0032142c00c8009046200ac066815b000215e4298898103320484240859b12061854844806d0a7a00048418231019a056c005814b15de16240a492672646022456d86f31a162b1a013d17915b5006601580cd2641002600480cd0002081c1f8400182b603340008081003200bc00580c501760c2409281270bc626040b18729004e021c09683ed074e01b45f3889c803308c4000c0010032002c6428c871a5234d4027803329ea34b469f809f1a82018c0498d2703ee4fd4106879118c9024e2de8647048a17a40868f3f05ce4cec108883511fa10640bf86731172160447a4001800202d4027c019012500060b880b5013e53d40328019001607dc05680e71c86329c6548e451c6237fc2de86ed0bd204141c282951116222448d882f108a183c30883070eee1dcc8648001000a013c1e180b911de10d421b922281cf02d405681f7013e53d4005810301ce39e47038e7d0bd2191c07485bd01e219d449280eb123618441ea947f030a35e2073c6dd03ee) (ReplayFast.packedGroup 6 0x85c006808d00da025a00fc0cd03261dc419280c100da5074019801f10ee08a411a86dd004600ec0228061005a0264080829f02be02bc37e870900ae00e494a8433108502be0168037015e272a060c0cd22c2260203ac0cd00d9004600888170ec237bc62c86b522aa1e4c31886fd00e900462688011102e14ec2a180cd028601b453b804e8023064c6ec8010816303342d54001800202c205ec00103cd02e600081be815f00042a540ad80020e0203ac00100e902ae000830a814f000414440a5800206a2009c0010025028e000833880a3000402840a1800234da04fc0010755027600083a2813700041cd409780020b1a049c001072502460008e4a811b000415b40898002075a040c00106d101fe000900280df0004175406b80020ed2034c0012385018e0008e1880c30004770405f80021f9a02ec0010fc1016e0008ee480af000477c40558002378a029c0011971013e0008d9480970004741404980023372022c0011c8100ee0008d3a80730004773403780023bba018c0011c4500b60008d168053000477d402580023592011c0011cc100863d98d18802f00044e1819b1102345c41781f703fa1a7a008c001013900260a9816c800f00040ae4005819a43dc0108005000e07fc0008009004200447788e5d006204543748ee2800f00040038d6300223bc40028e1f04ca21d443f80251f8238fa004c001000a008c70f4005819a000400b8009000e358c72e80111de2095c00280f91789005e00080071ac600a468a8021001239740088ef104ae01fc0fc815d04763ae405280cd01f205845349151002e05340ac40298002008400881fb00fe00c2011c23b004a030a010c0010012001c6b18e5d00222a4c7784009800239740038d6300420574066802d0012387c1348ed906fe063c54c4009800200846ef823b00223bc472e80290dd23b8c08a8d15004603cc004402d80020084008802904763bc472e86e91dc604540ff80011bbe077c75c93b502b20b0caae8d908053008401480011bbe00c468a8023000e358c0238e5d00223bc412b80f3005900c60028085031900b60318eb8805300145ca40218002001c00880211c3e0a04012c001000e358c72e80111de2095c1328f77110e089c69c80f91f2d00860008e5d000a009406182691db2008401480cd06fe2dda014c025000e1022010c0011a72001c6b18e5d00223bc412b800501e61ba403f8ee303f219e41ea84071a2a008407a402580020044012807f000200447788e5d000e358c0798227260a38fa012c001007200447788e5d000a335466c81b703f217542fb863b019a02ec29f80810f0e3e8c50f82e30dd20fd477140118002001466a8cd90022387c0148025011a07e413682f7018500960008ee9000200a40088e1f0bfa39740038d63000a00b40618025022a4af477182770de2033476c837f015d00960008029000a004470f802d000e358c71f809b1cba09240798cd319ae345408f8047004a00c413b8ed906fe063c06a884d109e20f443380cd160e2a640ef8eb915b6058416f82e100de06e41f283d90af21412018c0011cba00a400280111c3e00b471f8d15000e047c0128d630dae3bd406687ff01fe3b62012c001000e358c023809b049203cc22d84b50962035c7b4884d1dbe20f401287a4805b17f41368401043e4af4a2240298002004470f815d04760294123826d044500460008e5d000e358c00880291bbe057411d80c50062155c011802d1a2a4adc76f403180020dfc77a8ed904e2029a014c001000e358c72e824f01e600a408b82271c7e243c44380f9051500a6a7a8010804320fc44683fe802300040038d631cba093c0258ee924aa21e442880f3002238fc04d80d708b617a46c580c302ba00e47bb8887107e21d443f8005017a3b6401081151a2a3bd43ff80c50516084c0ce864300de1b442d280c68043000472e80071ac6001407980288023000472e80071ac63ba400280f300223454010811500533b8c2c986f1041500860008e5d000e358c92a887910a2093c025800501e634e404b80f701aa116c0c78ed904e21b5c3ff8ef4802300040328e5d000e358c92a887510d6045c008837f1db209c410f8e671bbd004600080071ac649547bb8887049e4c2a003c001000a03cc72e80070226044468a80c3010200442c891f708da10042f28ed91c3e0dfc024824d03b500460008007022634540888d390042030c11d8e5d000a03cc66a8cd91de200a403f80111c3e002613a8008802309ac04640098092094420240078002001c0668ee31cba00141a286e900a63bc477485f10ba6002431d841f01be038c14f915100ce013a004c001000e3b8c00280cd068a014c77484030242031400080071dc6001404080cd068a014c7748403024239743748ef1002220ac3fc882d00020014066834500a63ba42e9803b25521f9c3e88f491f1614e414f800902d9004600080cd256e18d468a82371d7203e41cb9370800f00040088ee30052014c7748e5d0dd23bc404080cd000a3354018882b105a3d9c3fc8ed906fe4c840038425007a1574ab540318c6a0fc2008c0011dc600a40298ee91cba1ba47788edf010203340028cd519b2017420f80e3053e00443c687870a4603e40a9809504ba52fc60d4011802200da014c00506950046000800507ba0f6c68a8ee9021e))) (q (q (ReplayFast.packedGroup 6 0x44fc02085e1255205247b4853900ee44fc0338f490082178495481491ed214e40098f450a3600d402880d701521df2028d13b1f721ec43d687af059242bc240815b218612fc0284035a27e019c05d815a802700d414f80130bc244fc7b492a901160522009c29f006a004c05190de80270a7c009952b0147022c0b84013853e00d405180870025028e01a83b90b5202aa02ec02b01d100de01580368003000440e819300ba05c4ab48115053e098407e405d82e201742c58193103a18c40f487170146130c45d818080bb207402e873f01720c8c0c0405d903a064c02e405780760242027c02b009d01461a5801900ae0734028809d0136009c04880cf0aea14c41bc8753034d03ae058801881d3066401340e783320252071c07f0031037e17d847a81b700ac035405f8b16017a06cc7ad00bd035e08b815a81ab00ac01340cf805601b203fc07f053e17641a58199004e12f41ab80ad018a1fa4a37407f8696033c03f80b1004d033e01b8531039a013c01380cf120a23cca5740cf839a15dc1a5829f019a0034962806d1faa02b2066c087074901ee066807a818f03341af40c3819a0d82060c0cd02c502be066826e8037033400d40a5819a17ea04ec0cd045d026e066889c813303342124097819a088204ac0cd0d2902460668692811f03344c1408d819a25f2040c0cd12f501d60668b7480df033460d406d819a2c1a035c0cd183d01a60668c2280cb03344134061819a20a202bc0cd105501560668b0a809f033456d404d819a2c22024c0cd15dd011e0668b12808b0334522403d819a0dca01cc0cd1855005e0668bda80071d4c397857d0f3a4eb488c4001819a26040ad8001103a064c02e873f0006005c01781cf1472395a000c193103a18c4000832280671a8496c4027819a008c4c090f7113a001c01381710072003401e8b090a7a4c8c56d8045068a204c0198692808b162429e800d01da241424b804503060062022c0852106454496780fd014900f609d90e68073033487b898102e202140118007004e15048ee8adb00720d1401e804707e601145844047810a454489d8346808b03342c4889d0af200644158531060e1d543d692752542051c48187290c0a233cabb805f21860e7433181eb160d00e606691dd0a82021489e84bf1ee20fcc11b83cb211e019c5844027806e00e40228171019a227400c853121ee26040118047001a0acc45a853d120a4c8c4798731004d011e06690f71302021425f8633215d0116066803921ee2604022800d010e18bc89d8923068e05c2022c0cd006e00e44c080110d26227487b8023116a0cc44818ffd116e1ca428781708073033401b889d21ee26040118345105220b45178039008a0f440068aef0a5e2e2a022c0cd00462c1c3b08599068200dc44e90f7130201240668023082e0d0401b889d0b06011421e88d312aa011a022c0cd0b1e06240228aee8093033420b8583119a24044a681eb087a434c076839d016a0624584800d0f76519c0438729022e420c7dc84ef010204fc00e4047934a00b2022c805079900fe06688110076021479c81530a8623e49918023103a0d140cc869506c21d7401f8c1f0652039403e82fa807f318c0688328807703349814039819a025424e848707a2307a019c8a7005b0334aaa4023819a114460d4007819a001c19385fb019a001c193885e800f008c2c1842b0066066401d800d000e14f40168019259e1d0481a803f23260172016c0cd01da240c467890111ae125c01c8171010a4c8c028802d15b612dc1838b07028e0f8446e403b819a10ac2a0808700a212fc01c8485160e12cc3dc83c70c4a0bb48b7840b01224802003c007082100ce066802301062c2c2d5801900222cfc0288c23000e0096043800c8047033401b83310066008c04180110cc9008e0668033006e0cc42c1819900462c4c00880190a621cc40149417230200949fe80ed160e003417785d10f710096066873112063ff49238aee804703340cc83310b0616dc3ce8b090a7a008c012800d097e00e42428b0723be05c2012c0cd066200b43ce897d12f601242c184970a5e03b401c8901120612dc46b88cf1ffa2c1c3df87bd24ee458c5eb88dd0cd219c4396817902ee1ab402383a0804703340328087001a125c29780ed007224044818905096e044c08a88d71ffa231c58380250076008c3df91630632013201bc0cd266d00ce03a8051010a05c2018c48b239900863ce814f230e1d741df401f819a064c36194591fda01bc91080210ed61564034827b042e09f2006c02b019a0eb40064017896e20740c980a320f9003606681ae800f0f54215839f00d60182001c171019a18c400180070e1e1afc35c808d00d9001e0668003032601b2001c631001a1b743b88055004600dc003832506b60d548b08017008a000c02b86bf1a8a0e340a18bd3009e070c16780288007170c7c88917123221f443592950006435200bc5c31f9e00ec72788fb10e200c447e826d1f22015a003c03700aa170c01186dd000e1c3c13682730062276c012400d8dba007c006870f0e2e1afc35c808d0066002c04781c70642458403a8023000a01140c0801702220092047c01f0dba003438786bf0d720234019809b0f2100ce066822704da09cc0368023006e00ec018808f00490036066801f0c62185c04e93a329e6) (ReplayFast.packedGroup 6 0x24001809b0162006401280010696001c03580710079001e01d800700a1003e14f800d06a600ac005801100720a7c004857f09ae132c024800f007a00bc1a5817b0f4e49c4024858b06a6018422b848100861054141806a8023002c14f80090afe135c265802b0b1e066402e804706a6162c024803d00f600bc3d3800f0696003481f8901115e105422b86b300bd0036012800c801f0d4c024802f001e01142f0804100ae0044012400b853e000c00f834b0026006400a805d06a600fc04f8049001600bc04985df052e02bc06b80550166009432094330c1a34740504015809e004e001829f229e204446d400f808a0182004c29f0056006c034802d0066002402c8b3f002e003c39e8019060e00f415083270532012a007c53d007e55dc00980a6801300cc002853d0011001601b8331002a00140078019057e50543988028801f00ac01b8331002a0014a03806f001e0d2c0018761006a0dac5e493dd0b9e3f1201ac03d0056005c198800f000605ec14c87a3134a0a844a68053114a120c0b9806b06764672016c01b009e0076001800118b2075200dc02b003614f40cc804c80370664208805d001326f40018049003602cc0168035003a019c0044035809226f410a80888037420c01a80d70036007202fc5e10021007e409801e801b003402f4061809203ba02fc04900ad00f601e8199014900d601a80d680b702cc79c40578242056a02ac11d02b5014608f815a801b00340ad4007800e056a012c02502b50126062815a808b12f40ad40438962056a01dc0e502b500d6070815a805b01cc0ad401b81ba056a001c003003500461ea83ba801b12ec0064007896a0032001c003005600d402a80070356011429e801102b5000e001802b006a104402a8527006e251c0164003807600d40018077019d00ee0158027006b056c003829f02ae073400c952902e100ce0418327014900c625b815a8007056c019805d006600ac001834b033212442bc8007053e055c0188037006a003496289030c2a05c499191512a5214f40978945011e47e201ac157010e150402190c702d6251400c812f173d00c614f845b0006090c018829b026e00d400387ad017a0d4c02c874b00bd00c6001834b006612442bc86ab00920a7c01d80c5001a00c4068952502e1012602e8032806b00cc001834b09221aac22d82430dae00d4006805d007712ec06288a100b500d6001834b00660664048845b04861b5c015808d010212442bc86ab1b1e0f04962803103c6443c480875b0eae235c803847324a6106c12982670df2182c4888925006a018473f40358f6e19da019c04f000e0a7c2a18011a64605c2001c02b0006004403e80548023000c36e802b0022038a001c075007615e4001800d258a240480388d709160f0422d86af08ca11cc7de80d30a9e027401984bd006900ee015803b00a9000e0248003006e0004027c0190162026a024c02b0356066402283c500b900d6129825f04c639c471786db1c09000e0158057000625140cf879d0d5e066427b809d00860a7a001c075000600d4293819e806b18bc29f879d0d5e001c4a48729006a1fc41b18359007b00ac02440358b0a257c30a8ffd09ba061c06440038d5e1edc00c80650a561cbc3a98a610006258433188f3226e51aa003c007005602140ad803502b605c4028829f07d2074c01e4035803201fc03c804f0eaa02142bc8051006a0a7c901809121f6443c04e80cd001900f60288079010a15e40278035053e090c008803d240602443ae86f7221e02740068ab7082603140314085813601e60ba80e700a200ac0cc803506ba034c0a7819110ca259c03c807d007101e635787f280a3001c1a54035800e0d2c028800d006a0a7c571817080a3014403a8007005601e402a833f00fb0044075407980a201d4003802b069606640ad80cf00fe06f400c40758056015a028c3d500a201d203bc38302b501d60158243000e0d2c01380ad02b50146003834b03321fac01dc1d5000203aa01ac0db0332033a003c03b033200ac03a829f006a00ec0a7817506ba001c015806f223e036c0ad8243010a02c400c8543075d001e01a803b000e090c058801900a2066414f815b00ee4544a94815300fa051203bc02b00e9018e222806280a302c400c80bd006e01440cc87290b0a0d740ba89f301490146058801906ba053c36e9025033201dc14f94b91336161c09e815b066a11340284077801a05d436e802b01b6025c7a14051a97204f44cd83b3127614ec2cc841d09620bec06f81190d8e0214065833c807f162c1a980d880770a7c04d803b0a6203542bc8035007e12042cd890511e6056c25d800d060e01e201fc0d502e2056c04280c5024100ee0b8800701aa00640ad859904860a7ca949151010a14540aa8153017e0ca403e8121001e0b541a68050800f00d401580070122009c015809b173a259448481ab008a056c2bc903f001a021c2a086dd0856010c25d80c721a602dc04c4007848600f401a802b02ea053c1ae800700762e744b288630162066414f815b0322006406880d301b6107425884790a3e54a403a403b805600ea003c02b00760d7436e82430d520664060829f02b6001c03080151e0e3c1436992d0800f02c400c802b02e200fc0034035812a06640274013853e004c01a816880a3002c09a80d6806b)) (q (ReplayFast.packedGroup 3 0x240c46b86151ffa20cc96b40078056001c011829f0092005406b40078856017400080370012000c015809b01620064003803918b20d2c21f87a30079001e14f809b016200640ba80090a52000401b857f099600ac3ce843f0696001c0ab805b02e1001e3ce87eb0b2a005c0619055230e257c1e088f100d6105401880208003004404d800700560044007806f001600e414f800301620064000834b0036431c0098017007631bc035401b853e005605981708027001c0158011001e01bc058801900020d2c24c8009073e002c01c829f0afe431c06b8017018602d43ae843b07f9001e0158011001e01bc0058039053e) (q (ReplayFast.packedGroup 2 0x67c006800480130064058800780060a7c015800d004d000e0048529000200dc001802b000e034401d800b0032003c03581b309b60074471854f0696235c15d400f8006001c01d8001006e00242bf802b033201b496289030c2a06ca005c003000e00ec0688001006e00242bf802b0162026c03692c51202) (ReplayFast.packedGroup 0 0x240018001006e0a7c0038199003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30213 : (runProg 6 (evenMask 217) (s30213,get4 s30213 0) p30213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h26 h64 h78 h79 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u90 := (R u26 Z1307 26)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3250,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4794 u20 20) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1877,(R (R Z5738 u93 93) u112 112),Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z7502 u88 88) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z181,Z3521,Z181,Z181⟩,⟨(R Z1197 u88 88),(R Z5031 u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2049,Z5869,Z2049,Z2049⟩,⟨Z2769,(R (R Z7687 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z365,Z3758,Z365,Z365⟩,⟨(R Z1411 u92 92),(R (R Z5267 u79 79) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2222 43),Z6785,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2871,(R Z7811 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R Z4220 u79 79),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u16 Z1637 16),(R Z5389 u20 20),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 Z2337 45),Z7246,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3305,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4869,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u109 Z1925 109),Z5770,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,Z7537,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R Z5202 u20 20) u79 79),(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2065,(R Z6348 u64 64),Z2065,Z2065⟩,⟨Z2785,Z7709,Z2785,Z2785⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3810,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u26 Z1520 26),(R Z5284 u79 79),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2240 107),(R Z6936 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2928 113),(R Z7850 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4404 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1744,(R (R Z5476 u22 22) u112 112),Z1744,Z1744⟩,⟨(R u49 Z2495 49),(R Z7292 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u88 88),(R Z4925 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,(R Z5807 u112 112),Z1972,Z1972⟩,⟨Z2680,(R Z7604 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z285,Z3641,Z285,Z285⟩,⟨(R u26 Z1320 26),(R (R Z5221 u22 22) u79 79),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2096 u112 112),Z6528,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2821,(R Z7744 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3859,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1575,(R Z5301 u79 79),Z1575,Z1575⟩,⟨(R u107 Z2277 107),(R Z7033 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2984⟩,⟨⟨Z883,(R Z4656 u112 112),Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z5541 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z7438,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,(R Z4949 u20 20),Z1164,Z1164⟩,⟨Z2017,(R Z5846 u112 112),Z2017,Z2017⟩,⟨Z2731,(R (R Z7659 u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z332,Z3696,Z332,Z332⟩,⟨Z1367,(R Z5251 u79 79),Z1367,Z1367⟩,⟨Z2197,(R Z6599 u64 64),Z2197,Z2197⟩,⟨Z2843,(R Z7781 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z582 16),Z3883,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1591,(R Z5336 u20 20),Z1591,Z1591⟩,⟨(R u109 Z2319 109),(R Z7135 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z968,(R (R Z4768 u20 20) u79 79),Z968,Z968⟩,⟨Z1853,Z5671,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7459,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3260,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z4808 u22 22) u112 112),Z1042,Z1042⟩,⟨Z1884,(R (R Z5746 u93 93) u112 112),Z1884,Z1884⟩,⟨Z2639,(R Z7512 u92 92),Z2639,Z2639⟩⟩,⟨⟨Z186,Z3546,Z186,Z186⟩,⟨Z1211,(R Z5047 u112 112),Z1211,Z1211⟩,⟨Z2053,(R Z6100 u64 64),Z2053,Z2053⟩,⟨Z2773,(R Z7691 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z370 16),Z3762,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1420,(R Z5271 u79 79),Z1420,Z1420⟩,⟨(R u107 Z2227 107),(R Z6826 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2878,(R Z7817 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R Z4233 u79 79) u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1655,(R Z5402 u20 20),Z1655,Z1655⟩,⟨(R u109 Z2361 109),(R Z7255 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3089⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3314 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z4878 u112 112),Z1128,Z1128⟩,⟨Z1939,(R Z5781 u112 112),Z1939,Z1939⟩,⟨Z2668,(R Z7560 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z231 65),Z3593,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1308 26),(R (R Z5206 u20 20) u79 79),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2069,(R Z6447 u64 64),Z2069,Z2069⟩,⟨Z2796,Z7721,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1526 26),(R Z5289 u79 79),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u43 Z2244 43),(R Z6970 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2946⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4536 u93 93) u112 112),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1768,(R (R Z5499 u22 22) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R Z7413 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u45 Z3124 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,(R Z4929 u79 79),Z1151,Z1151⟩,⟨Z1983,Z5819,Z1983,Z1983⟩,⟨(R u49 Z2694 49),(R Z7634 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1324 26),(R Z5226 u79 79),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2101 u112 112),(R Z6540 u92 92),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2828,(R (R Z7753 u64 64) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨Z1579,(R (R Z5305 u79 79) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2300 45),(R Z7072 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2995 u90 90)⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z4692,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u107 Z1818 107),(R Z5572 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),Z7442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3189⟩⟩,⟨⟨⟨Z163,Z3488,Z163,Z163⟩,⟨Z1185,Z4969,Z1185,Z1185⟩,⟨Z2028,(R Z5854 u112 112),Z2028,Z2028⟩,⟨Z2742,(R Z7665 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z348 u79 79),Z3712,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1381,(R Z5255 u79 79),Z1381,Z1381⟩,⟨Z2202,Z6624,Z2202,Z2202⟩,⟨Z2850,Z7787,Z2850,Z2850⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z3984 u79 79),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1607,(R Z5360 u20 20),Z1607,Z1607⟩,⟨(R u109 Z2325 109),(R Z7171 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z980,(R (R Z4773 u79 79) u93 93),Z980,Z980⟩,⟨Z1859,(R Z5693 u112 112),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7466,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3291,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1064 u22 22),(R (R Z4854 u93 93) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨(R Z2651 u20 20),(R Z7522 u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z191,Z3563,Z191,Z191⟩,⟨(R Z1225 u22 22),(R (R (R Z5193 u20 20) u22 22) u79 79),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨Z2057,Z6306,Z2057,Z2057⟩,⟨Z2777,(R (R Z7696 u64 64) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z383,Z3769,Z383,Z383⟩,⟨(R u26 Z1429 26),(R Z5275 u79 79),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2232 107),Z6837,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2889 u88 88),Z7834,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,(R Z4244 u79 79),Z750,Z750⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z5410 u20 20) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7261,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3100 u92 92)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3325,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R Z4889 u112 112),Z1138,Z1138⟩,⟨Z1955,Z5789,Z1955,Z1955⟩,⟨Z2672,(R (R Z7577 u64 64) u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z3614,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1312 26),(R (R (R Z5211 u22 22) u79 79) u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2079,(R Z6472 u88 88),Z2079,Z2079⟩,⟨Z2809,Z7730,Z2809,Z2809⟩⟩,⟨⟨(R u14 Z466 14),Z3826,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u26 (R u14 Z1538 14) 26),(R (R Z5293 u79 79) u112 112),(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R u43 Z2248 43),Z6990,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u26 Z2959 26)⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4573,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1774,(R Z5521 u93 93),Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3388,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z4933 u79 79),Z1155,Z1155⟩,⟨Z1991,(R Z5830 u112 112),Z1991,Z1991⟩,⟨(R u113 Z2712 113),(R (R Z7643 u88 88) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z3674,Z300,Z300⟩,⟨(R u26 Z1328 26),(R Z5231 u79 79),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6577,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R (R Z7762 u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z532 43),Z3875,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1583,(R Z5309 u79 79),Z1583,Z1583⟩,⟨(R u45 Z2311 45),Z7098,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2999⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z4708 u112 112),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u107 Z1830 107),Z5584,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R Z7446 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3196⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3496,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1189,(R Z4997 u112 112),Z1189,Z1189⟩,⟨Z2035,Z5860,Z2035,Z2035⟩,⟨Z2751,(R Z7675 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R Z352 u79 79),Z3718,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1385,(R (R Z5259 u79 79) u93 93),Z1385,Z1385⟩,⟨Z2206,Z6657,Z2206,Z2206⟩,⟨Z2859,Z7791,Z2859,Z2859⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4104 u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1622 u79 79) u93 93),(R Z5374 u20 20),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨Z2329,Z7194,Z2329,Z2329⟩,Z3052⟩,⟨⟨(R Z985 u81 81),(R Z4777 u79 79),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1866,(R Z5701 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z7477,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3297,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1078,(R Z4863 u112 112),Z1078,Z1078⟩,⟨(R u45 Z1899 45),Z5761,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,Z7531,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z200 1),Z3572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1255 26),(R (R Z5198 u20 20) u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,Z6318,Z2061,Z2061⟩,⟨Z2781,Z7702,Z2781,Z2781⟩⟩,⟨⟨(R Z401 u80 80),Z3794,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1489,(R (R Z5280 u79 79) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2236 107),(R Z6868 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2893,(R Z7842 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4284 u20 20),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5449 u22 22) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7270,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3104 u92 92)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),(R Z4897 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1964,Z5798,Z1964,Z1964⟩,⟨Z2676,(R Z7587 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R Z270 u22 22),Z3620,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u26 Z1316 26),(R (R (R Z5217 u22 22) u79 79) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2087,Z6497,Z2087,Z2087⟩,⟨Z2817,(R Z7737 u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u14 Z477 14),Z3831,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R Z5297 u79 79),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u107 Z2270 107),Z7005,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2973⟩,⟨⟨(R u16 Z802 16),(R Z4604 u112 112),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1780,(R Z5532 u93 93),Z1780,Z1780⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7434 u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1159,(R Z4942 u20 20),Z1159,Z1159⟩,⟨Z1995,(R Z5838 u112 112),Z1995,Z1995⟩,⟨(R u113 Z2719 113),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z324,Z3682,Z324,Z324⟩,⟨Z1360,(R (R Z5247 u79 79) u93 93),Z1360,Z1360⟩,⟨Z2176,Z6588,Z2176,Z2176⟩,⟨Z2838,Z7772,Z2838,Z2838⟩⟩,⟨⟨(R u107 Z554 107),Z3879,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1587,(R (R (R Z5322 u20 20) u22 22) u112 112),Z1587,Z1587⟩,⟨(R u109 Z2315 109),Z7119,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3015 43)⟩,⟨⟨(R Z958 u20 20),(R Z4734 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1847,(R Z5662 u93 93),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R Z7451 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3202⟩⟩,⟨⟨⟨Z176,Z3505,Z176,Z176⟩,⟨Z1193,(R Z5016 u112 112),Z1193,Z1193⟩,⟨Z2044,(R Z5865 u112 112),Z2044,Z2044⟩,⟨Z2762,(R (R Z7681 u64 64) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z359,Z3735,Z359,Z359⟩,⟨(R Z1407 u92 92),(R (R (R Z5263 u79 79) u93 93) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2213 43),(R Z6708 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z7795 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4212 u79 79) u93 93),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u16 Z1628 16),(R Z5379 u20 20),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7237 u64 64) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z1019,(R Z4781 u79 79),Z1019,Z1019⟩,⟨Z1873,(R Z5716 u93 93),Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R Z7485 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3252,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1038 u88 88),(R Z4796 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R (R Z5743 u93 93) u112 112),Z1879,Z1879⟩,⟨Z2626,(R Z7503 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z183,Z3524,Z183,Z183⟩,⟨(R Z1198 u88 88),(R Z5037 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2050,(R Z6028 u64 64),Z2050,Z2050⟩,⟨Z2770,(R Z7688 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z366,Z3759,Z366,Z366⟩,⟨(R u26 Z1414 26),(R Z5268 u79 79),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2224 43),Z6791,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,Z7813,Z2872,Z2872⟩⟩,⟨⟨(R u14 Z679 14),(R Z4224 u79 79),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u16 Z1639 16),(R (R Z5392 u20 20) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7247 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3308,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4871 u112 112),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u109 Z1930 109),(R Z5774 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,(R Z7538 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3583,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R (R Z5203 u20 20) u79 79) u112 112),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2066,Z6380,Z2066,Z2066⟩,⟨Z2786,Z7710,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u14 Z1522 14),(R Z5286 u79 79),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2241 107),Z6944,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z786 16),Z4480,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1754,(R (R Z5483 u22 22) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z7400,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨Z87,Z3372,Z87,Z87⟩,⟨Z1148,(R (R Z4926 u79 79) u93 93),Z1148,Z1148⟩,⟨Z1976,(R Z5808 u112 112),Z1976,Z1976⟩,⟨Z2681,(R Z7626 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z286,Z3651,Z286,Z286⟩,⟨(R u26 Z1321 26),(R Z5223 u79 79),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2097 u112 112),(R Z6530 u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2822,(R Z7745 u92 92),Z2822,Z2822⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3860,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1576,(R Z5302 u79 79),Z1576,Z1576⟩,⟨(R u107 Z2278 107),(R Z7036 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2986⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4676 u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u43 Z1793 43),(R Z5546 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2526 49),Z7439,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨Z139,Z3465,Z139,Z139⟩,⟨Z1165,(R (R Z4955 u22 22) u93 93),Z1165,Z1165⟩,⟨Z2018,Z5847,Z2018,Z2018⟩,⟨Z2734,(R Z7662 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z333,Z3707,Z333,Z333⟩,⟨Z1368,(R Z5252 u79 79),Z1368,Z1368⟩,⟨Z2198,(R Z6600 u64 64),Z2198,Z2198⟩,⟨Z2844,Z7783,Z2844,Z2844⟩⟩,⟨⟨Z589,Z3884,Z589,Z589⟩,⟨Z1592,(R Z5339 u20 20),Z1592,Z1592⟩,⟨(R u109 Z2320 109),Z7141,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z970,(R (R Z4769 u22 22) u79 79),Z970,Z970⟩,⟨Z1856,(R Z5675 u112 112),Z1856,Z1856⟩,⟨Z2574,(R Z7460 u64 64),Z2574,Z2574⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3261,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1056,(R Z4821 u112 112),Z1056,Z1056⟩,⟨Z1885,(R Z5747 u93 93),Z1885,Z1885⟩,⟨Z2640,Z7514,Z2640,Z2640⟩⟩,⟨⟨Z187,Z3547,Z187,Z187⟩,⟨(R (R Z1222 u20 20) u22 22),(R Z5048 u112 112),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2054,(R Z6168 u64 64),Z2054,Z2054⟩,⟨Z2774,(R Z7693 u92 92),Z2774,Z2774⟩⟩,⟨⟨Z372,Z3763,Z372,Z372⟩,⟨Z1423,(R (R Z5272 u79 79) u112 112),Z1423,Z1423⟩,⟨(R u107 Z2228 107),(R (R Z6828 u64 64) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2883,(R Z7826 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4235 u79 79) u112 112),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5403 u20 20) u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z7256 u64 64) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3315 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z4879,Z1129,Z1129⟩,⟨Z1943,(R Z5782 u112 112),Z1943,Z1943⟩,⟨Z2669,(R Z7563 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1309 26),(R (R Z5207 u20 20) u79 79),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2074,(R Z6448 u64 64),Z2074,Z2074⟩,⟨Z2797,Z7725,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),Z3818,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u14 Z1529 14),(R Z5290 u79 79),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u43 Z2245 43),(R Z6974 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u26 Z2950 26)⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4569 u112 112),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1769,(R (R Z5500 u22 22) u112 112),Z1769,Z1769⟩,⟨(R u113 Z2509 113),Z7421,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u45 Z3125 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1152,(R Z4930 u79 79),Z1152,Z1152⟩,⟨Z1985,(R Z5823 u112 112),Z1985,Z1985⟩,⟨(R u49 Z2699 49),(R Z7635 u88 88),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3658,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1325 26),(R Z5227 u79 79),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6562 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,(R Z7757 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z522 43),Z3868,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1580,(R (R Z5306 u79 79) u112 112),Z1580,Z1580⟩,⟨(R u45 Z2301 45),Z7080,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z4696 u112 112),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u107 Z1819 107),(R Z5578 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R Z7443 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3191⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3489,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1186,(R Z4974 u112 112),Z1186,Z1186⟩,⟨Z2029,(R Z5855 u112 112),Z2029,Z2029⟩,⟨Z2745,(R (R Z7672 u64 64) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z349,Z3713,Z349,Z349⟩,⟨Z1382,(R Z5256 u79 79),Z1382,Z1382⟩,⟨Z2203,(R Z6626 u64 64),Z2203,Z2203⟩,⟨Z2852,Z7788,Z2852,Z2852⟩⟩,⟨⟨(R Z613 u80 80),Z4012,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1616,(R (R Z5363 u20 20) u93 93),Z1616,Z1616⟩,⟨(R u109 Z2326 109),Z7191,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z982,(R Z4774 u79 79),Z982,Z982⟩,⟨Z1862,(R Z5698 u112 112),Z1862,Z1862⟩,⟨(R u49 Z2588 49),(R Z7467 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1065 u22 22),(R Z4858 u93 93),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1889,(R Z5756 u112 112),Z1889,Z1889⟩,⟨(R Z2653 u20 20),(R Z7523 u92 92),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z192,Z3564,Z192,Z192⟩,⟨(R Z1226 u20 20),(R (R Z5194 u20 20) u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2058,Z6308,Z2058,Z2058⟩,⟨Z2778,Z7697,Z2778,Z2778⟩⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨(R Z1438 u20 20),(R Z5276 u79 79),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u107 Z2233 107),(R Z6840 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2890 u88 88),(R Z7836 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4248 u79 79),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R Z5411 u20 20) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7263,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3101 u92 92)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R Z4894 u112 112),Z1139,Z1139⟩,⟨Z1956,(R Z5791 u112 112),Z1956,Z1956⟩,⟨Z2673,(R Z7578 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z244,Z3615,Z244,Z244⟩,⟨(R u26 Z1313 26),(R (R Z5212 u22 22) u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2081,(R (R Z6492 u64 64) u88 88),Z2081,Z2081⟩,⟨Z2810,(R Z7732 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u26 (R u14 Z471 14) 26),Z3828,(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨Z1560,(R Z5294 u79 79),Z1560,Z1560⟩,⟨(R u43 Z2249 43),(R Z6999 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u26 Z2961 26)⟩,⟨⟨(R u16 Z795 16),Z4575,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1775,Z5522,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z7426 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,(R Z4934 u79 79),Z1156,Z1156⟩,⟨Z1992,(R Z5831 u112 112),Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R (R Z7644 u88 88) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z3675,Z320,Z320⟩,⟨(R u26 Z1330 26),(R Z5232 u79 79),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6585,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2835,(R Z7764 u92 92),Z2835,Z2835⟩⟩,⟨⟨(R u107 Z542 107),Z3876,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1584,(R Z5310 u79 79),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R Z7109 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z936,Z4720,Z936,Z936⟩,⟨Z1833,(R Z5653 u93 93),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z7447 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3197⟩⟩,⟨⟨⟨Z172,Z3498,Z172,Z172⟩,⟨Z1190,Z4999,Z1190,Z1190⟩,⟨Z2038,Z5862,Z2038,Z2038⟩,⟨(R Z2756 u22 22),(R (R Z7677 u64 64) u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1397,(R (R Z5260 u79 79) u93 93),Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z6664,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),Z7792,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4192 u20 20) u79 79),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1623 u79 79),(R Z5376 u20 20),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨(R u45 Z2330 45),Z7200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3061⟩,⟨⟨(R Z986 u81 81),(R Z4778 u79 79),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1867,(R (R Z5712 u93 93) u112 112),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z7478 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3299,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1089 u81 81) u93 93),Z4864,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u45 Z1904 45),(R Z5763 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2661,Z7532,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z206 1),Z3574,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1258 26),(R (R Z5199 u20 20) u79 79),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2062,Z6320,Z2062,Z2062⟩,⟨Z2782,Z7703,Z2782,Z2782⟩⟩,⟨⟨(R Z402 u88 88),Z3795,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1490,(R Z5281 u79 79),Z1490,Z1490⟩,⟨(R u107 Z2237 107),Z6892,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2916,Z7843,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4296 u20 20) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5459 u22 22) u93 93) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2456 u64 64),(R Z7271 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R (R Z4921 u20 20) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1965,(R Z5802 u112 112),Z1965,Z1965⟩,⟨Z2677,(R Z7595 u92 92),Z2677,Z2677⟩⟩,⟨⟨Z276,Z3633,Z276,Z276⟩,⟨(R u26 Z1317 26),(R (R Z5218 u22 22) u79 79),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2088,Z6502,Z2088,Z2088⟩,⟨Z2818,(R Z7738 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),Z3833,(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1572,(R (R Z5298 u79 79) u112 112),Z1572,Z1572⟩,⟨(R u107 Z2271 107),(R Z7008 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2975⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R (R Z5537 u93 93) u112 112),Z1781,Z1781⟩,⟨Z2522,Z7435,Z2522,Z2522⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R Z4944 u20 20),Z1160,Z1160⟩,⟨Z1996,(R Z5843 u112 112),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z7655 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z325,Z3684,Z325,Z325⟩,⟨Z1362,(R Z5248 u79 79),Z1362,Z1362⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨Z2839,Z7774,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z558 107),Z3880,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1588,(R Z5330 u20 20),Z1588,Z1588⟩,⟨(R u109 Z2316 109),Z7126,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z959 u20 20),(R Z4735 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1849,(R Z5667 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z7452 u64 64) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3203⟩⟩,⟨⟨⟨Z178,Z3506,Z178,Z178⟩,⟨Z1194,Z5017,Z1194,Z1194⟩,⟨Z2046,(R Z5866 u112 112),Z2046,Z2046⟩,⟨Z2763,(R Z7682 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z361 16),Z3737,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1408 u92 92),(R (R Z5264 u79 79) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2214 43),(R Z6712 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),(R Z7796 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4213 u79 79),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1630,(R Z5381 u20 20),Z1630,Z1630⟩,⟨(R u45 Z2334 45),(R Z7238 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3074 u64 64)⟩,⟨⟨Z1025,(R Z4782 u79 79),Z1025,Z1025⟩,⟨Z1874,(R (R Z5720 u93 93) u112 112),Z1874,Z1874⟩,⟨(R u113 Z2613 113),(R Z7488 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3255,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4804 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1880,(R (R Z5744 u93 93) u112 112),Z1880,Z1880⟩,⟨Z2628,(R Z7506 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z184,Z3525,Z184,Z184⟩,⟨(R Z1199 u88 88),(R Z5042 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2051,(R Z6097 u64 64),Z2051,Z2051⟩,⟨Z2771,(R Z7689 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z367 16),Z3760,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u26 Z1416 26),(R Z5269 u79 79),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2225 43),(R Z6792 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2874,(R Z7814 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4228 u79 79),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u16 Z1642 16),(R (R Z5398 u20 20) u112 112),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7248 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3311 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z4872,Z1126,Z1126⟩,⟨(R u109 Z1931 109),(R Z5779 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2666,(R Z7551 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R Z5204 u20 20) u79 79),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2067,(R Z6400 u64 64),Z2067,Z2067⟩,⟨Z2787,(R Z7711 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1523,(R (R Z5287 u79 79) u112 112),Z1523,Z1523⟩,⟨Z2242,Z6951,Z2242,Z2242⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 Z787 16),Z4484,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1755,(R (R Z5489 u22 22) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z7403,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨Z88,Z3373,Z88,Z88⟩,⟨Z1149,(R Z4927 u79 79),Z1149,Z1149⟩,⟨Z1981,(R Z5810 u112 112),Z1981,Z1981⟩,⟨(R u49 Z2682 49),(R Z7629 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3652,Z289,Z289⟩,⟨(R u26 Z1322 26),(R (R Z5224 u79 79) u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2099 u112 112),(R Z6532 u64 64),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2823,(R Z7746 u92 92),Z2823,Z2823⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3861,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1577,(R (R Z5303 u79 79) u112 112),Z1577,Z1577⟩,⟨(R Z2294 u112 112),Z7051,(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z2989⟩,⟨⟨Z921,Z4684,Z921,Z921⟩,⟨Z1807,Z5547,Z1807,Z1807⟩,⟨(R u49 Z2527 49),Z7440,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3185⟩⟩,⟨⟨⟨Z141,Z3467,Z141,Z141⟩,⟨Z1167,(R (R Z4961 u22 22) u112 112),Z1167,Z1167⟩,⟨Z2020,Z5850,Z2020,Z2020⟩,⟨Z2736,(R Z7663 u88 88),Z2736,Z2736⟩⟩,⟨⟨Z336,Z3708,Z336,Z336⟩,⟨Z1369,(R (R Z5253 u79 79) u112 112),Z1369,Z1369⟩,⟨Z2200,Z6608,Z2200,Z2200⟩,⟨Z2846,Z7784,Z2846,Z2846⟩⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,⟨Z1603,(R Z5353 u20 20),Z1603,Z1603⟩,⟨(R u109 Z2322 109),(R Z7144 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z971,(R Z4770 u79 79),Z971,Z971⟩,⟨Z1857,(R Z5682 u112 112),Z1857,Z1857⟩,⟨Z2575,Z7464,Z2575,Z2575⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3262,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,(R Z4844 u112 112),Z1057,Z1057⟩,⟨Z1886,(R Z5749 u93 93),Z1886,Z1886⟩,⟨Z2645,Z7520,Z2645,Z2645⟩⟩,⟨⟨Z188,Z3550,Z188,Z188⟩,⟨(R (R Z1223 u20 20) u22 22),(R Z5049 u112 112),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2055,(R Z6232 u64 64),Z2055,Z2055⟩,⟨Z2775,(R Z7694 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z373 16),Z3765,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u26 Z1425 26),(R Z5273 u79 79),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2229 107),(R Z6829 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2887,(R Z7829 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u14 Z696 14),(R (R Z4236 u79 79) u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z5408 u20 20) u112 112),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7257,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3095⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3316 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,(R Z4884 u112 112),Z1130,Z1130⟩,⟨Z1949,Z5783,Z1949,Z1949⟩,⟨Z2670,(R Z7569 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1310 26),(R (R Z5208 u22 22) u79 79),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,(R Z6450 u88 88),Z2076,Z2076⟩,⟨Z2804,Z7728,Z2804,Z2804⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R u26 (R u14 Z1531 14) 26),(R Z5291 u79 79),(R u26 (R u14 Z1531 14) 26),(R u26 (R u14 Z1531 14) 26)⟩,⟨(R u43 Z2246 43),(R (R Z6981 u64 64) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4571 u112 112),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1771,(R (R Z5501 u22 22) u112 112),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z7422 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1153,(R Z4931 u79 79),Z1153,Z1153⟩,⟨Z1988,(R Z5828 u112 112),Z1988,Z1988⟩,⟨(R u49 Z2700 49),(R Z7641 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z296,Z3671,Z296,Z296⟩,⟨(R u26 Z1326 26),(R Z5229 u79 79),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6564 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2831,(R (R Z7758 u64 64) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z528 43),Z3873,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1581,(R Z5307 u79 79),Z1581,Z1581⟩,⟨(R u45 Z2307 45),(R Z7081 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z2997 u90 90)⟩,⟨⟨(R Z932 u81 81),(R Z4700 u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u107 Z1827 107),(R Z5579 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R Z7444 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3193⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3491,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1187,Z4992,Z1187,Z1187⟩,⟨Z2032,(R Z5856 u112 112),Z2032,Z2032⟩,⟨Z2746,(R Z7673 u88 88),Z2746,Z2746⟩⟩,⟨⟨(R Z350 u79 79),Z3715,(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1383,(R Z5257 u79 79),Z1383,Z1383⟩,⟨Z2204,(R Z6628 u64 64),Z2204,Z2204⟩,⟨Z2853,Z7789,Z2853,Z2853⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4032 u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1619 u79 79) u93 93),(R (R (R Z5368 u20 20) u93 93) u112 112),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨(R u109 Z2327 109),(R Z7192 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z983 u81 81),(R Z4775 u79 79),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1863,(R Z5699 u112 112),Z1863,Z1863⟩,⟨(R u49 Z2590 49),Z7472,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3294,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1071,Z4859,Z1071,Z1071⟩,⟨Z1890,Z5757,Z1890,Z1890⟩,⟨(R Z2654 u20 20),(R Z7526 u92 92),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z193,Z3566,Z193,Z193⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R Z5196 u20 20) u79 79),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2059,(R Z6310 u92 92),Z2059,Z2059⟩,⟨Z2779,Z7699,Z2779,Z2779⟩⟩,⟨⟨Z392,Z3774,Z392,Z392⟩,⟨Z1487,(R Z5277 u79 79),Z1487,Z1487⟩,⟨(R u107 Z2234 107),Z6852,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2891 u88 88),Z7837,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4252 u79 79),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5414 u20 20),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7264 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z4895 u112 112),Z1140,Z1140⟩,⟨Z1959,Z5792,Z1959,Z1959⟩,⟨Z2674,Z7579,Z2674,Z2674⟩⟩,⟨⟨Z247,Z3616,Z247,Z247⟩,⟨(R u26 Z1314 26),(R (R Z5213 u22 22) u79 79),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2082,(R Z6494 u92 92),Z2082,Z2082⟩,⟨Z2815,(R Z7733 u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u26 Z475 26),Z3829,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5295 u79 79),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2250 43),(R (R Z7000 u64 64) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u16 Z796 16),Z4576,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1778,(R Z5527 u112 112),Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z7432 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1157,(R Z4935 u79 79),Z1157,Z1157⟩,⟨Z1993,Z5832,Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z321,Z3677,Z321,Z321⟩,⟨(R u26 Z1332 26),(R Z5233 u79 79),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6586,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2836,(R (R Z7765 u64 64) u92 92),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z547 107),Z3877,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1585,(R Z5311 u79 79),Z1585,Z1585⟩,⟨(R u109 Z2313 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z954,Z4724,Z954,Z954⟩,⟨Z1837,(R (R Z5658 u93 93) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z7449 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3199⟩⟩,⟨⟨⟨Z173,Z3500,Z173,Z173⟩,⟨Z1191,(R (R Z5007 u93 93) u112 112),Z1191,Z1191⟩,⟨Z2041,(R Z5863 u112 112),Z2041,Z2041⟩,⟨(R Z2757 u22 22),(R Z7678 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨Z1400,(R (R Z5261 u79 79) u93 93),Z1400,Z1400⟩,⟨(R u43 Z2211 43),(R Z6672 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2862 u64 64),(R Z7793 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4200 u79 79),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1624 u79 79) u93 93),(R (R Z5377 u20 20) u112 112),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨(R u45 Z2331 45),(R Z7201 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3067⟩,⟨⟨(R Z988 u81 81),(R (R Z4779 u79 79) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,(R Z5713 u93 93),Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z7481,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3301,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1090 u81 81) u93 93),Z4867,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u109 Z1918 109),Z5764,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,Z7534,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z211 1),Z3575,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1296,(R (R Z5200 u20 20) u79 79),Z1296,Z1296⟩,⟨Z2063,Z6342,Z2063,Z2063⟩,⟨Z2783,(R Z7704 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3799,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1491,(R Z5282 u79 79),Z1491,Z1491⟩,⟨(R u107 Z2238 107),Z6912,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2921 113),(R Z7845 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4300 u20 20),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1731,(R (R Z5468 u22 22) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z7281,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R (R Z4922 u22 22) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,Z5804,Z1967,Z1967⟩,⟨Z2678,(R (R Z7596 u64 64) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨(R u26 Z1318 26),(R (R Z5219 u22 22) u79 79),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2091,Z6504,Z2091,Z2091⟩,⟨Z2819,(R Z7739 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,⟨Z1573,(R Z5299 u79 79),Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z7024,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2978⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4632 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z5538 u93 93),Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z7436,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,(R Z4946 u20 20),Z1161,Z1161⟩,⟨Z2006,(R Z5844 u112 112),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z7656 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z329,Z3686,Z329,Z329⟩,⟨Z1365,(R Z5249 u79 79),Z1365,Z1365⟩,⟨Z2178,(R Z6597 u64 64),Z2178,Z2178⟩,⟨Z2840,(R Z7775 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R Z559 u79 79),Z3881,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1589,(R Z5333 u20 20),Z1589,Z1589⟩,⟨(R u109 Z2317 109),(R Z7127 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z960 u20 20),Z4741,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1850,Z5668,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z7453,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3204⟩⟩,⟨⟨⟨Z179,Z3517,Z179,Z179⟩,⟨(R Z1195 u88 88),Z5018,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2047,(R Z5867 u112 112),Z2047,Z2047⟩,⟨Z2764,(R (R Z7684 u64 64) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z363,Z3739,Z363,Z363⟩,⟨(R Z1409 u92 92),(R (R Z5265 u79 79) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2216 43),Z6723,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2867,Z7805,Z2867,Z2867⟩⟩,⟨⟨(R u45 Z634 45),(R Z4215 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u16 Z1631 16),(R (R Z5385 u20 20) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2335 45),Z7239,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3075 u64 64)⟩,⟨⟨Z1031,(R Z4783 u79 79),Z1031,Z1031⟩,⟨Z1875,(R (R Z5727 u93 93) u112 112),Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z7492,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4806 u22 22),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1882,(R (R Z5745 u93 93) u112 112),Z1882,Z1882⟩,⟨Z2633,(R (R Z7511 u64 64) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z185,Z3545,Z185,Z185⟩,⟨Z1210,Z5044,Z1210,Z1210⟩,⟨Z2052,(R Z6099 u64 64),Z2052,Z2052⟩,⟨Z2772,(R Z7690 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z369,Z3761,Z369,Z369⟩,⟨(R u26 Z1417 26),(R Z5270 u79 79),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2226 107),(R Z6821 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,(R Z7816 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4232 u79 79),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1647 u64 64),(R Z5399 u20 20),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2360 109),(R Z7249 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3083⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3313 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z4876,Z1127,Z1127⟩,⟨(R u109 Z1936 109),(R Z5780 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2667,(R Z7556 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5205 u20 20) u79 79),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2068,(R Z6445 u64 64),Z2068,Z2068⟩,⟨Z2795,Z7716,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u14 Z1525 14) 26),(R Z5288 u79 79),(R u26 (R u14 Z1525 14) 26),(R u26 (R u14 Z1525 14) 26)⟩,⟨(R u43 Z2243 43),(R Z6958 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2942⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4496 u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1756,(R (R Z5494 u22 22) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2507 113),Z7412,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1150,(R Z4928 u79 79),Z1150,Z1150⟩,⟨Z1982,(R Z5818 u112 112),Z1982,Z1982⟩,⟨(R u49 Z2688 49),(R (R Z7633 u88 88) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,Z3654,Z292,Z292⟩,⟨(R u26 Z1323 26),(R Z5225 u79 79),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2100 u112 112),(R Z6538 u92 92),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2827,(R Z7752 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3863,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1578,(R (R Z5304 u79 79) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2299 45),Z7071,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z2994 u90 90)⟩,⟨⟨Z922,Z4688,Z922,Z922⟩,⟨(R u107 Z1815 107),Z5550,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),Z7441,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3188⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3472,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1168,Z4967,Z1168,Z1168⟩,⟨Z2021,(R Z5853 u112 112),Z2021,Z2021⟩,⟨Z2737,(R Z7664 u88 88),Z2737,Z2737⟩⟩,⟨⟨(R Z347 u79 79),Z3710,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1377,(R Z5254 u79 79),Z1377,Z1377⟩,⟨Z2201,Z6613,Z2201,Z2201⟩,⟨Z2847,(R Z7786 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z606,Z3886,Z606,Z606⟩,⟨Z1605,(R (R Z5358 u20 20) u112 112),Z1605,Z1605⟩,⟨(R u109 Z2323 109),(R Z7169 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z979,(R Z4772 u79 79),Z979,Z979⟩,⟨Z1858,(R Z5688 u112 112),Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z7465,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3263,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1063 u22 22),Z4848,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1887,Z5753,Z1887,Z1887⟩,⟨(R Z2650 u20 20),(R Z7521 u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z190,Z3551,Z190,Z190⟩,⟨(R (R Z1224 u20 20) u22 22),(R Z5050 u112 112),(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,⟨Z2056,(R Z6302 u88 88),Z2056,Z2056⟩,⟨Z2776,(R Z7695 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z380,Z3767,Z380,Z380⟩,⟨(R u26 Z1426 26),(R Z5274 u79 79),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2230 107),Z6831,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2888 u88 88),Z7833,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4240 u79 79),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5409 u20 20) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7260,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1131,Z4885,Z1131,Z1131⟩,⟨Z1953,Z5785,Z1953,Z1953⟩,⟨Z2671,(R Z7572 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1311 26),(R (R Z5210 u22 22) u79 79),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2078,(R (R Z6454 u88 88) u92 92),Z2078,Z2078⟩,⟨Z2807,(R Z7729 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨(R u26 Z1532 26),(R Z5292 u79 79),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u43 Z2247 43),(R Z6982 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2958⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4572 u112 112),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1772,(R (R Z5502 u22 22) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z7423 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3386,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1154,(R (R Z4932 u79 79) u112 112),Z1154,Z1154⟩,⟨Z1990,(R Z5829 u112 112),Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3672,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1327 26),(R (R Z5230 u79 79) u112 112),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6568 u64 64) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2833,(R Z7761 u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z531 43),Z3874,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,(R Z5308 u79 79),Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z7086,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z2998 u90 90)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z4704 u112 112),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u107 Z1828 107),(R Z5580 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R Z7445 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3195⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3495,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1188,Z4996,Z1188,Z1188⟩,⟨Z2034,Z5857,Z2034,Z2034⟩,⟨Z2748,(R Z7674 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z351 u79 79),Z3716,(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1384,(R (R Z5258 u79 79) u93 93),Z1384,Z1384⟩,⟨Z2205,(R Z6652 u64 64),Z2205,Z2205⟩,⟨Z2856,(R Z7790 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z615 u92 92),(R Z4056 u79 79),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5373 u20 20),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u109 Z2328 109),Z7193,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z984 u81 81),(R Z4776 u79 79),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1864,(R Z5700 u112 112),Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7473 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3295,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,Z4860,Z1072,Z1072⟩,⟨(R u45 Z1892 45),Z5758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R (R Z7530 u64 64) u92 92),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z195 1),Z3569,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R (R (R Z5197 u20 20) u79 79) u93 93),Z1254,Z1254⟩,⟨Z2060,(R Z6312 u92 92),Z2060,Z2060⟩,⟨Z2780,Z7701,Z2780,Z2780⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3793,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1488,(R Z5279 u79 79),Z1488,Z1488⟩,⟨(R u107 Z2235 107),(R Z6855 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2892 u88 88),(R Z7839 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4260 u20 20),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5426 u22 22) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7265,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3103 u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R Z4896 u112 112),Z1141,Z1141⟩,⟨Z1962,(R Z5797 u112 112),Z1962,Z1962⟩,⟨Z2675,Z7586,Z2675,Z2675⟩⟩,⟨⟨(R u14 Z262 14),Z3619,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u26 Z1315 26),(R (R Z5216 u22 22) u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2085,(R Z6496 u92 92),Z2085,Z2085⟩,⟨Z2816,(R Z7736 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),Z3830,(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),(R Z5296 u79 79),(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u43 Z2252 43),Z7004,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u26 Z2965 26)⟩,⟨⟨(R u16 Z797 16),Z4580,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1779,Z5529,Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R Z4936 u79 79),Z1158,Z1158⟩,⟨Z1994,Z5835,Z1994,Z1994⟩,⟨(R u113 Z2718 113),(R (R Z7650 u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z323,Z3680,Z323,Z323⟩,⟨(R u26 Z1333 26),(R Z5234 u79 79),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2155,Z6587,Z2155,Z2155⟩,⟨Z2837,(R (R Z7768 u64 64) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u107 Z548 107),Z3878,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1586,(R Z5312 u79 79),Z1586,Z1586⟩,⟨(R u109 Z2314 109),(R Z7118 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z957 u20 20),Z4732,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1840,(R Z5660 u93 93),Z1840,Z1840⟩,⟨(R u113 Z2553 113),(R Z7450 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3200⟩⟩,⟨⟨⟨Z175,Z3501,Z175,Z175⟩,⟨Z1192,Z5015,Z1192,Z1192⟩,⟨Z2043,(R Z5864 u112 112),Z2043,Z2043⟩,⟨(R Z2759 u22 22),(R Z7679 u88 88),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z356,Z3733,Z356,Z356⟩,⟨Z1403,(R (R Z5262 u79 79) u93 93),Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R Z6688 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),Z7794,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4208 u79 79),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1625,(R Z5378 u20 20),Z1625,Z1625⟩,⟨(R u45 Z2332 45),(R Z7230 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3072⟩,⟨⟨Z1018,(R Z4780 u79 79),Z1018,Z1018⟩,⟨Z1870,(R Z5715 u93 93),Z1870,Z1870⟩,⟨(R u113 Z2605 113),Z7484,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3238⟩⟩⟩,⟨⟨⟨⟨Z35,Z3303,Z35,Z35⟩,⟨(R Z1091 u81 81),Z4868,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1924 109),(R Z5769 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,Z7535,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z213 1),Z3578,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R Z5201 u20 20) u79 79),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2064,Z6344,Z2064,Z2064⟩,⟨Z2784,Z7708,Z2784,Z2784⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3800,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1519,(R Z5283 u79 79),Z1519,Z1519⟩,⟨(R u107 Z2239 107),Z6935,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2924 113),(R Z7847 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4352 u22 22) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1742,(R Z5474 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z7285,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),(R Z4923 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z5806,Z1969,Z1969⟩,⟨Z2679,Z7601,Z2679,Z2679⟩⟩,⟨⟨Z283,Z3639,Z283,Z283⟩,⟨(R u26 Z1319 26),(R (R Z5220 u22 22) u79 79),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2094,Z6526,Z2094,Z2094⟩,⟨Z2820,(R (R Z7740 u64 64) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z500,Z3858,Z500,Z500⟩,⟨Z1574,(R Z5300 u79 79),Z1574,Z1574⟩,⟨(R u107 Z2276 107),(R Z7030 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2983⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4648,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,(R Z5539 u93 93),Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z7437,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1162,(R (R Z4947 u20 20) u112 112),Z1162,Z1162⟩,⟨Z2008,(R Z5845 u112 112),Z2008,Z2008⟩,⟨(R u113 Z2726 113),(R Z7658 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,Z3688,Z330,Z330⟩,⟨Z1366,(R Z5250 u79 79),Z1366,Z1366⟩,⟨Z2180,(R Z6598 u64 64),Z2180,Z2180⟩,⟨Z2841,Z7778,Z2841,Z2841⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨Z1590,(R (R Z5335 u20 20) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2318 109),(R Z7132 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z967,(R Z4746 u112 112),Z967,Z967⟩,⟨Z1851,Z5669,Z1851,Z1851⟩,⟨(R u113 Z2557 113),Z7457,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3205⟩⟩,⟨⟨⟨Z180,Z3519,Z180,Z180⟩,⟨(R Z1196 u88 88),(R Z5024 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2048,(R Z5868 u112 112),Z2048,Z2048⟩,⟨Z2768,(R (R Z7686 u64 64) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u16 Z364 16),Z3756,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1410 u92 92),(R (R Z5266 u79 79) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2217 43),Z6782,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2869,(R Z7807 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z638 45),(R Z4216 u79 79),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u16 Z1633 16),(R Z5386 u20 20),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7240,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3076⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z4789 u20 20),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1876,(R (R Z5733 u93 93) u112 112),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R Z7500 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30213 ok30213)
