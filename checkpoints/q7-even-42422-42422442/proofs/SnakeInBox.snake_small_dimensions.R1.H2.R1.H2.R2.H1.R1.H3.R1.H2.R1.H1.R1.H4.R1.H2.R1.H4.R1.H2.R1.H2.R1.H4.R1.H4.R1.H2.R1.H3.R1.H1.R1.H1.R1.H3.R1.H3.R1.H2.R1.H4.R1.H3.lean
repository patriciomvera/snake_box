import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s37697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 105564390883356) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502109321) (lf 1004392886386851854) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274535) (lf 846764700808478740) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342585993) (lf 100066498052112) (lf 11342585993) (lf 11342585993)) (node (lf 12684992653) (lf 105565331374110) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125297806) (lf 1062972120223285308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484301) (lf 1044928582776586282) (lf 16980484301) (lf 16980484301))) (node (node (lf 44531361882121) (lf 116561320263764) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 105565331488812) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777875) (lf 8560136001704948105224) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 8781478931584518651940) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878685320429704) (lf 7822131135164449013776) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691421881) (lf 1135019269169315916) (lf 106115691421881) (lf 106115691421881)) (node (lf 8389369885) (lf 97865930522636) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 9002857882564526833714) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 12886392860) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 122606553661476) (lf 15772246155) (lf 15772246155)) (node (lf 108807751456828358694338600) (lf 9002776801278559600660) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 107212987154460) (lf 13624270987) (lf 13624270987)) (node (lf 7449600015) (lf 8265042151815214858270) (lf 7449600015) (lf 7449600015)) (node (lf 123709085573325) (lf 6051162634893771505672) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 855787294031331388) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 123158390112352) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 8265042159511796252716) (lf 16711622839) (lf 16711622839)) (node (lf 6510288981) (lf 6272532573176966791180) (lf 6510288981) (lf 6510288981)) (node (lf 136905775554745) (lf 114360215797796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663780156267462668) (lf 8264916043329066860560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 1144052856703139964) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 107761535320076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 129754720993336) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 12416524425) (lf 1144024264971190300) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 950352990869733412) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638012073) (lf 9002893894868871446548) (lf 15638012073) (lf 15638012073))) (node (node (lf 112709673787525) (lf 100066498166814) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094107699) (lf 9150593953745941037086) (lf 4094107699) (lf 4094107699)) (node (lf 123709085524113) (lf 765699906710355976) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896691) (lf 1099008062188847212) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 1144026468625399884) (lf 5704491029) (lf 5704491029)) (node (lf 16845889707) (lf 9298167914032467279916) (lf 16845889707) (lf 16845889707)) (node (lf 761931) (lf 882793497290637324) (lf 761931) (lf 761931)) (node (lf 16980599019) (lf 103365233573926) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627843104910) (lf 1008911879311720464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 9371954909019137376334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 801728704132038670) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 127556100358206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 1144052852273938460) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854107422429315212) (lf 14161330214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 1062939682751217700) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365067) (lf 105564391890984) (lf 87420906365067) (lf 87420906365067)) (node (lf 4093943829) (lf 105565331456040) (lf 4093943829) (lf 4093943829)) (node (lf 134705007206549) (lf 6567788562548890320904) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 8560054952304818077732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 756683904920027152) (lf 10134659209) (lf 10134659209)) (node (lf 16980091053) (lf 1135023666544738388) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 8781388846397831544844) (lf 2056403) (lf 2056403)) (node (lf 139105067245805) (lf 8707718980185845383210) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 352291) (lf 8265096187314162008080) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 14161084424) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 103363622961166) (lf 7047258149) (lf 7047258149)) (node (lf 3506485) (lf 134156257230956) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 1008898681950502940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 1062972117136277518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1098966279941685268) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454313395251101828) (lf 105564056190992) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 1116992773750194206) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 12617244732) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590573) (lf 828760198708920370) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851336) (lf 139651064447102) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651925158) (lf 1135007173199233068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777815) (lf 104462731952136) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 7674692301558441803812) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404098780955983101962) (lf 864783497095872528) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575585) (lf 1117005970171428942) (lf 12953575585) (lf 12953575585)) (node (lf 14832804045) (lf 101164465455116) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 9003074055346641010738) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 109964048269340) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 122607895838776) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 7674647256766074994708) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 13087801372) (lf 1155085) (lf 1155085)) (node (lf 12953428113) (lf 8265060166213724373022) (lf 12953428113) (lf 12953428113)) (node (lf 14027448521) (lf 7674476113383164837896) (lf 14027448521) (lf 14027448521)) (node (lf 1144045712696983758) (lf 1062952876890751036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10805715081) (lf 138551552901244) (lf 10805715081) (lf 10805715081)) (node (lf 16711622825) (lf 7822338316140471222316) (lf 16711622825) (lf 16711622825)) (node (lf 8120967257) (lf 78074720927756) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933496) (lf 9003074047650059616292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10551960965571011592206) (lf 105565331259408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 9371954905720602493000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890896033) (lf 8707908114877520871436) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408145) (lf 8560172059089269456956) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 1117004865827602460) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323589) (lf 950362886474530852) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 9003074038853966594068) (lf 7315742763) (lf 7315742763))) (node (node (lf 918813498284261508) (lf 900827138461597726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094058533) (lf 9372062969021915398174) (lf 4094058533) (lf 4094058533)) (node (lf 696403) (lf 1044923083607834632) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 6272640672762163413028) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 109964049170504) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 614427) (lf 1071944681640542220) (lf 614427) (lf 614427)) (node (lf 2089211) (lf 127554489745446) (lf 2089211) (lf 2089211))) (node (node (lf 12953329823) (lf 7527172381168909221904) (lf 12953329823) (lf 12953329823)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 10738581518) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8707908145663846449220) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205138888510980100) (lf 3441021) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532865973856059404) (lf 7822176178857304195102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929465414) (lf 1062972119015325738) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 765703206855852070) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113810124955787) (lf 105564660326444) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716799950965997588) (lf 918839888374759464) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9003002018649834406036) (lf 91268592222216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513108) (lf 93469494558756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416376969) (lf 918813493921284112) (lf 12416376969) (lf 12416376969)) (node (lf 8523341855) (lf 1144037462869262432) (lf 8523341855) (lf 8523341855)) (node (lf 2056347) (lf 91268860657676) (lf 2056347) (lf 2056347)) (node (lf 139104664527037) (lf 8707800044979138199594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1466531) (lf 9150593946049359642640) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 1004392886252634124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6778560549) (lf 9002893891570336563214) (lf 6778560549) (lf 6778560549)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 105564659351580) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 116009215361044) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 6936714443421567451156) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 918841536031588368) (lf 2885787659) (lf 2885787659)) (node (lf 2886000655) (lf 954868684722700318) (lf 2886000655) (lf 2886000655)) (node (lf 44535523123217) (lf 14966980688) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 1098976176351641650) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 112163273834572) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 927847087897952300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 8560226073697495678984) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 103365099356196) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 7822176171160722800656) (lf 1269907) (lf 1269907)) (node (lf 12953526433) (lf 1117009268706312276) (lf 12953526433) (lf 12953526433)) (node (lf 778319) (lf 8560136003903971360780) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 9002857885863061717048) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 15637749927) (lf 123158187999260) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 127558315409512) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608430249) (lf 7674674278363839266836) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217805837) (lf 113262784528412) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581225) (lf 7822347315643144585246) (lf 1581225) (lf 1581225)) (node (lf 14027448465) (lf 7674485120582419595272) (lf 14027448465) (lf 14027448465)) (node (lf 16040927441) (lf 936856485370658884) (lf 16040927441) (lf 16040927441))) (node (node (lf 7674566190327676371080) (lf 918844288233209928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819341467) (lf 9371864818334892130348) (lf 12819341467) (lf 12819341467)) (node (lf 16711885013) (lf 9002677717688710758412) (lf 16711885013) (lf 16711885013)) (node (lf 1121530463204868280) (lf 93469628776486) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86441664369572064459407374) (lf 954863186225037328) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 9150539935839179931724) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976714764448) (lf 129751768203276) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293467) (lf 8707800054874742849596) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 1117005965339246620) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1004417077119418404) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 765702107344224292) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401540) (lf 954870333990141982) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852154917) (lf 7379472340983537303592) (lf 7852154917) (lf 7852154917)) (node (lf 1728659) (lf 6125057697579801018376) (lf 1728659) (lf 1728659)) (node (lf 68727597867093) (lf 8560036937906308562980) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237127) (lf 1117015865977405536) (lf 1237127) (lf 1237127)) (node (lf 1126004372394033306) (lf 123158188703840) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810643) (lf 6272631652368769122316) (lf 1810643) (lf 1810643)) (node (lf 68727732019261) (lf 97867943788586) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 123708011454623) (lf 7822338300747308433424) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165191) (lf 9298276029010826690656) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8707908152260916215888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152083120300036) (lf 3383707) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15906218155) (lf 864785697058684958) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644899552838074382) (lf 1099000916571226162) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 1044926383753330726) (lf 15906726093) (lf 15906726093))) (node (node (lf 927820697673220230) (lf 1008900885470511148) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802102669491) (lf 1116998271979421736) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 93467615510536) (lf 974937) (lf 974937)) (node (lf 1135041812513980628) (lf 8707664933691781955620) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416458889) (lf 1116971880478375952) (lf 12416458889) (lf 12416458889)) (node (lf 106115691372703) (lf 1008916280579457096) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 7010528436916257636364) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 8781713122063677227050) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565637) (lf 9372080975723843518480) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 950373879980359692) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1008900880973791260) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 1004406080929234964) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 90169885884436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 11476770955) (lf 11476770955)) (node (lf 7449436175) (lf 1144019869072605214) (lf 7449436175) (lf 7449436175)) (node (lf 53331750395921) (lf 15973736558) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503584176538450182222) (lf 1044936279357980728) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 114909770817679) (lf 116561320345684) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953526455) (lf 1135012670757371948) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 129751499767816) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466033208) (lf 9002893903664964468772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478020865789331144716) (lf 864785696119160848) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 1135030264285593696) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 7674701295563557027852) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 107764488110136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 918844280247222300) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939107644646129676) (lf 134154579869812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899561) (lf 8707709960891962720276) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017453136196747268) (lf 136352529055772) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 8265096195010743402526) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 6124985639985762959368) (lf 15101206733) (lf 15101206733)) (node (lf 1941737) (lf 13959954512) (lf 1941737) (lf 1941737))) (node (node (lf 12013723795) (lf 927853686511222860) (lf 12013723795) (lf 12013723795)) (node (lf 12684976283) (lf 9150539918246993887276) (lf 12684976283) (lf 12684976283)) (node (lf 1843417) (lf 765699906978791436) (lf 1843417) (lf 1843417)) (node (lf 8523833459) (lf 8560118003799113007142) (lf 8523833459) (lf 8523833459))) (node (node (lf 88521357582479) (lf 900825488254631952) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377182341) (lf 9298167931624653324364) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 6936642382528994508814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 129754989428796) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 1144030862041055260) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 1071979317867429924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 855774099891798052) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 1134996726899245086) (lf 5301739535) (lf 5301739535)) (node (lf 7852236857) (lf 8264916056523206393896) (lf 7852236857) (lf 7852236857)) (node (lf 102762089264516544363790356) (lf 6936714436824497684488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564565) (lf 6789167521225479897124) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 1144037463741677664) (lf 10671546503) (lf 10671546503)) (node (lf 8389107741) (lf 954875283403079756) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 7010501415318493364236) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 7674692304856976687146) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123708011454609) (lf 9371864802941729341456) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 1004380791356112904) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 93468018163726) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 134154378182736) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 8264916051025648255006) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717199) (lf 1099000916973879352) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 801734202898137130) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 12886392995) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 7822338313941447966760) (lf 135802102669479) (lf 135802102669479)) (node (lf 974919) (lf 8560117987306438590472) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 7010591500505180471332) (lf 8523800691) (lf 8523800691))) (node (node (lf 828750302433935496) (lf 819742003263946768) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 17114325175) (lf 927853686309896268) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 8781415867995595816972) (lf 8389369941) (lf 8389369941)) (node (lf 1139544861982818492) (lf 6936804531906789441586) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1026913085091496068) (lf 105563719712796) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 119311039013061) (lf 9395920908) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 747685509006147604) (lf 16443547845) (lf 16443547845)) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 127005875298439) (lf 900812289282998300) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1004403881503293454) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 855771900063236116) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490069641) (lf 100065222352912) (lf 13490069641) (lf 13490069641)) (node (lf 15906349229) (lf 918834390145531934) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092566125265038) (lf 1071979319478042684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 1062942981286101034) (lf 16980484269) (lf 16980484269))) (node (node (lf 1224988445433233416) (lf 123158390030432) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642742935) (lf 918834391085056044) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 8707709954294892953608) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 9002839860469435924516) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878685320413320) (lf 8264852992934283558928) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575613) (lf 1144026468424073292) (lf 12953575613) (lf 12953575613)) (node (lf 15101305045) (lf 6936804511016068513804) (lf 15101305045) (lf 15101305045)) (node (lf 14093884494345342271550) (lf 103366038880306) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 112162400469020) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 122606687879206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757367775272) (lf 93468420816916) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11476885643) (lf 12215148572) (lf 11476885643) (lf 11476885643)) (node (lf 12953428137) (lf 9150485867354883948574) (lf 12953428137) (lf 12953428137)) (node (lf 14027448525) (lf 6272523563778688778248) (lf 14027448525) (lf 14027448525)) (node (lf 17114718415) (lf 882808891795603516) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 136352328081528) (lf 10805715085) (lf 10805715085)) (node (lf 12953526441) (lf 9150485875051465343020) (lf 12953526441) (lf 12953526441)) (node (lf 5973385289) (lf 8559928838321111941132) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 8707908128071660404772) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020038557708) (lf 9150359758868735950864) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55531042054213) (lf 7822338331533634011208) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348696) (lf 8560226075896518934540) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293453) (lf 134152767569976) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 15637881001) (lf 927853678659469340) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1004396186398179364) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 107762072190996) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552868493) (lf 107214598815774) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825623077) (lf 9298167906335885885470) (lf 3825623077) (lf 3825623077)) (node (lf 14027399313) (lf 828750301493657608) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 15839002732) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408787) (lf 954876383787122766) (lf 14295408787) (lf 14295408787)) (node (lf 12013887643) (lf 9371954890327439704108) (lf 12013887643) (lf 12013887643)) (node (lf 1007709) (lf 936836692819181580) (lf 1007709) (lf 1007709)) (node (lf 2072827) (lf 107763280150566) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140627843072142) (lf 1116998270368808976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 9298276019115222040654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 936836692953399310) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 134153170223166) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 6346436652957855711262) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 14966636582) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 59930162339885) (lf 1071946882005975076) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 87420906365063) (lf 107215269986344) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852236837) (lf 1116992774421282856) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 6789149491433807593480) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 8707628904894762926116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416376981) (lf 774698303697944592) (lf 12416376981) (lf 12416376981)) (node (lf 139101174472877) (lf 1144030865799495764) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728667) (lf 9002749775282748817420) (lf 1728667) (lf 1728667)) (node (lf 139105067245757) (lf 104465013653546) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351843) (lf 9150539902853831098384) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 14966390792) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 7674701296663068655630) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 134156391448686) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1134999473395925020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 1071979316391034894) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 10738630676) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 105562780491792) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 900825489194156062) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 14966816828) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 846774597218435122) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250834952) (lf 109964049014856) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653869361651925142) (lf 1144014372453990444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 7674728314962298044424) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 8560136017098110894116) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 7379454313390888255504) (lf 10671579283) (lf 10671579283)) (node (lf 12953559225) (lf 1135020368680943694) (lf 12953559225) (lf 12953559225)) (node (lf 16980353237) (lf 7010609501709550452748) (lf 16980353237) (lf 16980353237)) (node (lf 1148555359906676926) (lf 129754318340146) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 112163071557660) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 116011094507580) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257833) (lf 9002812830075578630164) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 109964249595932) (lf 24740957921293) (lf 24740957921293)) (node (lf 1581229) (lf 9150503881753393463326) (lf 1581229) (lf 1581229)) (node (lf 114912858284177) (lf 8707493781512778776584) (lf 114912858284177) (lf 114912858284177)) (node (lf 16040960233) (lf 1098981673909780540) (lf 16040960233) (lf 16040960233))) (node (node (lf 114909770817673) (lf 139650862964862) (lf 114909770817673) (lf 114909770817673)) (node (lf 1116998273120780456) (lf 8265060173910305767468) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120901705) (lf 720657313635139596) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521802424) (lf 129753378816036) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10551960982613777399830) (lf 900819990696493072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 9298276015816687157320) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 127552744914956) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457297) (lf 8707746011679214305340) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 1135019264605519900) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1004406082002976804) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 129752305074196) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046280383705464964) (lf 918841536971112478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094058517) (lf 9372080983420424912926) (lf 4094058517) (lf 4094058517)) (node (lf 1745107) (lf 1062937482117349384) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 6789149506826970382372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563219) (lf 1144027568137027662) (lf 2080563219) (lf 2080563219)) (node (lf 1126004373065187482) (lf 112163072426060) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1007643) (lf 1098966279404814348) (lf 1007643) (lf 1007643)) (node (lf 2056435) (lf 129753513033766) (lf 2056435) (lf 2056435))) (node (node (lf 15100813471) (lf 7600959357463881646096) (lf 15100813471) (lf 15100813471)) (node (lf 15503794375) (lf 9298276022413756923988) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 6272631653468280750094) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 129755526299716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 8264898036627138740254) (lf 11611234469) (lf 11611234469)) (node (lf 100948774286038799349235726) (lf 14161362986) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 801732003874881574) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113810124955783) (lf 105564659540012) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091763) (lf 927847087629516840) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 6936741458422261956616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135043461982863588) (lf 6789203550022498926628) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805747849) (lf 927820693310242832) (lf 10805747849) (lf 10805747849)) (node (lf 12953575607) (lf 918844288031883336) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 6567806579146423091212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664395965) (lf 114360618450986) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 9298167898639304491024) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 1004396184787566604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 107761669537806) (lf 15906709733) (lf 15906709733)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 900814488306286620) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 122606285127700) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 7674584206371291693076) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 1008895936393117712) (lf 2885804043) (lf 2885804043)) (node (lf 7449436199) (lf 1008911880251244574) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412305) (lf 15570985064) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735147) (lf 11946688562) (lf 8523735147) (lf 8523735147))) (node (node (lf 88520417992841) (lf 113262583898190) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515577) (lf 954868685662224428) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 8707800026287440527368) (lf 2023647) (lf 2023647)) (node (lf 66528306077753) (lf 8707718976887310499876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269899) (lf 8264898028930557345808) (lf 1269899) (lf 1269899)) (node (lf 869299194305118368) (lf 1135023667215827028) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1040479) (lf 8707709956493916209164) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 103366441533496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 136352327729180) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 129756533358700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016101) (lf 8560117993903508357140) (lf 16712016101) (lf 16712016101))) (node (node (lf 80999653353768227677749252) (lf 116559171977244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1384593) (lf 8265069173412979130398) (lf 1384593) (lf 1384593)) (node (lf 123709085556937) (lf 78074452492296) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958121) (lf 1062957274937262148) (lf 1958121) (lf 1958121))) (node (node (lf 1812127763) (lf 927851487487967304) (lf 1812127763) (lf 1812127763)) (node (lf 12685041835) (lf 8265069181109560524844) (lf 12685041835) (lf 12685041835)) (node (lf 1777877) (lf 81373255860236) (lf 1777877) (lf 1777877)) (node (lf 2056315) (lf 8560090982201348735014) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615255) (lf 1008906381753581584) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111478853765) (lf 9298113888429124780108) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714698912) (lf 130851279847436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375389) (lf 114361826410556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898341) (lf 1008922871206674460) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 1044957720103157796) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 801730904363253796) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 7527046293573482151976) (lf 7852154901) (lf 7852154901)) (node (lf 1744981) (lf 6272631650169745866760) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 8707610890496253411364) (lf 8389599349) (lf 8389599349))) (node (node (lf 1499287) (lf 1135030262339436640) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 136352328237176) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 6567779557548658819084) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 8707691958588081111082) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12953329809) (lf 8265060158517142978576) (lf 12953329809) (lf 12953329809)) (node (lf 15503777927) (lf 9372063005305799114848) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 91268994875406) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 127557308317776) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907719) (lf 3408255) (lf 9731907719) (lf 9731907719)) (node (lf 103915460059301) (lf 7527046288075924013086) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 14161428530) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726061) (lf 1062940782262845478) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394321764490) (lf 1008913530458210348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015777091751) (lf 1135012670488936488) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 8560090965708674318344) (lf 729111) (lf 729111)) (node (lf 1135043461982748884) (lf 9002812838871671652388) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14563942537) (lf 1134986279256293392) (lf 14563942537) (lf 14563942537)) (node (lf 140200686117047) (lf 1117002671636545608) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 7674611223571009454092) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 129753781469226) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 774711505958748292) (lf 756691601501437980) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107132035271) (lf 1004417075508805644) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 130851414065166) (lf 16443613413) (lf 16443613413)) (lf 3408201)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 1116987273641295900) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 14161182740) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757368004680) (lf 6789149498030877360148) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 1134986279256612880) (lf 13624254603) (lf 13624254603)) (node (lf 4228177935) (lf 7527172388865490616350) (lf 4228177935) (lf 4228177935)) (node (lf 53331750363153) (lf 16376291444) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 1062950677867495480) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940559) (lf 123158187999267) (lf 14026940559) (lf 14026940559)) (node (lf 136902151184567) (lf 1144019870012129324) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023575) (lf 134149546344456) (lf 2023575) (lf 2023575)) (node (lf 13872496543862660726840) (lf 107763145932836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478164980977407000588) (lf 7379472327789397770256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 1144037463540351072) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 8707718963693170966540) (lf 2089183) (lf 2089183)) (node (lf 3326217) (lf 8560226100085774745656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 15637749925) (lf 927851479636181020) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 134155385176180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108474212521) (lf 9002857866071852417044) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000834017453136398098436) (lf 138551552344092) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308953267) (lf 9150539910550412492830) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 81372987424776) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941713) (lf 1062977066146562152) (lf 1941713) (lf 1941713))) (node (node (lf 7748434236364146507923) (lf 954875282128011340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845873323) (lf 9298113870836938735660) (lf 16845873323) (lf 16845873323)) (node (lf 16711885001) (lf 828750301762093068) (lf 16711885001) (lf 16711885001)) (node (lf 8523833451) (lf 101166210285606) (lf 8523833451) (lf 8523833451))) (node (node (lf 105014166282383) (lf 918839886764146704) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172896167502018) (lf 9371954907919625748556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 9002677718788222386190) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 130854501072956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 1117015860944044060) (lf 59927477723179) (lf 59927477723179)) (node (lf 8117504253868195217548) (lf 1099000915631702052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 882795697656070180) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080497675) (lf 1135014319085289502) (lf 2080497675) (lf 2080497675)) (node (lf 3825508373) (lf 9150359772062875484200) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632852) (lf 8560027915313891016712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 6936741473815424745508) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 1144050657881211000) (lf 12282224791) (lf 12282224791)) (node (lf 68723570745373) (lf 1117004869988712524) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056415) (lf 7674584201973245181964) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 8560136020396645777450) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1008911880453079184) (lf 7822347307946563190800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 101164599672846) (lf 7315726437) (lf 7315726437)) (node (lf 3244331) (lf 129757942218856) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9731907717) (lf 79169333723152) (lf 9731907717) (lf 9731907717)) (node (lf 12684992677) (lf 9150359766565317345310) (lf 12684992677) (lf 12684992677)) (node (lf 131405532684431) (lf 14966784056) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 828755800662409258) (lf 16980484325) (lf 16980484325))) (node (node (lf 9346855575561) (lf 13087801526) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 9150593959243499175976) (lf 105015642841255) (lf 105015642841255)) (node (lf 581655) (lf 101164197019656) (lf 581655) (lf 581655)) (node (lf 8523800679) (lf 7674674287159932289060) (lf 8523800679) (lf 8523800679))) (node (node (lf 972865490509791368) (lf 864777999537651728) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 17114325151) (lf 954875284074168396) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 93467883945996) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 7674674294856513683506) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 927828389891653660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 14161117196) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 765699907515662356) (lf 16443547813) (lf 16443547813)) (lf 3391821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 918826688060915740) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035209) (lf 936826793389326350) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1044923084413141012) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261177481) (lf 107214598701072) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 954863187164561438) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092016033906830) (lf 12617146428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906480301) (lf 1098971778305130538) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389073414974177288) (lf 136352529563768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505322663) (lf 1008906383632629804) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777863) (lf 8781496930589865377800) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 101166076067876) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 9150296708473952649232) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 954876383585796174) (lf 106115691421857) (lf 106115691421857)) (node (lf 15101305037) (lf 8707691942095406694412) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 9002893911361545863218) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378424328) (lf 116560447045660) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679437) (lf 116010423418930) (lf 1679437) (lf 1679437)) (node (lf 13282196222757233557544) (lf 6789203541226405904404) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13624500363) (lf 13087719452) (lf 13624500363) (lf 13624500363)) (node (lf 11611218065) (lf 9298059819944828796958) (lf 11611218065) (lf 11611218065)) (node (lf 114912858316945) (lf 6936606350433440595976) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 936852087324147772) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817677) (lf 136352529645688) (lf 114909770817677) (lf 114909770817677)) (node (lf 136902151184553) (lf 9298059827641410191404) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901717) (lf 8707502790911056789516) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238713) (lf 127554355527716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1302559) (lf 9297933711458680799248) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 8707800028486463782924) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326221) (lf 104466221613116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 15637749897) (lf 954875276826345500) (lf 15637749897) (lf 15637749897)) (node (lf 130305886871693) (lf 1004400584444756004) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150634525732254580904) (lf 114359142055956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552835717) (lf 105564056305694) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825623061) (lf 9371954882630858309662) (lf 3825623061) (lf 3825623061)) (node (lf 15101206673) (lf 846764700003172360) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 15973220462) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 1008919579315667022) (lf 14295408773) (lf 14295408773)) (node (lf 16845791403) (lf 9298276000423524368428) (lf 16845791403) (lf 16845791403)) (node (lf 761883) (lf 1044923083876270092) (lf 761883) (lf 761883)) (node (lf 17114816755) (lf 8560226090190170095654) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 1135012668878323728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1062937482520002574) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 8707800059272789360708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 819747501761691678) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 1004406082405629994) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 1098968479770247204) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431687) (lf 927848736896958504) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852236821) (lf 1144014372185554984) (lf 7852236821) (lf 7852236821)) (node (lf 9003002018649834406084) (lf 6936723444023752441864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 8781415881189735350308) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805764233) (lf 100065222033424) (lf 10805764233) (lf 10805764233)) (node (lf 138551351550124) (lf 1117015865104990304) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056395) (lf 90169349013516) (lf 2056395) (lf 2056395)) (node (lf 139105067180221) (lf 8560172049193664806954) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1368227) (lf 9298113855443775946768) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 116009215295500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 104463134605326) (lf 7315693605) (lf 7315693605)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 1144006672784883740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 14161133582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 6567779561946705330196) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 107215269789712) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 918839887703670814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 1062972120357503038) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127393965) (lf 855781796473192498) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724190736521) (lf 109964250579016) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 900825490133680172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023635) (lf 8707745983091911983112) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 8707709969688055742500) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 7527028265980833103888) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171361) (lf 1144027567935701070) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980353229) (lf 7231970430594467725324) (lf 16980353229) (lf 16980353229)) (node (lf 1148553160883421374) (lf 134152364916786) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 12416524455) (lf 113262583201820) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 122608164274236) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 97866467393556) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 112155286593564) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417361) (lf 9298077834343338311710) (lf 1417361) (lf 1417361)) (node (lf 15101206735) (lf 76974940848136) (lf 15101206735) (lf 15101206735)) (node (lf 16040960209) (lf 12617777212) (lf 16040960209) (lf 16040960209))) (node (node (lf 14026940553) (lf 139651064529022) (lf 14026940553) (lf 14026940553)) (node (lf 12819341491) (lf 9150503889449974857772) (lf 12819341491) (lf 12819341491)) (node (lf 15101272277) (lf 6936642381429482881036) (lf 15101272277) (lf 15101272277)) (node (lf 9187586568371679461560) (lf 130852890460196) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399822) (lf 918834389206007824) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 7822347340931912024140) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764496) (lf 8781713105571002810380) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490065) (lf 107764756545596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 1144026463994478620) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301325) (lf 1004407181514620964) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 134150351650836) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891648401546) (lf 927848736225869854) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852236851) (lf 819749701456068648) (lf 7852236851) (lf 7852236851)) (node (lf 1728707) (lf 1098966279136378888) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 1008922877850550356) (lf 1237139) (lf 1237139)) (node (lf 1126004373065121946) (lf 113262584053838) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 104576584825608356753915930) (lf 10738565132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 8707664936990316838954) (lf 2056427) (lf 2056427))) (node (node (lf 106113677910161) (lf 9298059812248247402512) (lf 106113677910161) (lf 106113677910161)) (node (lf 13490512007) (lf 9372062998708729348180) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 6936714440123032567822) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 130855037943876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992683) (lf 9297915704756752678942) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465358) (lf 14966669354) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944442740780) (lf 828753601639153702) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 711647915559436422) (lf 107215270019116) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 954868685393788968) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 7231889363602151653384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863572) (lf 6936777502612443775012) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12416458901) (lf 954842291477118992) (lf 12416458901) (lf 12416458901)) (node (lf 12953575583) (lf 927851487286640712) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 6789167508031340363788) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 8707908131370195288106) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3020234789) (lf 9371954874934276915216) (lf 3020234789) (lf 3020234789)) (node (lf 114912455614661) (lf 950363984375562252) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 8560226076996030562318) (lf 16443580645) (lf 16443580645)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 918828887084204060) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 1004392886789505044) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 8781388850795878055956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 1008885487811190800) (lf 9597722763) (lf 9597722763)) (node (lf 4228210703) (lf 1116998271308333086) (lf 4228210703) (lf 4228210703)) (node (lf 53331750395977) (lf 15571083368) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 846777895753318456) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956873) (lf 113262785462350) (lf 9731956873) (lf 9731956873)) (node (lf 8120639529) (lf 1008911881190768684) (lf 8120639529) (lf 8120639529)) (node (lf 1826967) (lf 114358336749576) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164312) (lf 104464611000356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 9150341744470226436112) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 1144030866470584404) (lf 565315) (lf 565315)) (node (lf 778271) (lf 9002857861673805905932) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 8560145035292481929272) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 138551351017500) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827885064449117683724) (lf 129757338665068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638241481) (lf 9002839851673342902292) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000833945388945089052676) (lf 116561319460892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581201) (lf 9150512888952648220702) (lf 1581201) (lf 1581201)) (node (lf 14027432137) (lf 720657313366704136) (lf 14027432137) (lf 14027432137)) (node (lf 1958097) (lf 13154648132) (lf 1958097) (lf 1958097))) (node (node (lf 10403094675) (lf 1008916280780783688) (lf 10403094675) (lf 10403094675)) (node (lf 12685041819) (lf 9298086849239174463532) (lf 12685041819) (lf 12685041819)) (node (lf 15101272265) (lf 738678309214519308) (lf 15101272265) (lf 15101272265)) (node (lf 8523849851) (lf 6936804525309719674918) (lf 8523849851) (lf 8523849851))) (node (node (lf 88521357615247) (lf 1135007171320184848) (lf 88521357615247) (lf 88521357615247)) (node (lf 125908377247941) (lf 9371900864724097204300) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976446263456) (lf 134149814779916) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391773) (lf 8707908141265799938108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 1117009263874179100) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1062965521542905892) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 828752502127525924) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080514063) (lf 1008913529518686238) (lf 2080514063) (lf 2080514063)) (node (lf 4094107685) (lf 7600833269868454576168) (lf 4094107685) (lf 4094107685)) (node (lf 64327135043605) (lf 6567779555349635563528) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 91270471270436) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546515) (lf 1135030264486920288) (lf 10671546515) (lf 10671546515)) (node (lf 4094009373) (lf 138551351492732) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 6789140486433576091660) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 101166478721066) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813457) (lf 9150503874056812068880) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 9372081019704308629600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 6936741461720796839950) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 129756331606096) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11342520455) (lf 3473791) (lf 11342520455) (lf 11342520455)) (node (lf 95119232770189) (lf 7600833264370896437278) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717255) (lf 14966734898) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639757) (lf 1098969579281874982) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394321764486) (lf 1135001675037114412) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505339063) (lf 1144019869743693864) (lf 135802505339063) (lf 135802505339063)) (node (lf 680007) (lf 97865662087176) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 97867541135396) (lf 2023543) (lf 2023543))) (node (node (lf 14564139169) (lf 1143993478645252112) (lf 14564139169) (lf 14564139169)) (node (lf 140200686117023) (lf 1135017070146060360) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 8560054939110678544396) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 130853293113386) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026915284316102818) (lf 774706000279355420) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912455614601) (lf 1062972117002059788) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 134149948997646) (lf 15906676933) (lf 15906676933)) (lf 3424585)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 1135001672419213340) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 14966489108) (lf 15772278987) (lf 15772278987)) (node (lf 13282196222757368004648) (lf 8560036929110215540756) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10403045515) (lf 1135014318145765392) (lf 10403045515) (lf 10403045515)) (node (lf 7449600039) (lf 7600959365160463040542) (lf 7449600039) (lf 7449600039)) (node (lf 12396576851988690042896) (lf 16376389748) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040943823) (lf 1098979474886524984) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 123158188548192) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639145) (lf 7527172396562072010796) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002143725928598) (lf 720654015100207116) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496542763149099064) (lf 8560226089090658467876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10478164998020038606868) (lf 7600833256674315042832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 1135043458425127032) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 104463000387596) (lf 1826975) (lf 1826975)) (node (lf 3178765) (lf 114361557975096) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 1008916274136809500) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 1728672) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016073) (lf 103364025614356) (lf 16712016073) (lf 16712016073))) (node (node (lf 112709673787531) (lf 139651063988252) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308920467) (lf 9298113863140357341214) (lf 16308920467) (lf 16308920467)) (node (lf 14027432081) (lf 738678308946083848) (lf 14027432081) (lf 14027432081)) (node (lf 1908945) (lf 1099005863165591656) (lf 1908945) (lf 1908945))) (node (node (lf 1220629) (lf 954875284275494988) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 9371900847131911159852) (lf 12819259563) (lf 12819259563)) (node (lf 1777865) (lf 846764700271607820) (lf 1777865) (lf 1777865)) (node (lf 17114833147) (lf 8560136018197622521894) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191075032088930599054) (lf 927847086018904080) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7822338331541218279556) (lf 9298276018015710412876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 738678309348737038) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 134153036005436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 1135030259721961500) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 14161313828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 936838893184614436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497671) (lf 1144021518340046878) (lf 2080497671) (lf 2080497671)) (node (lf 7852204069) (lf 9297933724652820332584) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726246480931749908) (lf 8707601867903835865096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641320661) (lf 7010528450110397169700) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 1144052856904466556) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 954876382914707534) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 8560027917512914272268) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 8707709972986590625834) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 9150512881256066826256) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 1004403881100640264) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 7231970431693979353102) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 134155988795496) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11342520453) (lf 107212047613968) (lf 11342520453) (lf 11342520453)) (node (lf 11611185293) (lf 9297933719155262193694) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297862) (lf 1004407183125233724) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676941) (lf 846770199171924010) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361898509) (lf 112163273752652) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642841239) (lf 9371954888128416448552) (lf 105015642841239) (lf 105015642841239)) (node (lf 974871) (lf 7231970428395444469768) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 8560118002699601379364) (lf 16712130803) (lf 16712130803))) (node (node (lf 972878685320429716) (lf 7379409277394614468624) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 140200551833759) (lf 1008918479602712652) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 8707664920497642422284) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 9002839868166017318962) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10847144904496058220550) (lf 954849988058529820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 14966423564) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 801728704534691860) (lf 15369543845) (lf 15369543845)) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999074) (lf 927833887449874460) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769540) (lf 1044957718626762766) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 1062937482922655764) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490266249) (lf 105562780229648) (lf 13490266249) (lf 13490266249)) (node (lf 103915460010125) (lf 1008906382693105694) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 14161510460) (lf 1712209) (lf 1712209)) (node (lf 139104127590605) (lf 11409817642) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851340) (lf 138551552819324) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 7010591510958326464662) (lf 1116992774689718316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023641) (lf 103363220307976) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 7231970443788607258660) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080612379) (lf 6346436645261274316816) (lf 2080612379) (lf 2080612379)) (node (lf 12953575609) (lf 1008919579114340430) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 9002839847275296391180) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678942) (lf 114361155321906) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 138550679928860) (lf 11342766245) (lf 11342766245)) (node (lf 59928551710789) (lf 122607493185586) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016103) (lf 6936777493816350752788) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 12886237212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417385) (lf 7822338308443889827870) (lf 1417385) (lf 1417385)) (node (lf 123709085573321) (lf 7231754255613330292744) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 1044938478381236284) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940557) (lf 138551351337084) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 7600977387255553949740) (lf 16711688377) (lf 16711688377)) (node (lf 6510288969) (lf 8781289767206029213708) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 8781713118765142343716) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 34636696870935) (lf 9371720687753653223440) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681115941660810297348) (lf 9150512912042392404040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 114358605185036) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375377) (lf 7674728343549600366652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 1008918473160097820) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121510062301381) (lf 1004403882979688484) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 127553281785876) (lf 7449976939) (lf 7449976939))) (node (node (lf 774698310208405636) (lf 107215269904414) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852204083) (lf 9298275992726942973982) (lf 7852204083) (lf 7852204083)) (node (lf 8265082710607389065360) (lf 936836692550746120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577880243) (lf 16375873652) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558232961156) (lf 1117005970372755534) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295240175770) (lf 9372080991117006307372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007691) (lf 1062937482385784844) (lf 1007691) (lf 1007691)) (node (lf 17114816747) (lf 114360350015526) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805829777) (lf 1144019868133081104) (lf 10805829777) (lf 10805829777)) (node (lf 5302198343) (lf 9298167936022699835476) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 1071944681774759950) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 114362363281476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316684945203691532) (lf 864783498035396638) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 61028331806735) (lf 1062965521945559082) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 11007164452) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113810124972175) (lf 105564659351587) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852040213) (lf 900825489865244712) (lf 7852040213) (lf 7852040213)) (node (lf 8117540287063797563540) (lf 8560036922513145774088) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 9002776810074652622884) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416458903) (lf 105562780172304) (lf 12416458903) (lf 12416458903)) (node (lf 1564735) (lf 1135030263614505056) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 6789149493632830849036) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 107763548586026) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1400995) (lf 9371900831738748370960) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 122606285062156) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852564549) (lf 7674728318260832927758) (lf 7852564549) (lf 7852564549)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 100067101212700) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 14966439950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812045835) (lf 918813493921603600) (lf 1812045835) (lf 1812045835)) (node (lf 4228210727) (lf 927847086958428190) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412361) (lf 14161674320) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 1044932980823097394) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520417992845) (lf 112163072270412) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651826838) (lf 918839888643194924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728663) (lf 107761266884616) (lf 1728663) (lf 1728663)) (node (lf 9372063017957968363702) (lf 9002857874867945439268) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302683) (lf 7600815242275805528080) (lf 1302683) (lf 1302683)) (node (lf 12953559201) (lf 1008922877649223764) (lf 12953559201) (lf 12953559201)) (node (lf 794719) (lf 7674692288364302270476) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 8560136028093227171896) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 11342766217) (lf 116561118134300) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162573) (lf 116011631378500) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 6936804515414115024916) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217707533) (lf 112163272884252) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953395345) (lf 9371864810638310735902) (lf 12953395345) (lf 12953395345)) (node (lf 123709085573265) (lf 720654014831771656) (lf 123709085573265) (lf 123709085573265)) (node (lf 1958125) (lf 12751994942) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 918844280247222307) (lf 14027071633) (lf 14027071633)) (node (lf 12819341483) (lf 9298077842039919706156) (lf 12819341483) (lf 12819341483)) (node (lf 14564368585) (lf 8781316788803793485836) (lf 14564368585) (lf 14564368585)) (node (lf 1121531562716496056) (lf 134151425392676) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10551960982613777367054) (lf 927841588460765200) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 8265096220299510841420) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 9003074034455920082956) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522833) (lf 8560226102284798001212) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 1008919572671741980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 950373881590972452) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 747687708834709540) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 954852741804097566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3422855189) (lf 864785697729773608) (lf 3422855189) (lf 3422855189)) (node (lf 1990867) (lf 10738532360) (lf 1990867) (lf 1990867)) (node (lf 68727597867123) (lf 7674593222366639472676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302679) (lf 1144030866671910996) (lf 1302679) (lf 1302679)) (node (lf 1126003272882405530) (lf 116561118937172) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1827037) (lf 6125057699778824273932) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 9002812842170206535722) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954577) (lf 9371846788543219826704) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503843527) (lf 9372081013107238862932) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 8707601871202370748430) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 134153572876356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205152083120300038) (lf 3359103) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611234445) (lf 819749700784979998) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929432590) (lf 1004403883919212594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484331) (lf 846768000148668454) (lf 16980484331) (lf 16980484331))) (node (node (lf 7600770206283894702214) (lf 927848737165393964) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957911) (lf 1008911880922333224) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 8707628889501600137224) (lf 729159) (lf 729159)) (node (lf 1117027414004498644) (lf 7674647265562168016932) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12416360585) (lf 1008885487810871312) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 954873085050912840) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 6936741460621285212172) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054703836) (lf 127554758180906) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274378863047984037892) (lf 9298275985030361579536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 1004407179904008204) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 114358739402766) (lf 15638241477) (lf 15638241477)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 927836086473162780) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 1004403881905946644) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 9002749779680795328532) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 1008913528579162128) (lf 10403029131) (lf 10403029131)) (node (lf 7449600043) (lf 1135012669817847838) (lf 7449600043) (lf 7449600043)) (node (lf 44535388905489) (lf 15839518828) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735119) (lf 855785095008075832) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 116561118781524) (lf 10805715087) (lf 10805715087)) (node (lf 106115288719529) (lf 1116998272247857196) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 127552476479496) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164280) (lf 8560172045895129923620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537050976269) (lf 819749699845455888) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1117015865776078944) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 103363488743436) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 104465953177656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 12416524453) (lf 139650862661660) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 134151156957267) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241449) (lf 101165002326036) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017446539126980612) (lf 123158389325852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564660367504) (lf 9298086841542593069086) (lf 105564660367504) (lf 105564660367504)) (node (lf 114912724066449) (lf 6051198663690790535176) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906709713) (lf 1062963872007028816) (lf 15906709713) (lf 15906709713))) (node (node (lf 12013707411) (lf 1144024269602144328) (lf 12013707411) (lf 12013707411)) (node (lf 16845873331) (lf 8265096202707324796972) (lf 16845873331) (lf 16845873331)) (node (lf 16711950553) (lf 747685508469276684) (lf 16711950553) (lf 16711950553)) (node (lf 8389615723) (lf 7010591501604692099110) (lf 8389615723) (lf 8389615723))) (node (node (lf 105014166282395) (lf 1144014370574942224) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 720657313769357326) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 127555966140476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 1135023662652096540) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 1062972118612672548) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 846766900637040676) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 1116999920575774750) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094107669) (lf 7822194198753371848744) (lf 4094107669) (lf 4094107669)) (node (lf 102762974726248130400632900) (lf 6789140484234552836104) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 6567806592340562624548) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159251) (lf 1144037461594194016) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 139650863120510) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 6936714439023520940044) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 7231970447087142141994) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15101075617) (lf 9298077826646756917264) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 9372081032898448162936) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 8707628892800135020558) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408169) (lf 130855843250256) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13490004103) (lf 3506559) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125925) (lf 7822194193255813709854) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 1044957721445335096) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639725) (lf 11141382182) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927828394254614662) (lf 1135014320024813612) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 7527172394363048755240) (lf 101717107859607) (lf 101717107859607)) (node (lf 778263) (lf 6936804508817045258248) (lf 778263) (lf 778263)) (node (lf 8523817079) (lf 6936804524210208047140) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139145) (lf 6346391609265000529936) (lf 14564139145) (lf 14564139145)) (node (lf 12819292319) (lf 1144024269400817736) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 8707628891700623392780) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 134151828045866) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 100066161573916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 1071979316256817164) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 738678309751390228) (lf 15906676901) (lf 15906676901)) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 1144008871808172060) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 116009483894820) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 6936741465019331723284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 1144021517400522768) (lf 11476787339) (lf 11476787339)) (node (lf 7449403407) (lf 7822320294045380313118) (lf 7449403407) (lf 7449403407)) (node (lf 114912858317001) (lf 720652915320127496) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 12349341752) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940489) (lf 123158187999299) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297257) (lf 7600959372857044434988) (lf 136901614297257) (lf 136901614297257)) (node (lf 1777753) (lf 6051171644292049518604) (lf 1777753) (lf 1777753)) (node (lf 136905775554793) (lf 8707800041680603316260) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164998020038606860) (lf 7822194185559232315408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1144050657679884408) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 7674728317161321299980) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 127555697705016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 1135017065582231580) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 1826976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016041) (lf 104463537258516) (lf 16712016041) (lf 16712016041))) (node (node (lf 112711552835723) (lf 878296495940796446) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177395601554) (lf 9371900839435329765406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101206729) (lf 747685508200841224) (lf 15101206729) (lf 15101206729)) (node (lf 130857723298000) (lf 15570567272) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46731190509573) (lf 1008918479804039244) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819194011) (lf 9150593961442522431532) (lf 12819194011) (lf 12819194011)) (node (lf 2040025) (lf 855771899526365196) (lf 2040025) (lf 2040025)) (node (lf 16980599027) (lf 8781496947082539794470) (lf 16980599027) (lf 16980599027))) (node (node (lf 8191210140627843104918) (lf 954868683783176208) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 9372062994310682837068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 747685508603494414) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 7674728344649111994430) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 33538124849165) (lf 1135043453861691420) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 14966620196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1044925284241702948) (lf 1941613) (lf 1941613))) (node (node (lf 5301854223) (lf 100066833752104) (lf 5301854223) (lf 5301854223)) (node (lf 7852204053) (lf 9371720700947792756776) (lf 7852204053) (lf 7852204053)) (node (lf 121510330671253) (lf 90169080578056) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 7674611236765148987428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805764245) (lf 711647907975233552) (lf 10805764245) (lf 10805764245)) (node (lf 16980123837) (lf 1008922876978135124) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 8707601870102859120652) (lf 1728715) (lf 1728715)) (node (lf 14020088509751603462204) (lf 103365502009386) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 319523) (lf 9298086833846011674640) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1044957718224109576) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 8707709957593427836942) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 130857722298476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13490004101) (lf 878288798419763216) (lf 13490004101) (lf 13490004101)) (node (lf 15906218149) (lf 9371720695450234617886) (lf 15906218149) (lf 15906218149)) (node (lf 8191291231262545068174) (lf 1062965523153518652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676909) (lf 882798996190953514) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898505) (lf 113262785380430) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322675) (lf 9372080988917983051816) (lf 135802505322675) (lf 135802505322675)) (node (lf 103367511432038938879508502) (lf 7674692286165279014920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114800375) (lf 8707691955289546227748) (lf 17114800375) (lf 17114800375))) (node (node (lf 972878684649324680) (lf 7526983229984559317008) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1144019871287656606) (lf 1117004870659801164) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241755165) (lf 9002812825677532119052) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 101167015591986) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100616656707719) (lf 774711497837576220) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906181) (lf 122606285078542) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 828750302298963988) (lf 7449944167) (lf 7449944167)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p37697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cba568d0e5101d10165698a6315a22b5c366910721d62b642cb90db080a0d6456e50eb95a22b5c0a090eaa217208c884c87110dd43ae56890eb15ad441e5688ad70d9a075c56a8ad8a1d715ec26486cd21d543be3a190d78b1a1a043ba4ad395a643bc5688ad70d9a435a878c18f0b3a3fec1a5815502b60afa86bc9ff15ab05048784ad395a616747fd815b15992b4e1bb8acc95a32b443718add220e2b642b9873521ae1b344ff83590eb2219443387c1104a21cc6168ad495a32b3c3718add220e2b6439a85310b261b34568835913fd2b462b984cb0eb221944358867105a20943dd85a50b46149c56881d3039227fc4c38a630932061c569819d027a42ba883cacf0b2e075c88250d7a20e435c56b86e3071e0d92883cc3f21ae2b5c3718add06a61b344ff83650b02437c56f8735220a2b643ac886510ce1f04412887315ab164c2d285a3090e13cc27885270efe1df456883670d2242d453181870352034c233903115a9441629885830b61440e2cb90daa2030f242075017a02e1d6287ac86710c943ce434881109b5435e1a986cd159e43cc87a8ad90a6e101453181d10b62155c86b50ff902a20b44358758a1af053c1b681be880b27fc20285370af613240c390d709b6148c56881d721fb12fc2da44058a6e15ec264813d064e075c2d8817d02f216d42c2851b00ca121c569872f0c2e101456885230742135c87dc3eb21f3203c3f9c8670fe543d64ff857b09921b3429090f521ef050426d50f58a42438456f89ff0af6203c43388250b26168a86ac53f064e4352879c9ff0af613241a986cd0b3a165c5318ad9030e148487990d89023215c40850f3828227fa878c57b21d943be0e58ad8a1db1324875c52109b643a63128ff2a1cf164c39a90b90efe2194872c86710e5438e0d584fd0efd43863a486ff0b361e241bc8acca1bf1d2437f90dd8b360dbc3c450db8a6e430a86cc4db21af204442b87b7033943560e4814f02f9434e3ac85a3202f405c43250d18dfe166c31385d70e8e1a6c3c350cf82a605f2866c54b0eb1432e3668758a1931b6c37085d68f8b20b43e250c78e061caa862c8670f69430e2c385b0a183146c39550bf8e3242f6415882d10b542ee2cd86ff0f1142e639a8758a16f1efc43887b2a16b053c7fd50438b2e410a859c5310e5542c60c681be83df00dc0f750af8b120eac273500b883e402a856c099208d42ae30986110a3942a63a490998e161e22813c1e50c26409a427c1e5109e0be428e86132131213e0f2820706561c0442750a78ba2171402b8208a14b0104067507b8bde2fbc322428b8222031a068c28b20f50336066800901a1428e28d817ea14317e4375509f8c1208c483745ab8a0a141c2d5509d8b0613a284dc53b0c861cb284cc0610411425e04f824ea12b0e5421883a8a0f70104067907b06c9424e00380eca12307a436282be8fdf20843f7508f8fa21f22846c44508ae15aa845c76906c942261e68022a10f024405c50858c8e19a2841c52f0a39420602484e3028d409e030820a909f184c28e47318092409a394c7290a0e1cc241dc84f107541fe0c9819100451e7e430879ea0fb213c422507b8eda1d947f743c3873211541e15079872a179c26a83a89fd7078c7f5507788a211042b547798aca117a3b8c7710aaa1de283ac399078541ce030851ca0e3078c021828703e541be02d82089093004c0a347938f2621223e8c85f0fa141b60488431208a0922835c1e3009617f40fc50698736017423d860d07a9419e326864f0ad5080e2eb80230406175c011870d02ba0c3a832c3d30045418e0f185fb0d8a07ec00582bea0b3089c0f1906103ee16ec2de9058a0c3001c00482090b8a093a82fc651049d41761cc804b0bfa0efa82dc399009617f41e047d990be1f6282cc2090022093a231c509061d1176231855308b9415e20d845ea0ab02e4829c8470f4720843d150518f42413e42787eca09b078c02585fd03ed412e42287cb909e1f2a824c79d0fd202e40a083a8a08f195c12750458cd61f6442f8840a087160c29685aea0831e9c81fc8710f7d03d62fa876e81e703cc00880f4a07b1b14377503b93c61b5c4f75039814a15aa81bc60f0c961aa22d5c5970b561e1c2b2847c90b321643fbc84d0fed40d62cb8535098216ba819c5970a6e16c2818c599201940be04c826f018d2fbe1ff83ef0a392fb65f68bef0a39196632c824ea05b0d3c815c74d0e96175a814cffd038a10460c6802288171044282840aa04f0e6427185f90785409632a86530ad5408e29e817ea04314f40c04625904a188e433880e8b6f18942db8622a03f15ec26c819b203b204442b87b6a03715d40cd85a120331ed480bc8671049405620a8432a027107c242501183ae27e2807c5350b2e129c80585530b5913de27e84f70efd40361e48482a0170f242cb84a708fd40263a4878a8967165c25985850b59401e3a18776a00b105c22c5003864214fc0c050018efe3ffe3e2882d10ed0d2638685d68307196c2b54179830614240bc4347869215a41a34ffd82aa062c0e246898cea1a1c2eb46778cee1a242eb4ffb831e06fa7fcc5170a0e021c2064ff782f605f47fac08106553fce2c785210ade168a7f8c571093210ca7f7c097013615aa7f6c5d10b7a3fae02381fa9fd304dc15f4fe783ba07ba7f2c0410191) (ReplayFast.packedGroup 6 0x1aae39386ab065a1dc2272c4e516012b5e0a0819c89cb139429f8ad7162a061c3a18703064243628bdc58d0b162c3c1d08b12a1b315d4397872b0c7a1b3437190f7161a2c4c2938141092a4364587835321ad1e462cd917b1609001600288210f21411e0f39046a2cb132c2c59164a35741342054b03932e02b4581482b827a0672272cad7034a2c54272882b03b540368d78b1a90572c5c294857515ae061c2ca8405201a46bc58d86f70b4620944158867105a1ed4407885b2376185c30c8b0d0106130c29e840f0816142c82691ab043e46f61118cdea3571d0c38c86cd0ee646ac1a98b13033a04f427451bb862a1c6a8d7c59b237940362948575235d200e8068b1089cb2c5458b8803080a30fc4cc8743237a2c6c8dd84e521ad46ee8dd899889cb0d4c27251bda2f62c028ddd153161d200e4018b14a37346c481051b38dea14748d8c1531601200e40191b1162e14a456b81870e8646ec8dc91b2a377020c29e91b6a373020c29e84c30aea23a4476813d2372435c34083530ede1b3486c8b130756050c0a2845d081202f484451b9810614f42618b0f09162c441e4840f08121ae4398876ea36f05e40bd8153065546ce2618eb890072c5c56b91b10a5215d42ca8b0d2366121c25884bd0b422c445878823078e1054438880301be11aa8dac0a9033546ce61f87431d722c34476848f092a2c445878681082e117c22c876f018217e4088811f078211fc29984e3235946c658b85290aea2b5c8d7c5950b162c4c8d7882510ce203c8d5c4c9028246aa8d7c5290b45448e1e49122a35b14640bd4815905a20528d5c6d509b51ebe3f387aea35321c440151a78072031a82fc1e720bd46962c391778b2e072c8bb4ad795ae29c288fc727223e43428d1c54b0a860672869c4cb21a54686264852502821b542bd84daa22f132c88b519f815a1234083519d899642ba854c59d06ee42a28cdc045018d2b5e56b8b0089cb15d42c78529062a1bdc85f85a31626209441584cb0b1614cc433882d0f6a216c38d87190c321b3458684e509d20eac09e8b0f015a068a860c509218146662c686810edd34be05681411a5d465e2b5876f226e1a0421151958e02189c39350f78aea163c3718b130992148487b86250b41464e2c6876ea1ef1b3437190f7162544be1d884e4a0031dc4800872aa1a71b8c89750018cf619bc8934adf8b1a1dd256bd0e1038e0ada567c4a920610c2638c830910c910162028ad703ae2b3a56dc59320012b368b88718880b2b3c566840515be2b661b9859b2151298e39a898693ff16740ad818f0389261e1ac86d321a510164ff8405159e2b5c0e4836914c51efe056819a880b101456d8ad90b1e14a42ba85a3104621c43df919314c51efe2028adb0dee2b642c78acf10de1dfc2a587bf15ae06b406a81d3130d464e56781c915ad464620b856aa31f159c230518d8b3645ea8bfc1430045451e36f85d6a17f14a47f986d5217d44e62c785730e6a451a56bcad713fd2b760a0857b0daa436256bd139159e2b342028adb21c2298c0c3917f15ba16048c683530da6463c8c88adf0e6a1d64435882d0f76067409e8141230a2b5a8c8c36b0b2e42a28c7cacf06322b32184c86710a50c1e183851b06114636566917d159d462e3dd882d10d546262cb85392185400680081aaa30f1c2c8aa5139a27227fa8c2c1530a6605f28aac59b22a944e656c840515b614a42c785750b462094433880f0f6a45fc89c8adca30715542ab834aa2732b348708a63030e2b3c2028adb02a60c6489c817d0a662b5c26486d121ed44e609e9138a303132436884daa2ff2b3c1af8acd22fb0dac18c8392a2f70de485451798b2e45de29c85b0a1c3054c2ce90e0a2eb050486c5173810640828a2c597228945c63118852a2df01ec0398022a2db0c640c0817d007642c2873c6f721cd434e2c785290ae6434a8b5c4c90742135a8b4d10910a12066438881909fd459e38287090bad459629984e8a2c71b3438c516190aa15c48aec85722b9457e2cb84bf0a6a16b28aec8270b45456e1648e54a2b321d4403c84d100d455e34084bd08bd455639e8788a2a703348a8c0ad1a99453e0568d46a29b1b4c38c514b882e11f28a4c5290aea168a8a3c77f2216168a8a2c4c50b653fee2ce837b1ff5450e267856aa2833fbc011513f8962120a89ec585097216b289dc633226e175a892c35f224944e61ac819ca26f19bc3a0876ea26b17c40fa51318b3a44c2858c59d06e242c402a81c2a16316741b891052162062c01151338a4e126c2d0513186da3fea897c58b09d14276265909c8f8f1f9c3e3512d9d2a3aac16e8e568977161425d85aea2570d9475650e186ee3fea202d0e1080a14fc3958703159944a61718ef4a24f1c0437e85d6a24b1d0c3b951238d4611f2890c59b06ea06fc2b48788a20f441c3df47478e8e1d142eb511f899e1d14365511d8b361d241bd878ea237132c2c484e8a233132c27451178756139288ac4cb09c9444e416882aa1a318cc86851118b2a03540d750e186422b32202c40521c22b7a86cc4c921b1443e34d869f0bad443629f817ca1c7164c871510790e2208a882c59d06e2056c0df50e38b46208c43887bf10de438a867c53f219d43ae2cb9104a1cb21ac86dc82d0f7606720c6c18d01c206f2202cacf080a27fa569c53b0c7a)) (q (ReplayFast.packedGroup 6 0x45d61e48406a0db14c483651498b0616c289fc13d223544ce01d803f09cd448e0ae805980b21472876c3b5222942c63669095827a13aa842c517080d41b62c185aca0c3011c275504993fe2c020abc157004540a68d487f8a03f0e54824501b8b2247f2808c53323dd21c62f1906c90cf15ec8ba486582b642c2430c59d2051217e264901e90af163c80d48558ade43b2426c2e510c9212e25491229087166489f483f8b1e44ca0f7c5e903dd20d62c791489067176c84248318bc64252416c1e720c11f9e0e59010835b16540d645a78b1e169a124c1e104910e961ca83a4874f0e541d343a9872a0ea2235c59108d5136e26484da89af132426b44dd899213722d2c58f0b491dfe2c9877e836316540d841a98b2a06a20d7c595035d1e062c987808efb164c3be47858b261e12238c59108e111be2c8846e88d31644234446d8b2211b23f1c7e70fc51eb641687ac8f7720b43dd47b190c21ec23f5c8610fd5208643088428ffb21343fe47df909a1f7a3d5c84d0f5513fe42b84fe903f215c42a45a190ce16823fdc8670ff51536438854c8fcb1f9441f47f18fca1fc20c4c82103111e6641087988b73217c2dc481d90be212a2dcc8310b71206e41a85b88f6320cc2dc454d903a15322d0c81f0a9913fe40d84fe83131ec40c441fd8c02077e0ef81fc835716540d542ef8b1e168209cc6c502720bbc15f51178a5e162488b5207829e06fa3c1c5930f0542be2c590ae8977165c25d51d38a7e474a8edc53d23b5433e0ec9144a1870c8486750798b36430a01ac03520f1425e0f39096a0df079483750ad83ce42b281ec5fb207919660f38658a013166c80450138b32404a0fdc1e303f507e60f181f887770e641dd43c187320f02365c4cf0d9504ee268813a83eb078c0fa41f783c607da0f9c1e303e5082e0f2820a841b079410645b38b2e16ca2d8c5970b6116be2cb85ae8b5b165c2d6420983ca0822103c1e5040d08160f2820489db132c27644e78996139a275c4cb09d5108e1ce8422877b0e641de43bf87320efa23fc59908fd16d62cb85b487ab0e6c1ea424f83ce093a240c599090111f62cc847c8907166424144858b3212123c7c59b0f1d1e1e2cd87868f17166c3c542bf83d20afa7f4c1e91fd1400e0a99002838716740e141bd8b3a06f20dfc59d037d07062ce81c08f13166c3c4478d8b361e324ffc37713fd481639e90baa30f0dcc8c3509f83ca427a82cc26b20b112ce29a84b29ffb16747fe5203829a05ea900c00901dd44ee3958729232a1bf489d41c58b3a07128ffc3cb0a3947f60d4854908d547ee1e484ab081d45a629d91618c7a1c9a897d1690e3142be26586e7225d13a637b84cb0b1e42bc27486cd161e458438c51f78dce1b7c88750998e7a42622d1c66f22cd147e28f900d23ee168a8fcc599079214728fbc531160218f48e945a38b462c52432c2df05ce3bda2d1cb0d23ea149c2c784e5163216042d1882510ce219428f900d0a62139458c858111d223b41ac8b010e06474c39586cd0dba1d648688735163547d628f91f386422c028f8c359225547be0be8181028645ba0c6c59d031947b61fb851ca3cf0ddc0ad830aa01b147c8f3900ca06b1b5c81a50fd8b2e14ec87e51e9a362408a83ec66b0fdb41f43f651e78c7a14ec8e98b00a3cb034c0568104a01b147c29f900ca2bb061c7fdc6d71ff54036589840509ca147c8068b0d1632457458951c190d61ffe41687fea06b13242c08359206946be40a886aa2bb148c264858122ba072c0ea8a711332061c89e8b0f074202b40a0901ea27b165c89e515d8b2e148c81985b50b0a121c26284ad161e266458883a100ce02b43f9c3c7202a0f943f987faa01b40342728b19161a1b5c8ae514b8e5a1c0c58043eb8a460fa41f583c509f20f1c1d0877d16222c3c34884a3229545762728b190e6a2c5429185810b1e168c412886710ca47a2879cb0102a605fa81ac759028243ca070c0e101c6008a7fdc58106b245d2407c14f1ff51ed62c785a28a3f46bc58b8b1b0dee139458c85930b0210143da851f0a7214cc29e8b1516262c34368861922ba1c523dacb1b23ca2c5458b8405062a1ed2401c1cb21c11ed62728b190b2e1bdc39a8581101e2c4c2c191e709e614ac58684bf206a16bc4cc81cb14e2061c40188670f6a21948e091eb8d9a47a61ac87589007164c3e0887303521df406980d70d22200a8f3c4e510a22c6285ac597039642d2428c6f70e6a16041ac86d306121d62407c6f70e6a164c2c084c90a4a1b4438c885110a621c4433881d101e219426d84d70eb21d540ca839f0cbe15342098427161e161425c8458a3cb2c6c58b84e514c62c628f1c48f238944d60f19134a3c304f488c51df827a05f23a0c7410e7e175a3fac8570fe9477633d91dc8f7b1f9c3de51dd8cde175a8edc14f038e020c0bd51d98b0e457a8ebc489165521be438859310de1dfa8eac5972185438e85e871a95b7438c27984f115b5474e38183210e5d434e09e814121a62c4a8e8c353239f197c3ba50998b3a0df484c51cd8182008a26cc4c909b145768ae8854a39702b40cf51c980ce042a8e3c4fd0e35139627285390b2e161c2d881d5056d47161e383e8a38746a43d351c18a72132c274813d222e40d458789990f7f15fc3df503583aa40d28dfc53121a5436639786070a39) (q (ReplayFast.packedGroup 6 0x1cd450891eb0e51482628f8b150ae60e8c2998641010e482458b85290f6a20948628a11258e0d644c392c5234604f40bf52098a3e021c3208b150ae60e8c2998329241228449638b0f259604f41ac92f7218a20942d28ad3090e4be628b840ea5ef4bac0d18a71015a071c4cc52f580ca0602979c15303014bc61e4847ca5df1d043b751e9862647a2919d0c521ea48ca976c547086d4bae0c3819c8b4719ec2d152e9882a1532973c5070a3605ea96cc04507794b4629f83290bba4a7628d817ca507159c22f52498a7e0ca489d4e9b808a17e41e048eb878e48422eec53f0c7e0ca439743a391d62c3458a8b130ade14841d1813d1d362c649248b172506136c31188250bba0bba941c6d5162548fe2b78521092a0e8491f5249827a2c34589856f0a42492436686e109b6188c41282ef091e12545888b0f0d021634802804907814926508900d236718fc19487289d3704f4589856f0a423a6c8bdd24909b5434e1e085f508bd3a6e36b8b128df31c4c74d43a391d62c3458a83a30bbb126c4cc8a11056640321d1c3a3162a2c4c2b7852105de209431192d90df22c5a1d1c8eb161a2c54589856f0a42163c7f98823104a209c41791a90c461fd43d792d11332126c1d190d3162e46cc36a81db103e0fac1cf917b07422c3c340900516220f1c264859d23e61184054929d00ca0f7c2ee87150a0e1bdc9418b1aa3e7104c8f2c0d908d546ce5898b150a4215bc4758b0d1fe6209431188270fea4b444cc849b0746434c58b86d509ad434e29f90d323660e7c1d0917b161e1a048028b11078e0fa40328067080a18fc19492cb0a361cba802c4a32009434e29f861723660f7c8f290d309b5479636684d50e5205c465d51b38a7e1364869d0d314210e8e58a8b131fe62c641d18b17104a188c37cd1a114211776969817f0292143c8d984fe87d70c4c38e8619258a10121d1cb1511d62c34968899909362c4c7f9882f0f5e209c3fa88250c46208c884856f0a42163c47488ed0e2214fc8f9851f041e18fc50881db0b3a053c965806500ea01f48a58b1b0e6a0e8c1f584d725ce177437c8b0f23ca21828a5c6ff0e5d0e8e2ce849b1fe6209c3fa88232212163c39a83eb0e6a0e8c0a7853f0e22126c7f9882f0f5e208c88488250ade148447488ed0df22184069810525d21b348a552e9a1ea188c26d81970eb14b9e29f84d707ca1b341e284f9078e1cb458886ff0946105c23e8b1b0d224a22968cb131fe620943118a1125a2468458b52e58a423fea971c3df1a29147e28f8a10a5c3441c17752df810205e296ec73d25b71bfc3c352d1a01a020496852d9a1862c0296bc08103011b2e15d86caa5ab02b46cf52d38a0a14640bf52d1a3624b2a967c6390bad4b360a481a8a59714fc194817ea59317f483a52c78a7a14640a7840f0986076a962c31d160143de32080870a7a0ca43948ad30a2e43dc243840ea587146c0c052c1900e20a295fc14f03014af627d846aa577122c90852b98c7a103c20585170e6245a2907c39f081923ae58a8b130ade1484508900d11d62c5c90e87b491d7021c2b785210652190c3da88250c4623ac09e84db09b21b341cf920ea56f06f453852b58a9206a2475c8eb20454ace2969148a56314d425f85b4a55f0e7c3669114a55b1614819527d8a5e162c34084b5233a0eac93e52ab815a49fa954c39f086543ee1d0857721f61362566cacd09b54a9e02283bea4df49bc43a5209896a4822952c09501954a8e28d81bea4c312a493052a18fea0f92475c53b0a32146c20688eb0e594a7e2b2846086fb1c2c1be878ea53b0364082529b81aa06a294cc6430c720efa94bc7430edd4a561bd9290a5271cd481a52918e921e22947c7890f0e0d9c34881af08da4a3640387c2a5171d042b552898e6a1df2943c4fd0e314a1601f803908b94a0e39e837b0f11466e04a919aa503161c2d6527f8afe43143fd819b0a9210ca93ec45908ba106c93dc041018d49e68d086d5159949de2a3877ca4eb175c939c41d0d3a11f2938c6470bb6187c3358821107149be403846ca4db1cd437b877ca4d70d142b5526981aa0da40d78fff0efd43e687c84d6a4cf027c82352658dee1dfa931c6970f05478636691e088f3409423c8422a4c30f2423f525da32a1d043b9513987424942475c6cd24b9239e20d845a8f631bdc89c46fb878e11aa37cc73511d6239c1b391390f021bec37c86930c3a1ec441c525f807e0ef292ec39f09ad496e20c856a82af05740ab52598f8a06ba92bc5370b59495637b90bea4a7063c0e252518ade1b447f986258c4a135a927c7650ad549362ba87b5030e492e411903f0351492631188250f69491e3fe8812a48b15bc36a9228a487034c236524188de45643c0523f89b2188c91ec82505dd48ee0aa8022a4731bdc91bc7350efd48d60c781bca467468c3ac520f8a76190c907840ca46317e41df522f882e11f2379c5870b651bb637985bf0dd948b629b85b4a4571524235522985de189426d522782aa04ea912c65f0ee1488e39e878a800b001440d52218e161e2290fc5ef077d487641286232341485e90b8714a437160c29685aca433012c2fe81faa42f13e41f152158e7a1e1a909d1f70f0d484620a8468a41f145c396520d80920efa904c3ab2411482e2c285aca413190c20551fd8bde0eea8f7c7030e59) (ReplayFast.packedGroup 6 0xb247c65327849a175a42ec7e310b94c9625c85b2a6470f7c75a5321879212a4207531f8aea14a48e7531d810e0c740a99020a6374b1420353198d02401298bc6191a2d4c5618d870315a521be4378822a62716343408458a62314ec31e8406a61f0aec378530d8a6e431e18d90c6a44b1b34912530ba43a3fca984c043018d4c1e04f8022a60b17ac3b853038d9a050426d53018e6a4bfe1b48adaa5fb4a3423752fb8aa616b297bc099049d4bd62518480a58f1ae439452c5807e41d295bc39d0ad54ad68898ff2a2230da488852ab8ade0bba924c6a308f9491e81f8823107d482628d81c4a4031d1c3c351f58cb6029412751f1808607ea8e8c6f70e3118ee318863b0bad46e62f986ee9037206c3f783a4a36b1d241a551b181ae4ad423651498c861cba806c0d702092c6606b81a8962707dc00382088d4f1fc43e746a58d4e1a942eb4b0fa23244543b78145133317d41df48ed8742050442f43eb8f0e1e243488367133211ba1d1c3a30a720fac8a488ec961b061c0d54a1187aa1472476c3eb074614e458985b123aa161458c8a11161e40348d883650dae0d647de86ed0e6223b47d683a1161a190c7fc872ea3630e8c1f585391422475458c8b1306ca0d6487bc1411c792fe606b86fa962b135c923843a962315dc80a924709ad2c061d08d4094e30c4c97a499990121f1c0d648018dae05041ac8e3a87d70e8c0ea81cb133229c45088595030e0fac2c38b012436121c58a8b0f019a15fc0568bf910022c342568b1101ae0f1c20a846b100a43143fd85a1033e10dc39991d090030e8c0ea899914222c5458780ad0afe0334580921b090e0fac2c381cb14e2061c29c90af094e2c4406b8415100204f40cd8b1b8f6640fc8d48b17a57a06a2400c57f09ce34cc1cf83b3086607ec4008d650f7a0b840cf4b1596020e8c25c921a96030e8c1f585871422072c53881d5133214e458991d9161a44f42d68b0f019a12b405683a11622368406b83bd1a52001c90043eb87460fac2c18a11163216040e58a71030e16540ea89990a72486c89e915f090e12b458780cd161a2c44056841501ae0f1c5fc846b100a43143fd85a1033e1d4421b48ed865247d2474c3a11b4213a62fc83ba87d70fac58c84e9074628448068b13039629c40c388e916361cd47fd83a3039629c40ea899909e613c493448e9874628440e58a71030e14e437f872f0c8623a21f5cb170746284458c81cb14e2061c1f58b1291d32c3428fc5231ff513a61d18a11201a2c4c0e58a71030e0ca458b83eb8a4a3fea1d1c3a30a662c5447488ed09d247c42c5851f21ee2c5c29491b9161a28442ba83eb027a050c0a28b0123620604032808100ea2664011849b0f6a20bc3d791b52412215c0828185030e034c95b5209815202b4587868123d7106c23051b5962a28442ba88ed11d20e8c8f8851f21ee2c5c29484e90a662c048d88181010226643da88270fea20948dc8b0d09360fac09e839f25562c3c1da91ea96034b1428f43eba3722c3458a88ed11d20e8c8f8851f21ee2c5c294858b09d214cc88c86cd236a0fac8c28b00a36b0e8c8f88b15142215d447688e90a3e43dc58b8529236947c62748b1923e228428f9d2eb239f40643da51b98a3e13a404392c5237146d642d91130f6943ce36186eaa093054404444e9962a412450884e521e62c34274849b249113a61d1904909d228442728b150aea43cc58685270f6a20943fd90c5027a162c8da8b0f25ee0d4c3a182b3133202b442b8549239e10da8dac3a3209213a40a291b509c62c54508857521e62c3429387b5104646a4272858b09961a048028b11078e0acc4cc81db23e6167423080c70e863fba8dacb15142215d48798b0d0a4e1ed441290c5074613a40a2813d2092162c299911523ee4824243849b091e12544cc8b11161e071c20b8a7108be061c8da5209874614cc824858b222a0e7c58a8a110aea43cc58685270f6a2094274813d09ca482458792ab24930acc4cc5209a0920e8c274814521e614cc2c5911523ee23b44748a1109ca0ed415981db241218ac97752098b3a0e8c82484e9028a14cc2c59115076a07ec87991f7142205b40af816b09ca132c47488ed048e42ac97751f78d0219ec1df50f78b161b8c92450f389d205ac1d1813d209228442728b150aea190487b8b170a520acc3da899924fa20944178b0f0f5e126405692ab020e0e7c06c840b09522c42274cb15142215d482484e50746162c29991bf09ce446458b85f90a521ed441387f5258a13a487991eb961a0e7c50884e50746162c58a8065010201f44cc83bf09361a041f283c5078e2c44251841708be11fc8f4c095018d13a68248a1109ca021c8f48b1520920e8c8df8b170a52162c29991190d9a23a4476919d09d22c3c58d85710e7a47dc3da8787104e1bd440f8718a0932c5458c857324122c3429387b5104a43148f58b17142246c4824813d06b2468c4c350499632147c9048b0d162a149c2b987b5104e207c8f58b17258e284441787af0fea0e8c299817f00ca02044cc81db093616740c7904901a604140568b0f0b124bec1da84e6a5f72c5429383a30a66132c47488ed0b12139c1cf83e5078a0f1c28e8b110946105c23e856b0c1640aa963c6d307d547ae58a857324122c3429387b5104a43d428f83a30a660ca431f914b1636)))) (q (q (ReplayFast.packedGroup 6 0x31da646c2631919301e6108c23042230a2601c60f040d2f661078c031802087c10e8c07285e2f62629c05b04092f7e323866a97b72f6c111821d18a52f6e5ef821f17b550d601d8088a867015c104543180ae0812a17c057285b18241045341a682322a572c55b0a9e4d7a532cae506d22992a15c52716dd50a69aa80b2a84f165c2ce81daa84b1cd456d5423845e015ca10c60f0411507e2cc859d022a03caa0ec05303bd506e1f0861ea83303e407954178bfe187aa0ac0f90191504e6368299181d504632b94108337061c2ba819aa557148495554118c1e1aa2a07c42b15ed50363f287d4a817183c83754098b32167404f805b01ed501e29f872ea80b0b5c16d8f0ea80700cc1d29051016950060158fe6a7ff018402d847ea7fb19441389096a7f717949fb93f9a09619aa9c5c5ff0bc24e2c9fbc0311fcd4ea61fe905c9ef71fc43cd44bb8a72075425d4efb8d2e1e02777c3c7091e11aa718c53903ae05f2709ce131c623bec1678f7a9c5300e408693a89c27384c71482db1ddd384e16182c51c254fd67058e6705b63a7a9f9c5310b161b8c88a46a18d420f3c23e53f18b12105c251867d076a1162945c58d25154fbe20185ef007e0f02806c48d20194fb626d901d0f7d2c562918b14a7d7149c24782ee813b04d404e8022a747149c9d153d58a4e169a8aac87510ee201c889846909de0bba79cc53300f605140bd46398c721cb2768c03f0bde100c1df4cf984ea010c067412b823a04ac22d4ce784ee4f02325d1550e0a48141af8ce70ee24f5432585c10e7a1dd42c586ee99cf1cf4357878a99b7339c77e8ed1042e336a673ccf9042208746734cf999f2084c79c53e98b16163483a53d583ce0d7c0f48346a70f17d42fc8770a12712549c34f338132424c0644d6f80160322325cd6f0c9533ce6648e710426397a670ccf3044208546704cf39e66084c67953739ca639ac10a8e8e9adf1cf48aa835f0b7a1c143c591870d5e0aac6b74f5d9eba3ba46bd825f1ebd3d76786825904a63592786d3d51e21356e6ad8f0904aa363a6adc25904a6356a771cf591ae6097c76f4edb9a9a35de12f8e669adf4dcc3ba464b86be455439e878b0c96459a6abcd771db635bc12b8d569db7097476d4d779b263c3412a8f5c9abf357c12c825f1dc5357e6bb82531abd4f9e12e8fb08c97192c32b93990ee94f960a3817ea7c706d404e80eca7c3007400780cea7bf17dc0fb52298a4248a2581cb03141d4f763d7882ea7b707240df53d9815a042a9ebc4a10b594f566cb82551ebd4f4e0eb91d4a7a317ec0fa53cf83da1f8e36a87e2a79b34e41298d34a79702c405589ac9db7098c76d53c9808607ca970d2e1035103d62c586e701ea44529e3d0c503311f8e8d08141102e1f8c17450e385a2393285ecec304ba3a1a7a6c2c31ccd3bc685e871a9daf01f403a80229d2f438c3da4d7d9d2e0b0c72c4d6b847207ca6a9cd6b1aa6095c12a8d7c9aa73bc412e8d529ad73d3476b82631ad54f1600c8146a7873fbc20880c69c4b38949e18ef305be38329e1c2dd05b638aa712cf7d1c4a0b9c7754add8a4a2b729e0c5f703e94efe0208146834715fc05881a0833306642a281a2a77b181438753bb8a521ed29dcc58b0cf61b9c3b753b788da4ed62a082eea767190499053b18ae20bba9d7c0eb01d2008a9d6c0cd1a994eae02293a9812a03229d3c0470096139a9a8c3ab26a107063ba81c10ee54e961ad819ea74715cc17753a183d2079c1a3539f8d8a4e762f986eaa7371bac2fc84e6a73315542ab834ca72f130c9cac641081d4e4e00380c8a723107c011519d8a5e46729c7c52f081d1046020804509cd03860aa80e083831cf42d1921281c303840acc155038607040ac8410a68f010c9a3538d812a03c286ec74921b94e2e30f93898fca1f3a9c3c3a10ade405491ec7fb24794e162b28458a707063c0e053818a121464206537f896e102a9bec3d101ca11fa9bdc6d51d8d4de62e686eea6a302149a84acd8dee2b320aac18b02aa06fa9bbc56f22f54dd635383a4a44f062c91353738aae460c1a682bf0032093a9b8c58d0d1a1dd2912c5210af6126405682ef10ae20942a487fb0c4610dc91284daa6df187c035936d8f3220f29b5c09926d300e4064536789164d9620a846ca6c70afc1a553618016424293cc52524f14d7e3418774a6bb050471d4d8b86aa362a951c743069546e63b991b90ee948ee0ac923aa2431a5c6e3437586ea16c4283850922410dd62ab855506ea4a8c1ba8788a64b161499244c18a6a13042da535b8d061dc29acc3a11f9d4bf697e81b0962b15dc1d08b14a6af1bb476350ffa1fe136a9aac7cb0f414d4e332875aa6a31904261840aa69f011c9a6c5fb03f54d2e0249074a693150c3da510ba2160bba998c6070c0a1472994c56f09b54c162f69304a2534ca499891291f054cc616682d11e214ca679793291f794cae9959330a65f1b54566486f90de0bba995d32b059a4cba9a3c5f7051207ea9a2c0e703792b362b78acca6633aac9988e90a6871b542bb8acca683325c3a98c9ca67f0e8426c51afa35e42e299ec6d3225f1cd4897877ea6771c6485ed0bd05dd4ce63628fe8a66f0d2c32c8346a66b0024127533387422c42998c2c91cc94cbe1718e52a6574cac745532d895a16ca995c2d11cad09e613c905ea653) (ReplayFast.packedGroup 6 0x21c18e9022a5bf0c7496f55418da61b545e3553f895a486a90bc4d71026188c3fb8853242d54f632d8422aa77123480a5539a05615aa21cd1c1087154de246846aaa6354c421c4bf9892e10545fc509d8a5a4272a9ac4f9242154ce29a83c9094e1022844c39b2111453637b914caa4b1e9c083531b827a4b3a957c7412a491e7e25383c90a6a4c6ca5f479780ca52fa38ec79f0f2d0f8e40f87f50e3a4abc1f15041a082041a2d5c6a3095a4cb42d585acaa630e7c3669486aa5f12bc821552d8da21d62384c7090f1d54ae1b49238aa531b9c88c55278dce19ec3bb55258eea1dcc36f8676aa47201c40955218d465372a8fc5c32a3b1754375551b9f220b8478155198b82174c37555178abe1212a8ad0ab0415544e2e485d30e1e52e2a88d4330301543e0a9830eaa1b0154076550b98be30741678c74a593012c96455098c32019c68b5507808e07e2a82c04729d5540e102820700be42aaa80c52d213a48c4967443b870e3aba21ac4350a8210ea90fc3fb243d46062929180a9ff16f42e686eaa443035c235437386e64882a7ec5bd29f7173437454e98bf609f462b42ff84de53a217ec2ff05fa1472281c5030ad5531e36294c6a9f31054245869722aa1e0aa7bc69701b24d92a7ac3cd081d53ce29793b2a9e3154c97854ef8d9a48a2a76c48b276153ae2fb81faa9d3026406554e784960d32a72c0ed00aa4c82a71c66506ae1d5aa70c5fb03f1537e2138872a67b1bdc99e54dd89621202a6dc5f30dd1536639e8774a9af1664a6ac3c92105534e1b79008a9a30c5438c54cf8a5215c436a8624a99b07b478846738ce6175a231c50708c5532e06a8106a99319940578436a953015c0444427a1ea188c2be85250da2135c21394a88c4b12541d0862505dd531e2fd86ea884f109c3aa53798b7a4de2a62c54b0359530e899817aa983001c00480eca97f14d42539100a97b105406b81a9251a11aa976c75b0a864bb2a5dd03f221206b42a592649bbf1bdc5ab4dd78da61b545c94dcf9bbe373c1298dd6a9730e6c266851ca40714cc0a19202a96f16f42e28644a96b053409d529d8a0e4a727e0d3c103ea17ec3b74d099a123f041108f14a96707a40f2830ca35b14148d654b19f4638dc26a8f98a91b0f340314ee38106523477154af881e10242f79074a95b015401c8088a95714f40bd817d010e0caaa54c4c90aee1682a53c8b3116a008a87cc8a51146008a038d0f907c501be037800100e11c5e38b84f10e3952963c194a3a2b24d92461c15301020c740c048c19182230c01148d991b2236c01154a182a201dc0bd549f8e161c1415f548f895e16bc282850908fe159c0de533f8aee4cfa9fdc26327f52b362948acca39715fc8e551398a4e44e2922c529248943ee29190faa45315bc914540585be5012928c52124a14bae2ba92eaa7b7166ca4750798bf241e29ebc58527ad4f4e0a793da99f3026467c4d6b807a35aa425c59b109507be0ee81ee906300cc4185131829e44c2967c52d259d0dd629c93d283a307441ba549d8b0e495a857c52f215d38c618c81531c61526e2928ffaa9270504a495391890612041e89390a933075c9595131839244c23a3c7090e0a1d1c887878aa107132c8414469891e0f1c23444798ad6028423c43098dee0c2485c4ffb9ff6152c81a5497831e16743a1858d0ad552560e3814f030206348b754938ade14848f95491882a3bbaa47c4cd073614fc37f851ca91b17242e094670c89522e289856aa1ff1b5c87f548990e643d485c54878a5a160c88a548581622242a41c3270dfe501aa40c3990ba6170429986eb222951fe7128e350586385aa3ec23903ed51ee2b48774a8cf130ca33547985923382771c399073614f42064d5b9ab63b8aa3bc4fd035551d6007801d018e033ca39c4bd262551c60f58d5704c2357a19fc33f0ad551be3de81a0a8db1d0c3ba546b8b3613341cd8c198e163062a34c4a3262524e61cc813d0a66139a499c9390916125449949399272123c498531387320e74989546787320e6c041853d081151962589460a8c70e641ce858d0d021182a30c39d07364922988c39907364c42a2fc23b1919517629884e6a8b714fc266839b0e0630660a9851c982f0c9c8864c15982a306416a8c16a8b307ec15181f8a8af24441d08918a8ab250449b83a1129d45d62549174a59f160c273507989c60f023afc62f259d1d5e3ab85430ebd29d629c9078933b16642ce899d14ea03644bb499d81be03544ce54538b32165c2ce8a7901be2ccaa28c18715b5513e0c39424a20f169488381aca4c71f1c43c9262878701142fa83c298b327045be849716e12c4e30482270be22c4a5fbcbf704be3162a1bd43717f951361068246a8972e7c34b8b889903037c34b8c0a986b30b461a8261184131a60f481e7069d09e604c827898cb31a46328257190131a6129826118d1512632e85d698c7318c62f821317c5511e2e2824ea7bf010c9ef54458246076a646c5f118af010c0fb4bf597ea3132621c05702612fd628885130a2a140c6468bec97d7310c5f5825717e9310e12a826318d12fa65f48c4304ba315aa21cc6d04aa2ff2a20c11701e550fe179837ea87b1824103543b8022093aa1cc60905e6081aa1bc25f18bd424e1318c9698ef14ac8494bdd8be208fc01e81f697b72f6c6238bdd0442)) (q (ReplayFast.packedGroup 6 0x1cf4299858b07ae18644708267a4262c3a0d8c7f50a660f8c53883e881cb03945a880e516e2571c5be8ddf09e6020c29e815302f604f498e8aef14622e6c37b8187055a0e8c058835503da0da40d187b30f7240fc88487df03621e0c14c82669bbf03945b880830a7a054c0bd813d22e60c4c51895c717362df40c386f7055a0e8c1aa836903461ecc3db9109103e1e0c38d86970c2e4c845c340e5ab8e45ec38880e51bbe020c26182b30a7a0cac8db81810a3252bc02484089bbf039429e80830a52054c8b9817b062604f46ef8b8316f61bdc9974ddf81ca15c4041853d02a605ec09e9173062614a4a468acd945e28dc36a8acc81cb03945a580e51bbe020c901853d0a521e342b88a210f6a1d0c4128827218a207cac786cd21221c6474982c505824baaac7c58b22321dcc09e95c881cb14f4294815301ca28aca7cc5750f6a209486292de81cb15c4041853d02a605ec09e852901ca52363da8825218a3b8e0cd80b12b150396261878d0b16563498e87111dc6054c8b980832406132c29e8a37114e1bdc3a18369268628b42cc958f109e0394a4653438ae253e28bdcb77268645ec5a453438dee2dac294878d00f60204aa993430dee2dac2b885290b1614cc51487b5104a209c3a190c5103e1c6436691152232549e1df813d2a4e57261a992eaa2f72dacae68b6f0daa15c429495c9062605e409e917aab931b54ae48accab9b054c37b8b6b0ae214a43c6858b0a663ce4461817b1452554c09e87b5104a209c3a190c5103e4bac38c83530d9a549c1df9114ab9746345a555c78566571a9a1cb6f268657260a08a28ab8f1c448c68ae106560c5474f52c38a0e4b0aae2c71b0e2a0b6416f819cab8746345a455c186aa0e8aadfcfef019d56f639e93b90e8d56ee88c84ed0a5e41723a3c7470f1156e62fa9074ab6f095c73e55b586c23ab2ad9c047028d56c60249078ab5f13442b555ad89ce48c488c52bb878e4f5441191a92575471e4118827207e207c8e381aaab57186475f55a9808e07caad3c2911d0d56866678e67042639daac7c02320fe3fbc2b580a10261563629e8145009945162c39144aacf1b7c365551d83fe5232a68d38720e91e3e39e91988f1b557c3c6878f17262e649858a348fef1fdc414478f8f1e1314821478f8f1a2e645aa878d146a15d429487b5104e207c41290c5104640fc0c3853302a6230c579831525be2dd430c871b09fa1bdc0d481ab17420d9c3c752df8aea061c041817b027a06741aa958a8f1b1c443c686d109a64d5a966d18d169d1e369668b4f259a1e3425d8b8f145e14a4ab18825218a53445b78827103e375c1ac956f25d64b7c57654d1904a431429e94d1055a04f4ac752cd8f1a12eca8e8b512a3a4b34510951d8f1a12f438885330976054c4618f392b4e1604a8e958d0a561b4cab38aef06b20c5418495a0aacf1e3429988c32b4e1c4425e81531e725474ac6852b0da61604ab18825104e43d440f918d2aae186457a83592171555e38b87150dee555aa8ed11726fe559c2f6951cab1b569c29988c30f1a12ec5b895530a524634ac655a782a63ce429988c30f1a12f438885892902132c25d8a31114e28042b986d32ace28a4ab7885b22264fac5168599082e4fc4350902b0ad656269be907eaacf14cc2c484cb233a0eac04195670286102428890891fde106cac455a586d206b2ac7d58f25d51e36aaf878cab470c5442855a1a31a2e6a3c6c78d0e221bb46eb8ec6a5bf04f496f559fa31a2882ac8d20300454b36294956310462094413903f218a207c1598581030e1c44195959f010645cc9669590ab3f1b4c570956f16911e363c683591d5a56761568364ab1b21445bb54d1904a4314411903f0b02061c041959102f64b3606992cc8f1b28c451585292ac6208c41391a9103e14cc29486d31442230c50094d12b1a13e437a83790f1a1a4435192bb1459566e40487c7035156662c0835b0cca56148c5875a8f1f1d24385878f0d46037c5c5559786d22ddaacac4c3081d564626195910261564e36684eaab2302a4156819f2b1f0d6c1d1558d8dee28da954c4152551562e15683a2aadf0c54ab74ad1a4722b448c050ff8af243faac4c4b70756116aac3c0550045217e05683a110bd27364f289cd0742275a869d0d308b556162bf80b1033d410682081acab0712f422e5581a0a619aaabfc5c1004555f61da84ecaabf14e4aaf557b8b0a12e42d7557981ae55de0798dc8aa470e84a9188eaaaeb1044064404d876644cc20893a7009916ae2d586a3095a154c2aa847d0a2e1e1a976c7b90f7a1ff443692ec91d7122447555738a52558a8c0c579230155c6835845caadf186438b537f8756020c9bf556d827a01940bd556b8a1615aaab4c3ab081508f611e9070a5434a8441355658dda15942aa90f3076a5592ab3c5650aaa445c1d590f32acb17cc22c55638ae61ed299dc52926754a1e2799286a143139c8509118aac3037ca48531b873e4c6a58dc0d7082a2c6c0cf520f878a483aaafc4c50b694dee376937aaabb1bb43698ec6aab70cac8b955598d46552aaabc31515e9554e18a8ae6aa47548caa955558742554aa9bc4152a6d554e292857709ad554604393b2aa9f1c348ff554da26605faaa5c70b06f21e32aa4c5f50775485e2959216aa8f054c18e817eaa8b01940bc554382a6) (q (ReplayFast.packedGroup 6 0x1514177478f882a1e3606b8b1687cf1f0c81f880710464eda1a4c417094649220d8c41710950486258924881cb1e3407284bb0b1a06c4429806501020d24490891d15de186418a812107ce05840b78a310f1e404420d885887cf12ec57783150c3228c41f3878f971e1b548d091710e2d0f9e25d8aef0c321634299911b09ce1b341cf83e7078e2e1c20b88588243020425d8aef062a186448e892100ca030c05e8121021a28c41d1916f06aa07b43f18b8f0a66050c88d84e70d9a0e7c22183e7078a0f1c6ef434990a602043c78cf3069201ec0d883d70f1a03942c684bd0d02216422e856527de41ac1e085f90eee0d841d18acd0c322bb49858a00959b14ac51091631cbe098c75d478f8692214c040807b03621e340728cf31c2604f429583d70b1a12ec25e868110b211742b290790f1e1ddc1a98acd1dc715d48f94acd94020c545664e1399e60d2442981b107ae1e34072815300f612f43408859262611742b3841b0782170c8b782b902750d264298081036214ac3c680e50b1a1c441a4832b1dc6384c0b08f9a9c2703943c6858d036214ac429834901021c441958ee30a6601ec0be911b09ce0534a709091073212f442c84170836384a771d157027a0584771515780f6020406181f3021a048405e853302fa446c2738519029a42441cc844308fe384e8b78913091e384a1a4c853010206c4295878d01ca054c1a4813d02de3b8c7cdc3d70e2212f434088592626117420b841b20220ed42e588e11226191430c8315091e3e6a771c0a9017a29c445488a720210d263c680e50362214c040853300ca16348c2911b09ce0c4c366834919e621662c6915686930e7c295841706920f9c30c8a0115d615d424792a127d50f9e295871710b20f9a1a4c419082e15641cc84cb078a0f1c489834899e7214c04081b10a56039405480c31dc6458c1d1485381ca12ec67981b122f62e3c36a88532ade0acc577485381ca12ec5c788530c464684518517b81ca12ec6798b5101ca12ec679891d124214cc3c68681097a06c42c68153118605ec577813d22f6054c79c9203099604c422f845d0ab2106c20c802300ba0d228bdca310a5602a406183a3231a0d545cd86f707c64f1c4295163830e15d43da8f45904a431478ec355033d33ce159878d01ca12f4989868103620f5c2c6871119e60cac0bc813d1e3a117422f804920f2157c2ac85650ace105c20d91969e3b14ac0548a71144133ce3c680e50d0212f40d8852b0b1a33cc0c385750f6a208c413903f2352207c78e813108be034c209841703523bbc27e83e315d53c766798575036214ac3da8825218a061c07280a9018657040cf4cf38f1a039425e93130d0206c41eb858d034a3b8c098845d08be41ac2af8559082e106c20c80f7000e005402e805b06920f042f78a010c3233ca688cd111e3a084c7a2434982a614cc1da851d0e0e0d22771c78d01ca12f498981b10b1a030c05e80c1114e28041d181f303da1d0c7718a2d0b32105c9be802320fe56ba771c48f1cb9377e23f8b8694e315d48e7819a836306c40728711097a377c53882b30a7a020c19591b722e614640a68409075e051a6efc1b101ca12ec0a98a71010614f498e917302f60c4c09e82ad0746463456683551bbe2bbc9e78b8e9bbf14f429494f8959b2b345184a7181ca12ec5b881b116de4c2c51441b18a66039438884bd036229c404183ab081214649a8955a94e32d240d8c53302a6230c0d8831322e6554a0d8c0e50f1a163425e868102a63ce48c681b10dee14cc25d8a710c2e4dfc5b88529145215d43da8825104e1d0c862881f22c6377a538c0e50f1a163425e868102a63ce429984bb14e2020c88b83ab24061b3420484590e2e106c4299089218a247496f88a694e303943c6858d097a1a040a98f39231a06c437b84bb16e214a45388a28836314cc4958b7701060eac901840908b2106c84440e58f1a06c48bd81b101ca1e348a28a31171e05048d08187102e1ef477151418a1e05448a040e5836203943c6914516a103963c681b101ca45ee8a28b7c84cf0f3c28e40e584ce1e342c5853302a63ce407283d72b5a04f429588c3036245145778a311736061c37b83e310a64314771d58b1d2f0d540d14a7586a60d840d183a284cf1e3429980e507ae06c453a870b28d6247439e85330b16099a072c78d228a03920d8c1b11d2e2dec9858a2a9d2f167c07281b10a5212542b894cf05de209c40f8e97172a1bdc1f182b315d93a5ea6792cc87c718648dd41b183620f8c5a54ddf8b16445488c804923ee04f4ae4877687c71e342cf80e5036214a42b8849505de162c1598827103e2094862853307ae0f8c3669115223241ac024813d077e16fc7f48a2125d60d4c99543e3aade2b820d8c5330f1a167c072852911860f8c0d88b8315d228ac37b8619062a29c62ba8e968e370c5450041b18ae214a42cf80e50f1a162c0a9853311860f8c0d886f7092a0bbc41290c51e721c6c189831502fa280409e8ee28e3714a41778827103e2094862858b07ae1c6c99d86190d9a280488a91190e86549a0d8c5290ae212541778827103e20948628a3715ea061c30c95c509f206c21f1c58b0a66054c26585290b361c2ca35851d078a0f8c0d8890f15d228ac18a81870aea1ed48e383672b7906c629484950ae20bbc0d8882687c7) (ReplayFast.packedGroup 6 0x133c2af85612891592eb258e011d560b7c74a564bac9637fc16c8e08ac970b5c1728e9cac9317bc1e0564788560f741d2502787f60eea284c5390b691276233849c80bf142417b805e9f03049c066484f85ee213a787c27b03e93bce0488e2b8c920922105c68508b9017e813820b00be1472713cb7109222e1a706c011001202226afce0d1abe389c17182c91c5538367068ef31e1e0b4c7764ef385960b947794e0d9c1a38441668e169c4f357c71382d11c75357e17382e1059e3e026abcd571abe099412d8d50ac8b4eac7148408a4031a8c8b39200ac8707548bc56418a7a42240118077081158fe02a938cac7b075c8bc478fa35240fc0c3878ea91f12bca47563b82a2071c07181bcac73020c29e85890756467425b958d0812050c84480bd11cd41260be904902f158deb1b82db059e3dfab1bce37058638b2b1ace0b059e3a4ab19d6332c6a38641658ef4ac6b0b841648e2cac673c4471e82cf1f0558c668383df1f5958be2f6871f0dd558b6009801901e151bea378816ac5710c49fd56298ade15c42ba8a44a6bb1b5c9ae524b830e492c2d256278d06401ab12c57f0b022ee2778c5291de1588e2ba819b2c43431441285a4a5c3061c294857525c14936294924ca20f061c883561f893202bcb0ed60327bb4f7408350cba1964272b0dc37b031e4a44804851b24ce0712037c5df07be01bc7bd83a4ac3305bcad0409d8a7e0c9c0c0817d00aa00ec04e557f83c655fc0fc5617807a58562f881f8a98713442658146a49f1db492753b98a660514a6151478b164ee48a3876eac27014401380fb00d5506e2ed86012835584624994aca41346840a088170f7a06627c8c00901e111e623c9208809b14bc0264f7d9f223bcc7c082d51ef93e46b088f0f05863e42b08c2c105923c0aae0c1e32b825162aebd1a92212575a9cdc5330b124e6c88d54b58e021bf42eb90c92969583e35192dca7e344248d4869727e21df2326c6510c9a0d32b06c47d09020f44076560ba08e004410456098a7e1caaa2ec6f128ba1baab03ce0f05a63c0a72dce651bee135472d5605a1562842b01c571093216928e1c415091a036423691c3233d58067268fa305b63cbaaffc4cb099e1bc2afec1cb2bf7053c91a55d788de11b427c92768f0f1bfc819922d0aaa1ad43c3548f81ce523c0e785530aae11fc28c81bca2b30c648b947858f06456423845a78926455c41195d70b4d06be0d781ad09f613f42a4854b08e245643c255f9892657441f387e390461f8aafbc7490f0d38d61798e34a03f178c218901eabeb009c2ed84312be70f7c1d254eb84ee53aa71ac229040938be7178e3505c6383aaf8c14106aa34b2af7c58b0dc64492af6c4c5245957ae3289096abd3074c46155e78392054c18c902100fe2192af2c5750f69453e066914eabc723e4aefc1530e06577aaf0c63d23a5577e19094b2ab3712d431e86810d7d1f8e0d781ad09e61f8a8abd1a9207e455a1f3c7c307ce201c277846e8b4f16942d385412b3552b62b985a4a457124c910d22b10464882876c6e50a6243b2a47c1cf291d4ca61af90eea5431484994419183224a828f9c52123e51b2e38386caa67f148c99f54a1821a52b29f6c53d29414f0e2bd93eca573132c9e14b0f8b162c3a80fc033203d43c629d92b891db148c47647f389121fca438d3a121e107860f08870abbb15cc41f4f9b8a4e126c06b8f9aabb7106432e55d98dc6445aa62c5312989573636286f0a9f3208c27bc36909ed531637190c6a51b03cc6f74e13882e1d0c6348681094653e48bd87770bf2384a27bd03f298a13da910c0d7092657342d385450a8213bc0d6928d2441566e279959aa98b0354a6255d78a8a1692acdc0d72b3611b2591d5630a4e2c8a7cdc3c71f355756319872caba74fbc01f83c10bf21cb2ae8c4932455573e24d93d4ab9b124c2d2922b1045572634284b508bd571e1e584069bbf037c6ef501b8926035c293883f078e208c7cd91a92035444681f91090f021e0c2a5947689ef442481f836909ee4442ae2c7010e5d320e41185a497ef2fdc64155c1801e175aad7c62d0e5d563e1c88f04aafb4d34abe81faab170ae4185556b8e661d62aa9c3692aa5556e26884cf057d554e39a8efb24b221dc27991132ac5496677d887701be4962a9cc63d081554d639a952786d23beaa7cc74d0d3a5232a67c017003a0e6c076847ea96b18cc394522ba35240fc06b81af035a13ec915548d8b32105c251956b245d4fc624595348e1f182c38753cf8c6a18a42eb52b7899a4ada9e3c6a323754ede4dc93b589262db29becee91e5609746b2532f8936123c4de52f58ae642e296fc681096a1162966c4cf0ddd4a8615c94b4a247448c0445249882e1202909c68d0eed47ce2b784d6a39f105c251845ea38f128c566839b245d46ee20b92f4959b132c2cc841709461a8456651918b3246428d8c49301ae2c5e8d4903f0a96151c58b43b7876e139a8cbcf931f42096c7aa517b8b32105c25186a1200a19f4338885293bf037c4ef51719f661d4c7ea51638fd620e28abc0d7236213ec2375143882e127c97850798daa55527cdc7c3207e201c41193b508d5384e2cc86a110a5377e3c387890d220d9c1f381ad0a8a152417792c108d933ce249857105de208c81f91a90f1d2b369f8953890a7175c81591428fc7))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc3819063069d5ba61b283830e5e0d443819090adc31da4a7f868e89d70944b7096e92dce13ac4eac9d5015602bc52444eb8a625414275904d00964a6411b8728add35b84b7496ef13a95bc675d83df1d655bbe85e85f7137e4b1ab76c53322295b8637c96e12dd3040485e86bb1d711be612896e90df15bae74082591d4d1be60238feb0be217dc0f982370df15ba6023825104ba3a147f585f103e63a0411b96e8adc30944b7090bcadd31c4c73d46f99d821be475d56e7adce3a0c12c8ea8adcf099412e8e7cadc35b8411b823b2dcb3b1cb71cebf0e263a7ab70d04d09d614bc35c86bb1d6a3afc75c83df085a27224eac9d5016225c2b6fc5cd0d1d5b7626a86b7015602bc52256db84a20332b62c0812d895b660ea80e4adaf413427556d5879245d4a6b92730762449ab69c1cf21c15b46b26817ead9f072c95956cd8a6a129c97d92f08d4f1a9c0f756cb86c64d7ab64c1db029e494ab63d23b0a395b1629f96c4886b02bc332843488df0f1c248846ea4831a5c92054c9882a5322b2cd65925555b161948180a23f104c777486f8dfe447a2a0c529091e150477791a9100e208c43a82ef0a8649922a0c5290dee151c2a0886e88d31bdc23456c38f5e041a897c5250da21bdc89752778b020d6c9a94469a7d61a5c41191a9221249dc23456c181564f729bbc6d126ed5afe37f9290a3830764959475ba3821d6aa98c7b90f7a1ff4436875b0eae151ca98526b868649aa806c0ad0f1e1e9c80656bd80220322b5dc5850942116ab5cc6432d295ade2bf80ad2a755ad639a93f0ad67162c2b552ef8a72161c2d686e327e646fc0a296892c121ca4380921f0bde112497756b18d2e3b12b57c1d522055ab60c7814f038e06fab55c14f038e48d2b54c58d0d1a593ab53c0d92bad5a960ea8508ad470f5c1d084971a864b6475856a18626214287dc7292c12185c87d53338a561b44999407d80fa05fab4fc0d52b494f769ee85a49637061c056848d16355a763c787b2a74b02ac9d2528782924a1c189817c8cab1954211569b8bde1c9ab4cc53b23f15a5e0a6910cad2b14ec207545d8bf6541c1a393990d8a41aca2e56938bf6541aaf9d49f21b93b3e0f481e5060d37b62ef95f29a23063c3a4837b069907ae0f58ecf043634420f5c1eb04423442658cded19620f7c6f356919e8e0a7c6f74709840e300c384568f8b120eac22c568d9f763d7cb45c2931e815a26959816d21395a1e38183210a7e474c39585ed2b991b26aad8fe90d9215aa87dd29d258604f403290faad0b005400d80f0ad0707a40f38350ad03054c187818102fa50d602b9434acff053c0de567d814203c2b3dd67b158e1b5c55d567b8da61b5455e40698fe21e6c0345051a0a202e2b3cc3df280530662cd8c1880b3054402c503ba07659c636a86b6acd3375c5ce86d7172145060a69140a247400c0a98321221a00ec38185390b2e57b481985dd21fa1544891565d824604440de46058a62162c302551ba16e2b5aa73cf931e2208447a047458d661d12a44c0cd0b1a3fbaa20d5031e8138be7de87131f6d2136717884d2a353bae1718eea9ef30b347be4eed9ef20b1c16e8eec9ef33bdc1688f78a5fb08ec89a464b86d63fa21b7c36f0c9549be011907f29cd452634e92f0a11f0f1c24880d725f92b5e2bd8ad6901f071c4074f0f839614224f2c53f065245224f1c1bb288127868b1862082cf05d40b3851c93a300aca0e908f1fcd26fe11b8f0e936309ec6b5484f909e540a4cfc5e504c64fda4c8c69701b249bc3be4981a352442490884f90ef925b618d870306151adeb2e86b713c626fc4c8835306be27944b687350da616043ac886322624424a95898093231adc4f194892ce21adc4f189bf0b0e16344b689e113a214a48988981030e579441290c513620c544c882a3133e0d54ac249b1937e44c44c089b106d259a2b38c9bf2ce2449435b87430eea17cc37786c50d8226c41b583192cef054c18556718d6e278ca44c9e50dda1b4c7de835912d94c06a44952a93cf0da43d846b7937e59c486f89e72262260435b89e112da15d40c3930113c959d686190032ce700ec0a3530f8e060dac1938153061614fc86391d30bda4c3ab38c9b10e0626fc193836b02a60c3c89889810a7e437c4f3835f218e474c370823106d23e5c7d282d505ae3c54a838e3eacdf16ec30486f10e591d761b583928d6f26fc0eb89bf0d6e0c6c4d846b7937e25b429b85b10b0a274488189e506b2437c4f387350eba0d7435b899eacdb1bf47f449db86b656123aed13d13a225b44df85b50556267c06686bb01620d6c3328d928d6f033433280b11a8e267c4b685370b6216144e880b10cca16d42438581095a1adc4ed8729082a1b3421b91c10eb959ae1b39264a42b02740e145a38b461abc90a5669937e0dac18c8f96a40b0dec90247b18a521ec227ac7c10f86168440384f508e1599e70c816b19bd5976b2e89e6accb072c4075663a4b6175ab30c0610411597e37f9294a1a31bfcafb4745a1a21d1496d565da31a26c284dc3292135596e11a90a6acb3575c41146058ee61ca439586050e8140860a880772041595e7dc8f112cab095c7af56538b0e5946341964f8e860d843ba467d8cfa175ab26d1332b5954062c191332a01206e2f58728817f02fc0628022872b0e5440d5449899a) (ReplayFast.packedGroup 6 0x37b60168dec9cd3074c96b4dfb8102076a3c5c51b0e7a586c0c7837b101e494c3c583510d4658b4a4f4d498352208c69fc4f305dd1fce1d087f29a770bcc6014d3780920ef2666c1d52bd92b362c48acc99974fcc371858b270e4972664c5ed0dd2171c3224cc7a7824f443b84cc3885e4fea65fc187211d2c6e2bf8b1a8383162c39e81c0996b12fc90d4caf8dba443a590cb21091e475a590cb2109162c72621c69723851e56b0680f28b6f17bc95343a78e260f8411185b683bf332c73383a70bb23ad2036c60100a6506c41b87d103bd00a6014806c874f0e9c12e8ccb04a237ec3ca8c431cce08dc97e90711a8901a6028802d0bc60f74b2380ff00d1310e6658e67188601943ca8dfb074e09741288c9f1a8a3a64021934d1d7a32bc7f585bf20e2089c65a82c71d1d32d67f4832d2586543a657c25100864d3475e8e9905be381264fc25125f9310e3ca8dfb074e097412895b71362327ca2f8cc88f2b37ec1cf83a704ba332c1288c4307ae0f7c1ed8cb50f2a32bc11b907103e600f464f4caf9a6a32f41c58caf281932d665a8d35197a32bc02080c723d238346de8291197d32d69a780471362327c6638caf019a031c22680192dda051a3cacc4307be37ec66587951bee26c465a47959996399c62183df1bf6197c3ca8ccd13620b7c6614ccd93623332657c11f024e331a621ccaf1bf60e9cadb839f04ba197c1288c4320e239fc22e8d3f070612f415b4c4384ba09448388e7f1a7e0e0c15b8c431a6e18041488d1d022a327c10d8e68988739fc69f8d3b1a3a0a646a4860f0d6a310c1044d3b8c2e0e7c629811502360bcc64f840b1a8639ec69d4e7f851e0a5c14a8d371a92502c68e4e7b8446503a73ac11f019932be1d3825d1996094473a8025005a32fc6578d35197a047c8f482911b7932be65f825d04720a446574e759cfe18041d3825d199609447428e7b046e089c7368d3700864d3473a82df058e47c46fc8e6b0b7e04dc7f481470a664bca73dcccb074e097473f8e7b0c0232fc028820f0bc6094469a936d074a591c2128f811cb939ee733860104a2089c69b8e7b1b7d39fea3e8e7f041e178c1d3825d04a256dc11390a51a6e36fc3108043012a044441c80cb0fd63aeaadbcccb1ccd51f610785e3074e09746658251052251f441c883d0fd61e641d28425197e014403580f92b6e089c0668d34ab6f033469b547d841e178c12886211cce429611b82271cda34dc3898043269a39d265fce85197e089c65e4e85845e08e47274e7f841e0e9c12e8ccb052239a465782391ccd32be1288cbd193e32bc73dc043051539a67348e79a8fa20da734c5e30c3d37ee1d3825b1d5917661289218874f332c7288251074e486473f43a78cbe332c72895b71bf6083c11b823b1d02176c1138e690c0233041ef839f1cf609443ca8e85214a1c4c02385d90c4234e441c87eb074d37ee6658e5104a237ec97e8e809bf7332c72882512b5256dc6608ccb1ca209448268e7f1bf64f2469c95f50fd21f440f9800b27a207d474285bf214a0b4c73c82bf05da39a402986010436077a852cdfb05be39ea1d3c02d07be0e9c6f684d3084a051c00c90a4adcf0944b6ec03d03e556de6658e512a8b09446b5540d84820ada85ec011018d3aee21283a4851702541454ccb84ae3a1a3cac25127a217ec9a691f1041e0094025803d217a332c97e8227281a5bc475d8e730c02014c036879528fb1f44a0e540d84ba39fc7408e6907be57d4029936d8fe21e6c03650bd841e09446a38d41193e4bf411385e31a8a34dc1ef860100a601b4760c79b0fca187a73ed6e71a7a34e412d8d469cdf3944730825b1cad381e26a8eb48df31be413095b68df33a0c1298ea889d71be427582511c0e35ac665cccb04ba3302703c4eb04a217dc66789e1807a51f24dfc03f133113ae27586f99d0e095473345e78bce394412f8e7c8bcf096412a8e5689d7094427592c913c21c4437c8259137e5b9c75185f71c0e011c9a781f71d56083c113823b0bce39bca0696ea9c0f26fcb73806504a25ba24dfc6f913c213ac96482510bb2381c2fb89bf1d824bf43944ec18bee1da43478eb38b9a1bc2703c25d0e224b2401382511d66381c97e93d11d765bc410782270bbe39cc30080530c424db40364e0784ba381c9648eb32dba3b022ecc2510bb11be627592c904a242f42ecd34f1fd617642fb86f8a17b551485e8251046e0e2c15b50bd84a25b9cb7a84eb259239fc85e8e850bce5b9c2fb89e10e220944aa2804703ee083c113823b1cd23a04a06c60107be503285ed6e700ca0944b7949e180ca094485e96ef13c23a14b79d34f2dd35bd40bc49e1adde094427590bd2dd239f49648e7f0bee5bcc73d82372a0e37ec0cb84d513c22912b79d0bd2dde1ae4740871313a95ba62fb80652dd15bbe12890bd0bee13ac964806504b25bbcb798ea32dd33facb7456f5846e4f02b79c251217a17dc2758feb2de55036a0e940d0c415bce70582590bee0194b6e8eab2dd326fc0bc49e1815e1ada37cc25125fa009c02386f903e6083c11389e104ba3aec75996f11ce618040298621107220f43f58799074a02bc03549e19d063a0473f8e692bea0f7c30089e089d713acb7490bd2ddf17ec12896e11d0e096475656e98bf6094429886e303f607d497e800b274e08dc2aa85572dd2)) (q (ReplayFast.packedGroup 6 0x48c4ad80df1b91256e00e85cf049e22fc0ef895a9b8b22c42e785c9038e597c35490e12d6224224adce831ce60a440888dc49133226415a892491af131490d489991625c0c89088d712a2226445c8d490d222414aa5869712b535262ba81870926035c1f391571a91448644c970311ae005c00e80ef2242075c49251219162035c2e785c92e0a256c3549120ae0b14e4266839b18322412b81c9052e03007400b96ff81e227fab7ec6d103ae3b1ab7dc6d112995be624588aeadef105449f5173838e053c8b956f59e5636c412a8f72ade7035c6fa56f184ae31b2105c4bd0186082aa40c589290147962448415078e4792b2cc4b50d0a5a3aa2bd2cf269e521a869c3992436515c6cf44b38732003c1ce801d0b0a44f425984b90a5a434c22c8685018d581e06c81089c4b03c40e246258a42189260acc151c4a0b1c1689606abcf123cb2c54718d2e22c26abd4711aad3bae7be95e71dd63bb2af3cf7d05b23bb2ae0c2db1d1123661cc800f0042007400b88d127e623624a3d5c1116e16042bd8946ab8315ccae05463a8ea518a59dc1c7167557062ba856f128952e60a793daa8ff003c010801d002e43e2991c4bf26214c4e29b913c9683130c988494ba6463afa4a4c399129e4fcc4ae4947873225549f9894c928b0e640078021003a005ca5393f31175250e2c388cc922b1c0cb2148cd8e86233247fc5310e0652e2477c4b92625239687089ff038e03c2458c8b1122923362ce818f256d22c65a0894711fe252446685870b162514458930b128523365a0894711fe25241b7894b0dee0e648988375119a251429488b10aea4c2c0c395e5128620944138533218a207c88a84e70d9a04f438c819d062a0d5447282a311dd23fe5a0894711625704412862311fe46844a148ffab82209487a88b128fe25142b98b41128e13341cd86d306b242e447f85331832252aae0c8b11682251ca3f883512894dde2949376a8ff1d3c5a08e6f11fe3c0e0078021028e38c2737c58329013056712947f058a0b3c7814b41968223fc737831b2bce250c2e785d30b9217041af95c11829590e2cb8537297130564588141182a516a5a0d5e7001e2d02b0bc23f2c2d39be47f95e7128625242e085d30de24c344a285211ff622c237cc6f91cdd588e3819622abcf14c447f87032c4623341cc93f312925264af352ff830e4bfab11c59d02b652e2433c5230dae219aaf3c9450ae6437c4a588b1289f0da4a2751e383b63532825c5610ab614726b6c52723c519a632385e50cd2412ca004d559aaa35b412b8d84a8f7155ca3d55cf84f64f429c9c58b226e44541cc85d6a56b162c88a4125824a033233fc0b101562762339c67f0ce5471629b8726a2f717ecae6510584d6278280cc0330171403604a939327193e460a380071f213fde02a8e0d01e1332e3fe8432968b2d145a3c39927e52d162988cca968300840a34b3b829e5b12597c58d23212c96299818d21c2063c7fb963b22fd2c2695a887691d721d440388ea960353bc58043af881e102c1d7908894fb1aeca364a1d8b0e590a4d2cfff2d3d23de04e8375074523d6a4e83210e061af4a03483fa04a1aa21f4c53703871c0c31f831f0e5d027658483a3165e29f40a7900d16820fa42b796f1134a23dc47a81c92bce0dc488281c3143a2c9404e883f243a2d1259ac70705760c2a597c3e9201a2d045a38ff287d35bc44d2900d16825ba453e9019165e1264b01882307d22cd43c78a1c87d340345a096f1134a40645979603104a431424c857116760fa4592853309962c240a991f90dea1c0c5a2917b143a472c3df82e505ae4cea8bdd6e914fa061c50e5019add229f459d83e9164a28748068b41233a050c0a2813d0b120eac47b88f522f64064b11517bade226948068b4111ee23d424384932c822cd40c9917aa2b7456cb015019815212d447396409d7702b4b01901903310fa6b7889a5201a2d04ae78b0907d210145a38a7d201a2d04b7889a5105e1ebc24d8ebb00ca27fc06981089d770c740a78533030207241d143e9968e29f40a7900d16825bc44d288270fea207c24d85270a66132c03391c507d23aec27c8b090e060f8c5a251c58c2e18645a291d316113aee1f491c5078a3aec59a4b4796125bc44d28823231a2d1ab78c2b507455bbe18c92f2add344c41d1500da01a0e8ab4ec3651b2d59262c28539097216b2806c1d72abe14e480651538926575a5a3c4f7168d403650e89a50b6216148a98b2e9d1b1234806499ba562266a6becd7d1d1958163fc8436933714e428484c5133555ee2c284a10b65266e4cd8a132af6454c58e55b7895a16d20e7c1cf2bd954460c3969d0f7d4b1629b915f097e18f456985830e52145c96254ef9a6e497c0bc54838b0a58f2a3ec4af2d49503e9d3934ca58b101cb4a85f92589503628b86fd24e941ce839960480e3148c1d08489078e01c28a7c0f9229d4c660eb922d290658f42aa86b125b54b5e90d909d290e012425c921ea4bb061c97590b70355475e0609648a2b740648e550a58dfa58220c1c18306a1423e11a942e9ff3163498c4fe58aaa1972738ce71043e393a7cdc1532a211f8e06b8f9b2ba21f8a7c0c7010c4e1cba75ec51b1ff2021c39890229d77166428e4e8f9d12456c74a4e85893653ba73fc0951fc91d761af875c9cf7162c29886e32275) (q (ReplayFast.packedGroup 6 0x24642c5893891bb1d3c458858711de4764b2988f728ea237486784c51152244448680b10912434a46ec1cd034a22c400e801701de23741ba88a891bb594ca3a874f11ee23bc46d88dd01ae34a2472c7a7233d23761ba888c91b702aca4248cb8a724a02450c529030e5794411903f1b891f8e06c8de084171aec2da41cd8416167407b8711029e1f8c0e685391006544a0e6c20b11420734450820b038e007400b96ff12051f8e3f1820a9143082c89888a091930c4c8ef48c18d2e575a448c49309162242450c20b0fc6228407b859d0e22007400b814f0a662394a8948ab9156524445748bf8b162332450c8b101ee1f8c450892d0ba61c442e086e90b9e172448c89290da21aa434b8fe2914303dc29488b1073a1334a4b89111152246490e94ec91335b249c1487f80ca04123f1c37b031e007400b814f101e3892105c021001e005c00e88c10416235407b88b1231a23743f188db0e6a261c45047e38fc60e644508835104a188c43f91a12dda234243fc58b234223423f1c7e30e22174c2e086ef0b16231c450874306be4ca4b658775119622fca3a86bb091602c46d347e38e225462259c69724d9082e463887f0416234407b87110e9e39ba105c20b0b0a433c259420b81ee22c446587e31132082c4644899aa461b4443fc37511b51f8e34894d31289082e0eb92b081ef082c3f1889901ee003c00e85970042005ca2d88c08fc7226407b88b10fc621fc49686ff2d7e57dcb2183670d224c8c0a48ccd1152243465f888c90ff1f8c07b88991162437c45e818712124c4c991894110fe24dc1e394bd11fa227a484c149122a24223f1c7e31266075c07b4933803a24cc00b820b01de1dec45886971162252406f8dc69293173c2e486a8926703dc44c87e311fb0764af6487f890e075c91647e3913203dc2cb81ada8b623ea095c187035903de09580f712b21f8c1bc89028fc704ac44c80f72d7e256207bc12b041623543bd88991162173c00e85c9002e240ca2d80f70d523202105c12b0fc6226410589028fc7072c3f1889910fe14dcb119033001e00742c280c928fe454447e487f8a6e588c44247e39132073c0e3812b039b4384481412b913221fc2ce812b28b6301a095c12b0fc621fc49988b1091615c434b894926860d9c0e680d31303575c64141cd93fe4e0c0e688fa9293122c2b884f109f20bbc9609210926724cc4884947904627fc06995d69267073487088fc9263020c81148d989160f9a43fc7e3025622644588b41126621fc46c893121a2251634b88dc926322c444c812b0fc62d04499887f21a22d044a28527126253b441191a92ac124c61f3894091b324c44a3852725760f9c46c4947968243444a2c3e7126d24c65a0893090ff2d0449988b10d2221fc498c8cb2576232243fcb4110fe24c429389331162173c2e488d90ef61aa246cc9410dfe1d246ef487f968224cc45885cf0b9221fc86f86a890ff1a4495d8b4112191f8e095889911621f8c43f88d901b2251434888b10926251c37f929106ce57e446588db26ca4b04b0849478d2222c424985a71196236c46e873511c52516249894511b643441f3895c928b25144a390d111b9251e2b9849321a22504496922112124c5449b85272036069c679494589260f9c39a849311961a5c471c571082a45544c0877d104613c417748d9802e007407787e30b3e22c41cc839b11c6131c29d863d081a019406c874f0926251446588d90ae2148445082ef015a20bc3d78104928b0e649f9874f0926251c4a28e8d1279251e955882f0f5e0422471c39909264c4447180d71bce370c1cc93f30b3e076c86f83e728a9238e3a78399001e007446588d911920e8406492d5114121fe44c812b11c60e649f987e32cbe21fc45884930736251c4a48941117a4aac412882f0ff61ebcb5b94550a7618f4206806527b1251e44c88e302560e649f996290fc622c424985a5104651c4b5348e3913204ac43f9701120d227691280ad06a6066243fc8b10fc6597cb8088fd1212124c2b985a52d6a208a3f1c88d2262224444688b10916437c44f887f07cf037c34b836907ce06ba105c59d28b504ae44c820b02561f8c44e932911191f8e00b812b003a1f8c077887f0b3e22c406f9553113e318c6e447e382561674a2d888488df228489888a8841722c444c812b0b3e238c5ff8c6308de251c0ed8dbf064e124c2e48017041624dc3f1901b06ce05244848703061e17741044dbf88de22c434b85a688df167c09588e317fe318c458846f11b9318e86f81da88df082c46485270926036434b846f2352208c955956311b12ffe00b812b003a238c07788b1001e008406c8bff28b6318c0a488c111620364249859f001e008400e8017128e492c87c4c639162238c06c80170256007407785c917fe516c1068dbf0b9e4f6c3548dc709261a5c14e88dd0fc6082c49b4c07a9722422471d1310a7e588c47d420b896a4c42095c20b02a60c8429f87030b9204ac1b581d32dde57a4a19830e8257082c29f945b0642153c1cc839d0256230c097812308b504ae00785c90b82005c10481f911c6153c1cc839d180e04ac6314dc581be56924adc3692221082e1059473120d082e4ad820b1162554c484495b9b8a003c010801d002e2302105c7491b8a22c41cc801d0b92005c8c692db041a03dc10586af2b06) (ReplayFast.packedGroup 6 0x1b4c59c4e3b8082530a4f1c76913c5319e26584d12ce5315601c84cd09a20254ac34c4198ce315412d8c4098cf09841298c668a071404281449d81fe10ac24e498d87ba10b44c686411391370e82e96932229278e2f995fe81db005c00e80ec802b278c00a81bb022e0e2425681da8f2f148c8b5447b8f2e040a00ac0150376045c4f183890b56076a17ec55308f9005623d81bb07120dfc00a89e30b32045c8e9815303b6232c90d853927ae16b42a88dc302fe38ec1e4879f05fa101c2fc85fd182938ee02a94c1011208e4376880b065a30526b1cd631b423f1c2178fca9b870e2408b81bb03b6486c77594c1028d11de2cc850b08ee15aa6bfcf9d1f660b647ec4d639ac63f542168db09ac710ac2188da688f706ec1c4811708f6076a685c09f01d9213624b8d0a88f7486c0dd838906fe0bd408b895d002a278c2cc91d302ea0c7446585ad056e1bb42a885530d96059c350805d08f603b435f801b0ce500561c489e3022e06ec35e86b3002a48bc282913d03b5202e426880b280a384416e8e3a9a632dd41d08b92802b06ec08b89e307121af435986b91c4239246bf8d63056e5304b0a8eeb03b6051c29c96cd0b5a0ef42a986a12c1a005404a809f0c660a3419696691a6135fe0dd811707121af4710895d213e17b46e186ed0e4a1bc42ea86c50e8a35fc1bf4e49a436076a720ceb71dda3df2710c8cb03b535fe0a9830c9ac718fc31586370dda00564ae8d7f01da583400a841d1ac535fe00d809f014240ac32e8d63a402175c365837e9a63358c69882cf1f0a3d3c7c48df51afd34c66988e211c8237d47244d639dce3c647948df51ac53bae009801901d93ade7bc8eea90172134a0282d505b2385a1a0c00927890cfe1a0833e893b384c1ee904f10161272759c3db12693ac60c791b493bf03544ef44e9877613a4b4d4e738ae614a4885926c9cdf02c46d04e698da25552689c3df1a25017e28d805e80df00b40374c638b1a318a49ac037126922c62be88b080e315dc0384e258a5a5402709c5e32c8d18962b886249beb09740f043a98bd20ea26f3c6ff2389377e20e9148846708cca1c4dc38d8258ba6dfc5752c492d062c3932c92bb0e745a0494f8e9625720aec15d129d349e13e945e85130a249ef4cf3814a54f265fc58921d9320ea3080ee990351940774c77a8d203ba101cecf040529d61af8a7498c751a47094c378b12471a587c533161d301e2c4957c87c714ac1f141e18c9207825ffc58d25bd2d06a6780ee810b02149cb495d8e0e559a4a7c0792a3925362c3935e875300dc1d449498e021824a034945893258724a0c0ad0afa431487a91cb0332152c09e90ca927f061c9d240e1829e3ce40704939807247a2365c74b0d9524de9e896d6926b17a49ba81ee92673f6c79582211a310f0e02283c308aa4e3c4cc49158bca3f9a484c031085e03f405b49079dfa086c7654903859e0b4c79743b78b120eda480ccfb04263c12477c5bd1d6523768718e1882b3079c004801d013e056246dceb708623ac246cc5e5280122c624694c880ff14f403f817a9143369c7ea82631e41227e16795c0912315d4883488581024b2a43ec4311f59215e0ea955e839b0c9c29f81c9257d03de290903481df215c43e892910fa23ec45881cd10fa03bc8c69553125903be43e8921116203dc0e6885710fa069438885d3003a170400b8e6f0dd25b6407789291232223436896f290fb073443e885701ee22c444888851142227a45dc31902a614cc73448a183a6061c4508835104640fc45d8dc512b922ee0c381d311421c44a8c8835104a43141cc930b130e0d6439a91a31176253a450c7112a3216444aa89590b020d6439a949b0da6253485c8c372902218cb7b854c913f03dc38888572a322214448887d039a0694458801d002e03bc44f8955112e035c3698df4913f20d441188a112ba227c8d88986917714cc84a488591760734458918d29a61a442d382b5110922ee448918d120522be1b4925891575bec4aa48918ba6215c2e080f70e22224473786e891230e64a438f0312020e64a4388571e06241cb7e80f690fb22a407b885710fa22dc3888e6f1e06229243ec0f70a5222c443e88af29da208c8d481cd1122037c455489190ae22c40e6853d1176003c010801d002e43e4a359553117921f642b88a901ee1c44a4082b501ee215c45d8017003a008400794a70da2174c38885c10dd207340d288b101de5bcc43e4857839a22c446e8857115222dc994836f117a5be41f3485791ba073407b88b110ae0ad4a398921122214a420a848b29da208c8d480df257a4b8242bc1cd030e215c46e80f71162224447796a9074522460e6818701ee22c41b7932911b214a42ba889105de208c46d8cf32ba20da44a048dba65222441b783e7113d2366007801d265203241b78017039a069407788dd1162173c2e4893f112e256406b80ad0d521a5c693485791ba07340d280f71162007400b825110ae03bc46c946311b6242449f889701ae12343c795249213236c0c385290aea22447a282ee91df2484488888d0a5233ca46cc8d911524ca445748d990ae0944007801d084a032c43e80d7015e34a242bc85711de22a41b788b711b222f2477d473115d215ea398857056a244242bd46710ae122c244893490af02c415a8187124224342948c7710ae)))) (q (q (ReplayFast.packedGroup 6 0xdac4b693292d0d2d765b08b5d22622a125aecb6329a61a443518b5d1a920ad435b4b61a2622a149948575030e0da456d873516c12eb67568ba387123e925bdc8252bc92d668c68abe9653208c27b86b695f315d4a274aa7817a4732522d61b1a2124ee0558198898302ac78e44af96f613045d984af175e291449d8bb50e6a2d641b5962925fe2a9c0c793d290cb35fc7d98f9d05aa0b5c79096931c891306522835f056a1adc1558b29019a02ac1aa8d9688f31d2423c44af895e2a9c4328b58895f06945bd81d7095e1adc26084ad2af22eb2260cb7b03ae1422257cb7b095e2ed4b1e855506e62d62257ca45095e2ec45bd81d70a7248f45d98b59118643b457c8ba30a56568a257cb7b03ae48f45d9922d2632130424384af176a2e8ca898baca47b0dd45bd4479831e16741bd929508f240228fdc08323f524f620e8480927746345ac4865927a24ec5bd81cb0a725bbc432803b1c61483eac59674a02b54dc80a84ef24794056a9b920f20293646a8e8d911e1609946ae4d9184c2098c6c8551d9b523c8c12f8fb499c708546715513878e1cd4a80c36901be4902a67c33b29930ce4a5eccf30ad5370e9d38dc329c256eaa5cc5390396053c0bd46a78b0a464202ec05d0a1615ac23b967c87531a9c1d453d5892a4f52a5acd071e2208847db54a79b2e3ee412e8f5e9ea7056c0de4effa1223e1276cc1c7294d355676c8f531aaa095477f54a7829e039c91a52b781de166495b5491a81e4efaa43c53309961044adf4f139e263dfc77a82dd1f193e8e76382e71c153c4e7898f0505a23e8aa42c67b0d024fcc893804922d226626facec31a9a3a1c6fa8eb4a6df014c300936ea8ef14142838614a8eb1d0c1a75461873a5182a39c5530aae029aa38c557069d51be1cd839d08fa03ba313c5c70c4e1bbaa35c6570d5151a623e926723ea11faa32d33503ed518e39f85d6964f1c9432247978aee1e5a39fc58b0e7e1b7c3b94b219fae0a4c7a34b1f96422ccc5938495163d51861cd93df01dd517e1af946ca8ab0da45e454398aca1a843a0540f8032002c067540589965aca9efc4b108fd4f6e006801f028d40760a091a1203a3a5a9ebc53f1f024324a5a9608a78b004c0038146a74b05042bd946f23414e5e2999382a71f105c35053838b164864a0792b489db162c276422b807a08ac0f95115a81e44529bac68101994d864ce8c0e9f0b58dc7c28e18a18f1b34863535fa66219129a1c0ab08094cb600c800b018d47c6b0091f105ba0b7c70c51f19c6e0b9c782512d8bf647c274cc0ab24113a5617683469ce33a547388e6c9d2b3a5474c82111cbd3a5610a82191ca93a3e85594329d17063c1a64709ad223f5a14dc70906d60e0c14d82a31c023a2c89693612c9535be00c8d6e9d17380432593390b7e541c7324e019d1e3804745932d05aa0b6472996931d21380616182c705820b147558e572d263802747ce951d123a3c16582cd1bfe5a4c74e532d9d123a2c16b8dfca25b592ca70912ca6475a4cb0b8728a25b44b474a8e5705b63802896d12d1caa0b846ff512d85aa0b5c6fb4e65a25a399417182d91ca9399674e82d51cc9484e3a1858d24252bfe43587bb033129b6536836915fd3bae535836915f91c2614d835d072510ee36b8ec6853710ec1c3838b05520a8c18c8ead226229943a487091cee0a3c14d8e871b9209ac7758e672be60b2474952aba7a6155c8bb52158392053c90a9206a3d716248f547478e921d1a8fdc53d23f53e46b168f90a39302ac8e44ed786463b5c0bc489d89324aac0a08825218a2272988c17f02f2053c0ed4d3f8f4e1eac81f88291a7e06a2970d3a703e54b7e839830c9ec3360477a82551ea13c4e16182c71e5d3b7612791f5032615aa6cdc18715b935c609a81469ab3366c6b88edd04ba35626b8c26304ae35c26cdcd9b1e2609547b04ed99aaa09741318ed888f3143423c52d58b1654a28b0c53b0dfe45823afc50d204a449a192c3250ebe1ca2919c58124654afea43920d21394af6256922ca577407499f4eb186f63ac292cc5e300660e92925c09f01e148962f082211fcd48862c6845ea43b04449c65211abfe1c9a8f0c53107813a0e0ef8d471d06095473051df8b1246428e3c5310a3947163ba858d0191236e46d8d42a36b15d4b1081988eb715242a5875b086d467e8f480072719030e061845e9f0b3c141628ef499cb3e14672516b84020c3a8acc15320e60c42890d1211c81455eb3490cea2ab036477751518a624542640c39b01de320407686a30909454688586e50e4d45261478e76a24305b46af50d38636434c8634f899f120c42885c5ef0bda4452883c00b011143b60e9815322b1438e14f8f40a1a717b439750cf8dda3ef27c2cf851e79432e8b7817aa12b1cb40bf9617101540d629990a0a04f053c0e581be8c731b9431c50238b021ccc2aa90c521ea06748f08758a037011cb0a4fe382ea05b48504f3f85220a6479f4f89863a213a7c2c2211d993df6a3b92369ef30b6416b885498c3318462e821317c104660dd811903b53d3e2f790269e8b560405d4f298abe132c2a892c920b60fec22f4f1985da300a114c2291a753c0e265850b0a0256e4aa4803f081d3bf63ec8e2a9ddb458c30f4ee78996142c280840d081e112c9644eb7807e56e2724c5e1042a180430f4b398dae) (q (ReplayFast.packedGroup 6 0x5fc0c8807b00e60474089916f20fe092ca3980a7083656b2ac5c0ef096251ba319c5310dca18cc39348ff81de166447f55878a621b94aea5523828a05fa37dc4890df54b4e041863d25a6548a21cc6650162566493b85490871497635190d0876f05141db4b7ba5d6497486284f316f53fdeb678ff6aafb58b47fe50cda18a43d486691ca916b063c2ce88b4a2b7580c75d915b1fe2209409e854b073e43d4ac987589fe302b4b01915b104a15243fd8ff0aaf31ad47d955698d464b6aab3ced10e5922d638188b4aac342acaafc4cb197e16248159662aa8312a4b6a5367896a550292dc701224e40ac92d52c189164b049b35023a04615aa18fc703063e42ca475c69711d63bea4f3c14f038e06342ce818f0e863b64b1d856b13ce108aaaed5df28b60c8480852c1a5821692aaac2911ebd55461488f40a0c3486483055418c7a55a20ffc1ff26b554f605688ecaa530a9c1b252e98b224ba2a92c53d2aa12ec61f49687176137ee6fd954697630c8429f8f8102a61c0c5d851698c7a45a428b95238106130cb4a551d865e0ccc185551ba6b60c3a75ec0ad29192ed628b863f176a3af2a89c0b113a553e61b082b6a977098c69e4ff7829e072c8bb8557037a3c3c25692b1039e3e44a5c92d11fed528e34b95e6a7b3125c03393d8a92b148c949548da57606629a2c281056d4b7e31e853b22e910fe21f80cc916b22d44ff418b8642053c2ce853f038e525496f818b268951560a58004a89f1c0cb3b4bcf8e06054c5e75439a6b60c329f2c64313ca0ca475e53dd82b606fa9e9d51b2d3d1286250922ea6b714748559660a48f050492352df829e14fc3818321218659d48b984d1026e4b7a907c32102a61c0c9075319a35e136a980ca6910a94bfe381815306425a1c185528f86c24d6a923c6d72465488e3518ace90bf148c42f51c987422a8a59bcb372445471602a924aa1db0dec8045017a52a0dec28d92529c630dec0c783509b1712348764c81807238340644bc7a8f631a25e2d4b508092d860b88eac96bf1d2496d86ff0d66501a5acc013029a284259ec39d19012cde35180ee957f405cab14ab180824712534c6cd179529662b181bc94af0f849b743eb882a037c1f584fb251d29562908ffa94a71d3cb2988f6944b1a5c24694a324d9038e071806293fb0dec44c48cf91662d3a45ac05d0a3922ce46788b3226227f2459c8cf116622d452b8a53064e4f5c337945f0a9e154454f8a2494a7233c52b836f14b20dd452982b50d6e2d842578571167a295232ec41d0cb9295e4678a25119e295c9878a552aba233c9878a55231a296452b836914d12a160e9955e94d3233c0eb87b114a523460eb8392919f2d7c8988b5906be29a41938743119e23449eb866f0eea153c2a88a85153f0c9c29f8f8102a60dac38182b10a3a59841874a69966e2d6415a86b722620dbc5af8abb106a20bc3d78b61095e12640568abf05620aac53480cd14ee310c6d391c9156212a454f4b5996be44c45ac930f15092d665af9131150a44c45af8b59166d2d7e5b084af166e0ad435b8499015a15fc06a93dc966f2f141ba8b5f178a0dd45b084af056a1adc056913115720dbc1af836b055651540668d8b166d2f165e281d70a1212b42628bc722622a145b084af0d6e02b489880f301aa347415580cc978f075c28484c5256214e471896ef0562212601d884901112f165af930f178e2f1291ec15103014856a2d9214a42753e4b0151d79e3a1ada8e6c3cb0d51454e00396bca1db02b42bf84150f1e58124a2c0ad128942562b285670695276e87a90c513b6152c93b501f81ae0f1c24883ea9793128c7fc938728712d865b0932503ae2d86212846d14a64ca45e38b6117892f1e5e3954116be0d642c09131157246349808bc89e3b061c6bf4b6196c22d7a6bfd69f1ffe54aa6a4c30d211e474a5e7c53f06421cb40bf908f061d2f2e19087032c112ec61868bb1002608225aed5df18ee2d724f3c5d1004511b6257846d13ce28ba5d7c1c721c12d76190870315a64f5c5d791d293cf44c499489fd14ae28945b0918d14aa279c52c4b3da9f24eea594d2472d3d11b62578b2916ba11b233ec6710cf911b65a78bcf17962a4487089ff038e034c35b8575172214a43da882521ea208c8d48b932cd22cf44c392f50a8e2e54aa586910d462e14249846c979746343a1858d0aea2a445c88b95031e43844ff85290dee071c06987b50d6e208c4129109218a2f2c3be854b09820e8c1b08c6322a62e125e7c3210e06054c548837723ce0c3c15c8bb18a7e3e042ee8bb0979b0d84909478b8f164a525e5c6910d2e52345c24bb5896a021cb5c4bb38fb2407a5aecb2916ba12ba5b1c53f218a43d45b14baf88322eca5aecb4f16ba2e448c68835104640fc0c38b9506d213dc88894bb1b8a1adc34880d3170a12f49244b5d969e46345d78b4f06421c0caef891916ba0d8456991d327ae177420c82b717671a042c684bd10b2475c22c4bb1841250cc00393e4975f2d3c8c690ef16bb2e5457c8b92967b0d645c94b29895e2ebc5ae8b29167a44c45accabd1576261c39a8b58967b4ca42574b29975e2d745949329056a1adc2ba918d179a2f3c41a8825218a24fc1558b3c96530dac9948af9179620d4594836903a63aba5d7cb6116b92d8e0ce90b9027a1b3484a4b6182a6) (ReplayFast.packedGroup 6 0x2e229d9c4f70f654d2e5c896d90d6d4c8e46b8bd713854c868e58ad7095d379626585390b2e160c7fb90d906ce05b481a909d0d82379290acb7316d61b4c85091caa3cf436429596a0a1b70cc419a830aa1b316047fb86d306ce1284468886b027a436a869cba121b20c8486950d98a722e845cf96d9138e526c5ca921b157344f42568b8316362e32428cab916ae214487393130a6e4364958863d02e24c848c5cb4b16332c6c5a6485186260cac42b89a90a722d540c38b530da6214425084f30a56218c5a4903f010e2c649d98b4c95732ae498992c521b2439e66689a8a1b32d540c38b4b16922c6c28f8b4d2a7e2d3a86acb532db226a2869c18726264b146668b8316ee271c58d8b8d0a3e12b490d8b94a19b1b5c56b90a1a31612826ebd14103012f5e1b48ff695732d5c5a983691fee2d52558d0e116a129fe81595d494f33e4c383c3911d5919de18781cd07e7132cab041cd8e0e0aec8f3404d809a294c53c8ab114fe0c9c29f8363190e322c0e688d311aa2a1c0a98703298a474c5e590d30a3a436455c86db0e82050433b93711c7a3ee455487311f5a0e842158aa107e63eca0e6cc8b190e0c9c29f81c921aa0dc40e682a30536540c99194e6956329e40268a5307462d4408e8b8f02820d843a1868321de3ee43b88e3d16fa1b841a0934b1f5a0e84215843116e23ecc6cb84c3156129e60268a5317ae44c41558a7897df162c3a196ca97af013452983a315262e5c5eb8b8f16a22ebc4e09209015a5aa45be4bd7831e1d0c0a7859d1242132c299858b16a227fc5d78377129e017428e870d2c0129de34b848d01b252923c2c6970f09013602683a314ee29fe8988a7894ef013404e83a303ae52644cd913114fe525453b4941a9320e8a468c53302a640d488c87070d8a0c2a3d6c31524f11ea637b92788d4f1b5c36a8bd68ce71b5c250c581217101366eb84a100990dc618c83711d9e167490a404d8556054c5cc8a93173616745d7837713fe063c4e080d3009a2e5c29f870306420c3c18582bb25fe1c0c5cc858112422474265851d26b642ac1e2831f2abe1b343728b7d0bae40ac86688052a6e19cc32e8b86809b27fc0698baf1382063c2c08921123a1b4ca4d90b9171e218c435819122121eb493684b30d222e1c61b80eb01d22df401180ad028a041c243849716e253c402644a189420dac18c835d11a112864018a9909422a541908803152e4c4c66683e917624b14546897b14ce250454587a927b112864018a970b02231446381530a72165c38886d31fee42e4431886b22121eec3d6881524da12cc8d0869105422a3c5489007095a132c2c1897b09422a3405681990206041c09e8065092e4b3c8508bef1515128626583b7159a12842b486a697df1c1c5f791009baf439c6eb9637a2622a1a873cdd716a13fde369858121cd375eb178dd715023fdc5a94dd79bae58be1ae935783ae3ab26ebc7111502072c9598dd726ad45ae386916aac534134ac156278d2212c49c84dfb863a14cc6fd9184ac4b076c74f56238246047c0bd559581065652b10c3612c4d039e07780e728c13fd67fa9590a0c34f440f9853320c1564679c9590aa2702aca89561d819a162495c561ba3b6050c84451599d6255f4a4f511b8b12446c8c8939b0e0e4562b0ac6a32afa42424d2c9a524c958462bd857f095d583e25688caac0b12e4465560186c2593c9d08676abf303346cb55f38a4a1b4498c55e9aa8641caaf3c67d08b152e609e806529714d5e0e59356a5534aa496754c98e86365c6b287691b62095ca648d7aabab4c9c1a640e1838e0382471c48b11c55446246951093a3084c4e85391a8de4e4234ec0bd0d392f1e3a18bc68c4f16ec31355d18bb62f7a24ec02d0939434e38190d2926f56a449b490984c6242202fc50f00bd506e10d941a8f1f12343c74e318e9238c2912c02b2449496621892589273043449c52c5a6264b12709c02d1c2538d602d8e34945f22cc51743b78a660eda6efc4a91bbd570696e869b0d3e583c07790c89f370c647cd514f884a453aa98c57d2a6156fe26996a2ab7b171cb3746058dc61812976c57d25d95036380940ca28314548a040d19c760342484c08d121156ee2f996e083d701940f5533389124cca938c5ff24e124fe2c0893eaaeb0264aba52758e1a49d2ad1c6c52069564e7f79574a4eb145c3839274aa5f4864a2b548581aa2ad606c8ab4a2b3132c8ce90350d8a45620c8c14303211a9e35383d120fd51ce34092d7896a4b4e887968ea0af489c641469d897a415a32ec69d049a1972133c5990e1a099a6f2c2bb1bc924c649896d09303124c34b8980a5831a5c960510f883646741d584b502865902865c18f0e920decb4188bf2b793e261e28f888df7105437d4f898d2211c2641c14f038e063486545a38b461aec6414de582a63e24185462d8dc618b2319c6ff0c661b7488749df81e6277c6f251c38e921ad496d5147a5ae5a24394513f8d22470a887d10f21a144de81581830bad442e83f955ea00f0754a97482b9056430a657d3f30dc60e64316c531232a162c89b91bf290a1d0c8a3411d8a62162c371870306421cb488595df27e60e648df894f06c22f34803920d0c5a19da03dc6ff21a201ec8b04113a18a43d43ac92eb0d9a44fa03dc633195d01ce0a988ff0642577c29890c325a6))) (q (ReplayFast.packedGroup 6 0x22c454e42af83ae4aac9588aa2824b01cc02682af09720494989949d095a23d48c590e6824b12e426e81250b0e583c8bc86c3030e4c8456e94a48d874d2c25782a996362e12092c2512a5e4acc90d88d7024a1304154451fa766067a26ed605097309441b2851f097112ee09b93be897309441b284b901f25b6425d81d5173a2dfc95980b12cd21bb49a58d9529224d7225cc25106ca1374128836522ae14e4905858522f209441b2952f076e12e478880ab1b2e113c0638fb901325952302d0a1127d12e60c389c3138a379486a42af809a0abc25c860522065abc0e5897b152205048ec931315163af4546451f999a147a302cccd04a20d9428fc2512626137606684c11b2d12e625c8b472206072c46244b984a20d9425c90eb04a207544bd80ab262657e225cc583039640ca157c04d00e612e415791890396075454a897b1d322a4225cc2af04a20d94b3486ed09723aaa260c0ab016226ea25cc1cb152a2a5ca4d8a90855f4acc12881cb03aa25ec05582af2c0a094429c938312f602ac2cb87432c3a0aa2157ca950b060d9454b85810e6a3fdc369875906ce21ac3dd8199033e04f40c28bd7206a4274361834a855314b43a180f50996161c2cb91d92a7e532495f4073809a094403982a91736130426e851f2bde12e41af82af15fa331ca6644b9973622cc0a0825113da02ac70584b91a99147e5cd832712b2255c026825103a60d7c4f680ab1b2e0334996851f11664efc87b451f997e181226ecb9b17aa137445989a1030e457492384f30f824a6a26ecb9b056a132c26e8bd517361304193853f12b2255c026825113da02ac4e78bbb197e16241db8f811a9a30fc063902b1fdd13765ea858117361304193853f030e01340e989ed127e1edc40889cf177626dc45981410dae147c26e8ba9073e2b4c31e84b52109273e49f87bd10da02ac4ac895716361994a718bc125da1b3424384970e561ca45d48635281926de5ea804d1736074c4f6893f0f7a21b4055858109820c9c29f8cbf076e09440fd838f1e22322c6cb8f932c3a0b74ab544c1809a13044db8b9b056a27b499488fe936f01345cd81d313da2f4c2608251030e2b7445985330b1602ac1af8c8b1b2e1d0c95c44c197a62e6c0268bd50982268615a89ec89831b4c2c0895912ae2e6c0c384c115ba1edc3de88b3103e21b4a7187571776197c3538ba92ade0ac457e46a7876e4b5a154c2a903ae1a9c95688ff03ae0dd4916848721d622cc95688fd21fa27c433f89d9139e1b5c3328b1491ff094407c80ab27591a9e1ba94990dda22cc0eb81410d4e23fc1ba88b30d4e2a145d88319136d23fe12880f9015638246a584b9a65a4efa154c18712560aa44d084b9168e5274b578b95090e271c2bd819f0f721eaca6544b993420aa40c38ba10b0212e45ca81410dae06843de886d29c623fa25ccba10b0612e481949a1815602c44e384bb170512e60ea89c7015624fc25c88ffa6262e0a25cc6652a610aa65cf82a9173e5b6429c89c71572232a154c1872db2271c56e8b950b0602ac29c892d1256165c1288ba106ca1604369893f0f7a21b43ac875729c61ccc32f8b832c3a0edc25c91cf1b1e4b4c5c6849116ed01ce0268073158a44c45cd42a38392053c8b6407380e60dd4154858105465264459814103ae44c4a41922d155e121c058866525da21463ad81a2854701cc1ba82a9054622cc0a0853922622b2429290ff0a96407489e8aae855344c456542a3a93201ce54c880316ad0136026885100e60a8c1548b4311fe0dac29f89a12186483c09e95ef013a2cac86384a0965716040c390e49343054c381832706d60c2c15d830f11e2061c0e989a12d3e13dc3e387b310f22b5c8e588b3165657bc0ff809d2a6a2cca47fc85105522c120ffc59902a614fc38184cb11fe0edc13381ff22150aa61558072854701cc428804d05462d0c15a8b0506320dac59f818713422b7445982a906be3892154cb3f013a1b4c25090d910d616243dd91cb16550a8e03982a311662144026818716ca2f4c15493d313d12d96039804d0546366c45942a380e601344288b6506d6434c1514b6986d2061c7fb89eb2d3e13dc3e387b310f2472c9328bb92346162409e88d096cb2fbc1518b6916c92f5e2998bd696d30da47fb8b6685472da418c8bd306ba4c8c1518afca6470c547c94bd7ab464462415c4f7138101ce42883a3055a01341d18073034a076cada40739736061c5cc8073033b43345c7407397322f5c5cb8b9b16a216045e586cd094221ac3dd81871056061c0d281db033a04f40394bd797ae2e6a428ca5310a14c860ea8add13854bbe2659592968f2d1c977521580ae39c2869c35d1c4b0da47d24851809a38944284d49864e054c38196ef2d0e3522712d4991166075c0c3962f013a147c4cd4bb183ae4ac49928a85139e53bc9ac89d890a321448699215176238945c9814106421c0c9898ccd15a62e044e28ebd16e938962c18537199a495c99089c497630c840a987030a6e061c2c0931315a62f2c36684a110d61eec0ce813d02fe38945d8521590a2434c90a8539173a5b644e2818715ba2e4c90d9321a27a12b45c08b1b1715485629c913d10ae4854b3484a110d61eec40a9321269646844e15321830e4c8290ac539227a061c2c1921b2646457c256921523ce52965bf94959636) (q (ReplayFast.packedGroup 6 0x1eec40a8a6b23424c744598aa1230a125c09e8850833b361c6c195bb1b09052e0128005024a01cc026814b0a7e06744f5913115862d9c0a9877e833b00140a58025024a01cc02682a3033a26cc801870302a60c9c128836b061e08ac157419d833a0a8e0028125054644c44c142a382960094002812500e658dc193853f06e2054caef9003218600ec1b5920f11aa1c0c1b5896d061e0aec02b907f07e6166455985990d2e036407994231815052e0928073029627a44f58ff706d20a8a21cc1ed062a0ba2151c005024a052c4f4807313d61b4c250886b102a46844598533112e224c4c182a303fd052e0128005024a01cc026814b17a244c4561818715ba2d9c459815311e9052e026802500e6052c2c0804d000a049403981ff087222cc0a095f322622b0221cc319230a04f42c080ab22622b0436984a110c621ac88487bb03420614936869111a612cc61b8ab283ff0494543913100090096002812500e60134012818703fe544c6df819f0f7a21b413489eb13a61cd49a942699b7e061c28f4225830e1cd4acc84dd176d07fe0268073024a0014012818704a209a40ff89eb136643344598589044a0abe0c390cd1166132c0a983270a7e0dac381830f038610e44c941ff84d201340398125000a00940ff82af261e2d9a157c073030e001486688b283ff0134002826900e60494157802516ce054c1b5896d05760c9c381830f12a607240ff836913bd10e60f68c5f26b50abe026800500e604940a5802484d301340398125000a00940c3826913d227ac4d98add063222cc2c490d884d301340398125000a00940c380ab04d222cc866920917a109a60268073024a0014012819d17a22d9c18c836b16d1089629981aba43244520cec04d00e6052e9d9893e804b07244c18ac30156160439a8025116614cc0a58aa90cca566421c89db0eb60e7c3eb8487092e12345508ab3079245d432084090c2e18f45358065158207b418a8224829707244c18ac304a202ac0a58cbf064e14fc46a88d3033a054c381836b23a62f2c18786090d9a1b742eb84a110d61eec0cc813d2cb605fa0cec1c9150d052e0e48ac30b022b047fb86d324120d9c25088b310d60edc2c487bb033e06640c2813d17ae40d4603874b06960e347c2402582822bfc3394005824a01cc026819d16fa0abc3618a93004a2e3c0a0818703461edc408933f16e200142528b96804b2df40028b970a7e1e145cc93f30dc61d645a8900306421c0cab34005830e02c456e9585171e1ecc3dc87df16a20644884903f1236247448f83692b4a37140d5911124ca034c06e80db05322e1c0a586910d2a1a4c39c826909624e44331802500091e1639a927710d61eec3618a93030e5612361c1c715610abe0268125033a2df40588251019a478c026819d024a0abc5c7814116fa02c4904948d172e2dc4252d5e116a10abe0928073033a0abc5a88b7d0e8616740c7940513fe02840c8894f0b1614cc265814f1382248448e805d0a3a310c3868b87083a03ac2eb8023028a4b52157c04d04a20674066812516fa02c4b4e419d824a06741578a93094a20ac36180e50f0a2e5a361c0e5172e2d4419086c2905704941578a93030e01cc47f8b8f15ae20ac3d948ff824a013403982af152627045a88153094a23d6299877f815613dc06a87a70f66040cab68198894b0494157819d03b612943bf878596ba2d423bfc125094a06743acd1bf02da1b0e48e89211cf51296157812503b62a4c0c3819d00e62e5c56e8b8f123a0edc2658b970dee061c2c689210e861b0c25284172b124642361cb870c0b0da49318dc489b70da406f8784855f0674092804d055e2ac45c78141038e2704055920903322e5c3db8811038e15ec2ce82510e86063c2c68921123a466436686e109b6148c5b8959b0ebe279415b42af824a053c0ce8921123a0edc30282af031a1b0c8df81430046063cb1d46c3924224740a78b24855f01341288125055d18160268125038e0944157c533033a4e0c34089c10156132c2ce82510e86525cb0e841b083235946d88257049e35ea0cec12500e62e641578a93030e0674092891d0c0a58e45b88589055e2a4c0c38b990b020134128836500e62d440a986c306421c0c5b187c110e60da47be46c39732479c5cb4605824a0abc026825103b644aa157c073024a2e6439a82af171e4a4c33984f10a46218c5b891090efa1a448a18697170d0abe092814f009a09441b28b991242247403985330b120abc0e380e106ce3fdc5cb96c515de4b84a6642af824a013403989c1015616241db85330996053c2ce825106ca2e64490891d1b2e587406391e90ad202640e28f5f06ce3fdc5cb8cbf03f63c440f6825715de3ee483391270bb90496039804d024a0dd4157860503ae43ac45990330ada4ab41938a8511fe061c12880cd257a4ac4a7786c313ae273473746c389921cd494986730a46218c4e492e9139518160eb964929322a14459814104a20334b0886ed11fe40ec6da80b113aa57cc4eb44dd8da61812157c375055d12e61af8d96855f5924a4c88b303ae094415784b9064e44c455688fd256202c40668b01154912e612886ed226259ec5568a85016203346da42afa93222cc0a096490af6075c39a92930ce657cc278852310c621ac88487ff0efe0d9c15792ab11fa4ac495e897d1536) (ReplayFast.packedGroup 6 0x191c7db85ff0bb6341c1818c851912199c7d6905d1e2252d413188d927f619a49c587c90f9a1f3c2b884292746149c1ec881d0fca208c41386990c3a442437b87352a5613fc2a68133011e0622333c6470bfe176c013843107be57d449787e90fde0e5440e8847107a1a64333861f0c361bdc2b982230d9e4cea3ffc101085e1ffc4e482ad05662c7457b826304ba3c447af90591e82086c97e8fb68fff10bc080802707c20f747db8fad0d6641747dd8f110c8e098c2f28f448fbb024404687ff1ebd1b0e2fa92a687e70f841ee8fb70b6e3eb2181c7dd07e60c0c08f82b31412234c35c86c291a70fcc18182ad14321f740938fb3148e3ee4332842b14ba3eb43a18775008a4e1c2c590748fbb1f74181887d82523ab23eec3030942365c1f98a4706063ecc217842d1f723eb415682b30d72282482694b48ce710bc2168fb9137e3eb22d4c6b91f6d0fce18184c507e512e614c8fba894304bc75643f3ad4a0c0e18184b907e612842d492b103ae0ada2d4d15f0b06476412082391f264b1478882dd219d12861f98303019a365c25c84a1095a1ad47dd86bb1f7216a49ab82b68b5308e43398f11148a098c50b8697143d12860668d9724363ecc92f84a11f5a25a451c80fd07b637847568fb7213e09145ee8a0502e2539a1f9c303019a365c25c8d0707e614d425f8fb312a604047dc86af0d723eecb66840f0a2e57dc2d443f39a0e0c0c0668d9709720fcc7dc86bb24363ecc25088d487e7341c18180cd1b2e12e44a98fb3095a1ad41f98fba8f6f3c441318bc487e719cc0c78a450b5203ec7568de1002a3e941f982971ebd0fce8fa83f28b5325ac34b897487e7321c64580fb1d5a37842d490970e9a15aa181c3f3148e25bc3db87dd0606365c71480391bc2032406c809b24c2293a181c2a7190e322c4158fb90d761abc1388fb31f763d7cb46842d052e50c4a198fad1f4a0c0c200954e905710bc2188fb307fa3eb23eec3f3148e25bc3db82a71412321c6458a3d1902125c6cb8fb30d7a1aec7db87dd0c3209ac52d8f110a7e474c10a94408f6f0a9c5048d0700ce28f43db8d97020220ac7d986bb1f711ede683826f04fa3d7c78894b5043a084c3598f931e823eec11987b69057341c155842f01f63ecc7568de10d6a21f408c8fbb0fbf3d7c3dbc2971f490fce1538251190e322c3db83f307ae14d48af84bf0b0620ac35786b9050a09fc75b8fbb1f6e101c6cb8f11271608543ef482b87e612fc7d987b705563ee44ac826f1b2e10bc51543f38f6e0a9c6408d9710561f7435d827f07e520ae3db82a704d60fcc2568673238a57f21f9cc811b2e14e4706921b1f66142478785ad094205c4a8686730aa628141f984808f6f0a9c68387b722be4ac425f8fb31056365c4a981011f72258435c827f296920ae683826f04fa3d7c9cc80151bc2403c07f867312c20ddc14894b5287a3d023dbcd07054e255c3db86bb050a486c41547b7854e341c4ab8fb912fa365c13e87b7296a1af42db88d28f6f0a9c683895712c2280c3db84971bc23ecc9d586bd0eb525f67dc8d0705560a9c3ee895304d63ecc35e94b5140121f6135826f296a365c1fd887c92db1b1c9de495987ae2564714900f2bfa19ca4accf5f1f7209446cb828d012238ac3ed904f24b23eb496493a924351f767af8fb904a202a4048828d1c5641743ee8fad0f4610c480c495792d228140338a3892a710bc46a493f9ebe08e4117828d1e8238a448fc2911bc1246e14e8fa491ff023407d80b291eb0b6c71e48d5820225a2469cfb308563eb2449c0951bc121b6acb8a8a90d703cc3498de090a30f5c263482b9f66365c250c42f085a12823ffd3fd1bc11f8e00a8eac8fbf146428b935b1e811f5e5be8b8f07422dc23dcca2b145223ac51647b79a0e036407d80ff1b2e3ecc13e84ad0d7a52d4503478d9e821e1614f8fba8eff0364516475bac623eda116c20f0486090411b822d1f6e341c7888f410bc250049c48e488d271a4c06a80df13791a4e4bd80d9151d19ce34986728eb30a647af46c3851252d2349c0f31bc2035406f896a8ce727ec4af80f30fc5198e55591c91575168600a8de08b2b0a646f04581949a0e84520457b84aa365a28fd4231e8113764b380d7145912e650c8a4712de03340578d96894b2a941d08abc89433ee4aa48fac84d3105413443f39f263c44a73821d2846341a1b8c0ab0162275a15dcd2b1a8213546a542af8afe16045c042a38af6460440b88110f7a21a40d0854b2a5909a62ca85a10f8220143c6422592f602b454641ff83be3aa20d1c3691519067675494bb1cad052e0588d92824b5b740f9804702f1009699c8e3c800b001415a802480e716fcb6f404d9b0236241618d64804b00940028125009a094403980cd2a2612e2039c00526520096002812500e60134012814b2a2606740d1826913d5068e0c395130e6a068c13489d3136649dc861886b027a1eec74b41a38e6a061c11289e913a649dc80e886b136622cc3dd8319230a04f40d1419d824a00140ce913115850676092814b009a009400280730e6a067429f832703fe0dc40a9900321861c0c4c18aa900760dac93b94c3061e21ac3ff88b11566099c0e18f9a833b01cc39a8125029636fc026951304a20334012800503fe44c44c1831904a22b0455486d30cca49dc0ce886b062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x378407d818885f33eec17c83039ebe5a3484f859485f31794028842505f23d0410994010f9e1e4c5ef42f984de427c1188de1080a50f410e8f9305e607761508fa482d33acc7d6411b853e378205ac9391bc10236013808d2c261c7405a40b3ac6237b48b19416811f0cfc7d2405180a2046c3f48051023607746cb8f1107ca3ecc17c808f04aa3d7c9fe8de101fa1abc7dd903108ce21f44b5408f81660f947d982f900a2046c181808f142a0f2424c8963022a1abc42140b387ca3ecc17c83d71e22014408d81dd1b2e00c43ee8303190e322c128827101663d7c3d087cb07e63eb476884011f6e17849fb820f042a087c7a08f9328463eec14c8de120de05a485543f38bd210b434c42f980a2046c0ee8d97137e19cc7d68a3907b616a20eec2851ce9046e0288d0705f209fc3578fbb07e6365c1f28fb328de07743348fad25924134297823b044e103c7a083cb0526046c3288f5e87e709fc3578cf900860a247af828b044e3cfc6f042f980a216a468383e51f660fcc6cb810100a21f7478883e111aa0be21f9c3e500a20a1406681111bc20fcc1fb840b008a033c357809907e90fde35c805087e7014414280cd07ca3ecc68383f30d720acca5a8a0287cb1aec02842f9805650a491241dda0ba3eb421683dd1471046e2fb81e328c61a3a047ca150916285a028c1dd10fa3ee40288d97011e3ecc21781dd05f208e418189690936046c1cad06b1f590be60288fb91b2e023c7d9842f1e22098c50a82ab145507767dc80511b2e023c7d98d0712a6077417c839508160acc156904c872b341c0ee82f907ae023c7d980511b2e04047dc8953004e10bc11d83951f5a4134128826b01763d7c3ce80911df90e562f18667011a378408b8eac83bb3ee40288d97011e1ffc7d9408f80a2365c7dc808f025a1af47db85db03ba3c4411c803d27523eb40198431115a28141f283d724b21edc3f7825104ba20f44f08f5f0bf641647de87711e82292c30086610c361b3c1ca43e58112015c7a0839784321d620eec303011e1af47db80511b2e3ee413181dd07ae20ac1fe87b71f59077635e8fb7090e1ad47dd81dd043e1d620eec5ff0c8e098c0ee85db00ca267c9c593fb2c561f243e785271f5a1e4c3f293b1007e48c4419861d104e3ef43fa86cf07ca0e5c2dc408f89420fdc0288d971a0e3ee404783d70972378407d896908623eb41fd8fb709fe083c83544ff8bb603ec0138961044e4dbc7a044b987ee341c35a8fbb0d7a3edc25c822304363e4c7a08e3520b21f7a25cc6b51f761af47db85ff1f72176c04783d707ee341c0288d97282e20dc41c87d10fd649647d685fd009612e412881f7044e50747a044b9811e1af435a8fbb07ee3edc7dc85db07ae505c41b87d9097210141138ead1e82005448d44b980a2365c7dc826b1de63d7a047c0511b2e023c7dc43f780a2365c7dc808f05f301446cb8fb907ae234c27f8fac80a33ee418182f9024e044408f8fb31bc2341c0288cf904fa349c7af8fb707c20a447a08227209a3eb4205842b147101466838f1100a2094412b8f5f0132411c0678fbb008a12747d642f99f720c0c066826f04fa3d7c788805f1c5200e449f80c91902026c0658fb3045a0be47db82150a3e12e217ccfb306063b441fb8fad08fe10ac521849312d108b64b084991409032e17c80ca80bf033413e826f1ebe094468380511f6608b402f8de105321e9202fc0cd04a209f478888d90f9e1f942f293ab00be3eb225cc4b91bc11d665b08f9287eb1d647dd42ff85e63e9217cc20f023e00e46438c8b0d7a3edc10f82151f263d040b4805702ee0224a8a83f503df0be428e40cb8072047c17f8f5f04ae179435e8fb701960f5c1fe8fad0d6a07bc7dd87cf0fca505a065c039023e0bfc7af80cb294202246f080572aa1032e01c811f05fe3d7c11782a71e82032c14888928b6f10ac49a43a78b760822116c6bd2969017e35e86b51f6e3eec1ef941680a33c446838c871916121c4978fad008a014410794b5042608742db83ff07de3d047c994af0c12017c84182f92a05014602284870bca341c01588d90f9a1f3c3cc87930fca255c02885bb0bde17e47db8fbd07c2506c1d3806b1e823e4c027822d041101460228d07254e41d41eb852f00d6013c02880531bc23d0484f91012439255e07c849905fe0f661ec866a925f3c442f28d0707ba10ac70989350fde52d44238bdf0d663eea059c0b3093202e247fc6bb1f6523567888d0704aa1abc7af8fbb27fa1ae46f08fb7296a17842ff8ec12c2500be04886491c7a19ac017905491a73c4413183d711a63ecc1fd8fb7296a1ad49c58fba91a73c4413185e51a0e009c080842f031202ec7dd87a10f963f9c40ec6b329691fa62fb827f13c11ede92c87ef108e57443d2c6b51f75046e3d2825104ba27845ee8f5f0b7a3edc84b8de1011a046a3d2d2590fde211c2f1869917be02440468fbb1ebe37841359266823703f408d4699806641441d2466984fe0e7c97e840a8ccf0404216940289ff3c4468380330862496413189350fe252d410987a51e8223fc84f8de088530f6c1d243d98c923d7a08dc3db0235062605d905317bd046e21685df2805023e68383030b3e1ffc7d986bd0d6a3edc7dd808f08ca131c07c82ad0566046c6f0808d02663eb482e87b68267176c2189678811f) (ReplayFast.packedGroup 6 0xf7468045b78c1e508c32b86b30d6a083c2db8c03041234ec176918d212a4ffc35444b989723ed22dcccd91a06095c67545a98b520e9217fc2ff1f6116de2db8f0b19b2088c77b45b78b6e087410f8d008b6f3e3c1108cf68b53086410a8ef68b2b18042f0861d27124fda216c42d19c9147e10282070022511a25ccf0b04ae3d6a216c42d042a086c66c44a19b9a095c6ea442d9e1634041098f3c8853132c8e343f7a94212a4b1f43a59e7a3b3410f8f34872b3c1c12b8f5685ff3d6412b8f08845314b46e1417382e6059428e41338dba42ca05dc59d2d8d02d691d81c480d7182c3544059804e01aa028c0890a7e0162027c3db0b6d00de2f293f911b100c61eb83be805f17b45934003806e1abc01b8051084a3ee417f8fb70bb600046cb80030062083c05a8d07009e11742fe904d220a541c128802f1ebd02e6aaa8de0816b00c41078003006e0bfc7db821b04463d047c9940b20b208a46f08f5f01270a547d240318006014401b8fb905fe3edc00085db084a00c46839423047200f47a086010d6a11742fe904d220a09447af8649052219ac6f08845022a015441d808907ae187a018c051006e3ee417f8fb70002365c2ed802700623d040278fb30202295a027c6b5006d00c602880371f720bfc7db80011b2e000c113940b20b237847af809301f604cc1ca400385fe3edc01b8f11000652d410a851e8007014401b8fb905fe3edc0008d970062098c212899f0f921f343e887a3017202ec00186b51f660404683942303fa3d02000c0011e22010c13e859500023c4413e808f1ebe013c68394231e820a4405a404f80023c4413e8043084a013c7a0808f1ebe0a441458de0809f01943078227281608248268de1009e3eb4b188ded005a1fc43cd806b01fe55e2000c08f1ebe19242128257074a341ca118f41042a508c7a0808f1ebe095c32485db0cd6210442287d10f96245400081fc874b176c21293f924490bfe3598036851f09ac32b94648313023c7af891f011e3d7c7568015051e3e92047c657060500de7dd808f006e3d040b4c29f1bc24ff4b46408d8bfe341c21284551f5a58c42ef8eed1bd900de2508fb7011e00dc3f48d0704fe089c144904d1b2e3eb4b1887dd0bbe199c47f4037811e0144788816909423edc0468f41031237849fe8f5f04aa365c2278455006e3ecc7d687ef07b620f47244189811a1e3201bc5e1084a113c22a8fb31f5a00dc214408d9f7612847db85ff1e2217840b4808f00a210940468f5f04aa365c22784551f663eb401b83db074a1fbc41e82990c3e37841fb94b4811b12840b48f110312023c7dd93fd1bc209e48fa8d97011a08bca198613090a1aec7d9846703da281a046cfb700a2109468394b501f602341f0963108923eca0b4cf11011e014421284a11f6e178425c8f5f05fe3d0410a81691b2e10b49aa93f682d31094227845502d23eca17fc08f0b52341c7dd8189045e101410f8f930532378414b82ff18a516a60288425244a1f343d187ef085a37b42d444b9894206240478fbb27fa378425c90e28b533eb422a8d9689733c447db85e100a210946438c8b04f2417c6cb8011011600c405c87a10f963f9c10794b5043e08241028f9302ef184417b817726b5128635c808e8313023c3428050811f3eec7dc808f04a206242508f5f04ae35ac78844a184a212844f090590b7a3d0484b811a89433ee4788826305f2365a0c4c08f04a23eec7dc8051084a06242508f5f04ba365c0218d271f6e176c25c80b30b2b083c0f944b9a09a089cb4544a19a0e3ee4028842520b23d0425c8fb70bb6086c05984a11b2e16a48fa85948b53009c10d8589088e416c7d983d702024dba2cad0591e82321c645833f123512e60288d270476413435e845c8313341c04782511f763ee402884251e2217941318d9703123d0410984b91f6e13fe05984a18942046a25ccfbb0426014c7dc808f04ae3d7c1318d9704a2046c1fac4a10222026435e83f48943011414543f59f663ee47d68e1307ba1fc493d879b005238f20c4cfb9011e3c441318d970bca341c7dd8051084a06247db94b50166112c35f40b39a0e02cc7d64189811e09447dc82571ebe098c6cb91f51f7601446438c8b213e378435e8fb3093a3eb4229833f03b9023e7dd8fb900a210940c48fb72ba2211482783f5011e341c250968d006b08e4882826b0bf617f47de8fad006a56a471e44a1807a08e46438c8b20b2015c7af82991bc2045483780892862054c29e90aa811f0fd47dd8051084a574442387a3108a413c41d8c87191637b47d684a11e82506c7d9968d053a10f4223808e89430144212822720b241347af827d1b2e024401380b887eb3eec02884252ba2211c3d188450f963c449128d0707ea3d7c14c8de1085a365c1fb968a885b00c484343f7845e015490e914329410fd602884252ba221143e58f11244a341c32383f51e8208544cf829f1b2e3784137893887eb3c449128d0700a2109411790a728620c0c6cb93fb043e3e4c176816f2c650c0e13792f6831306247dd8303047609ac89a41899f760c0c0288fbb1f720624683908f1e82046c122811500aa492c8a180890d7a4a121f9cbdf006e0f963f683a485f3047c01c902e83133c447dd82f91b2e0f940c48f4087cb0a7c14e8de10fc63e920c4cf11005617940288425213e)) (q (ReplayFast.packedGroup 6 0xc4c09e817f02a628822dbc5770fe516862be84ae8a1f14943688579263113fe5158e69145112ce25989bc87ef15e4a964395872a120a1fac9c316e6125c5bf43a7994232ac12b8ca2872b120428285530b5d0c26547869715310bde7e48f1704ae3d9214bc5790da21494184408d811a095c12a8dac82d33dc46bc82631dc90236793825d1ac10006683800102d20ad435786bb05621ae41558fbb1f663edc1f08395080a0bdc9fe82971ebe3c4412a808d1b2d0bde7dd8de101fe119c17b439580021ae415582b1278252d217bc98b159e263a14dc3d70c8905a60008f410d5e05a47dd408d811a033214bc22704fe4f020eec5e903b902ce02b942d28620c6c05942338b7608ca0f7c2f703dd08ce2e2868e80db01b424a848b16d908ae2468499170d0436086963e83bb3ebc67f83df1f4d062632887431db905de3a19404819718fc31e8088811f34b46c684d51b2901b65b88489170d017e287817e804f17cc40d40038bce34f2000c00100be41647888003056200041188fb71f72017c10782b3054e009c04983a28007000402f80032846502c1d3808f1a0e37841568d97055616dc07d89888007017c7888fb90006032c0368fb705560ad42028027012501b60008fb9055601b4202809384c6365a001c00100be3c440498fb91f76191c00181770d7e06241d1826f055a365c4c480ad27f506261288263056e049c6cb41779f76427ca1686bd1bc201847d9848308ce2baa049c0011e22024c7c98fbb1916321c0c494b5286605dca184189a13e08cc0ee8de081973c44065800080bf0624158805e83130a5c02f8f5f1f72000432482ab056a4134589822b03123eb47db8d071b2e57d42f1825d086241f214bcf5f1f723c4412b805f00020a5c7dd94230d660aac5e242979f72095c00080cb080a0a6c14b8ba2819729e4049c21d043e024a02fc00100be089c02f8fb91ebe3c4412b839481273edca178d0680bf017c7af80010196508ca058de107ea3e4c69d809287eb341c35986b51f6e3ecc11180ff07c2262457382ad2355032e7af8fbb1d5a0a5c14c85a11f49017e7dc8f5f0c920004788825707460a341fb8f5f1f723c4412b83a3051a1794324800107ea19ac212805f01963e4a1fbcf110c1e508c1048d07103a0e8c01b82ad084a454a065cf5f1f723c4412b83a3051a0ab48a9820505e63a5202fcfb900020ab48a9942d1f6e1afc10f80cb00be2bba1facfbb1f72095c42287cb05323784088909f1f6e1afc1fb92251a0d0e9e307960a841b16ec2de943b041106261ec8c5700220e9a059d1d312920832036c231056a50b401cc007217900d6128824e804f176c85680cd205e3eec2128045007202ca000c001056200d2000cfb9006a00046cb802704720fd2013c0011b2e3d040c48fb71f7200d427f8d07004e176c001820f0d323d7c13583a301564dbc03683d72c623ecc82e82b309461ad44de886b1f761a5c87689c68d3309741ca44ff8002365c7dc803507eb0fd4788400183123edc7dc803509fe047c11c8039205e3c447af8257074624fc000968c89ff3edc7a085db041e0acc15380cd084a000427f8fba83133ee401a823b1e2206246cb83f584c60e5615383a283133d0401a82451a0e014c0c48de1012a04441228d0704763ee410782a70d7a0e8c8f4927b07ea01141ca41899e8206243c2466d813209d4984461d9eb24f9c6c7461b91b24e24a0d43d984fa4c221cac2ff072a186c1ee8e131ef600a21cbc03d29c1014638f872323da0142025c251018d010e4e2806716e900d61cb80030086365c7dc8035055a0ad41d1826301623c44b148ae8806b19b438883970086365c7a08fb90d323c4402586cf1f6e18042ed861d107220843f580350eb2262201ac5db000602ac056803507b11a6638882630b2a10147db82ab0d7a18f457789891f66126c573405980a60162336c3970006010c6cb8fb90cda3c4434c82ad056a0e8c82680b12b062ba234ccfb90086365c1cb866d1e22000c38e804b0d9e2d8401e8f9329c238ba025cd971e823ee40018d07004e012c7db85db0d320aac202904d015658c49b74699800626240558101080a3ecc13586b52d19012e6cb86bd0d323ecc02581011f5a11744c6471d95e2265415593428d331af42f88fb303ee040415589888cdb000c131899f0bca10143e782ad05561e4c5778af1131202b49fd866d0e6e261a1cbc0431e821a6438e83968eb30aacb6e471d9b2e3ee410d82171f6e3e4c35e86b31f663eec080842f053e37847568391022e26ec2d4845c872f341c34c8f410d9e0e5c7db46cf8d6617c4882968c8d333d0478894e704262d846834673998a34f40808ea48cd307d40f985bd2669199e2aa8778893b155494f41c58aae4a0a0a5c14f0389046e332814a8173131c35f40438086023c7a08fbb0172044408d40b9811e3eec7dc809904de033498480c7084a3c4402280390bca3eb4683821300a602cc7db86bd1f6612741fa8de0809f0e1c18d93628087013c13e8043051602e47a0404fad1a1acc35a8fb91e823d7c7888fb71f66095c10a8001009e10141488fad055a4eac6f046618a765a5488091cc8c37387c70882571c7116a62fe804b03f20a9c0fd43a5874a16a47c782111e15184682a95d08bff016c90e4395872a3eaa2f4c5e91f520f8467e45e987b6) (q (ReplayFast.packedGroup 6 0x443a391c57125811c2e1db94728df7054caae418babbe062a358cc7717911ab62688b588ccb086c9b741838e9a060a331c5130ebd16de21295be8b031c04ade457786522ed22b6c0d914490176288805c87730ee42764509938e12645c144dd89262de2252cd7b04c63ba223cc557231d0e3657c8a94870b1484a15438183d2079c718437383ce4c1c43043638ae62afa1aec4cb0a624d6a154c49b09322daa14bd18d16a507461c78ec68333077c7614071852e01c4b2483530b560aa40cc81d106c60e04a4c81d710ae22cc958838506e60e3423c835d134511e60c380ad163623b45d3438d830e2ef44338ba486e703cc37689852cf60dcc3318ab51a6e37a21c2c199052e526445983531b3606640388857055207441c2835d12ed0e160cc8297293222cc1c283530e450e160cc807103a20aa4b24835d14e50dce0a083728703066403885370dfe5afc1c090d086e703cc37689852cf62ad46dd4199852e01c42d5835310ae0e340cc838506e6137490d8479238615b21b9c8570b560dcc2b696bf06ce1a4c0c38ad7216e04aa1b9c8570b562a54547897b227e43420ccc38d00e2215c14b85ab2c920d4c0cc837309ba11e42d5918d163226a223cccb50b562a3c4bd8a8b0f3a46a434986fa86e71d242d58b7913762a342bb8187196a2dac80f870b169506661c68857052e59241a981412342205c3de8d9b044a0662154c0710552437c154825100e216ac14b964906a611e405885b729a60dcc252949903ae215c3768509019a160435686651b5e453c81d44a5830e02c4a4c93a511650dce03882a903a216dc252874906e62a222dbc35f0551129614b8479016201c415481d104a216acb2494d32932075c42b88b30dda59ec9588509019a149424386ad094a19946d7447980e21d2415483732c9211e45ad8071052e1d2415483732c920d4ca4c88571166061c9e593a488f301c415481d12c921d241b98a82855301c412883650552527435a92dc855301c48c68b53052e0d4cb24807104a20d948c6858708f22d2c05885b7030e47643a485ab0b2e4e9429c8857019a0aa434980f309962c3c9c187691a3e349412b94cf1a4116de8c6858708f22a022c0cbc3163627ba2b6d495138513761548a90886b03cc3498d28870b01c4b2495ca87030e141c0922d0d621cba1b1c74f06c623da1c6d66500e10a5e038829721ba141ca69838f0d6a16d214bd59f00e31de426e82970f6e01c4af6897480e301c414b87b7256622cc26e856d14c21b5cb248a4d071a29043cb88130ffa16049168487086a1e9226ec77909b915b61af807089bb137414b807111fa1ee226ec071052e1edc95988b3245a121c2db9649257a1f3c2b687d109ba0e8419390fb0d9a1e5c406881323521ff45fc84350f991376b24829700e216dc1c687b7245a121c3e7856d0fa24af451d80d70f921a5c26e47d1a24627da2b6d1030ad91f3e8918a228f9b0d7450b47c986ba284a3dcc53729320dd40eb8d4912c91ede0eb8070871b01c414b92b1071a4b123d2c35d143d16de89880708a47204c2a48cca89bb22c48149364891313041d140718ef201c2154c2a90d6d068640988170ffa1ef42198549034101c642b80708877148c2db4071852e1224a4e84ad23b210ec5148a2d094e28bc0388a20894f1b8c8a3448988760a5c1a984dd12e625d4244896b095a1e4c90d89b9094e1ada244c9730e6a59242448487097e26e41e387a52a0225ea038d1d31796185c36680708f4b26e485a836711d5122690d8489258a0c844b244898d6e26e424483a11f8e25948fe91d289bb10ec14b8353146a28dc26e84ad0f26486c51484a7145d137651a857d06a628b424684dd097e28a43d289f917f2201487a90b90d9a2f2c51047a5946a1cd4b2490b506ce1ee226ed22d1e1e1f9c26e928c8f2712b495e8537258a18f40b891008f0b12b478744a78afa129a2b6d123144d13fe10a8ce88877592451542978ef210ec14b885712e1129e1d085230dae46bc26b4297894e0d7c2539499094e10ec45986ed10ae25d414b8972894f10ec42b8966887713fca4c84a70e9e13fc0eb88b30dda10ea287ce0b1c0e3b1a253c50f09fe59241a9856d11660dd40eb8bbd0a12129c8988ac6894f02b458d818711da2f0c2538baa8adb0d7c52f4297ac7a15b40eb8353052e57cc189813d02f20d746b591f08e4702b490444a5acf612945888ab68a1f13fc0eb88b306ea4dea27fc59f06a61e4c27f859f06a61e1227fc4ff0e46143a3d0c16b2c991e7605687b30ff2066498d96b68e47167c1a980052c9228ac1b083a3015e14e48ea87e72502121c07c91d92a7e28a451684dd0f3a2fe2287c50f09fd15de2578d9b1519143e2cf8353000a28bc36a8361145e592451580f9074603340578db523b223a451444ffac920d4c27f921b2566167c0028a2b146a1f9c2be86d32172218c8d484bf14522fe42568a2c89ff59241a9850f0b3e59a40028a2b146a28bc2bb91af09fd143e29c859f06a6001451a8a2f052e143c18a87228f3b5b0c4044793800a28ca3c6c70302a60c841864785800a28da3bcc59f0eb30d4c0024737a4722d4a2d0c5790b411c8e0438a0082d32bc40728a66811b02340b4471dace2270a367d1f50ad51a66aa589ff0d22490a322c33b297917a6b698b528a1f001451782970a1e) (ReplayFast.packedGroup 6 0x1d0c89880f901c6464c3668473828248a21fbc5750ef644c40708841122506363bd9131031a3b643ef888901c204fc1fb857522623b644dc8527031e222456689bb092a0bbc41287430b3a50142c585330996053c23b84730a3a109c3738469a4ea26a2213c58b032e5884244418da26215d40c689131216222424793eb2d56208c06988c0831b109c077877b226215d409f862d031a270c4dc84691379109e3bd91310966244c4858889124e123c1e396ad2d561cd41b380d32481065e2999165256a04f41cf927e827f04fc1f28ed9032d0f9689886b70e3a2b520cbc19722622ebc8b9867706261ea45a94197a262065c4e186b701c620ca0cbd1312d565ab45d780d306ce2d4c5a68541169104fe0709131027e3b643ef86b70282065c4d4853f029e27fc190870306ee0c3c07588550d9a426ca16872c832f050476c9131137248fc4d48ed9226226ec2c681410a7e0c8442a86cd227504fe0cb813f226257844d4413f832e03843a1818f027e020c213814f167614fc0c581c71036020c07091310b3a163457082ad07ca3f046304427898643c21f2c63d0b1a12dcacd90250cc1065e898819706824f141f280f107ef27fc4d443e5a262062cb5580d30cee2d24a518b4c832f44c42ba813f0d6e26f44dc814127d6209431192a10d9a1e744d4413f8a7e053c0e396ab022a05ea070d1310b3a0384259813f17422e7c0c79573104a43140cb84cb0a660d644c38b5723460c7c3998377027a446c5c14197a26204fc5d080e1173e526c5ca413f827e12cc0cb818f22620f9406989ff16a90f962ba8841171624a456689451701065e09f84b301c2298c898857510822e24492853316a627fc0c880eb01d2008c1db8b7f032b0d6418f413f81c212cc8988197027e2e749858b92827f0f5c07c91310aea167c2c787350ef21bdcab987b1104620941b3910921ea226493680d30fda49449bb86d107ee04fc0ca87550f9e109c2f183e48ef344c442e8b90832f038425991310aea0e143da88250c46040c5ce91a11725040e2ba859f22620e143da882f0f5e209c40f882521ea208c88480f90b1e1cd43bc86f70f6249b41b3889901a61fb4928937707ee1b443e78197032a1c544228427209e37b408147ed928a11b23bcd131070a4a4c5c844b381c244c42598779125a1e960c689c68ef344c43ef84b301c206344e18a63138906360c7814f038e06345d790112c763fd2259d13101c212cc39bc9c7175e2d5a259c4b31db21de435b44b3a26219dc25989c5175e2d52259d131161212ca33bd1310d6e2ebc5a744b38cee12cc4e14677ad5a2ebc1b3873686bb3b644e3410593ca15dc8d940e18a7e44c433b80e1125a2e840c7835914aa2e5418f8b83159a04145c6431f8aea456a082c4cb226224b429f814f0b3a15d424980d90b4a208c41791a90f5e0c7c5bb863d102620dc0828b82863f15d424985a5104646a441280d9099644c40c7859d23ca3bbc5c18549082616248114105815a041403287a481c319dc898831f06ba20ec0708b55226203840c7853f029e23ec56687ed0c7a55023f6c73506b22d2429383630fda2d2a070c7110b3a038403e483ba26211b45c99603015a12641ac8825236a43d409e92f50d9a2d3c3cec377179d0d7607c913114aa2d54898883a863f19dc07c91310aea219c435831f0aea21048988b4c863f132c077853f029e1674190870306ee561c187835d215641cc18f902b0f3a550a435c8411709219e2ba884114aa2e2a33bd1310cee271c0c58b568cef44c43ef86770ef23b6435b89a900fb14fc0a7859d13fe0c843818377032203ac074830f00460d740a2807c8ef344c42908ed92526271233bd1310fbe219c43581c7138a26f435b87350d2e238c4dd89a90b3a063c2c48cbf0ef214fc0a7832106ee19da435c867226243845a789a9031e58ec0a7818d246a0454ac84867a262219c0e38a551389219e89890e116aa217629092929087019cb03484181b2260241dc53f0e22053c2ce80e106421c0c5e591d306ee0c3c2f692ff06ba08d44a495ff259640ac3cec4e10f391d7e29e870b096a16241d591170ebe116cab296592c3920de25a85890756445c3af86dd2bcd10e6366900081c74cbc9db40e1a8b62492042d1db010a04f48b9871126a24dfc88b82ad0656238430b86cd2a3e0e8c84c955710ba10e2042d1db0286020c8b99467029e071c79c8533031a0384b0d80e3010a0bcc40d40e38046422407146fb80420e649f981468317053c0e3818d0b3a1beca2d818a90670504922482b87161c1a410cf4d1d2520760288e70903716746298a592a05205e6568d89044636aa409c70123fd1ffe324904504911ff61aa893a8feb132c8ef47f38a6204cc7c0955e8fdb3aec3f68ff08fdf0d7418747ed873e42c23f3cb6d170a48fc5bc47e397124fc45bf47df81ce22323eecdab1b121c4c6da47d99c5e3e4a3e8cacd11651f3e1ad9573104e207c41290f50a5215d42c786d126ee1d5438a8195084e57423d0c5330f41165610a85948ebf0e743af470b98ee1c2a358c6b121ad08a62c182288e9b176ca0b465d8e9a19723e6c53d2b290ee637383b88f9322cc54847bd8642513a099c6fd02651ee6038894c8d87115436147b7880a0ac41d147a58ae240523cec15b11691e5e46689e68ef3143492d475f876e)))) (q (q (ReplayFast.packedGroup 6 0x20943118103027e4ca48d08085113a2aaa0c6c36f020504fe08188b306be14fc1938141027d02ce193853f06d61c0c0a981c3061e02cc0bf413f827e21549ed818d0871065e0099106831b003c37d413f90aa38dc16c8e3c8207040c45980bb0a4215d43da8825218a04fc155809c8207295445940e18a7e1cb205dc8b3056a02ec070930b29260d5415589a281c302149858984817702ec4598141292621547bc86cd059a0c9c98096091c6e59b47bf40bb9166021415a8141260225e2042d1310206063405d90cb2ab22d5405d818d0e92063caac913102061fd404281970a6606545a540bba262021405d8103031a3b640c785330996053c2ce892d12562e7c0708acd106a1d0ca028b830a12209420e84270dce1b7c2eb826716ad065e76c835d2ab226a20c6c103226215d40c6819721960f8c24985a5104646a41f2869916aa053c08184cb0b3a14cc2ba818d07c6124c2d28823235244c42cf80f9032e27f406983e508d60f1428e838101760fdc3af869906f62d2c18f835322b10f961f283e30206065c8658749031e132c898859d0a8e104c20a856b0b12261c5c043f78d323bbc5a443e58aea06341f184930b4a208c8d491310b3e03e40cb89fd01a6040c86587490702063c29984cb017616745ce819516fe16243af856b223e2dca1f1d1310b3e063407c819713fa040c86583810a66132c05d859d171606545a68b792a9630643af9068832f063407c818f020614cc05d8085226216744958b9f01c22e3441a858b0e8650142498823104a104c8d487fb22aa2ddc3af8b8319e602b4b5b839f09ce2d5c09e8377236a0d4c1a6418d81de040c29984cb01760214898859f031a432c40789fd138a270c4de80d32ae6261c41189a90a8e46a4aa58f891831063649587a48207040c0c6873d2132063c3c5837b101e43b494783612c2a0d2a0c6c0bb010a44c45cf930b1729040e898859f01c2203c4fe80d3020606343519559223a145c1a4894516950636070818d106a208c8d4913102064c2c2368b850932105434c8b4e831b02ec8988b9114aa2e72081c0e1101e02ec1f240e1810a44c449580e081c746344d440bb810a44c407180f92cbe24b449580e10e8618b45ca8141113a2e0c05d91991d0a2dda071c0852262038c902873681c7597c0cb40bb8e865aa48cc82b70aee2792042c77b029e44c42ce8575031e02ec29e80e3010a03e40818743117e162c8579405082606341f19603093202b44118825084e43143fd86e30dbe10cc1cf84e7027a3aec3df83530a9631a41fb94d7095245d493a93bc87ef442467987e32cd60d321f1c18f0176038c04280f90206063485788bf029e44c42ba890f10822de4a6b84a924ea2d2a0c6c7430e1649f41b08c688207021407c80e301761dec89880e100360034081890f0192126405683f70952369a081c1e303ca467488b951f26ce18f40b7816b010e39c4470408581c602ec0a7913107c622fc8578085084a0634444862d138614a408189bd29ae12a42344103a9da122c34b8947135102160818085031a26ea042c743031e1c2c4448c6912460d4c294808487c71dec0cbd131096622245d788f8831b162cac684cb038e020c90187968207162cac684cb237e57640a187971375038e89880e3020611b45a789ff01a62512081c18d02062274071418d9fe6209431180bb031a44c424495e11695040e3bd913101c2040c48b418d81c610942368ff3104a040c2c690c5226259441d1813f82821ff2081c5210ef644c40709293124d038e05d877b226204fc006801f1112051c8ed40bb831e053c898859d0aea063405d80e3099614cc08182a90b4a20943fd84c70e8622fc2c594050826107420f83e3015a065c21986e70dbe0e7c273813d0286051475d835318d2175c01193af079e42ac91a87a100c50f8e07184c70b1622fc3bd818d0176040c89882a908e615d42d28827103e243c3168b7f0dee0f8c5748b4b0a66053c87089ff03220c743d09523275d131e3bd818d0176038c08191310a660384493890f063e23e41a984b786ee4e82239c57522620aa42d288250a66132c0c7814f0b3a24344858b6b01c202b40cb87430dce1b7ca02841d0bae099c5a441038996063c3bd9131082e1fd42c494970e9603840f481e511f2578c87083771fc60c1a071d13101c627fc239810308ee2d3a081d1310206038c4ff8b4a88e7038c4ff91311691038e898818d02060aa405d80e30aea0e143da882f0f5e209431180d3096e11cc4a284af091346845bf4473a262122434183610cba4a3c5e386cd08e612bc48c93d9091e2bb225bc0d3226225145b5448f86524f5a23bc141247d040e0c680bb01c61d0c07c818f0b1a105c8c8850b1ff2318c34084a306c2473c8cd847e81c744c43bd80e1124e578c08140bb831a15d405d88410b3a11dc0c680f92262038c1fb87430b1614cc977859f098e063ca0284130aea1694413881f104a1fec0778b6d12262de4293862d015a109c2198b891a861b3437b87a125c61c5205dc18d0aea21040c6913101f2038c1fb8477017627fc5a640bba262244c0c787430b3a501420d8419076e162c29984cb01de03e4069805d017612245e686e70dbe175c3868b4c891315d4b6083a288ef063423b8575108111de8988575031a21ac23b81410fcd11de0c683f70d02) (q (ReplayFast.packedGroup 6 0xefc2618c90852b167c0ed8d590566045c27585e7151a0a5453345e786d22e0c57a8295816207b46a882951a3d153e98f958489d728dc1b489f880d300e419a83390ace15741b883a90b3e076c8c693970a66132c0a98069063a05b4427916506221da428b8d59022e04bc9ef88a1034713ac24581a3170513ae5c68369151d01a629980390e8603d419a833906e20ea42cf81db129e4e5c0a990db1d9e1c349c987691aaa354c0948117025e05fc27188a10586337c6e88f2b00d23c6a263d39702a6144c263916502da5474a218c5e898f1da4239cc5f21262ff21d4c03907450dc601c83a30e864e5c2c584cb187e399c6a681d304aa1da47438b0f0d5e0ce49fe8acf0c890d8e3718bca863f14cca028bed04be313216bc25b1b9508d611a826104be351a11acd3504ca3982092c2b1056a0aac16b8681046a13ac69c8253024a34d216bc2b10556049437c423585560ad49ba417d9d0e066412c82530cf6353462b8e6680730ad456c836b02fa0ac401c831902a61d7459a80b32262167c994847306be0aac6638743046a0b5c18f877128f6517c1a6858b26f21bbc84b9305041a074428480d513e90c7e35d86b910ca074424c8a148167054c18c836b05621c0caf7853f1f0202cc18793c504110b5e4ba836912bd08d65d68f9705aa3c520e8c1ed1e0a3c4479282d70446599a0bec2b1007205f453082ab02fa02744b98a0b03a207b41b5831902a60e4c11a8a5f0e064c548e980b3061e28fca1a8b1300ce337a11ac2ab062a1bdc85f958f20c222ca0e8c2ab02fa027450581ed06320e3c0928e66807302ec265808506d605f4155831902a614cc7678b35007202741af87430b161dd435d86af28de47743868267061e03cc9b090aa80730dac18c8153166a3b3c05d853309960aac2cf803906be1d0c99493970b161dd4066875d0d761abc11a946f23ba1c341879437215500e615881d102fa02141b5831902a62cd405d853309960aac49b917d00720c7c468939b02fe153c06683711d1e35946c48d9d1ad20844536431f8b3e05ac1aa800080730d5401c41d1856202ec0be838f0556074418c867d019a0dc46a6431788620ea2183c5330fc508d60008f931e2205ac47a41d186320dac0a98703061e0e3c29981530632132c8c292f3028a474c5e58c3f046a01420e1c0ab1a6905f618c817d11661d3c7f988250c46070c37686d710aa47cc09e839f03a21c2a0e1c17d0e9e4c3a0c2c73511c505f61b188bb06d60d8c18b8ecf03862b640be913105560c1c4fa8a1f030a258a183c363062e070c56c817d22620dac1558ecf02a62cd41ac85330e9e0c7c9cd86a7060d0d8e155906102fa0aac2028ad90386167c1b184c706b220ac15584050996054c299867e898f286c3168a1e863f1ef453189a3063e2cb21b1c17d05561014265838b071e30fc26381530a663a3c9794307827a179c86288252ae62c8a0bed13105620c6415a8ad909960aac2cf830702a614cc1b1893702fa0e3c23983570cff00046458e8f29cd05f60e1817d06c716241b581c30e9e167c46886cf02d60e3c1ab8000863714a43698362860f0aac3f780cd06b6070c56c817d071e2e8c6cb80ab016219fc1b4897e82fb0aac299893706d6054c59a8191019a3b3c3a7817d25e605141839021063635340e98ec713aa1ae4b71430786d652a418383931a9a0ccc27547ef86b6070c1b5874f0b3e16243f788d102d60e3c00046a7a9021a9a3f7c1c30d9f1d3c33ec58906d63b3c26582ab02a614cc09293b929022cd433e86a78d4e4e7488b467d86d6054c59a92f302fa3b3c155968129523834289870d060e49ec33e8e83068a0d0c36745e7a5d6468c4c38a7a8007179c9e680028fcf0b74763431baa324e7401181990132074e7338ec304c635320e1c153056a0aac3f38703063642cc29881c327a23e041b581d28fdb50d418647e786ae00e23decb31032a269a0e9c703061e101416c906f133a2f6201cc31b06d61c0c85982ab0a62070c9e88f8102a61ef41878f9b03a60b641048c8b18be00e419994428fc70514aa643638e6a0d8a3efc3591fed1f460c9824b28e91f3e2c496ec8f531b7436547a58aea51423d0c0d501b227ea3cec58b255d1e5e0a087be8ef314cc83593a729c25bb23afc5250daa05049e147558b16594239bc949040d1c7679d8ce9043a3b52317c62f2b891c2ea588fbd05ae3932380c07929e91a66815907f00460d2c15e8a7e80eb01d491e413b828604ea33bc6770a320f444304677a02612142b380b48cc31c0429d95ae8cbb084466f462daae614a4413881f062a45320c2c57306d2554c27b9213284a1ec452888231492061445c8ff30fa116969e2817e8b1f3c947cf821d1a2d15de18a933c8a83052493445099bb6374c1088dd0898f39dc73382111d3d12ce73b95a71b911226805936888e727cc4b08a05141a484c504446b8a6a52ba234c59f078910e6103943d2a0616ec3809210884f346c68784d51975104e8b3929087ef16fc15f43e5840e08142e38013057d0f8e6d887531b690f161ac800487030074008800900320b321aec2bf1c810b6638187ee859b4e84937418d95f22c2a09fce53058a395205dc8b30a4215d405d87b5104a188c081813f059a063499491a10a4215d43da882309ee22745df42cd916614842ba80bb0f6a) (ReplayFast.packedGroup 6 0xc74066836102fa09c4b27417d869a0baca3a40cd8796172c2e485c70b8a033209dc0a1011a0f2c2e585c90b8e171409d9397019a08040438631048d03369e780cc82770234265853302a6553c1b08ae4819b1f3415b40a1899614cc0a9808d2a9e15742ad859b0b2e16741e5870d0b8a16ec03482ab0632516401c836b06be45ac1a6830f0606502430780a117ee033477582a117b103362ae855b0ab20c7c63e40bd9a2e084c7a4408d811a05f409d858b017a1de438685cb0b9201a40a9853309961d0c0c880cd067a1a0c572828d0a3a3fbc83240cd8e861c342e482cd07a62b9428e408d819a02f404682b682fb033405e808d29f104ee06680bd011a0adc1b0870d0b96172403481530a66132c572851d07a641fc0348153099614cc3868ae50a3a0f4c2e585c902761f4401140cd817a023438685c700d2054c2998319019a0e240be96ef0fda4122066c03906ea0c6489891870556162c05e8779011a14cc265815304ce1c34034830f2156184c30494a901e60d7c2ac855b0aba02845ed90d700023bac066831e82fb0e243259048817b0a9c18e815322d6023429984cb04ce05f405e81d1802a4384079417d863a1c340a98201061a0cb48b540bd8c560c74386815304020c348b5833d041e14cc034858b017a139cad691f702fa156c86b417d8a66132c28e860d0b1614cc27393970d7e112c6ab87b6817b08049cb831d0c56091c3868153061a45ac19e816b0965023638681530a66132c04682a5063a08048b5808111864e5c1868117048e0cf4998860328263262046c2b501190286202945317b1023629980a1237e02f4034858b2b5a139c046870d02a647dc3ba904b0772199a05ec123023e46da050c58b011a1de415680bd074602846458c5f04be094c5fe827918d902860468143017a162c03491f72dda1d842e485cb02a60ab434083a30d761ae43bc853309961c3428e8189290e0f4c011907f280a0d34a3a80a105d607440948f0d02fa0e8a0e8c131060a074450040bd8b1651b2046c35f0b16054c2e585c90a66132c034808d0d724cc430386090ab206440f582ad0d3a2164011916f0516018a046c58b02a61c34034853309960234307860d0a3a0c1c05e91650ed20ea2183c1530a6607aead680bd86220c1a046c423011a45943b480690a66162cad685cb0b920f4c1dc81eb017a106c910408d86e2162c3bc81530b96172426580690286108c28883d30c26008c183816f06621d8c3b484e31fde47ac1b0808d074624cc14a825d09490cc60a181530e1a16ec03485330b165bb4198920c88470dc4386858b0ef2054c03485330996412c28e84232dda47dc3b744238ed20efc09686be877f317c64a822117c50dc6386815300d214cc2c584cb06e21d8c3b483bf2b5a108c28e8c3f025e1afa211c15300d2162c2888613011a0c1c0b68361033210121dfc70d06e21da40a985cb0b9201a429984cb075214741e983bf0286138c0118aa723d50efe0a984cb0a661c341b887690752147435f83b9825a04bc8d643a98ab230fc097812324410dc62c5877902a61c342dd80690a664594b768143241a0cc4185cc3f02da0c2a198c5cb0b92162c265851d07a6008c20d929720fe493a188c16d187d0c2e63d8c9d05ba317a183c70d041b0c3c196830c83d70644011408d8a66132c0a9826719e61c342e585c92a9e14742b595ad07a6028c8bf40698b165944034406d83d63452034c06900da486c2c58a7c80db162c0a9830706320e8c0a291bf0b16054c183831900d21d0c3ba83b92b1a132c299831d041a4d7c9d3841122664ee41db800d0d5e0c14b1982eb011a159c0c7834303b6045c0978d5b090201b4515430586aa52d46cb80b115d101a6106858b02a60c1c0a2800d00d20ddc0c7808c80d3162c0a9830706320d848c6853300e210441db80690eb228c217ac08500090a566568d65044236aa106c14522ca1b342c58153060e0c7418c8313237e14cc9d384112b1a0edc14a876906c211cc1064295828a459436691bf0b1614cc9d384112b1a0edc14a8c8b18be2ff412f820c852b1a0c2ad858b0ee908362cc859b0b2e139458f8a151436287c50c85710dee4cea046c58b2b1a0edc00480070a66139c1cc92d5129e1d0c0a984cb280a02342eb9137083a0bc4508408d8b8a099c21140698072167c1b881db0752253c3a193970b16054c034832f06624adc046851303461da4106916502da52ca046c59f0072463419687430b160cc414a81db0a66132c0a99405011a0c740b682f522ca139c96a851d0ed204bc182954f29ae0fbc41f86be860b0efc9af80090d7e11d432a408d8072167c0ed85330b16054c498803906621d0ca02859f065a076c29984cb02a602341599438811b00e41a9918d06ce167c19687430b160cc495b8295027a0c440b58153060e0cbc0ed8191272e145c386830505660054031830b1aaa008c20f84210d520234a25830916f61c6a188c8c516f6229a185c7690d721f3458742958a66132c0a987030dc64fcc8df83210e5a01241869299098e4d6a0d1cbeb17d101a601c859f06e2076c4a787430b1601a495b9683034608363b491dd161e18a41e587cc834700e41b883a90e8601a42c5859f03b646349cb85330996054c14a833323ea15ac289859917ea0c2c18881a3063a05b4106882d09ce))) (q (ReplayFast.packedGroup 6 0x209c40f8823207e4c2c48b852903c607940f491d10e2a0c4c18a86171d9e23841b38dfb048e04ac888816b053e0a2a090c00d003e229c0638a631255040e7438e6704aa3532077cf4b05263f7a076ce671d260b4476340e78436334a00fc01f001a031e8c688f8809b1aec0c6401f801a006c03881e703d2229c00f88c505ea0d64493818f28e9007e00d807103c607a4b19801b001a02ec453801f018e248c3ef89270b0e45e40b6800d018e248c00d80bb114e007c3ef89270b0e5b6444481e303d200141aa809d2c9e5aa4142890f015a0132063c00d2bc502ee006892a803f079c0f4801b00e20d9c1a3401d9206237200dc91d001b007400785d1003e0e0c006801b0b8617541c58203071e0aac04e81e3056a0ac444088df03da031c0e188a2803b4e840f381e303d20e1c05d801d05aa0b0477a40bb83c607a47888f8305860e1c7c940ab979a0272010c55527090076155809d1e0a3e4c1298f54802f0d54002400f817602ac2c5812501de16641cc839d099a0e6ca9f800f056a0484ac589210d2214a400b8571003a03943da85331046139c884815f0a3a1bd4010854b030e1df445e402181de02eca9f800f056a24840928529002e15c400e87b5104640fca3080d307360e7409095a51259007600780e7056a231a00bc0ab001e0ad463b8910801f008400b80ab051a003c00e8c77019203bc05d953f0b8203b404e81fb117e0d7c0ed8e8281db005c1b080aa8043005c05580bb01de16641ce833902ed005e00e85cf002e093c05d87550155005e007801d015631dc0648021002e03b4341818d054e55fa076c103001e00740558c77019202ec9cb818c81570a8c076892101560694042846e815703b415182a5111a003c00e80ab0192076c6a68911015a22a2152d46101a6562c348839b01de0e7409080e705460494494892d118e49b41b488770f8a04ac45440ab8156520405d42a3855602ec05582a329024f82151c0bb01de0e641ce82a30b120daa151c2ab001e173c2e0868f03f60aac18f82ab013a0e3c0e94125815604941518950824b0a94155831101760e6400785cf003a170403891c128ae031c1828124862302ac151895106ea0a92151c0ab054a00e4482428d8176162c1cc87692dd9040e357810281db02eca9f80ee817702ec077947d017603bc2568f0f12b902ee05d80ab01de0e7407682a3062224a4492891912221b44312890d10960a32188c0ef07360d2415180ed01760a32152c0ab12490a8e076892082071aeca3740ed81da22dc1b880ed8556027405d810312aa0d6c0558951115622cc2e985c10dd2003c010814703f646840a088111c2e0a8c43482630ead02ee055836f074603b44a880bb124903b61d1836f054a0c440768921118e24b441a8187104640fc27b95a5111a034ca3040ed854a0ad407643a386de22dc4548371807222921b7d60f01dd0a961b782ab003a173c1af874305490dbe1b7894312410dbe04288a886232cf41bd8b36854b093c1b68e8a81db03bc1ce839b01d90a3649688a91252021457c88c6815703bc055859928b60ad447d40ed92ba03b435a8484835b0e3c74141258d1e0c7a055c1ad051a0c9c155809d0156173c00e82a506a6093c09242a5835a0e6414693f301de1664a2d947f06de02ec002428d835a0aac04e80ab054a003c2e7801d0b8207ec898828d049e1a3c74141ad81de16640d640ab81de1664a2d800f0042007400b80ab03960724490808521f102ae18881d70556027415280ef0b32516c1cc800f0042007400b837127e60d7c45986fb0746225c45b80ab2be10dc618882a5051a0dc21d1c0bb21f10dc62e082ab0b9e1a3c00781fb071e0c7a188c31103b50dae251845a863f173c00e824f03190c4607784ad12b90c1e29f90a3280d0c160778399073a5aea152c0ef0b32516c007801d018e0aac47d428d81de128c4ae428b9cda39ac1618e4e831b0a346ab809c816758d4733409d813a0c1c14583a3062257bc059409d860a0e8c042809d007229ba04ec30507460a2c05d95ef013a437c01c818c816702cc1528305074602ec5824311813a0f1418243078746437c14542a585160e8c86f830508d223da145c305060e0a2c04e83c505160c444a0809d054a1bb459c8ec686230c1c3c8428b87460dbc183874f11ee2c14183874f11ee2cfc5a186f7060a0e8c188828b0f5a0ac42024311860e1d3c47b894f0b1623c447983a3011a4774a2f4307860a0e8c042803914de0c1c18283a300720c4404e8a631616437418283a300720c1c188809d14c62c2c29495e5104a43141ac8987234604f42ba8187033e02ec382939b056a2c0a188c3a30a525794411836f161613dc15a8996860f0e8c01c8b06860b0e8c15a830712c60dac50d82a513360c1447b8311063e15e436884970742485c30c87b686d70a9495e8310863f55ec50a43118622287c8c68a0e8623285c4b18697063e28642d38310863f258c18f8491054a266a198d527035f3ffc0d7431f91ee1cd418f899b039627d4a8084fb115d0c7e1e3950106235ba44fa430794320e8c01c8a0e860b250414542a583ae0e8a145c8b3074509c61f884010a390806b2b82011e56096c774420184a609847b941eb923a04ee04288a6819b01840f740a183ce4c9a046c1530a66162c265808d2a9e156c2ae80a10276) (q (ReplayFast.packedGroup 6 0x65415689a881030aac0428a81030e4b94038835316a62d3c29488350da6493441288272466052427e8533103e04f438c928706260c540ed817f01022b82245c2ab010a2a041a988b716a614a441a89870da649344118825104e151c58b84fb09fa46a487a881f1dde122c23887190e2a1d5c18a9270916f0aac04280df150122c65e58337854e14fc19081530ab21c0c10688b125e6430c19b803b298622b49ad48b1855601c415681da8ab35a4c1cb817e866f0cdc15c86c50e060c840a990db041a547429f800d25e6430cb3a80570076138463386e5004622c42ac8281116b507c05348b18ad642ac2108422915f424499c9696915b308461482c3184d20864108e9e81c30ca4070488d940222345798a6715f22bd2455c53f0e4d22a60b88896914f1adc4dc83a11375061651b8a35145628c40c28a2c914b1da400e44d59dd2388c1738f76837f04e419a832d037d0c461888a0088db0aac26a846d171d228e1498ed4913f31d462f82d1193916460b680ec803b007477a85911f1922767e18f1505ce38fa44bcfa31ccd224e7908e45059e3e1a2c8c2e71c5913d62c884f4911b01c4577488186a6524c236487d80e22df243bcc1f18220b3c612486f9842304c1678c2684c721bc77082631ae921be12b825d1ab921ae40d903c90d31ae48e94867a0ce17d433f48658286008a430c5f92ba657fc138456590961594ab4485d8bb2118230fc5db0c02086c30f485983061eda429d475069a0ddc84845e78a7e179a272c5c5083213923bbc58d0d0212f4159868b08ba0084a7490710eed20fe0428b989077360469982d31b69197687491f28cab386c70782151c650946128865c86df094432a40c384a20dba039c25100e50276061809c801f003c04e40a1814202720d5c251035520deae4809c8c6718cc04e40bf817e02721c0c38101390b36166809c85570aac04e423384a208ca419c251254920b612891a68cd30944334418984a2062228fc2510a3d10fe128843e905709447f5481b84a24e5a409c25127912046128927a8ffb0944a9746138c2602723fad6210139047608e809c8fe74a3c04e47ef84a2417a3f6c25128c91f9e9b8809c8fc70944a4847d184a2503a3e6c25128d11f1612894888f7b094489647b984a24c223dbc2511db91e7612889388f230944996478b84a2467a3bec2512b511d7612891348eab0944af5474784a2331a3a2c2510f151d06128908a8e7f09449e8472d84a247d238ec25126991c6e12893368e171ee404e46fb84a2541236bc2511f811b3e1288b128d4f094464646a595ca027234cc25127811a3e128934e8d1b0944856468b84a24132344c25120c5196612886588cf319e404e468584a23fb213fc27f013907ee12881fa85070a0c04e427b84f60272143c28701390d861b0809c84eb09d404e427d84fa0272140c28101390a16142809c818b031404e427784ee0272139c273013909ae135809c84df09bc04e424d849a0272136c26d013907d612881f483ef09440fb41f384a207ca15bc251056d0ab6156809c854f0a9c04e46838d0a027233fc2510d1d033e12880ce8cfb1a2c04e41f183e202721b2c25106c9092e125809c8cef1a3404e4663ad52027206bc78f01ae239232ed27b1c760d042c48fee8cab047c8d3464b9a9a0994761464585560d7c663463b83be39820abc70302ae0c3a007c00f0f39028600780a08c67003c34c4631801e19da316c00f20ad01f6007807c817f003c05f4413801e104a166c00f0599123e007848e86e7003c1b9462b801e1fca05ac00f0169184e0078a7e8c0f003c93a4603801e44da2f3c00f190501ee007807a8baf003c31945d5801e4f5a2e9c00f224d0c9600783248ba3003c76b45cf801e198a2e5c00f0e8d172600791dc8383003c0e045c1801e48ea2d3c00f10dd163e00787448af7003c8a04579801e48022b3c00f279d156e007885282af003c0ab44e5801e4a2a266c00f20fd131e007863a8987003c35244b3801e1d02252c00f21911216007902a88eb003c430446f801e40b222dc00f0d11108e00785d68047003c0114405adea4df412b84a487a70f4c79182531ed90f4e130825b1dc10f1e10f82151acd0ee67d782651b450ea62c783a9043e088467d43a9a37a3c121d1c00f023e03046eb439d88c2049c22c439b9fd247c21ccc31516a50dc61ab8a3486df411c0c6436b8b9a16fc155873f0d1d057e405815f1cc904fe1b5889f027d0dae6fe8dff058637da188c07106222bbc576847715cd0d262f995cc862301c41a9831115dd0c7e0ed8e9f03b62082188c46d2926299a182cc7b18be0b0c63a42c19d3e1f9c73342a5a2923aba151cf2f04aa36d2146c38f0556040c04e428b9fd23c4a0aac155065a489a10bc71d1202085c32e4235846a094c2bd42359e2209646b2409381263c446b282651e55024e11a80931f7108d61308234849f399c1298e86846b097c6d8419d846a0672101c2d31d39070e72582c51f1506b653280391dd505de15581ad013904ee6278c510ad504961c58f1282433d547d0825d1b11007e12a8f04801b003400f95e31245031e341809c803f003400f813b001a23140908927003e078c0f488a7261620d448b8825218a05dc36680c7024905de8b2813d25d60d4c8944125801a231400f859f125623e437b88a7106a) (ReplayFast.packedGroup 6 0x1fb6669825b19b90b5e16b8dce8fbf369412c8f688f3f094c60f46f3add63a046a282530512397a25cc4b91aea09947b644b984b609646d443d38e5a0cfa114c3d30971082e0eb807104160ad4b2482ab2db608a437996e50d720672379c22903ae082c37986b92dc91bce0eb8071041608a415a964905565b6c95882b10e225b94a5b85f10fda39f2114c1d700e20ad4b2482ab2db60ac495892b30e221bcc32282290f3e39f2379c1d700e20ad4b2482ab2db64acc38886f30f3e024a105c2b503ae1f7c29c820a8fbf01c4b2481d705565b6c73e8323055619a40eb964905565b6c038819c8f9b0ad4b6d479f80e6536a379d649055601c48a286f32db601348ea8b410b0e5924679945f07ee1d840518502845317ec11494fd0fd91e5612d8db0846b08d46bd43f78ca2164a0f9c1f303ea002c1fb47938fde1e1600494ea849f093c75647539982094c65e46b1a5be18f4254853b220200fc5a286b129a11d46a4f92948a870da42a142698afe061c6c58b1b0ea209a239ec3270ba915161108c5c8a8713dc41193bb0a8a150c4d2470f9d5a3b0c1308e668da3026401a46ab81f25b6a309d6492db50df63a486a306f9181e1d5911717fe42bc36f8419084513962de84e482af3b3c0ab417d8e8605f22d7c491108507f610c81fc82ef05dc0c6437186aa0dc22d3c2b52db116863a082828b2700d415541e983d21b1421145858e7a42ecae085a725b61bfc3554269891a09a2027c38b009d15f69d086128aef12346f7433181be1a5c1984549a90a277406f8984899314e40e5814f216a0d9c26441af86d21a5c0d787828a8346345aa452582d6102a27dcc4118d631fc12b8c4889af341c68d87531a3111f65158359170111ee514835916e910ce5c0849716e90fd63c281a6878f16144b343b188fa120c0dd909486ff28a41e28b74834f12b42be85ab0f9a583c0d3837f076228bc5488b9523ae2e4a1d8c5ab0f9a583c1bf83c7076228dc51a89f912ce13ac37b84f70e6a218c93484f30da615dca7182a714010ec62d587cd2c1e167c1d883c5152d0ec63e6960f0b560dfc1d889c7138a0da43ef43b18f9a583c15785390b0655d42d5837f078e1c443ca84ad00e202b41fa8ba1076221341ac8d8e876316ac25687950f9a135c265853903ce45d41d891f90c0e2d5a1fac0d5015a061c27b969f1afe0da43d387b30ff21f1c3df8879027a49949678547073e10cc24b847b16e90f1e5468a2b17022e0c78e89ba86ff069c3e684ad078e0dfc5bf906d095d0f1e519906d145d0dfe3ca87cd0a82069c1e384ad0b560fd490d91d315222e5435b8b6f06fe0da406a80ad09f50fd65cf89c3152a0fd4056818701aa0da482043c78a7212b42d581e7297e1e4c8ba816502d601dc5c8909d1a160ec4a6b90310c0e1b0438741a78a8214e43e6879509a6069c29294bf0f3e54943c9917502e24dac03b85bb15e208244e18a9516fe28cc9648d0b015a035468f83c71a4514960d387cd0f2a14945bf91d3169514963e685ab0a4a2a6451b89c716ee061ca9e4525834e1f343ca85251386474c4d44525834e1f343ca8525152a474c540452589a6069c3e68795095a16ac06a83690a4a28cc51484970742474c1bf8de31f7e53041de452586d203540c3812b0f8243143cb44fb892e378c7998d98834f1f34b0781a7152e28d45c088bb1389069e29285390f9a1e542d581a71532457451b44d782a62d5a0d3c593034e149440c41a78e6a1bdc36884d30b42149427b8d7f24d220342a4818709f6135c51581a7073e45d451445938e6a164c4dd897b12ce54ac0c394de8a8314e43e6960f095a16ac95e90430b5e154c45c8541138e27144bd86b713860da426448b98a320544685847e8a8312b482187cd2c1e16ac45c8541145e2a445ca8f1d1725150645c87cd2c1e150454b8a35170222ee0c3875e8a8322e43e685ab0a822a345158f1d1705150645c8525095a14e42d78553257a1f342d5854110333fec4fc45418da2149440c8a3709d61bdc39a8541099120660c380ad278616dc09e881927da342c93048b9895a14e42d7855320864af43e6960f0f2a16ac5ce8b9f17222a545bf8a330e6a061c05695990b6e2dcc12594bf2a1a49823e6c4ad05561cb43e6850503ae56da3cac4ad0d6622dc295809f0aa61e5240cca2910322dca426c3f5092e28a454588199e3a2dda021cb75170234c44e28af3008621322c2c3c5138915f62c2852a8a9b12b445b452b8a7216b2264d12f11922b420d3c52b0dee1cd42c9857d099239a440691090a9a20640d39238916f120c240850525f51c6e04f871a90b302145004757946602145cb47199b020b14699405f8a02017a38ac15306421c0c29f951a8deb0944b6d44fd96a20214510448b938202144b3438d8672216218dc31b05ba0b0c638431b98b60b1c62242d198f20b4462341959d4a350c12f8e5c822715cc089408180e20d4c1558081032a021452a831b0b320e342948a632ae61b4c5ab8b95104a209c9198153103e04f46fd8af5062a55bc38c8b770dea53521c6c2ab01020654042838c86370aac0408195010a0c6c1c6c38d173d0c6e04282ab14c655cc4c38a99171a208c8d882ad138d06561a98a33063628da040c081231a0aac510848b16990206155955914422d4c040949b01a62d3c9e385331696))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9476a821b19bd0aee713849b2769098e41d825d1fc23e2c1698e4a84673d4471182d31eed03de07b89c6845b00342e988aa81cf08cc116826304ba039c76442779e5a3dd412a8db284eb01c4b6d836503b610fca4b42198432088c66842339da63c8c10d8cdc845b35746a7821b074d07de1ef8839107a1fac3cc8ded015e01620efc5b502465b6a0ecc099019d06a63ec819f04b63dba0cfd19702bb3f843898fda8227201c238407ba1be01ec0cf815d2c9216ac37f853700e2597c42b81a901e61a4c08984bf22c218f487e87310a49044e27488a71bb901ee006807b022506a6038819f2cbe16ac42b80f302ba1a4c6dc918d0d6e05044b2419fa1be067c0ae8537001a16141ac88571389067e86f959e82bb597c86886af01f216ac86f869301e6067c3a786ff02ba14dcb24811309d201c40d481d90cda37846f58d291be210c423e41d9a1a21a7c2d5800d02ba1bfc29b80710b361e1c2c78de72296474c356909102da58ca0d4d0d10d3e00340ae80f92c9216ac37f853700e2166c0d4818d22a61e1c2c786b507aa452c92b855102cd06a68688749001a057408980710b1e1ad46f3925722f651c20cfc15d2c9216ac37f85372cbe00343a4858521be2a5c2198a3517162e040c383ea82bb1bfc8b0915f0aaa4b6c34f869b21fa2b4c31e84bf00e217740b68171081641ac2fc81e92c65044eb2486ff0b06454495f800d0bad03de0ae81d901ee044c0cf835f1369067e0ae81d901ee26a4089c0850aea00340388353007225ec0ed89c5030e524c1b086b7011a206c4a78363138620d441290c5033e02a4260845b03a503de0ae81d9010a1d3c07b803906ca22c404040f79352076439a815d01ee1adc299808506a60aac4bc81872b3226b408987c1104a21ccaf294ad09e613c429381a9251226ac2338691228626ba0ecc15d12ce00e44b2415d80e21dec3ac896e8237046c44580391105046e445889500e20dd444d948310f60aac1ad80032db6046c44740bfaa8a09f2053c5d904f5027605384cb259202742ec82870abe154441b409d813a077c0ec855103ee132c05392c903c6157c26883fd08be315405f815d20d5027604e855103ee132c05392c90abe3b9c41b41d98a16140404e80a709964b24224840f010e41ac053409d814e0fec26592c903c6157c26785510a02176483582ab045a131c0ec8679241602740ed8c3c83bf556c0ef422d84ea09dc79441df8996029c96481f70abe154441b856103ee158c0ef41f78bb2029a0efc275069d07662b18561099e13441a6834f06ee0afa053c4cb09a256cc2858501014e103435e8408814f00f44d8856103be158caa2826b03c6157c26880770046029c0ec80150599076611c954503be142c2809617080e1fa41cb84bf17ca30cc617843103b1077e28585011a4e09f4aa2840c83b3132c6178c3908da30420e4c085173220045c741ad835a4d1c0e441ad983e06b471d836510ee304419982e703be30e43b48c32835b07640d6879f1855076642181c98cda077c61941ad84f231aa001c00303ae07640018391071e07240d687cd05560aec12c82b503ee00e41b6823305621ae435d82071eaa3dbc7b58f31043208b21b6c0030712072415587cd035a0e3c15d82591eba3d8c32286af044e3dd414e8f3083b30aac001838f035a1f341aa82bb0b3e076456c800483b3072400187cd035a0e3c1558355057607649e542bb855600043f48f5c846b297401c8a2683ef544c52380af12dd072635782ab0f9a06b40e48003071e0e441c482b5056208d4322867f03ee001c00482bb0c9e1ae435d8347298e1f74326818f27c658342a48d288577517496341c9835a000c3e681c9055508d615585f7035a000c3e681c9871e08d20d6c003039206b40eb8002835b000c1c781ad0f0a0fda0d6c003056a19440f387cd05560e4435782b127fa1ae435d83890e5a1fbc804848101460aec39e874306da36ac6ce8d651b12087c0d6436d93aa05643b3836b04be321c645856a86d7317462f856a85771f34155867f0be614440ac854913aa34a20acc7d90fba097c7828f2f01db1c4c792407380121fba027c80b026e3902001c0030ca20aac1b5867f0be617dc027833301d9013e001865105560dac33f85f30bd617dc03987cd056a1abc9fe86bb0e5a1fbc24080190146056415d8555009e0aac28f836c809f013c013451f85565b946a68d770e0d0aee15d800305560dac328867f0bea17ccb76436d93aa22e215dc00305560dac328867f0f9a0aea0acc36d02b10aee15587ef0bea17cc2fb8e651166006400482ab0e0e051c15d4511864e009a1b5c0030ca2164c05280a310c60d7c19180090cf65164288851f06d60d14995451f8a22000c3288593001222ccadc83410a1d144600186510b260294051886306be0c8c00c876106d61d9c3b0838725461b1402791b886d7079c155836b280a172428985110d5e1ae41c3861525460bb428f486386be000c1588393067a3802001c2ab10c61f3442e80029173152468e486390ba1f34146485d85560ac434c47cd8f9a0aaa426c5f3273a43cc84680728de71bcc75348439866307c1308c2a805b0f7c6f6802d26d92066396879310b90aee72d825f0575128672f8d4504be3a9a16bcdcf0942098416b42ff85fe206412d82611dbd20667b482531e3d) (ReplayFast.packedGroup 6 0x391a11fc281045b05140288327008e0ada0c1c091176609220b0cce1059e38741108cb8828b051402883272b39051600680b900a21b8c19083270d9a14fc1b081610c5a05140f68183144205045a74183862601c41a982e90fc228845a887bb25d62a020b0c0b9008e0d8439f87690e4a1b8c190832706261b341a9813d02de058c9e28205028a07b417487e10f7620540b0818f2d5a597419780e682c301c41a98a2116a24bac95087c8828b0c9c023832115c1041615a959c80a3011c082873700a202e4ae782b515c2085c0948820820b014415a80b9008e14fc38191d30316054c18683370c120d94a19942d0dc61692028c0b9008e014408282ab06be1cfc0a288ef1f0a0e3c1a092c3102200d4a0386b91d05051605c810500a214fc7c0800d0dba1b942118145071e05e20a2c4cb001a0514270838f0706060428a8151099a060a082c53f1f0202e4023816106ca0414103906f13fe0cda082c0b9008e01c429f805126225a4c0388105063d058602394f880a302e4023839716be14fc7c094330f1a3e140b5822d22620e0c0288a651af9014605c8047072e14fc7c094331f0a05ac73880b9008e0e5c7c2803b298605ac0b088ad00a108b605c8047072e14fc7c094331f0a00eca61816b02c22d7c15b8361045a2234456881c845b011c05c83970a7e3e04a198f850076530c0b5816100e2167440e8362820b085c1b140b981720aac02383270e521d74b0486fd17960e6c15587290eba3c4a05cc22d01720414119c5911e2508b605c8105003902e605c8365055a08b45e581050a3e0682116c04717960f9405c832d2d7e0cd4082853f1fd21bf4395816d02de481cad0888c834301c40ed8896826b01c40ed8df4820b02e41b2827a817302e4337867b0d7208b205cc743233200346578361026a14fc2c2835f179602e4b6d87e30fa245a42f3801d065a2274275810510d902e61b081350a7e465405c804706be2f2c2028333003a081c570816d2c3104d65e5804720e20d8434c81f30efa098c3348232820b2d2cb088105016212545a7835302820e840d0933e820b01c45498b8f10fa061c0a092bb14e902e60238bcb0a7e582439490c10dfa02e480d828a81730d7c94e817f06c204a415b40478a7e0ca402380b90e5243040bf823f23e102e615880470bba146c44285130a1a041496882a300e2076c31f800d054e0d940c7876b094a1da43b184e50ad6409405c4047826a011c1589528874705ac410413586522f2cb0487290dfa08ec14540478dc64f141d18135028e011c01d85dd05460ca4381871f28990e8e3b583290dc614fc3b183a30ed20a8c00684a50b9e106423095b100922794a61948a8b9f18fc9f2876b065214fc3b186e10ed20a8c00684a50e5e143428985cf0ad602e620e8071056602e230fc6df0dce108a163c09911cd0b163e783408407080c1638e09058a3a42163c2c705be37f230ac36504e516566118c31184216545f34607885e02443ff45df99da097465344718bbe11c2073c1ed01cd086666d821f0431160683b886680bb27fc1bb8703064214fc0c7814f0b3a132c21482d900ba01f427095e88a3f01c427e45018b0241ba016c21b00a600b2210c42109171404519442186a6005c210851f091517ae11b877c84073a241018dfe8b7316e401a45c9adda35c225dd6ed097516e640d83408b2714bc30383ab0c52571a2b7c123033102960c98fef0ad60294202456189964b322a7c305192e317c19996f08a9301c41b14525828a2192291c137065a527c3c4451f9102061c2a7450180e228bc2808a36884328cc2108b908a23167403881db1876308416e8c288a0349545184081810228d218dc071172e02045ce42d186360b42210c07106a61d5c2108a9485a30b4463744f39ffa076a274c17f025244321d1c341001a0a043f1881102460e8a26cc60107be39e430f44c785564634153832a82af0c840ab4467891a119a260c56b06d60b9c60d449d84c608ca245c07115262a544fc930b0f9111c61ef860103ee188215dc071057511b601180a320711086a498b96878f165473b438d865e0ccc1c642a38a7e0ca4317419b815a15fc42f933f0742148a08ec7e70cee127208dc00d004503761518f7681b73e04211407581b61adc1e389c1138e03dc444896708da076c2ba897b01ba270c9dd85290a66209441389a9218a207c0c88a63138a162c3a18069011a253c3b986cd0dce47442118313062a4bcc8c28989027a01d4975819b004613341aa80a90496108445a940481bb26a41e389c112ce271c236897b03b6036c35b80f701ba2be44e240dd86424fcc371811d0bb2399206dc3c713823fcc41286230a4215bc4e388870236259c236814112f629c442a84d900661b640c38ff3104640fc2b783692b4a2b6c8888b0d01ba036c39d87390d2a51521e3c59f078e259c2cf801714a50cc61b4833088db122c40189a888cf15fc05695110f1e04f43fc92a8881b1304206445f8e8e0dc221fc08d0ddd10ce2dc87ed04c2094c67744319b9203f46a6422b84562df2206c967015e28aa1fbcdab1aca08546b4435d9e42097c6d3404f809e0d7215dc2bb09150fae7d082651b110f5625f9538874f154c7f2439981322044405437584be2fea1b6c39915c10d8e42c8aee85530aa462c42d385ea28c4b0f8a2a859b)) (q (ReplayFast.packedGroup 6 0x5b6c017803b0f7a41c42ec87b906460b140bc403b85565b6c3c88013005e00ec40893bf0136025c29985892dde0e2c0c085150d923c4c09980da80770aac0678199268e0e2c9fa402f805e0a044d8802f016e00ec09b80ef023e0d941b796db0a9e064c3a1809b0f8a1634128836b05b6306a077c02f023e26c401780b7007603bc1b280e70ed21442077c9b1016e00ec0774137936200bc05b803b019e31ec7aa8f0504ae3e8408f80e701df16848f840e786ca1d9437a402f936200bc01d8d891aca0b6c699816b1a9902de01d802f019e003415580b717fa36244d88d6502ee0b7416180031b6a3d843b48335273e18ac1a440b7936202dc06dc0cf05560e3c0cc40b78076000c22b8455016e47c425d8f12816f000c22782ab007600342f987690ce202dc06d8305056a1bd440885692aca18ac1a0403b8716004c120832b007605c411e816f019e3a1c05982ed05d60a92048c11f056d00ee01781711a9900be017816f0076033c04889b1005e0904155819d00e2076c74380b3065a004c757832b05da452201dc02f02de00bc0738171037e26c4059402f936200bc1d18f84805f02441b08091033a00bc07380130d8a05ac01d86eb0bf204dc15380ee826f0a0c0678fa11eaa3e6471b8649030503be1558549062a0c6a01dc2ab00e2076a017c0e701220a0c155802f033a26c403880ef27ea00ec09b9081028e58942698ebf1d6a3b0c733821f062d03be07390e121224ce40aa40e79362039c0b788a881cf26c48f8816b058102464d880a9019e0a3404840dd819e037206dd39f01b6573205bc0e71f0a036c9cf40919362033c05484050b4202a44d880cf033a0adc11784050d5e09dc0d18255114500be4d880a9019e00bc35c8404805f1acc122819d03560154017803f08060222017c0cf01520a0c4d886bd0356427c1228d6301223dcc7748f751e623d9c2f1864717be58ac4228211209e3d5492c883102de0f5c26984d50c4e00ba048c2830152358c22e8b21050601c40eb80ef0122192405b41d79f9a0a4c7a140b78556178c019866b108a211c82787a324b220c405b83d70936134c3eb41ab819e06ac84781fb03ae3dd414f8f3083f7033c6ec8df303eb0a4c6e941d793621af40eb82991fad075e324842f05323cb42f29581121106ae14180cf1ee63f7c14c8df0833b06ac4d8819d04aa04a473341c780260caa0cec1ab033a0a0c08a8df105323f7ca1182911e9506ae0ce89b10152033c7b982830252040a0d1c0cf1dd23ddc26a82dd02de3d520cec9b10152033c32f8405055905167ee82df1c8d04fe7e782df1c8504ce3b489e31099033e067826c824b32741b582e71839033e06781250e820512092c0cf07161e4c092833302663052092c0cf0df60e2c001833b06721fbc19983410266068a067c333019e05140ce8124819f0cec19c872d019e1c742fd8009006a173400986eb0dde1dac28181aa819f1cb419d8339065e0ccc006813f0ed6004c28181c701320c0c2de85c50b9a4de42b086030822033c817839d0246138c43741c7827e004c3b5872d06760ce41998473280a4de401a8341014b542c06580a4827f0d94099c35f06660e2c1c782b10e7e004c37684cb067622b409f84e10719036e00681330a62036a0d1c58909965bb41689076833b05141c5814506660e3c101814505560ac43be418ba5ce4a420a2c14504e6062c34285b906c9062e0a282730cd20acc0a28273031610340a2827306ca062c054814504e6163440c418b828a0cec199819d0316464c9a3883a833b18540a2418b828a0ccc67c883a82c328ac5199079145d0516199813584660072082c6570825039e7c295cd23e1032e6398c5d059e306a012c2c305b600947c140b98a0e4be2047c2370cd101760eb805d05560034047882b03f607d4004800b0ba1023e05c807103ae0aac0ce82b50c260aaa02ec0cb00e201742fd85f70ee20aac3fe82b52c92082c15585d905621df440988b313aa023caf8835714bd032e038805d0bf617c415585bf0b7a00349868537064a1ca40f98391070e460c2d8405d80ba02e6a41800280bb16f4155807100ba1b44100405d855601c4049405184be0b32023c61d0fbe099412d8d72802714fc02380b900ba004c38191d30642054c0288337041a0d94304838f1f350146023835f01721da4371853f0026054c190855900ba014419b8333065a0adc90781230809004e02880b9008e14fc99c90912ab60ccc009800b029a5384065876906be05141b084e90e4a588c0d1951515c207b407381290c75032e08280b900a242440a6800b00264ce429f81350e4a032c0bf413581720144848814d267204d41c78c16826b014402383e506ca0a04038805d03b60d9405c804700a2424400594e10e22165405c805100ba01c40ed88af0e4242440a6955b0a7e011c99c817b032e0d94141833304e204d202ec05d2262147a02ec1610316053c2ce8051017214fc006870323a60c84b4385ed09964cc4242805d041905860b0818b80a202e40c581c7037e22ba0b0c047028b0d7ca7c40518172014402395ce80a308fc059822d047e02e40288725064e0c841b0853f008e542c21c814500e205c40ed816106c508fe116836100a208fc0b68e671a9a02e43928321008e14fc3888c3f1d7e10e41e34161859a33840b082cf042a) (q (ReplayFast.packedGroup 6 0xc5e00986f28453004c11442ff80260bfa188c0130e350c360098ade8617004c3ad430580264a8a061c01301850bd600983b882bf004c0af42ed802612da0bec01302f9003e009800e85d3004c31942df80260e0216ec0130fb10b6e009867283ff004c0ff42d7802615f2169c0131b210b4600994d8859f004c89042c780263ac2161c01328f5070600981c08583004cb4642bb802658ca152c01321dd0a8e00991708523004c9d0428d802631a2145c01305ad0a1e0098c648507004c61a428180264d0213dc0130d4909de009938684eb004c6ad427380264e62138c01310e109b6009846e84c7004c625425b80261dca12cc0131f59095e0098ea284ab004c3ba425380263eea0c6c013031909460098cd8849f004c6454249802638f2122c0131d41090e0098c868483004c616423f80260d3211ec013069508d6009834e8467004c1a3422d80263d7a111c0130725087e0098d968433004c7d9420d80263eda105c0131f25080e0098fbc8403004c6f041fb80263e920ebc2ab06ae0d5411a41c780263ab20e1c25b1eed06fe009919680bf004c02f94a6835b3dac12c8da683570e440d1c013049d06865b8808514510676091806e8333004c75241938d02004c10086628317004c7ae4183802634420c0c5bb0b8e10fa0bfc0130e86063c42941798026435a0bbd5db0845029e00987250ee1007e15583eb003e205c13280a71a31007e155817704ca1cfc00f41779b4236c46d58cad02bb13646b441559ede09646d540e381c6017403a807b1385038e10580750416038a000c013000105160098d06821b004c086413f8026341467f8ca50c8e330a086c10d00aa492c0c6413780263d02099c0131e2104960228832823f0f5cad840f780263ee2077c4e309c20b1a076c0131e423ecc1298f6a8127004c100868d0125039e57d803915c503760098ea681b7004c10080b1802601c404c88111abe0cf4b6d964901621cb432c834301b61134251878b1132076c0d68c350ad5036e05882b7002601c404c88110d1a202c12186be81a3004c3b840b18026024c00980b104010306009870e8163030405840cf86aa0d5c52e40c180260e4438740b180260e62027c04f0e510296009820080df004c37c404f8c7e01bc3538bcb00264294027406f80de01c6009809280df18fc3ae405f80be3dcc1328d7a80bf09643ca40598a6610442bd402f843200ba01dcef91e6e08547ca402f99b600bc6718cd6805f0884483401f9a323f2c7ed8db11e960574238401380260ab401d401380be0d9403880c1005e01bc00f80590ed21bec06e82dd1aca004c35c80ed146602c45bf4059805e0304067840500b21df2037c02f0182033c037802f02da030406786fb020501be2f5840480b30acc01d401f819e04846c48f550df6007a017c02f01a200ec02c802f0182033c081402f80be0d940178769002600ec006811700b247c418982b30b46071c4ff9165084101661598698805f017c02c832d002603040388365007603e401780cf080a176464f8117025e358c20580a509da12bc213806f03e646344ff84210622088c0a2406f819e101464f85d9041e08dc090813f00de0512052d5cf0e3a1dac344903d046e089c23193a680b3030402f83650e8600ec07c80cf01b6101407395cf046e048438c80a500b2070a073c0cf0939036e3b688a505661b5a068c0cf0331030606080db00750306038805f06ca4d1c3b480c106160342060c03b0246017c1b293470ed2225a038c05f06ca1d0c2c6807101ce4d1c22287690182229419a8125211a130464d40c180e2039c22a805f06ca1da49a3803b018216343a18e3b0976172444f908c81cf00ec03880db819e15ba05bc5c1246901c602f8365019e01c4340840481031f3c0a340718076017c3bb836480bf0ad401dc05f071e017c01d80cf00e20d4c0ed9427002602dc17a808106ca063c3a180db0916206c2999405080a1da48b292b502da11042068d8881b7017c03881db00261d5c04083650e86063c1a980b705ea03dc0a7803b019e0c4c510831506ee27fc0e6854906a2034c8b582d30026033c006858d08b61014435876e81030d841a9805f00e2076c05b82f514620d4c02f807103b602dc17a8013010102de02f807103b602dc3a28364816f017c03881db0e92053c009802f019e38c494a85230a0e131c0bf40a784463f6a02cc0a7019e09ec12e8f67193e3dbcafa87f10f360f7c107822700b23cc2052c02f019e33c412e8d1880bf00ec01780cf1a9a3a1c667805f016e03ec6e480a50206399c1418ec31de61f6c3e5899f244a568484f8ebe814b029413d40b781c603da052c03b00be033c1b281990bb2327c15b87690df608dc39484ed0a1e5b945c8405f819e0aac0cc885d020500ee05b803b014a017c009802f187a30fc06d92e702f246b40598313037e04e4196851d031614cc376842106c1036e1408c3f019e039c0cc40b7850200ec052805f06ca1e44b6d81ad0e86464c2228455292e1f3c9df81a0814b0a1c3de934706ca5b6c3a1919280bf0a0401d83652db61d0c8cc803b284e5b6c1b2874304a2163403881db031e1e44009802f001a04cc9a2805f02ea090c18e90910196029413a8b2f075e0aec449405f8e8600ec017807100be4c447c28b2f0a0e4244196950f0bfe27fa01dc38f0556) (ReplayFast.packedGroup 6 0x416380f91466592411282c9152a061c0ee8e21173a09a424682d1058909a600082c901f20b1c5198a9503ba38845ce80d5030e5924112826905a316ac5cf969f0f8243141ac91ca84d303e416280f3180a09a2164c1cb058f0b2416382c485930b24abd82248593000451980ad095a410c5c885b7256204aa163c2c7264a0892163c00114664ac403d8c43173d0b160008b88856b00045cb422580022dfa0eec0012c922dfc2bf84ad097e2e24095846705562e420acc41725e204aa03dc00103ba05a42cd96490b5601ec296858310ae0564112874925de10d20acc00100f6215c071964903ba0ad423395ca80f700042d5964903ba01ec0b4812b10ae038c0ac8187058a2e245bc875f17090b16000853901c65924b0882c5095e3a34a888b4f00ca019c09e954701ad0b1600080e32c920aacae54159800216acb24807b02b10ad600085ab231a2d320acc8c5152a2a341128a8f152205649998a96855702b43c783a10ff254ea072c00101c90776000959e83831fdc6b641af800228820d0c06701ad05a6407837b058e43b4351957d0ea104ae0d08001025626e40b48a8b035e2dd4b5785a716e506be00081af145211a40b441af8002570a0d0c001025626e40b496d3169104ae00081a102562a2c0b4859f234a0dfa0d0c00102562a2cb32816882b3161c2d182d08257000406a8a29034a05640958b49231a21b20acc00102b20774514818702d21f0486291cb2c922daa0acc00102d206845b7890b094e2dcc0ac81c116ed06860008a29030e05a40d08b7300f62ddcb4f87c1218a59243cb8b6a83430004514818702d259243af8b6a82b3000451481870dee35fc5ba80d502d206bcb07815882d300045a4800102d228a40d08a8b0aea0aac5b9918d16ee4eec413881f0a52298c9858b7516de1d0c2c5825b0d9a474418a8ae71bf604f47718355054d0aae0008b49000246345bb816914520684545800112162be45ba8caf070a2dbc2ba8ff3104a2f2c311930283ab0acc06b416980022dc20acc00116d9035e0ac918d0002280406b836314ce2bbc4708af502d22b8400083690f4a151c57c8af3030e15d40a983210e0607544118ff30f6a2bb427784f10a4e136c57394d715d507560008369207e13dc8888dc52b4a26243488aeb01a612c449e85d482d3000406b836314ce2bbc5008af502d2000406b8aef15e2280441a88250c4607548d08aec83ab000406b836314ce2bbc5008af50e862bc441a8823207e05640c388e10b16023412d861f1b8a0da427b95a515d644444c480d3083a1a44a6e416995f22bca06bc001055605a44c485392c922ba40ea8af30b0e16b48bb84ad14ce035c57541d585560ad43bd846882d3287415a84c511ae0754916800115da2bcc57884c902d10ad60008af50002463457042b1800203e415b42ab80022802141c001107e28d20d0c001034108ae0f4826c8447304c1708c208407080c12441c3838606aa101c2e7040507ce03381d683bb000423d41bf800206fa0ebccf519760b2c0a241c385c60b8472641ab9e5e04cc1728e1881270004006853f0b0a1bfc03d858f0e4e1cbc92e90d10bae4634194965f0126017415681db01e61a4c0d5933922f636dc1708dbc812700043578093055a06fe0ed81c681271cfc04941ab800203cc3498dc105960b246db96931b7906a6000822b093213720cac19505920b8410a9373267238120cace4f05920b8473593391bf1060e0008b5482b30004570410582a6053415f40ef82460a0a073c123018101760008370803f00045a84003a1da0dec082818280030ad400183910002039c155805d0d76065400f8003038e1d5418c843106aa259202ec05d01cf007c00082ab04f2030202ec00103a60aaa013c74304f20c34b6d401f8002000c0d582aa800700041558003014a0aac02e80030002036c013801f00e253fc1814027800600041558743004d000e02e8003044606a400082ab03160cf4077400383520004155818b003e06fc0e1939f0352000c00082ab0ca20d141a191f105621ae401a816b02b20024162834101ce530c26f8bdb0b01070e1c48001046603be328800305563e1478986bb006a03bc1a041bf803e000c00086870cea163489281bf0ac21d0c2c6819305560e2411e855d0f6d06fe001858d224a007c00186870cea07a4000819305561b14377808d057e00643f741a9835209e40df8389046506fe02e801f0006000413c819308aa115c155939f0f225bb49df91f083530aac00082790345009e1868024803f007c00180270ce21ae400685d3280d067e0f3818a803f0004155801f26520096b6d8070803f0aac000801f03ae082c121824f02662a7c012400180ba06a400040cf85ba067c0df80cf038506a615582b11025033e38981a8809f061c302403984b209947e5401f8e521ae4027400180020ac432240018556551400080cf0072007c15881f2803f217415595450002327c2ec81dd00be4164158801e83bb0aac1c382370cd208ca009c01303b900960098024809b004c02643378026117a0d4c0130351067e009819e866b004c216433380263c32023c013008d05660098158823b004c08e41c980260722197c01307490cb600984a0832b004c0ca432b8026210a193c01309f50c9600986b08647004c219431f8026135a18dc0130761)))) (q (q (ReplayFast.packedGroup 6 0x12b4b248043033a0ab2021d6db054e010a01ec099095a592404b85870b064b24072810f025600f442b80e3061a011c15380d700ce08d418f8042846b025c2c1830d0b0e155c2aa917b0469011e151823b008d0c3642b83f4807b025c2a984ad061a11fc1e8803c861b015401ec03d021e08e442b8088821f592404b8583259212b41e485352a66585c20340e5812e161c2d5859f061a523c18c810f257a041c07282c9078a03ba18cc30d012e59242a984ad08fe14140ef82ac861b5924b6d827c8123072c2d940478026011c25c83db07c2177c6864001800202420b0c00102c10c260009444860700042a042fd80020db2177c001066d072600081c885cf00043bf42e5800211f2171c0011741061600081848087000402142dd8002509a16bc00109d50b460008a98859700045c542c980022a5a163c0011a610b160008308857f0004a1f42af80020aba08cc00102310ade000884e856b0004a5541db8002076a154c00111890a8e00082b6850f00045ab427b800223e2139c00116f1098e0008b4a84c300045be4243800226a2102c001145907e60008b8c83e7000454741ed80022d320dec001170d067e0008b94832f00045c7419580022e620bdc0011725058e0008b80827300045184135800228aa086c001146904160008a3681df00044fc40cf80022a4a058c001150102760008b9a813312b435788b727fa026400a82730a5502662da85b30a0a0bf204bc4ad0a55006632880350eaa002400c939080f3399c66795a1044250b475f407585463f62037c00100e9012e037809d008a025c03c804b0d1501e604e804500f2039c04c409d80f201bcb2481c5097a00040c781db0c9606fa03cc06f08aa19c42ec855d0ac615a42ab87b70315012e159804a80df1764058807900de027203cc0b10ce217d403c806f0bb2033c0cf85d30bb9033e058806f08921764340818b068a559409a40b18bb201bc0384079800201e425e82b6813b02745fe8c5f04be093a04ec441016101e603c81790d16027406b40b180e2114483b836b06ea090a04ec05d03da04ca03cc68b00de062c03786670d0217d434581e70fde0024242874b068a01e433386810bea1a2c879813480f301e48ca82bb09c61bc203cc53b23c101be229845500f2027434e80b10d16048c32c806e819714649ad40b1856602762ec809c814f000408380cf0d1e4c4204ec455008a026681780a480f3000422a8443089601142298503014e142c26884cb013a0c9c05881e70132036c15b80231d3601e49ca40b1814e02c404ec4cb013a416a058c45502460caa053c4550886114c8c8856b0bb203bc00085d90b3a03cc05386931812098460040a78bb20114131902f050d01fe15980b0805f0ab45298001012601d415380d70a7e031c06886e10db60b0c13d807f031a04340958067027200bc9888721014e0c8408280cb2a06058a082c001067a041415f955b05ae05ec28e83cf2c5a13ca0b1c33528f233541658cb6805f0004153807f018e0634086813901ae024c03a812b00ce14fc06886e30db656c49e2811d055200bc053832102da3fa4102833528f232f2017cf811a2a082435e802e8273031c06886e3032e212429f80c701a21b8436d81391f02028209cc0d1064205c484880b2821b000406b80c701a21b8436d800d058618f419295e1027250c40868163056a05c40df8693032a36f20b1c661014104e6000800d064a035c8e986e302724ce49e28f91040a0cd4017947902c605b40de86931b7904e6000853f26220ad40ed817b027202ca03fc001054e14fc06380d10dc25a4c0fc83972622029c0f9906b27020ad40ed807e83e7000429f80c701a20a9cb49839726221b840fc800b0642424406b809300ea07cc0954275809a09d215ac63d23a60a5e00084fc83d700040f54269800228dc0428b9a844b102c09541dd9d7e3ae41ed8eb48363021c0954191811a003a089c7830f0213c49a441078002041c4e18113152a17a43ab41138002064414b944b173e0b14519818701be0cc46e286050a8e1f0c27c81128323000408389c328fa000415a819103ba2a545198521020e270c25881b1058e04ac23b8224832300040ee8a95020e270c0c8812b095606c20c8c00117222d4c8c68001020e270c80382b50a4e09a4519857505de208c81f81dd152a2d4c0c38923173e0da457c95a5173a034c03481912c4e4442134c269090e000408396a5138509a6134812b090e0ad424a8527044a0b1e0008a3303ba2a540c3810713865794411903f16a60b1c06995a52ab22e7a163c001082e4924a90869112b62e7a134c001090e07740d88a9483bb000408389c3291e1d5a0d8c00103620ad4083947d138506c60008ddf020e270c49181b123f618d43148578836300045cf800114662be45ce8ddf0792041c4e189230a7a020c8fd84090c52159c1cf81b10d962d4a0d8c00112461b3430f865d1721041e0008a331246077415a8757152a061c1638107090e126424d8225025606c45cf8af92d3e2e7481f859310463fcc5c84107800207743ab8a951466061c15a8575020e04ac5948268820f000416381dd0eae03e40ed8107044a127c75c4107800228cc0ee8757152a061c15a857501aa34fc0568106858f000416281dd0eae2a5415a849307ce09a214bc001052d09a614b8b9e83bb) (q (ReplayFast.packedGroup 6 0x38c086804f05060b240c381950aea0c0c1718b291082484c1b484f72d3e04ac165816310461f1c8a188790d22044a027c04f06060b8c086803d2c920b2c157816301ce04ac000806d01ee024416440f788ce0aac0bd40e7809e4b141908182812359240b181cf00da123405680d929ee201440487fb0f5e5adc1cf80912d9e0b1a048c87f07a9013e086830305c6041c37b80e7032a00f41658091009e0b22048c0e7032a0244b698182812301b408680e7032a0c0cb248163007a0b2c24680ad055e0b8c048839f021e54ea048c10d06060b8c0738195007a0b2cb24816300da024407b848d259e04f43df81030f6503de0738195060659240b1803d05961054036848d05c6041c37b8114812301b408880e7032a0c0cb248163007a0b2c17181070dee05ec07b812b097e024208ac54b132102460488557204e0d9c53b4111821a039c0ca964902c600f4165810705921e3c233880d234205ea087c7f9020746a4a7b40f7821a039c0ca964902c600f4165848d015a10eca5c819a81cf0c0c1718107021a02142ba82c92776061c411903f2d3e038e000806c811f06ac0e18202805f023c01780e70586038c371800104de09f40c98d6f277e0aec087909102fa4fd2047c0e701c60004151863f01ee017c0389545011e1a3c18340f78f7a009c05240e7801a19bc0638001091e0a8a071c00101a2031c8d982a281b714f409540cb9296333a05cc20705e60bec78940959a263f12029cedb038d00ae5f8825f02750006156802b06aa00040d7405180ba00a2000d18d055a0004015c0290252071a000c00106aa0ab2000c2b301ae0ab404a86b90d760004015868b19ce1fa42058029025621a4029402b8002025435c802b05ae0acc06b82ad017204a41d48d09057e014205cc2ad012a1ae4000818b0d761d5415980d70262474c0418107025618641964001812a1ae435782b3055a048c0008111051209e405c4095855a025407382ad0566204a04ac2ad00e20ab4159866900bd00ae01581172d5501ce042801e80a300a4028829480a7041c30c815480570ab4159805300e61abc35c802b012a000408880b98052035c3a980b904420c5a05ccdbd1cc60a6472840958056014c08182ac805701cc35d82ad0eaa09e40154073855a014c0e980e70559014e15682b32dce0bbc014402b82620454afd4029805200ac0298d2700e5014e015802900a601ce0098127012a5b6a029c053054608c40bf40538056014c073402b805601c4029c02900a500ae014802b00a71aec35c8012805700a403980130d6a03dc015814500a6068412c820d043e04dc12981f70e9901ce02f802b0be208ec151828f026e094c14f8199040100ae1139059054600ac039812f03fd01ce01486cf002500ae01486cf0d76004a014c0b900e60a8c0158071041e089c11b80288173012c03996da805300a410540738056012c159868b00e601140ec80a480e70acc34580710057036c35d804b0d723c0c01580732592062a015c6bb0d7200ac106821f049e08640a283e1020204ac03680b90a5e0acc065840e81b7036c35d86b90785036e36183cd07960fbc1e483ed243a00ac10482010432051415980ff00d9030e25a812a812b12d4185812a8057014c015812b041a05141f0821880a708340a2821b026d00ae1eb801300a603e415682b30d1608340998145005604da029c053054601b41068145026e0864080821f04fa038c099861b01ed014e00982a70096014c095905d012a002402280c30fde0cca061c0f71142030c16983e1027d025682e89992462036a029c013054e012c036802900a6049416d8015012a53cc29783b301e658b438081b906e6048435782c08243063411b8120812b025400380092a4a03c204ad2c92b7241d42fc80da80e701ccadc405380da051410c80ff040100a60bf81d5033a01b41068145026e086407f810107c2014c100821f012a07f43e987d50f321f94014941b049203dc4088284833b07540bf83130d761ad41068145026e03dc1298601033a0a9c12381a11cf21d320d0c3d70616012c82e419d81ee176c3008145054606744e88132833b09ac149822c805717840158664827f04fc128417f82fe04da0ccc117038d05fe3598253053e08040e38015053a07ea087c3091ade05fa059c0b305d639641708e0281cb186408340e385460a1206ec19904ae0f6c06e40138816004c09540b587be04aa04cc27f08b901be1e4812a80db01b403740978b16096a036d18d0485011e02a803f05d1010e0f280070022016c05a403d807a51f4071403d808e04ac07c8043007a0264256964900da14d41e496450911011e1eb80f9008600f404c84ad2c92011c1538c8100db063478781a6808f00f404c861300e1010e18684ad243600f404c818d095a592402192d9008a0f242354043895a011c4658042808f011ca99812b007a02640c684ad2c921d3c03682ff06465b6c0ef83e1056614dc664822880db011ca99812b007a02640c684ad2c920ab415380e322a6035c033809724ae154c350820900da1acc2f687250a9a0e9c0f48e7f1f0901b63a7801300da125c172409781ae1d3c095810719924c5a023d533025602640688043063e011c15682a70342038a023c03d0132063425680db05fe044409183e107ba0e5435982f6808754cc01e8099031a) (ReplayFast.packedGroup 6 0x5e29d812a800b0b3405e822109fd000601d801b0002008c01587a90a621c0c013804f06b2132c00b81f30b320aa401680cf02a60c84b4c812b0a4e00e41bc80050c721c5201cc04f2ac6209487a82d114d24bd2015c0010046009c027802d019e00ec083918d14c60b42013c01b0002008c154800f0075006e00080230f9200040118141005a033c52a8855009e1b5401340058986552a000c02d00760004043801b0ef60004016800506b200bc027401b8ef6000401c803b005a0004083801b0056203400791a1032d00ae01284f700550006000807700022be4034804e800301cc027802d004600041ac81be80e701a40398106801f00943a1800e80e720d4412862300f602ec012803b0e8646840cf800f8a66023407a800e80d300b4017405b8a16545a011c083010a00ec00b81bd06fa016c00b8085037a00ec134802f020e1bdc01281eb010a27fc1bb818f0e860b7c18280eb0572008c03481970f5a01ae15380d680b7013c00b8085037a00ec1be83c4802f00ec2328001002e074400b803b06ee000403680d9005a02c200bc00100da036401680170162005c4ff803a802f01ac000846501e602740da8017249608fa00bc09d00e6000423280f3036a00b405382690d2e0214b42962d00d601b401d80070022016c0ab81070dee08f411f8005002e0d64126804f0146025c0558197028e09840648d2e81470d6402781070302187c0cb8147207a49e40a082d51c2902760008465014603ca039c00108ca03cc05381b500e640dc021940b28224e34113818c80e7000423280f3036a00b4053803b00d601cca35823e80e702140ad859d0b761c34306830f064205b40b385510996158400b87f5039101ae053800100da03640168465007615a404e86530d5201ac307860d00e602d4079815b27ba0c3c0ba904a80e71194000806d01b200b40398377007502762b480a7000200b423280ad06ce027407981bb2d6209a204ec0a7000201b406c802d1be6027434b826903b502b62b4800100da036401680ad016b052c058c1db1b9102b6053800108ca03cc04287430071027601d8f53014e000403680d9005a11946e38697058a48ac04e40a7800201b406c802d08ca01cc854803a8147438401d40958c8604aa043d18d013900b6016807b08d2013a041c803007501ee8c6803b80761194041964910ae01b406c808700f612fc78780f30aee098a043c03b08ca020c42b806d2c9214e404381cb2bfa4754806804f055e098c143856d00b2041c40290eb119e123405684150ff654ec21b839f0cbe0e8409584bf11b5021e04380b0812312fc09540878076020c42b806d030e0364b248263050e15fc20a869700be13d4ad240838106038c01d80df034a119407c807383b655da01dc03b00e6020c00f828715f2013c0178077820e150c0714073807601cc09581ed00ee020e14b80b080ef212c20f855f2446034c2b281071bbe14f40d2827b003e49340a491f90e0a159c8fd94e480e701cc03b8083007a07e2041c07707ae01ea03bc01f00e60a1c03b81ed01621a8c000806d093603544488367201101de0b4826880e700ec03980b1003e061c2ba8b2901c5017e3998735009e00943854059891a53da01dc03d03d900e61e2804e805b0094529402b855a01b2014c03f005217f4964905d27d2021c3bc40299da200fc012802b0e6217e491893e920ea10041f88743018e009400691bf00ee4764014802d03220ad2016c4cb0a2a01640a6846d031900a604191bf020e003404380d7099601dc0b2817105ba076c0b992ef005206347c283150ad6196c30f8e8f0c160cbc19e803b0caa0b84765829d1e0100ae01287f2805306cc0734027805e041a012c02500020a8c01381e3047608e41138237005219b4b6d83d90d025924025809b005e116435a80d1014e05e42fd9477096500a600082a3004e08e4014802d005606b401586bb00bd00ae012874300561aec12a402b804e0004016802b0bb20a8c11d8039047200a405a80910256099404a402b805a000415180270472345411d93fd0bb2028a013c001005a009407b8743004e095435d802b0431009e000802681ef064cb6d827481cf06d40db8474814701b405a8091025603ec658403985ea3f42015c7ef01461d0c3968025027600ac12f8bf3031100b601c9649007200b4095800100da124424d80250d02012c80281bc807300b4095800100da00e4016812b000201b42488497007a09ca016c001005a121c1518681009619045ff845d0816106c416402da3b20004151806d2a4a06a2012c0010b16163401292c9005a121c2c3806d007204ac05ac2a3047208ec20540398936125c13040258b0e16342ab8039004a1d9c00096db03b6062c9fe814b067a0b3a01cc02d0b1a0094000806d2db6062c9fe8430804b16340008024805b02d405480f700e203dc07380b50b161634964810300520994086812f00da0a8c057823b044e3f6c7a58039005a3462086c0b501ce040c014826501ee3b0a081c12d04720a8a07bc6bb01cf02d405480e704320d740d6905927fa1abc38440e7816a02a44509545016a00a41328fd4816b163400096db016a1aec6d340b58b1a0004b6d807100020a8c2c696db0b164b2411c8227047632b4151820f0b1a5b6c6d08dab02ba36c2048cd9f1952368c20580b4809f))) (q (ReplayFast.packedGroup 6 0x128c00385bb20de00cc2fd81f1054a013c013831e806706340918004800f00cc0268007090e038c251964901860a9c06b80b500ce013c02b803f01260392019c04d000619f4003847901c6128c6e4967f01ed000e25180330006038ca0c806381ee3722019c4a30006013400380e3084a030c34184790d6a1af475a8d4d1d8a3b0c0658ebf006603bc04581212cfd000e001964901c6013400384a3016a013c02bc0df0226032413485731081000e071964901be015c08c82910005015e0719649202e037a026c6bb009a01c404d80c0809b040c02840458e5a16741e9926b031e0c44026403f8192044c0e093a2806316a404c402780aa0222008cf211e8e08547e94007800e01aa005c6c10dd1001e003808d010e16a400285a9000e009c0438077011a002610783a9077e0024649854517c100260f79502800f002c06c800b019e16a406f859d002200c400380ad0bde0a9c02480d704ee041c1d480050a7e0c8421c40078b52015c2238449008a00240038011019e002c06f814f0b3a473c35e804901ce041c07d853f007d015e0038031002216a47a780b10b760a9c02b40318022033c00580df029e16742d484cb0a6600c4003803f8d7a0a9c06b805721560012018c011019e002c06f814f0b5200fc0788031023e1ad415383d10b76170c2fc80eb0c6202e4031403f812a004400580cf0b52112c223843d076a063426580df029e00fc026c59d067e494a01fc1e70a66132c06f814f0b3a06d4126855b21564cc4153800501ad004601f85a9001605ac0b891f10bf200c42d4803f012a112c0c6843d088e033c005817102d6037c2ce91f11f0a03e4265926a8017002c08386bd00210126153950901ad004615395ab01ad002e00885a900160124022804c809302540c680d108965052005c0490b52079c03680790bf200c4058800b0dba175c15d833d068a424403d80a30166091203cc5a90092023a036c0cf005e013c02485a90892111c21e806d003a0a04092406d805e17e4aff82bb017649aa02bc0b701ad004600480110b52049c03682a701ae022403c40498b52012404a80ab00ae04ac2258128825702ac02b8049024d04a6125818c824f0044071811f806216ec90f85a9054e035c04480b784120012055c049088e137c05540578092025408f85a9252e013c02b921f01c60a9c06b8067063e05bc90a808880af047c02480950b52112c036818d03ce4a5c02782a7239e035c033831f02de048c04480570a1202dc07b4125987a49aa04ac5f5012903ee5fd8be101f63032067ca53019e00f4b24804f0b520a9c35d80d700ce049c022804d19e60492093c031015617e42c1852d25660c7c0b59118824b013c2cb803f00920c7c2fc80b10996160c93581d68247027c090c05501cd0476178896c800300040b0411780020b9a082c001030903de00087a081df000430840ed800206ba06ac001145d03360008104817f000407740af84fa55c2041c0df1d71016e24880be804b009402d407b867a09c202dc26f04fa064a01bc15101ed00ae01b802b1be100de057826e805737cc693848705160a9c01580c90b32120c02d85050a32145c6ec935b03e900ae1458647092212340158cb3181a374460780cd006e084c10e807b0106374c6ed81ef287900ae01580cd9ba2048c6f540c98002081205fc49b0379026e04d80d50d56113c05782b1014a08e4028409b81aa1aac057964900a20ac405f836f0f3a06c407680a50136126c24886af090206f2057c2f900a10256224803080a7033408b80c901c602bc158809500a50326066922d0226038c08b80cd1d72126403480c9014d045e066922d1d72038c24d8113800204e2066c113022e30fc61e8eb9054e1ae435980d71d863b1408e8e670242048c75a802b0106333c03c95a12a0608740668e9e8247179421583f28243044c75c8117023a399c15380d701c6071c0338ccf211e39dc17082111c1605bc74f411d8d723b0c15380e304fa09ac6a684311d0e04040f08ccf1d6a00fc02a80890055045e07186b9056208ec0604113822e047406480538096089421280e30562083c11c8113018209e402940c99d7e3ae434186bf1d86038c15385db01ae048466794231cee0854733827d1a9a117401c828f01923a1a090c2210202399c13e8d4c823b045c75f810703ba1864025806a822f038c75c8115814e12642468001027200f410240af838e0094355804f1a9a0d6c057813482273ad411282391cce068c49a40a7800204d2051c00105ad00a60518029014d044602b808881eb01a407a410f8a660436292954681f317e405640f78036147207ac09700de028a079c01700de029a011c023010a139a044c0f9011103c607c885081cf03e407840df81f2076a036c4bd00d90366097806c81ab048c03640d1824e01b2067c4c500d902ce05993f48033079c00c40c984ba181a063ceff23e101f6aef807c817b0f8c10f40bb8446090205ac02502390146012805081130f5c04440b187ae0eea056c3d7078102ae1eb83bc814f103c09540a3880e04aa04ec4090255025e254812a811b0fec095408787fa04aa042c3ab0255020e1ff812a80f70fbc095407787da04aa039c641025501a631e812a807718a40954039875a04aa016c635025500ae201812a804f0fe409540238a5e04aa00dc3cd0255) (q (ReplayFast.packedGroup 5 0x28a003c6cd0c4a0352002c01701e9000e01980090006004c0058019054e00c434181c5000e038c01a80d7000a4a14044811100aa0042002c0050752300ca1082f300850026001801300161a0c22e803900320a9c018800701b6035c01a80150022508ca108061001100460018013001600c400380e3000a00441fb817101fa142200ac00b0d06004c0018031031a00640f382a708ba001c071940b013e00540028047271e048a00cc00b00061a0c00386be8027002c153826f050a09f400c80d70026000c0298007075205ac8f88f850d8a0a949cd86ec8033001c00186bf00160a9c06b8019000a3c6469d82328033000c00d4013800e474c076400b854a0174071964900960ac40038003002608e40d8800b08ba0ccc357801900b60862005c0030096001c04d80dc800f001c001800b003705c4029400b800e0c4c30b82a5007e041c00586b900361b3438b885b2226592402795730225006e071801f01ae019c06d802d00765924013859d007e0a940278007000601d408080ff00a602f40b6800d0d660094158826f02b25124015801d037648742e5811d006d002e152804f00161ae418f400b8082036c016803b17c25924013814f0b3a00fc00f80030016027400d86b90006117401080450b120edc0118fef0286046a022c2a50dd9002e1528085001641ea020c2a500063454b24803f003e013c071805b271e1ae414d85ed063d00fe00f80d7054a013c00380e30e4a01a401f805100ce1a0c18f403f800e05bc3929617011d007eb248007054a013c189861701c60c7419481070da61c5c42d9113003e01ca01ac00300a5001e0038033ac92009e001802701c5001e00180e3000e1ae43598159245e46ec28c850b07a2427c074802500660a9c06b8217250a0222019c0250d720a9407182b1014a011401a863f0c6e01fc2c494fa804b000c0718d2704760ac40184007804a592407180330b52016c0034033ac92038c02d80030d7211746938006804b1acc016803b004a1214176827a804b01cc016803b031e000c071828d05621ae401981cd040e00fc135826f08ba02149f78024807f07342e684cf0d7201cc07182b1005a01a401d818f0b3a000c115826d0d8e0af405780c702be0634020907b010100ce0508176804f037c0294025842e035a003c0031e42086416a8f9c80075924001804d004a013c00380a9018a121c071802700ca030c044815100aa128c01980df021627fc3d58829003f577400f4033a46a018a013c003009a09f400380e30186035c03386bd17c22f8c1d480050092041c29f82b6800f0134153400381c6030c02680030cfa0a9c06b80670d7a) (ReplayFast.packedGroup 4 0x3b400180a70002032420a8009000a002c06680e3022e1a5caeb87a70e46044c02f8091132216bc37b80d707d2041a000c0ed0006038c00580cd007a044c0539213017e00240028097000e041c9ea882f0f5e00344ff800101a603ac074804f22720354084806500ce043c06b40098006045407140058006002c06680a701c6001406481170d2e575c411800902260414a76802f0a52041a004c003014e002c06680e300b2201c43a805f00123bea002c0e3007a020c002800f000f000c01e8113014e00bc07687030642004403e863f000e0382007c03d000a038c041800b0026013c0768001800600f408980a727aa2094311800d001e0002009c003019a041c37b8113014e4f544128623104644240a7800d1cd248dc73980d501da0a8414e8c8f1bde14cc7a3826701d603a4104822f02190016076803d00de49cc009804f01b6038c041814f0226166400580cd000a438408387b11ce6323c14e86910a3a3d1c180831a8027000c06d80a7022615c4071808300160334006802f0052041c30b8073005a00ec37b8ef108460c4c0e682fc800b054c0378599005e01a400280f30e060c848f7842910c10046381859d02b627fc1bb82d9061e14fc280400ba31a03b2004c367216a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37697 : (runProg 6 (evenMask 217) (s37697,get4 s37697 0) p37697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h32 h64 h76 h78 h87 h88 h90 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R (R Z5078 u32 32) u78 78),Z971,Z971⟩,⟨Z1878,Z6112,Z1878,Z1878⟩,⟨(R u49 Z2579 49),(R Z7179 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4002 u27 27),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1135 88),(R (R Z5248 u27 27) u32 32),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2046,Z6588,Z2046,Z2046⟩,⟨(R u120 Z2774 120),(R Z7327 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z366,(R Z4492 u27 27),Z366,Z366⟩,⟨Z1401,(R (R Z5444 u27 27) u32 32),Z1401,Z1401⟩,⟨(R u107 Z2226 107),Z6851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),Z7450,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z616 76),Z4778,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1652,(R Z5766 u32 32),Z1652,Z1652⟩,⟨(R u45 Z2339 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),Z7703,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R (R (R Z5128 u27 27) u32 32) u78 78),Z1005,Z1005⟩,⟨(R u109 Z1936 109),(R Z6236 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2652,Z7225,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),(R Z4124 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1168 23),Z5280,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2077,Z6716,Z2077,Z2077⟩,⟨(R u120 Z2819 120),(R Z7362 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z392,(R Z4572 u32 32),Z392,Z392⟩,⟨(R u76 Z1449 76),Z5476,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u43 Z2243 43),Z6888,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3082,(R (R Z7478 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z696,Z4808,Z696,Z696⟩,⟨Z1742,(R Z5788 u32 32),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R (R Z7021 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(R (R Z7765 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1032 88),(R Z5164 u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1975,Z6298,Z1975,Z1975⟩,⟨(R u120 Z2673 120),Z7276,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z286,(R Z4206 u27 27),Z286,Z286⟩,⟨(R u26 Z1308 26),Z5304,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2093,(R Z6766 u16 16),Z2093,Z2093⟩,⟨(R u113 Z2921 113),(R Z7393 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4648,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1507 93),Z5501,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2299 45),(R Z6925 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3139 109),(R (R Z7538 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z774,(R Z4863 u32 32),Z774,Z774⟩,⟨Z1781,Z5846,Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R Z7057 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R Z7811 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,(R Z5192 u78 78),Z1113,Z1113⟩,⟨Z1994,(R (R Z6398 u64 64) u128 128),Z1994,Z1994⟩,⟨Z2743,(R Z7303 u16 16),Z2743,Z2743⟩⟩,⟨⟨Z328,(R Z4274 u32 32),Z328,Z328⟩,⟨(R u26 Z1324 26),(R (R Z5353 u27 27) u32 32),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2200,Z6795,Z2200,Z2200⟩,⟨Z2983,Z7418,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),(R Z4752 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1554 93),(R Z5696 u27 27),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2323 109),Z6943,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3189,Z7608,Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4889,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,(R (R Z6026 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R (R Z7144 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3569,(R (R Z7851 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R Z5083 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1885,Z6156,Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z7186 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z190,(R Z4010 u32 32),Z190,Z190⟩,⟨Z1140,(R Z5255 u27 27),Z1140,Z1140⟩,⟨Z2050,(R (R Z6599 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2778,(R Z7343 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4512 u27 27),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1408,(R Z5452 u27 27),Z1408,Z1408⟩,⟨(R u107 Z2230 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),Z7455,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z639 u29 29),(R Z4789 u32 32),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u88 Z1659 88),(R Z5771 u32 32),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u109 Z2360 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u128 128),Z7728,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,(R (R Z5148 u32 32) u78 78),Z1017,Z1017⟩,⟨Z1953,(R Z6256 u16 16),Z1953,Z1953⟩,⟨(R u120 Z2660 120),Z7242,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z247,(R (R Z4152 u32 32) u78 78),Z247,Z247⟩,⟨(R u88 Z1241 88),Z5287,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u120 Z2081 120),Z6725,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2839 u87 87),(R Z7366 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4584 u32 32),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u76 Z1459 76),Z5482,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u43 Z2248 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3100 u128 128),Z7484,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4839 u27 27) u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5810,Z1756,Z1756⟩,⟨Z2476,Z7027,Z2476,Z2476⟩,⟨Z3393,Z7777,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1067 u29 29),(R Z5169 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1981,Z6314,Z1981,Z1981⟩,⟨(R u49 Z2688 49),Z7288,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4220,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1312 26),Z5311,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),Z7398,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨(R u93 Z1514 93),(R (R Z5663 u27 27) u32 32),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2310 45),(R Z6929 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7560 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z809 76),Z4868,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1815 107),Z5856,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7823,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3876,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1119 u24 24),Z5202,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2017,Z6436,Z2017,Z2017⟩,⟨(R Z2756 u56 56),(R Z7307 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z341,(R Z4330 u32 32),Z341,Z341⟩,⟨(R u26 Z1333 26),(R Z5374 u32 32),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2204,(R (R Z6805 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2993,(R (R Z7422 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z599 76),(R Z4760 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u23 Z1592 23),(R Z5701 u27 27),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2327 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3202,Z7619,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4895,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,Z6044,Z1862,Z1862⟩,⟨(R u49 Z2532 49),Z7156,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,(R (R Z5092 u32 32) u78 78),Z991,Z991⟩,⟨Z1889,(R Z6170 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z7193,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4020,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1160 23),(R Z5271 u32 32),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2056,(R (R Z6672 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2787,(R Z7351 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u88 Z382 88),(R Z4560 u32 32),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1412,(R Z5466 u32 32),Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z6869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,(R (R Z7460 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4793,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1668 88),(R Z5776 u32 32),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7004,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3325,Z7739,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1022 88),(R (R Z5152 u32 32) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1962,(R Z6276 u16 16),Z1962,Z1962⟩,⟨Z2664,Z7251,Z2664,Z2664⟩⟩,⟨⟨Z267,(R Z4164 u78 78),Z267,Z267⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5292,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u120 Z2085 120),Z6742,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2872 120),(R Z7377 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z401,Z4592,Z401,Z401⟩,⟨(R u93 Z1495 93),Z5487,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u107 Z2271 107),Z6915,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3104 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z750,(R Z4843 u27 27),Z750,Z750⟩,⟨Z1771,Z5825,Z1771,Z1771⟩,⟨(R Z2484 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3447,Z7783,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5175 u78 78),Z1095,Z1095⟩,⟨Z1986,Z6328,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7294 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4232,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1316 26),Z5318,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6779,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2958,Z7406,Z2958,Z2958⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4700,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1518 93),(R (R Z5667 u27 27) u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2314 109),Z6933,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3167,(R (R Z7587 u64 64) u128 128),Z3167,Z3167⟩⟩,⟨⟨Z813,Z4877,Z813,Z813⟩,⟨(R u107 Z1828 107),Z5866,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3881,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1125 88),(R Z5212 u32 32),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2022,Z6528,Z2022,Z2022⟩,⟨(R u120 Z2763 120),(R Z7315 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4350,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1390,(R Z5379 u32 32),Z1390,Z1390⟩,⟨(R u43 Z2213 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2997 u90 90),Z7440,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4765 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1604,(R Z5756 u32 32),Z1604,Z1604⟩,⟨(R u45 Z2331 45),Z6963,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),Z7627,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z928,Z4903,Z928,Z928⟩,⟨Z1867,Z6078,Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z5097 u78 78),Z998,Z998⟩,⟨(R u109 Z1924 109),Z6200,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R (R Z7201 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1164 23),(R Z5276 u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2064,(R (R Z6708 u64 64) u128 128),Z2064,Z2064⟩,⟨(R Z2808 u56 56),(R Z7357 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z388,(R Z4568 u32 32),Z388,Z388⟩,⟨(R u76 Z1445 76),(R Z5471 u32 32),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u107 Z2239 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3075 u64 64),Z7472,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4803 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5781 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7010,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,(R (R Z7753 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1027 88),(R Z5157 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1968,(R Z6286 u16 16),Z1968,Z1968⟩,⟨Z2669,Z7261,Z2669,Z2669⟩⟩,⟨⟨Z272,(R Z4180 u78 78),Z272,Z272⟩,⟨(R u93 Z1292 93),Z5298,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 Z2089 120),Z6750,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4624,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1500 93),Z5496,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6919 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u45 Z3117 45),Z7526,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z755,(R Z4859 u32 32),Z755,Z755⟩,⟨Z1777,Z5830,Z1777,Z1777⟩,⟨(R u49 Z2505 49),Z7044,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R (R Z7793 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,(R Z5182 u78 78),Z1103,Z1103⟩,⟨Z1990,Z6340,Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R Z7299 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4246,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1320 26),Z5322,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2177,Z6784,Z2177,Z2177⟩,⟨(R u26 Z2966 26),Z7413,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u107 Z556 107),Z4708,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1538 26),(R Z5681 u27 27),(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u109 Z2319 109),Z6938,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),Z7599,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z823,Z4882,Z823,Z823⟩,⟨Z1847,Z5960,Z1847,Z1847⟩,⟨Z2522,(R (R Z7106 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3517,(R (R Z7842 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z177,Z3886,Z177,Z177⟩,⟨Z1131,Z5217,Z1131,Z1131⟩,⟨Z2038,Z6564,Z2038,Z2038⟩,⟨Z2770,(R Z7321 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z353,(R (R Z4474 u27 27) u32 32),Z353,Z353⟩,⟨Z1395,Z5391,Z1395,Z1395⟩,⟨(R u43 Z2222 43),Z6843,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),Z7445,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4772 u27 27),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u93 Z1611 93),(R Z5761 u32 32),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2335 45),Z6968,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3210 u128 128),Z7688,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z5063 u32 32) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1874,(R (R Z6097 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u113 Z2556 113),(R Z7174 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z982,(R Z5079 u78 78),Z982,Z982⟩,⟨Z1879,Z6132,Z1879,Z1879⟩,⟨(R u113 Z2602 113),(R Z7180 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4003 u27 27),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1136 88),(R Z5250 u27 27),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2047,Z6592,Z2047,Z2047⟩,⟨(R u120 Z2775 120),(R Z7328 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4496 u27 27),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1403,(R Z5446 u27 27),Z1403,Z1403⟩,⟨(R u107 Z2227 107),Z6852,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),Z7451,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u76 Z617 76),Z4779,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u88 Z1653 88),(R Z5767 u32 32),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 Z2356 109),Z6992,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3236 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R (R Z5130 u27 27) u78 78),Z1009,Z1009⟩,⟨Z1939,(R Z6240 u16 16),Z1939,Z1939⟩,⟨(R Z2653 u56 56),(R (R Z7226 u64 64) u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4142 u27 27) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1238 88),Z5282,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u120 Z2078 120),Z6718,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2821 120),(R Z7363 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4578 u32 32),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u76 Z1456 76),Z5478,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u43 Z2244 43),Z6896,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3092,Z7479,Z3092,Z3092⟩⟩,⟨⟨(R Z697 u16 16),Z4810,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1745,Z5790,Z1745,Z1745⟩,⟨(R (R Z2458 u16 16) u64 64),Z7022,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3378,(R (R Z7768 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1033 88),(R Z5165 u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1976,Z6300,Z1976,Z1976⟩,⟨Z2674,(R (R Z7277 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z289,(R Z4208 u27 27),Z289,Z289⟩,⟨(R u26 Z1309 26),Z5305,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u120 Z2094 120),(R Z6769 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2924 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4652,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1509 93),Z5502,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2300 45),(R Z6926 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7551 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z775,(R Z4865 u32 32),Z775,Z775⟩,⟨Z1782,Z5850,Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R Z7062 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R (R Z7817 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1114,Z5193,Z1114,Z1114⟩,⟨Z1995,(R (R Z6400 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2753,(R Z7304 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z331,(R Z4276 u32 32),Z331,Z331⟩,⟨(R u26 Z1325 26),(R Z5360 u27 27),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2201,Z6796,Z2201,Z2201⟩,⟨Z2984,Z7419,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z594 76),(R Z4753 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1560,(R Z5697 u27 27),Z1560,Z1560⟩,⟨(R u109 Z2324 109),Z6944,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3191,(R (R Z7611 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4891,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R (R Z6028 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z7146,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R (R Z7852 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,(R Z5086 u78 78),Z986,Z986⟩,⟨Z1886,Z6160,Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,(R Z4011 u32 32),Z194,Z194⟩,⟨Z1141,(R Z5268 u32 32),Z1141,Z1141⟩,⟨Z2051,(R (R Z6600 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2779,(R Z7344 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4554 u32 32),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1409,(R Z5453 u27 27),Z1409,Z1409⟩,⟨(R u107 Z2232 107),Z6863,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z7456,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4790,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u88 Z1662 88),(R Z5772 u32 32),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u109 Z2361 109),Z7001,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R (R Z5149 u32 32) u78 78),Z1018,Z1018⟩,⟨Z1955,(R Z6258 u16 16),Z1955,Z1955⟩,⟨(R u120 Z2661 120),Z7246,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z261,(R Z4156 u78 78),Z261,Z261⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5289,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2082,Z6727,Z2082,Z2082⟩,⟨(R u120 Z2867 120),(R Z7368 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z397,(R Z4586 u32 32),Z397,Z397⟩,⟨(R Z1461 u90 90),Z5483,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2250 43),(R Z6901 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3101 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4840 u27 27),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,Z5814,Z1768,Z1768⟩,⟨Z2479,(R (R Z7030 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3395,Z7778,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R Z5170 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1982,Z6316,Z1982,Z1982⟩,⟨(R u113 Z2708 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z296,Z4224,Z296,Z296⟩,⟨(R u26 Z1313 26),Z5312,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,Z7401,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z525 43),Z4672,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1515 93),(R (R Z5664 u27 27) u32 32),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2311 45),(R Z6930 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7563 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z810 76),Z4869,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1818 107),Z5860,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z7069,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3491,(R (R Z7829 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,⟨(R u88 Z1122 88),Z5203,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2018,(R (R Z6446 u64 64) u128 128),Z2018,Z2018⟩,⟨(R Z2757 u56 56),(R Z7309 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z344,(R Z4331 u32 32),Z344,Z344⟩,⟨Z1387,(R Z5375 u32 32),Z1387,Z1387⟩,⟨Z2205,Z6809,Z2205,Z2205⟩,⟨(R Z2994 u90 90),Z7434,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4761 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1599 93),(R Z5753 u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2328 109),Z6960,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,(R (R Z7622 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z883,Z4896,Z883,Z883⟩,⟨Z1863,Z6052,Z1863,Z1863⟩,⟨(R u113 Z2549 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z5093 u78 78),Z992,Z992⟩,⟨Z1890,(R Z6172 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z7196,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4030,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1161 23),(R Z5272 u32 32),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2058,(R (R Z6686 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u23 Z2802 23),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z384,(R Z4562 u32 32),Z384,Z384⟩,⟨Z1413,(R Z5467 u32 32),Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z6870,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3067,Z7464,Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4794,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1674 u128 128),(R Z5777 u32 32),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7005,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,(R (R Z7740 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R (R Z5154 u32 32) u78 78),Z1024,Z1024⟩,⟨Z1965,(R Z6278 u16 16),Z1965,Z1965⟩,⟨(R u120 Z2665 120),Z7252,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z268,(R Z4166 u78 78),Z268,Z268⟩,⟨(R u120 (R u88 Z1246 88) 120),Z5293,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2086,(R (R Z6747 u64 64) u128 128),Z2086,Z2086⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7379 u16 16),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4596,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1497 93),Z5489,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6916 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3105,Z7517,Z3105,Z3105⟩⟩,⟨⟨Z751,(R Z4844 u27 27),Z751,Z751⟩,⟨Z1772,Z5826,Z1772,Z1772⟩,⟨(R Z2485 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3451,(R (R Z7786 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1100,(R Z5178 u78 78),Z1100,Z1100⟩,⟨Z1987,Z6332,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z7296 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨(R u26 Z1317 26),Z5319,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2155,Z6780,Z2155,Z2155⟩,⟨(R u26 Z2959 26),Z7407,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4702,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1519,(R (R Z5669 u27 27) u32 32),Z1519,Z1519⟩,⟨(R u109 Z2315 109),Z6935,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,Z7593,Z3176,Z3176⟩⟩,⟨⟨(R u76 Z820 76),Z4878,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u107 Z1830 107),Z5867,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R (R Z7836 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3882,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1126,Z5214,Z1126,Z1126⟩,⟨Z2026,(R (R Z6530 u64 64) u128 128),Z2026,Z2026⟩,⟨(R u120 Z2764 120),(R Z7316 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z350 u87 87),Z4352,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1391,(R Z5380 u32 32),Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z6834,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2998 u90 90),Z7442,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4766 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1605,(R Z5758 u32 32),Z1605,Z1605⟩,⟨(R u45 Z2332 45),Z6965,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5057 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1869,Z6080,Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R Z5099 u78 78),Z999,Z999⟩,⟨(R u109 Z1925 109),(R (R Z6230 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2649 u56 56),Z7205,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4043,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1165 23),Z5277,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2067,(R (R Z6710 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u120 Z2815 120),(R Z7358 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4569 u32 32),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1446,(R Z5472 u32 32),Z1446,Z1446⟩,⟨(R u107 Z2240 107),(R (R Z6883 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3077 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4804,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5782 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7012,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1028 88),(R Z5158 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1969,(R Z6288 u16 16),Z1969,Z1969⟩,⟨Z2670,Z7263,Z2670,Z2670⟩⟩,⟨⟨Z273,(R Z4184 u78 78),Z273,Z273⟩,⟨(R u93 Z1293 93),Z5300,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2090,(R (R Z6763 u64 64) u128 128),Z2090,Z2090⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7388 u16 16),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z455,Z4626,Z455,Z455⟩,⟨(R u93 Z1501 93),Z5497,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2276 107),(R Z6922 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3119 45),(R (R Z7530 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z758,(R Z4860 u32 32),Z758,Z758⟩,⟨Z1778,Z5831,Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z7051,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R (R Z7795 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,(R Z5184 u78 78),Z1104,Z1104⟩,⟨Z1991,Z6344,Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R Z7300 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z314 23),Z4248,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u26 Z1321 26),Z5324,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2178,Z6788,Z2178,Z2178⟩,⟨Z2973,Z7414,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z557 107),Z4728,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1539,(R Z5684 u27 27),Z1539,Z1539⟩,⟨(R u109 Z2320 109),Z6940,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z7600,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z827 u78 78),Z4883,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3521,(R (R Z7845 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z3979 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1132 88),Z5219,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2041,(R (R Z6568 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u120 Z2771 120),(R Z7322 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z354,(R (R Z4476 u27 27) u32 32),Z354,Z354⟩,⟨Z1397,Z5409,Z1397,Z1397⟩,⟨(R u43 Z2223 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3016 43),Z7447,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4774 u32 32),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u93 Z1614 93),(R Z5762 u32 32),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2336 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z7691,Z3211,Z3211⟩⟩,⟨⟨(R Z934 u90 90),(R Z5066 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1875,(R (R Z6098 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R Z7175 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),(R Z5080 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1882,Z6145,Z1882,Z1882⟩,⟨(R u113 Z2603 113),(R Z7183 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z186,(R Z4004 u27 27),Z186,Z186⟩,⟨(R u88 Z1137 88),(R Z5252 u27 27),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2048,(R (R Z6597 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u120 Z2776 120),(R Z7330 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4504 u27 27),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1404,(R Z5449 u27 27),Z1404,Z1404⟩,⟨(R u107 Z2228 107),Z6853,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨Z1654,(R Z5768 u32 32),Z1654,Z1654⟩,⟨(R u109 Z2357 109),Z6997,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,Z7716,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z1015 u24 24),(R (R Z5132 u27 27) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1943,(R Z6250 u16 16),Z1943,Z1943⟩,⟨(R Z2654 u56 56),Z7238,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4144 u27 27) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1239 88),Z5283,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2079,Z6722,Z2079,Z2079⟩,⟨Z2827,(R Z7364 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z394,(R Z4580 u32 32),Z394,Z394⟩,⟨Z1457,Z5479,Z1457,Z1457⟩,⟨(R u43 Z2245 43),Z6897,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3093,(R (R Z7482 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z724,Z4811,Z724,Z724⟩,⟨Z1754,Z5793,Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),Z7023,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3380,(R (R Z7775 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1034 88),(R Z5166 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1979,Z6308,Z1979,Z1979⟩,⟨Z2678,(R (R Z7282 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z292,(R Z4214 u32 32),Z292,Z292⟩,⟨(R u26 Z1310 26),Z5306,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u120 Z2095 120),(R Z6770 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4656,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1510 93),Z5506,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2301 45),(R Z6927 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3143 109),Z7552,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,(R Z4866 u32 32),Z776,Z776⟩,⟨Z1784,Z5854,Z1784,Z1784⟩,⟨(R u113 Z2511 113),(R Z7064 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z7819,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1115,(R Z5196 u27 27),Z1115,Z1115⟩,⟨Z1996,Z6416,Z1996,Z1996⟩,⟨Z2754,(R Z7305 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z333,Z4288,Z333,Z333⟩,⟨(R u26 Z1326 26),(R Z5362 u27 27),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2202,Z6797,Z2202,Z2202⟩,⟨Z2986,Z7420,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4756 u27 27) u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5699 u27 27),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2325 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3193,Z7613,Z3193,Z3193⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4892,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z6038 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),(R Z5087 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1887,(R (R Z6166 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z7191,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R Z5269 u32 32),Z1146,Z1146⟩,⟨Z2053,Z6616,Z2053,Z2053⟩,⟨Z2780,(R Z7345 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z380,(R Z4556 u32 32),Z380,Z380⟩,⟨Z1410,(R Z5464 u32 32),Z1410,Z1410⟩,⟨(R u107 Z2233 107),Z6865,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),Z7457,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4791,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1663,(R Z5773 u32 32),Z1663,Z1663⟩,⟨(R u109 Z2363 109),Z7002,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3262 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1020 88),(R (R Z5150 u32 32) u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1956,(R Z6260 u16 16),Z1956,Z1956⟩,⟨Z2662,(R (R Z7247 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z262,(R Z4157 u78 78),Z262,Z262⟩,⟨(R u120 (R u88 Z1243 88) 120),Z5290,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u120 Z2083 120),(R (R Z6730 u64 64) u128 128),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2869 120),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4588 u32 32),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1493 93),Z5485,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2269 107),Z6908,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3102,(R (R Z7487 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z748 u16 16),(R Z4841 u27 27),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,Z5817,Z1769,Z1769⟩,⟨(R Z2482 u128 128),Z7031,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3397,(R (R Z7781 u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u93 Z1077 93),(R Z5171 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,Z6320,Z1984,Z1984⟩,⟨(R u113 Z2712 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4228,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1314 26),(R Z5315 u27 27),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6777 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,Z7402,Z2946,Z2946⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4676,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1516 93),(R (R Z5665 u27 27) u32 32),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7584,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z811,Z4874,Z811,Z811⟩,⟨(R u107 Z1819 107),Z5861,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z7073,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,(R (R Z7831 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1123 88),Z5206,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2020,(R (R Z6448 u64 64) u128 128),Z2020,Z2020⟩,⟨(R Z2760 u56 56),(R Z7310 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4332 u32 32),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,(R Z5376 u32 32),Z1388,Z1388⟩,⟨Z2206,Z6811,Z2206,Z2206⟩,⟨(R Z2995 u90 90),Z7435,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4762 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1601 93),(R Z5754 u32 32),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2329,Z6961,Z2329,Z2329⟩,⟨Z3204,Z7623,Z3204,Z3204⟩⟩,⟨⟨(R u26 Z894 26),Z4897,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1864,Z6070,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z7158,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z5094 u78 78),Z993,Z993⟩,⟨(R u45 Z1892 45),Z6176,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z7199,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z4031,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1162 23),(R Z5274 u32 32),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2060,(R (R Z6688 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u23 Z2805 23),(R Z7353 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4564 u32 32),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1428 26),(R Z5468 u32 32),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2237 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3073 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z677,Z4796,Z677,Z677⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5778 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7007,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5155 u32 32) u78 78),Z1025,Z1025⟩,⟨Z1966,(R Z6280 u16 16),Z1966,Z1966⟩,⟨(R u120 Z2666 120),Z7255,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z269,(R Z4168 u78 78),Z269,Z269⟩,⟨(R u120 (R u88 Z1247 88) 120),Z5295,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨(R u120 Z2087 120),(R Z6748 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4604,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1498 93),Z5492,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u107 Z2273 107),(R Z6917 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3108 45),Z7522,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z752,(R Z4847 u27 27),Z752,Z752⟩,⟨Z1774,Z5827,Z1774,Z1774⟩,⟨(R Z2486 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3452,Z7787,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5180 u78 78),Z1101,Z1101⟩,⟨Z1988,Z6334,Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z7297 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4236,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1318 26),Z5320,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2175,Z6782,Z2175,Z2175⟩,⟨(R u26 Z2962 26),(R (R Z7410 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4704,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1536 26),(R (R Z5670 u27 27) u32 32),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2316 109),Z6936,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z821 76),Z4880,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1833,Z5868,Z1833,Z1833⟩,⟨(R u113 Z2519 113),Z7098,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,(R (R Z7839 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3884,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨Z2034,(R (R Z6532 u64 64) u128 128),Z2034,Z2034⟩,⟨Z2768,(R Z7318 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z351 u87 87),Z4362,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1393,(R Z5381 u32 32),Z1393,Z1393⟩,⟨(R u43 Z2216 43),(R (R Z6838 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R (R Z7443 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z610 76),(R Z4767 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1608,(R Z5759 u32 32),Z1608,Z1608⟩,⟨(R u45 Z2333 45),Z6966,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z931 u90 90),(R Z5058 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1870,Z6088,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R Z5100 u78 78),Z1003,Z1003⟩,⟨(R u109 Z1930 109),(R (R Z6232 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2650 u56 56),Z7210,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1166 23),Z5278,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2072 u56 56),(R (R Z6712 u64 64) u128 128),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2816 120),(R Z7360 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z390,(R Z4570 u32 32),Z390,Z390⟩,⟨(R u76 Z1447 76),Z5473,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u107 Z2241 107),(R Z6885 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3078 u64 64),Z7474,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4806,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5786 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3372,(R (R Z7758 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z5160 u78 78),Z1029,Z1029⟩,⟨Z1970,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1970,Z1970⟩,⟨(R u120 Z2671 120),(R (R Z7264 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z277,(R Z4188 u78 78),Z277,Z277⟩,⟨(R u93 Z1299 93),Z5301,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2091 120),(R Z6764 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7390 u16 16),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨(R u93 Z1503 93),Z5498,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6923 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 Z3134 109),Z7534,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z772,(R Z4861 u32 32),Z772,Z772⟩,⟨Z1779,Z5835,Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R Z7053 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R Z7796 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,(R Z5185 u78 78),Z1105,Z1105⟩,⟨Z1992,(R (R Z6346 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2731,(R Z7301 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u23 Z317 23),Z4252,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u26 Z1322 26),Z5325,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2180,Z6789,Z2180,Z2180⟩,⟨Z2975,Z7415,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z558 107),Z4732,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1547 93),(R Z5687 u27 27),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2321 109),Z6941,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,Z7601,Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4886,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5992,Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z7138,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R (R Z7848 u64 64) u128 128),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3980 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1133 88),Z5220,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2043,Z6572,Z2043,Z2043⟩,⟨(R u120 Z2772 120),(R Z7323 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z357,(R Z4484 u27 27),Z357,Z357⟩,⟨Z1398,Z5411,Z1398,Z1398⟩,⟨(R u43 Z2224 43),Z6849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),Z7448,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z614 76),Z4775,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1617,(R Z5763 u32 32),Z1617,Z1617⟩,⟨(R u45 Z2337 45),Z6988,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),Z7695,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),(R Z5067 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1876,(R (R Z6100 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z7177 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),(R Z5081 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1884,Z6152,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R Z7184 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4009 u32 32),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1138,(R Z5253 u27 27),Z1138,Z1138⟩,⟨Z2049,(R (R Z6598 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2777,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4508 u27 27),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1407,(R Z5451 u27 27),Z1407,Z1407⟩,⟨(R u107 Z2229 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),Z7454,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4784,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u88 Z1656 88),(R Z5769 u32 32),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 Z2358 109),Z6999,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3258 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1016 88),(R (R Z5136 u27 27) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1949,(R Z6252 u16 16),Z1949,Z1949⟩,⟨(R u120 Z2659 120),Z7239,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z244,(R (R Z4150 u32 32) u78 78),Z244,Z244⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5286,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2080,Z6724,Z2080,Z2080⟩,⟨Z2830,(R Z7365 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u88 Z395 88),(R Z4582 u32 32),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u76 Z1458 76),Z5481,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u43 Z2247 43),Z6898,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3099 u128 128),Z7483,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z736,Z4812,Z736,Z736⟩,⟨Z1755,Z5799,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3392,Z7776,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1039,(R Z5167 u78 78),Z1039,Z1039⟩,⟨Z1980,Z6312,Z1980,Z1980⟩,⟨(R u49 Z2682 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4216 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1311 26),Z5310,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2097,(R Z6773 u16 16),Z2097,Z2097⟩,⟨(R u113 Z2934 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4664,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1513 93),Z5508,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2309 45),(R Z6928 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3145 109),(R (R Z7556 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z808 76),(R Z4867 u32 32),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u43 Z1789 43),Z5855,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z7065 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R (R Z7822 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R Z1116 u24 24),(R Z5198 u32 32),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2006,Z6434,Z2006,Z2006⟩,⟨(R Z2755 u56 56),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z335,(R Z4329 u32 32),Z335,Z335⟩,⟨(R u26 Z1327 26),(R Z5373 u32 32),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2203,Z6801,Z2203,Z2203⟩,⟨Z2989,Z7421,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4758 u32 32) u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1572,(R Z5700 u27 27),Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6949,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,(R (R Z7617 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4893,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1861,(R Z6040 u16 16),Z1861,Z1861⟩,⟨(R u49 Z2530 49),Z7152,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z5090 u27 27) u78 78),Z989,Z989⟩,⟨Z1888,(R (R Z6168 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z7192,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4019,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u23 Z1159 23),(R Z5270 u32 32),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2054,(R (R Z6670 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2785,(R Z7348 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z381,(R Z4558 u32 32),Z381,Z381⟩,⟨Z1411,(R Z5465 u32 32),Z1411,Z1411⟩,⟨(R u107 Z2234 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3047,Z7459,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4792,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 Z1665 88),(R Z5774 u32 32),(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7003,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3263,Z7736,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1021 88),(R (R Z5151 u32 32) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1959,(R Z6266 u16 16),Z1959,Z1959⟩,⟨Z2663,Z7248,Z2663,Z2663⟩⟩,⟨⟨Z263,(R Z4160 u78 78),Z263,Z263⟩,⟨(R u88 Z1244 88),Z5291,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2084,(R Z6732 u16 16),Z2084,Z2084⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u88 Z399 88),Z4589,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u93 Z1494 93),Z5486,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2270 107),Z6914,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3103 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4842 u27 27),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨Z2483,Z7032,Z2483,Z2483⟩,⟨Z3399,Z7782,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R Z1091 u87 87),(R Z5173 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1985,Z6326,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R Z7293 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4230,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1315 26),(R Z5317 u32 32),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2947,Z7405,Z2947,Z2947⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4692,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1517 93),(R (R Z5666 u27 27) u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2313 109),Z6932,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7586,Z3158,Z3158⟩⟩,⟨⟨Z812,Z4875,Z812,Z812⟩,⟨(R u107 Z1827 107),Z5862,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),Z7078,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R (R Z7832 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3880,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1124 88),(R Z5210 u27 27),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2021,Z6496,Z2021,Z2021⟩,⟨(R u120 Z2762 120),(R Z7311 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z348,Z4344,Z348,Z348⟩,⟨Z1389,(R Z5377 u32 32),Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z6814,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2996 u90 90),Z7438,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4763 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1602 93),(R Z5755 u32 32),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2330 45),Z6962,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3205 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z906,Z4901,Z906,Z906⟩,⟨Z1866,Z6072,Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R Z5095 u78 78),Z997,Z997⟩,⟨(R u109 Z1918 109),Z6196,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2628,Z7200,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),Z4032,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1163 23),(R Z5275 u32 32),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2062,(R (R Z6700 u64 64) u128 128),Z2062,Z2062⟩,⟨(R u23 Z2807 23),(R Z7354 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4566 u32 32),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1444,(R Z5470 u32 32),Z1444,Z1444⟩,⟨(R u107 Z2238 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3074 u64 64),Z7469,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z688,(R Z4801 u27 27),Z688,Z688⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5780 u32 32),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7008 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3352,(R (R Z7747 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1026 88),(R (R Z5156 u32 32) u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1967,(R Z6285 u16 16),Z1967,Z1967⟩,⟨(R u120 Z2667 120),(R (R Z7256 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z270,(R Z4172 u78 78),Z270,Z270⟩,⟨(R u88 (R Z1248 u87 87) 88),Z5296,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2088,Z6749,Z2088,Z2088⟩,⟨(R u120 Z2878 120),(R Z7384 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4620,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5494,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2274 107),(R Z6918 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 Z3113 45),Z7523,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z753,(R Z4848 u27 27),Z753,Z753⟩,⟨Z1775,Z5829,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z7037 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R (R Z7790 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R Z5181 u78 78),Z1102,Z1102⟩,⟨Z1989,Z6336,Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z7298 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z4244,Z309,Z309⟩,⟨(R u26 Z1319 26),Z5321,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2176,Z6783,Z2176,Z2176⟩,⟨(R u26 Z2965 26),Z7412,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 Z554 107),Z4706,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1537 26),(R (R Z5671 u27 27) u32 32),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2317 109),Z6937,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3180 u64 64),Z7598,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z822 76),Z4881,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1837,Z5872,Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z7103,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3509,(R (R Z7841 u64 64) u128 128),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3885,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨Z2035,Z6552,Z2035,Z2035⟩,⟨Z2769,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),Z4364,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1394,Z5382,Z1394,Z1394⟩,⟨(R u43 Z2221 43),Z6839,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3005 43),Z7444,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z611 76),Z4769,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1610 93),(R Z5760 u32 32),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2334 45),Z6967,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,(R (R Z7632 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z932,(R (R Z5061 u27 27) u78 78),Z932,Z932⟩,⟨Z1873,Z6092,Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R Z7173 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R Z5101 u78 78),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R Z6234 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u56 56),Z7218,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1167 23),Z5279,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2076,(R Z6715 u16 16),Z2076,Z2076⟩,⟨(R u120 Z2818 120),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4571 u32 32),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1448,Z5474,Z1448,Z1448⟩,⟨Z2242,Z6886,Z2242,Z2242⟩,⟨Z3080,Z7475,Z3080,Z3080⟩⟩,⟨⟨(R Z695 u16 16),Z4807,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,(R Z5787 u32 32),Z1731,Z1731⟩,⟨Z2435,Z7016,Z2435,Z2435⟩,⟨Z3373,(R (R Z7762 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z5163 u78 78),Z1031,Z1031⟩,⟨Z1973,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1973,Z1973⟩,⟨(R u120 Z2672 120),(R (R Z7271 u64 64) u128 128),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z283,Z4196,Z283,Z283⟩,⟨(R Z1304 u90 90),Z5302,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u120 Z2092 120),(R Z6765 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z477,Z4632,Z477,Z477⟩,⟨(R u93 Z1506 93),Z5500,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6924 u16 16),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u109 Z3137 109),Z7536,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z773,(R Z4862 u32 32),Z773,Z773⟩,⟨Z1780,Z5836,Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R Z7054 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z7797,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1112,(R Z5190 u78 78),Z1112,Z1112⟩,⟨Z1993,(R (R Z6348 u64 64) u128 128),Z1993,Z1993⟩,⟨Z2734,(R Z7302 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u23 Z320 23),(R Z4266 u27 27),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1323 26),Z5326,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2199,(R (R Z6792 u64 64) u128 128),Z2199,Z2199⟩,⟨Z2978,Z7417,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z592 76),(R Z4751 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1549 93),(R Z5693 u27 27),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2322 109),Z6942,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3184 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4887,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z6012,Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z7141,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,(R (R Z7850 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3984,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1134 88),Z5221,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2044,Z6586,Z2044,Z2044⟩,⟨(R u120 Z2773 120),(R Z7325 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z360,(R Z4488 u27 27),Z360,Z360⟩,⟨Z1399,Z5417,Z1399,Z1399⟩,⟨(R u43 Z2225 43),Z6850,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3031 107),Z7449,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z615 76),Z4776,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1623 u87 87),(R Z5765 u32 32),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2338 45),Z6990,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z970,(R Z5073 u78 78),Z970,Z970⟩,⟨Z1877,(R Z6108 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z7178 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37697 ok37697)
