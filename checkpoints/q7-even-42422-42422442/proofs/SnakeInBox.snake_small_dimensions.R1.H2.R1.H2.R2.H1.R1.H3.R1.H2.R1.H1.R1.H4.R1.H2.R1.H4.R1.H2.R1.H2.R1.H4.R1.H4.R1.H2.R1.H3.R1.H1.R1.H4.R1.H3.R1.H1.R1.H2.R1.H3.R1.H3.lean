import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s37072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 140753326931980) (lf 57349)) (node (lf 128104447402149) (lf 94568603738142) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 9150593950447406153752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 116010825220108) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989885655097348) (lf 3309863) (lf 882795691481989156) (lf 1188989885655097348)) (node (lf 167133284139057) (lf 1116999922857476160) (lf 167133284139057) (lf 167133284139057)) (node (lf 8191291231262545068174) (lf 9298167906335885885470) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846266603) (lf 1071972721200316458) (lf 16846266603) (lf 16846266603))) (node (node (lf 936845489248256136) (lf 3359063) (lf 8781532981377116962864) (lf 936845489248256136)) (node (lf 9076653869361651826838) (lf 1134993977180651550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729159) (lf 918844286689706056) (lf 729159) (lf 729159)) (node (lf 13577312605488510992464) (lf 1098994320709419076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1810581) (lf 107212584542232) (lf 140753058463804) (lf 1810581)) (node (lf 1441187618913452080) (lf 1135039057157390448) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1663131) (lf 9298276011418640646208) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7231916388498450808846) (lf 1335435)) (node (lf 6789194545579406164104) (lf 1008895937332641822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906121) (lf 819749700785061918) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 1004393985898496014) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 3277107) (lf 7674638259462424887334) (lf 7379454317793767399558)) (node (lf 132504104607917) (lf 954875284275494988) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078755400) (lf 918834390816620598) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13429788193594314358860) (lf 1062965522348212272) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1253525) (lf 3195235) (lf 1071954575231516722) (lf 1253525)) (node (lf 101717107875993) (lf 113261241565262) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 1117009267364134996) (lf 1728663) (lf 1728663)) (node (lf 141303419347121) (lf 140746615259144) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253521) (lf 13087637648) (lf 8781587035567761784900) (lf 1253521)) (node (lf 1663171) (lf 864783497632940056) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 9298167929425630068808) (lf 1810645) (lf 1810645)) (node (lf 66528306077753) (lf 738671705165299724) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 1153029266276384782) (lf 10000343173)) (node (lf 1062946280693907620) (lf 116561320149076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 9150404802561591132190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196226605860044900) (lf 950352990869733412) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 147339658502154) (lf 3309885) (lf 8707664936990316838954) (lf 147339658502154)) (node (lf 16443138197) (lf 1080987068958376032) (lf 16443138197) (lf 16443138197)) (node (lf 132505178579089) (lf 954875282463555660) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007368016167116) (lf 950367285863284792) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282175639) (lf 3285391) (lf 8781505964177399201848) (lf 12282175639)) (node (lf 4228276267) (lf 927847086018904128) (lf 4228276267) (lf 4228276267)) (node (lf 8120901705) (lf 9298077847537477845046) (lf 8120901705) (lf 8120901705)) (node (lf 16846348531) (lf 747672308961034248) (lf 16846348531) (lf 16846348531))) (node (node (lf 1466531) (lf 123154966773827) (lf 8781713156148537688168) (lf 1466531)) (node (lf 117111747289221) (lf 7527091320773662916632) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645)) (node (lf 9445854497302812229816) (lf 882802288551657484) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 140747420958740) (lf 11208302727)) (node (lf 11476983951) (lf 136352529481848) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629957) (lf 9298059819944828796958) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803241) (lf 116009617293350) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671480971) (lf 3424585) (lf 7674674293757002055728) (lf 10671480971)) (node (lf 65424767508519) (lf 954846693550620696) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728707) (lf 864791195556511798) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 122609505796156) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268893321) (lf 3506553) (lf 882809985133166652) (lf 10268893321)) (node (lf 516151) (lf 1080976070419546188) (lf 516151) (lf 516151)) (node (lf 680011) (lf 7822338327135587500096) (lf 680011) (lf 680011)) (node (lf 136905641320661) (lf 1153022668803866632) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1324114369164140578) (lf 900827138058944536) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15503777927) (lf 8855337958876459368472) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 950360685572194312) (lf 1990891) (lf 1990891)) (node (lf 141304224719085) (lf 127550328635404) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 155655) (lf 141303419248833) (lf 7674512145478718750734) (lf 155655)) (node (lf 128105521160359) (lf 864780749256523806) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 9298275989428408090648) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 116011227922444) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 3244331) (lf 140748494700580) (lf 110512261111943)) (node (lf 11879686313) (lf 954873077803057187) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 100067102228534) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 950357389721616432) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 3440987) (lf 8781587024572645507120) (lf 10134659219)) (node (lf 66524816023607) (lf 109962438246472) (lf 66524816023607) (lf 66524816023607)) (node (lf 679959) (lf 1080973873275338824) (lf 679959) (lf 679959)) (node (lf 132507192107217) (lf 140753327874156) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1288063580369010710) (lf 83572547674136) (lf 140753461166140) (lf 1288063580369010710)) (node (lf 17248559295) (lf 6715326495137909162008) (lf 17248559295) (lf 17248559295)) (node (lf 6510321749) (lf 8855355999663247949896) (lf 6510321749) (lf 6510321749)) (node (lf 974963) (lf 1153035862943596552) (lf 974963) (lf 974963)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1153018271159943182) (lf 7158066364012550996100)) (node (lf 8560118009301034107016) (lf 1080950779504255006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 927836091842150430) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 950360685974847502) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812045835) (lf 3424567) (lf 1044926379994873894) (lf 1812045835)) (node (lf 1466419) (lf 1117004870861127756) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 1135007172930797622) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127639725) (lf 140751649767472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 3178857) (lf 1153035865762168882) (lf 14295408773)) (node (lf 12953526425) (lf 136350985748600) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 1135030262943416416) (lf 2023623) (lf 2023623)) (node (lf 132506789224625) (lf 7231763262812585050120) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1843345) (lf 105564056191040) (lf 1153049061109858372) (lf 1843345)) (node (lf 42336097181701) (lf 1116985076766146584) (lf 42336097181701) (lf 42336097181701)) (node (lf 1843423) (lf 7822347340931912024140) (lf 1843423) (lf 1843423)) (node (lf 13872496543862660726840) (lf 140747420631052) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 8781695092272004923406) (lf 13221666949)) (node (lf 129754184655012) (lf 105564660326464) (lf 129754184655012) (lf 129754184655012)) (node (lf 42336231399437) (lf 7600923336363444011038) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028488) (lf 1004403882979688484) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 43432789794827) (lf 3440961) (lf 140748897353770) (lf 43432789794827)) (node (lf 16443023509) (lf 1135039055815114787) (lf 16443023509) (lf 16443023509)) (node (lf 8855446076609906966728) (lf 1135019267558703180) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9298226494919463764140) (lf 1044957721445335096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282224791) (lf 3482023) (lf 8707746009480191049784) (lf 12282224791)) (node (lf 1414164371881672730) (lf 1116998270368809024) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 14564368585) (lf 9150593966940080570422) (lf 14564368585) (lf 14564368585)) (node (lf 2007157) (lf 7674611221371986198536) (lf 2007157) (lf 2007157))) (node (node (lf 1315106069256880132) (lf 136350381768824) (lf 1153052362329145452) (lf 1315106069256880132)) (node (lf 8412670170696942895236) (lf 9297978751853001097240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 9150593983432754987092) (lf 942183) (lf 942183)) (node (lf 16980599027) (lf 1071953475719790604) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 9002947938064399990804) (lf 13355835527)) (node (lf 16040419471) (lf 1116999922186387510) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472298815690) (lf 9150503881753393463326) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9150666052579048063144) (lf 140752454991910) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892837519) (lf 3375437) (lf 882802288551755824) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 1134990678645768216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045589) (lf 1008906383632629814) (lf 64327672045589) (lf 64327672045589)) (node (lf 1080995317913796814) (lf 129757338239036) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14563877001) (lf 3391869) (lf 140750239547452) (lf 14563877001)) (node (lf 12953575583) (lf 1008919575893114958) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 7822347334334842257472) (lf 1827037) (lf 1827037)) (node (lf 16443662549) (lf 1044909887320457224) (lf 16443662549) (lf 16443662549))) (node (node (lf 11342766215) (lf 954870333587488792) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 8265060162915189489688) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 950373879711924232) (lf 1990819) (lf 1990819)) (node (lf 1153060609606910172) (lf 17180360716) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 1138821) (lf 1157563658807279808) (lf 7231862345302922264590) (lf 1138821)) (node (lf 128104984289445) (lf 900806791725080606) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 900812295054622750) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 127558314950668) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 3178801) (lf 8781532974780047196196) (lf 110511187370117)) (node (lf 12953460905) (lf 1008916280780783688) (lf 12953460905) (lf 12953460905)) (node (lf 53331750412361) (lf 113261241761870) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 122607358148656) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3375457) (lf 8781695110963702595632) (lf 1220629)) (node (lf 1405189058732695606) (lf 123156577779808) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12618104419557378146326) (lf 1008918478260535372) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 132507192074417) (lf 639585914816921608) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140077751713934) (lf 86871082557470) (lf 1153029269497610302) (lf 8191210140077751713934)) (node (lf 17248559281) (lf 7600770210677578252312) (lf 17248559281) (lf 17248559281)) (node (lf 8389369941) (lf 8855365006862502707272) (lf 8389369941) (lf 8389369941)) (node (lf 16712130791) (lf 1153051256106614792) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1153022669206519822) (lf 2483101701)) (node (lf 15772000427) (lf 1135014319085289502) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1116987276192055326) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 1004407180038225934) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033517067) (lf 3277113) (lf 7674701309857208188966) (lf 5033517067)) (node (lf 16308920467) (lf 1080977173353726030) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353743) (lf 1080969474960392256) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057823917) (lf 950367285460631602) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3342697) (lf 1044936275599523896) (lf 2080579607)) (node (lf 16711622809) (lf 918834389206007862) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 7822284278442500816950) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 1152999579059339272) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1008911880251703440) (lf 112159850332227) (lf 8707908152260916215888) (lf 1008911880251703440)) (node (lf 97926681115941660810297348) (lf 900814493675225112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323098192) (lf 8855392030659290234956) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283625) (lf 882795691481792524) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 6493992585651732906004) (lf 1006706695)) (node (lf 16040468651) (lf 112161730093132) (lf 16040468651) (lf 16040468651)) (node (lf 59928820162573) (lf 9150449838557864919070) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915977) (lf 1044957720103157796) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593097067773902854) (lf 3178821) (lf 8560172049193664806954) (lf 9961593097067773902854)) (node (lf 134152365310100) (lf 711652313672171544) (lf 134152365310100) (lf 134152365310100)) (node (lf 8855446076609906933904) (lf 1135020367070330958) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584211047) (lf 140749837066296) (lf 7584211047) (lf 7584211047))) (node (node (lf 31337759301653) (lf 3228021) (lf 8707800052675719594040) (lf 31337759301653)) (node (lf 1564735) (lf 954873081829687368) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 9298276005921082507318) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867093) (lf 7231916385199915925512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125905692598437) (lf 138548129792067) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912811079) (lf 8265006119719660945432) (lf 6912811079) (lf 6912811079)) (node (lf 1892581) (lf 9298276022413756923988) (lf 1892581) (lf 1892581)) (node (lf 68727329366077) (lf 882806686598234124) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1122313) (lf 3227941) (lf 7231916400593078714404) (lf 1122313)) (node (lf 16040583311) (lf 918841539252813888) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 9150512888952648220702) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052578913616040) (lf 116009885728810) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114908697059465) (lf 3440975) (lf 1071953475719888944) (lf 114908697059465)) (node (lf 105015777091751) (lf 864777999537930270) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 900825490133680192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 134155384815676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080595979) (lf 3359103) (lf 1071964470836232252) (lf 2080595979)) (node (lf 35738356260921) (lf 1008922874427998292) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810587) (lf 8855392024062220468288) (lf 1810587) (lf 1810587)) (node (lf 136905641205973) (lf 7231979435594699227144) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282290311) (lf 1080971123154092056) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874309) (lf 8265069170114444247064) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 122606552645644) (lf 7315726437) (lf 7315726437)) (node (lf 25636552766) (lf 936856480001851404) (lf 25636552766) (lf 25636552766))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 7231871352502177021966) (lf 1138823)) (node (lf 101716705222793) (lf 927831144039825438) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668906181) (lf 1008898686111711262) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 134155384815628) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3326257) (lf 9002947946860493013028) (lf 6198790635083801870468)) (node (lf 16174686353) (lf 927853686511222860) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418185) (lf 136350985945208) (lf 62127843418185) (lf 62127843418185)) (node (lf 13429788193594314408036) (lf 936845485086998576) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1243039678052057092) (lf 3490145) (lf 1153052358302613552) (lf 1243039678052057092)) (node (lf 12416639129) (lf 100067102031926) (lf 12416639129) (lf 12416639129)) (node (lf 2023641) (lf 954876382243618894) (lf 2023641) (lf 2023641)) (node (lf 141303419347177) (lf 882780298318807048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1843359) (lf 11275624592) (lf 1153051259730493502) (lf 1843359)) (node (lf 581699) (lf 9150296712871999160344) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 9150539933640156676168) (lf 16980386013) (lf 16980386013)) (node (lf 1117028513516142774) (lf 792711602964119564) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 8560145012202737745934) (lf 4630618117)) (node (lf 130304007577771) (lf 107214598897718) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 7527091324072197799966) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 950352989795991572) (lf 15503777959) (lf 15503777959))) (node (node (lf 909820593553129611) (lf 3178813) (lf 6789194546121779052586) (lf 909820593553129611)) (node (lf 12416606357) (lf 1080980471888609364) (lf 12416606357) (lf 12416606357)) (node (lf 132505178579145) (lf 1008916278968844360) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 140752455090226) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563207) (lf 3260781) (lf 7231979461982978293816) (lf 2080563207)) (node (lf 4228358171) (lf 1116992772810670134) (lf 4228358171) (lf 4228358171)) (node (lf 5973385241) (lf 8265042165009354391606) (lf 5973385241) (lf 5973385241)) (node (lf 7986913395) (lf 738665109706276872) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 116559172468820) (lf 8781713142954398154832) (lf 417827)) (node (lf 112713432342661) (lf 1116987275789402136) (lf 112713432342661) (lf 112713432342661)) (node (lf 193520556769360) (lf 9150593979034708475980) (lf 193520556769360) (lf 193520556769360)) (node (lf 141303956185273) (lf 91263491948556) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2617434119) (lf 3293461) (lf 1153018271562596372) (lf 2617434119)) (node (lf 12819243151) (lf 116561320181844) (lf 12819243151) (lf 12819243151)) (node (lf 100344827885064449117683724) (lf 7822320294045380313118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789388457) (lf 1004399485067329574) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113809185431687) (lf 3293509) (lf 801737494722134064) (lf 113809185431687)) (node (lf 34638441930791) (lf 864774701003046936) (lf 34638441930791) (lf 34638441930791)) (node (lf 680003) (lf 1080987067146436704) (lf 680003) (lf 680003)) (node (lf 7449927759) (lf 122608297689148) (lf 7449927759) (lf 7449927759))) (node (node (lf 10330573028832560988180) (lf 3375481) (lf 8781695115361749106744) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 1135017066924834888) (lf 35738356211743) (lf 35738356211743)) (node (lf 9150593986187708924056) (lf 8855337980866691924032) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13724918087124272316500) (lf 1153018270757289992) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15369347237) (lf 711652308504789016) (lf 15369347237) (lf 15369347237)) (node (lf 15503794375) (lf 7527172385566955733016) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 9298276037806919712880) (lf 1876131) (lf 1876131)) (node (lf 1711436585662906428) (lf 140749836845068) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 9740205143286557491204) (lf 3162407) (lf 9002803831672416895012) (lf 9740205143286557491204)) (node (lf 1071961176731369614) (lf 1008911880586788928) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322920481182758518798) (lf 9150539910550412492830) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315742763) (lf 950367284923760682) (lf 7315742763) (lf 7315742763))) (node (node (lf 11879456905) (lf 3375445) (lf 1153025970023153712) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 954849992085504030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 1008911881190768704) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1062972120357503038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269899) (lf 3473791) (lf 1071971067906097212) (lf 1269899)) (node (lf 11806208975238779568176) (lf 1080987065535823968) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715)) (node (lf 16980549861) (lf 1153025967338799112) (lf 16980549861) (lf 16980549861))) (node (node (lf 8486322021408760414342) (lf 92369580482590) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 8855392002071987912728) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852630117) (lf 116010288283660) (lf 7852630117) (lf 7852630117)) (node (lf 141304224751841) (lf 1071971067906097164) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 90117) (lf 141303956250849) (lf 140753461166092) (lf 90117)) (node (lf 101716705222823) (lf 107213927727134) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135754527523827993837576) (lf 9298167903037351002136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 122607894986764) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454791) (lf 3326247) (lf 936838887815741476) (lf 92918464454791)) (node (lf 20402012209) (lf 1135014321366990912) (lf 20402012209) (lf 20402012209)) (node (lf 8781650092566125297806) (lf 9150666011339979096094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726091) (lf 1098994318964588586) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3424599) (lf 1153029268558086192) (lf 1204243)) (node (lf 9076653868811560468630) (lf 11544101008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 927851485944463432) (lf 974937) (lf 974937)) (node (lf 13577312604388730732592) (lf 140751649931332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14765211796) (lf 107212987195422) (lf 1071986461069115452) (lf 14765211796)) (node (lf 12953575609) (lf 1135043455203901560) (lf 12953575609) (lf 12953575609)) (node (lf 2056347) (lf 7600977402648716738632) (lf 2056347) (lf 2056347)) (node (lf 8121147507) (lf 8707800026287440527368) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7674638246268285353998) (lf 1597579)) (node (lf 8560118009301034123428) (lf 1008913529518686238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443769540) (lf 864785697058848798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927719) (lf 950352989393338382) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399556) (lf 3309875) (lf 7010591501604692099110) (lf 7379454317793767399556)) (node (lf 132503030833297) (lf 1008918477656555596) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858317001) (lf 954863187835650102) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091627) (lf 1071979318672736304) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14295441557) (lf 3228003) (lf 140749434224690) (lf 14295441557)) (node (lf 136901614297257) (lf 116559776448596) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827015) (lf 1135023665873649748) (lf 1827015) (lf 1827015)) (node (lf 132507057660081) (lf 6051171642093026263048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1581209) (lf 100066498052150) (lf 1153035866970128452) (lf 1581209)) (node (lf 1613893) (lf 918826693161484312) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9150666034429723279432) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164312) (lf 792714901499052044) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 8560226076996030562318) (lf 11074084997)) (node (lf 1062946280693907620) (lf 123158389915744) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 9297978755151535980574) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 950356289404665892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1207006482449645572) (lf 3350935) (lf 1153019372550635562) (lf 1207006482449645572)) (node (lf 12416491669) (lf 1117015865977405536) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353737) (lf 1008918477992099916) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167084) (lf 1004410481391730744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546515) (lf 3342703) (lf 9002866893062316474424) (lf 10671546515)) (node (lf 4228210715) (lf 954868683783176256) (lf 4228210715) (lf 4228210715)) (node (lf 5973286937) (lf 8855392018564662329398) (lf 5973286937) (lf 5973286937)) (node (lf 16577880243) (lf 7674593206973476683784) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 123158389719136) (lf 1153051262549065832) (lf 1351717)) (node (lf 8412670172896167502018) (lf 7822239225953552613400) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 9298167932724164952142) (lf 942181) (lf 942181)) (node (lf 9187586568371679461560) (lf 936845484885409804) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 8560226080294565445652) (lf 13355786375)) (node (lf 16040419495) (lf 900827140072210486) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132676) (lf 7600977379558972555294) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 122606687060006) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13892706443) (lf 3457353) (lf 8560118009296671146032) (lf 13892706443)) (node (lf 34638307680295) (lf 1008889889079164952) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 900819992575541302) (lf 1990867) (lf 1990867)) (node (lf 16175194343) (lf 127558314950716) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876937) (lf 3187075) (lf 936853181466918972) (lf 10268876937)) (node (lf 516127) (lf 1117004867438575692) (lf 516127) (lf 516127)) (node (lf 679963) (lf 8265060184905422045248) (lf 679963) (lf 679963)) (node (lf 16712114419) (lf 855758700152324104) (lf 16712114419) (lf 16712114419))) (node (node (lf 1324114368157466630) (lf 918841536568459288) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8486430125394151096454) (lf 9150485864056349065240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 1004403881100640264) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 129749620326412) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 155659) (lf 1157563659344281824) (lf 1153002877996924942) (lf 155659)) (node (lf 128104447402121) (lf 878307491057238046) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 94569275572254) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 122608297689100) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 3260715) (lf 8560145024297365651492) (lf 92918464454789)) (node (lf 12953460909) (lf 954873077803057219) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 105564660367424) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 950360688256548912) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 3490139) (lf 9002947953457562779696) (lf 10403094675)) (node (lf 66524279136281) (lf 112161461502028) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 1135017068803883080) (lf 974919) (lf 974919)) (node (lf 132507192107185) (lf 140753462091886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1288063580369010702) (lf 89620399390744) (lf 140753863868476) (lf 1288063580369010702)) (node (lf 12953526449) (lf 7084261376612771282968) (lf 12953526449) (lf 12953526449)) (node (lf 6510321741) (lf 9150503904843137646664) (lf 6510321741) (lf 6510321741)) (node (lf 974951) (lf 8707908112678497615880) (lf 974951) (lf 974951)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7674647253467540111374) (lf 1089541)) (node (lf 1400875) (lf 1080971123556745246) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 954857689606422558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1004403881503293454) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3506487) (lf 1062940778772791334) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 1135019269370642508) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709085573321) (lf 918839888374759488) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307900154029) (lf 140752455073840) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1745045) (lf 3211625) (lf 855785088431390776) (lf 1745045)) (node (lf 16711688377) (lf 138550009004156) (lf 16711688377) (lf 16711688377)) (node (lf 1630359) (lf 1117024660526923888) (lf 1630359) (lf 1630359)) (node (lf 141303419117745) (lf 7674485120582419595272) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1843393) (lf 105562780491840) (lf 1153051260133146692) (lf 1843393)) (node (lf 55531042054213) (lf 1134999475275661336) (lf 55531042054213) (lf 55531042054213)) (node (lf 1827023) (lf 8855365009061525962828) (lf 1827023) (lf 1827023)) (node (lf 13872496542763149099064) (lf 747687700647411724) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 1153049057485979662) (lf 13221798021)) (node (lf 11879669927) (lf 105564659540032) (lf 11879669927) (lf 11879669927)) (node (lf 59928820162629) (lf 7822284265248361283614) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 122606552842276) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789794823) (lf 3506497) (lf 8707718980185845383210) (lf 43432789794823)) (node (lf 101167016476820) (lf 1135039055815114819) (lf 101167016476820) (lf 101167016476820)) (node (lf 8265082710607389065360) (lf 1008919577503727694) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9298240007367613317292) (lf 1062965522885083192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159239) (lf 3506545) (lf 8781532985775163473976) (lf 12282159239)) (node (lf 1414164371210584090) (lf 1135012668878323776) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 16711885013) (lf 9298167919530025418806) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867123) (lf 8560054936911655288840) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1315106069256880132) (lf 136349106503747) (lf 1153055660864077932) (lf 1315106069256880132)) (node (lf 8412670172895966150788) (lf 7527136356769936703512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 9298167936022699835476) (lf 843843) (lf 843843)) (node (lf 16980599019) (lf 140749299908620) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 1153035863748902932) (lf 11208417415)) (node (lf 12819161231) (lf 1135014320695902262) (lf 12819161231) (lf 12819161231)) (node (lf 1062970472097464516) (lf 9298077834343338311710) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855486620552901755048) (lf 950356289807319082) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 3391821) (lf 936845484885508144) (lf 7600770206283894702214)) (node (lf 93696104730989123407757334) (lf 92369581113374) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1080963977670688822) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 130856044576828) (lf 1974385) (lf 1974385))) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 936856480001851452) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 1080977169931173966) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 8265069192104676802624) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 1062924286098374664) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15503532199) (lf 1008895936929988632) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874311) (lf 9150503878454858579992) (lf 57729796874311) (lf 57729796874311)) (node (lf 1597603) (lf 1004417075240370184) (lf 1597603) (lf 1597603)) (node (lf 1139548161054703836) (lf 936853181466918924) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204357) (lf 1157561459784024256) (lf 7674584203072756809742) (lf 1204357)) (node (lf 101716168319113) (lf 900827138461597726) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 918826693564137502) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 129757338238988) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 3211569) (lf 8560226089090658467876) (lf 110511187435657)) (node (lf 11879653521) (lf 1080973874818842696) (lf 11879653521) (lf 11879653521)) (node (lf 62127843434569) (lf 116559776645204) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930661) (lf 1004407182319927344) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46730922074131) (lf 3408225) (lf 1153049059767681072) (lf 46730922074131)) (node (lf 1405189058262908952) (lf 131952670802032) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1777875) (lf 1080976072298594380) (lf 1777875) (lf 1777875)) (node (lf 141303419363537) (lf 738665108095467528) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302681) (lf 89620802043934) (lf 8560226103384309628990) (lf 1302681)) (node (lf 1153027620231119024) (lf 7822131139562495524888) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8389369933) (lf 9150512912042392404040) (lf 8389369933) (lf 8389369933)) (node (lf 16712130743) (lf 1153055654153191432) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 1044913185855340558) (lf 4630585349)) (node (lf 129204227498123) (lf 100066832859171) (lf 129204227498123) (lf 129204227498123)) (node (lf 5167996939) (lf 1135001674701570078) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 936826793389326350) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3359035) (lf 1153025969352065062) (lf 11476787339)) (node (lf 133602945163411) (lf 1117005970372755534) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573265) (lf 1116998271979421760) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091597) (lf 1062965522482430002) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677910023) (lf 3178861) (lf 1062950674377441336) (lf 1677910023)) (node (lf 9150449853405433495704) (lf 954863186225037366) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 6510288981) (lf 8265006136212335362102) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464106941382832) (lf 7674512142180183867400) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 303139) (lf 112163273441356) (lf 8781695128555888640080) (lf 303139)) (node (lf 97926681115943859833552900) (lf 954857689203769368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401323098192) (lf 9150539935839179931724) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283577) (lf 936838887815544844) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 7231862348601457147924) (lf 2617319431)) (node (lf 12819243175) (lf 112163273670732) (lf 12819243175) (lf 12819243175)) (node (lf 51132458639373) (lf 9298023791147809767454) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915945) (lf 1071979317867429924) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956875) (lf 3195205) (lf 8560226092389193351210) (lf 9731956875)) (node (lf 134152767963284) (lf 92369178460184) (lf 134152767963284) (lf 134152767963284)) (node (lf 8855446076609772716176) (lf 1008922876038611028) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856897103) (lf 140751649833016) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 31337759285257) (lf 3277173) (lf 8781587028970692018232) (lf 31337759285257)) (node (lf 4362592311) (lf 1008916277358231624) (lf 4362592311) (lf 4362592311)) (node (lf 16711885001) (lf 7600959383852160712768) (lf 16711885001) (lf 16711885001)) (node (lf 66528306045013) (lf 7674638242969750470664) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11342749829) (lf 138551552508028) (lf 11342749829) (lf 11342749829)) (node (lf 4899528711) (lf 8855301930079440338968) (lf 4899528711) (lf 4899528711)) (node (lf 1925349) (lf 9150666047623862812768) (lf 1925349) (lf 1925349)) (node (lf 68727329235005) (lf 936849882931986444) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 40133852209159) (lf 3260709) (lf 7674638258362913259556) (lf 40133852209159)) (node (lf 855780697633505422) (lf 927848738507571264) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322920481182758551622) (lf 9298086841542593069086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1925227) (lf 122606955495466) (lf 1925227) (lf 1925227))) (node (node (lf 11879456911) (lf 3457359) (lf 140749300006960) (lf 11879456911)) (node (lf 101717107859607) (lf 900806796556959774) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 918839888643194944) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 17180549180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 253979) (lf 3383707) (lf 140750642249788) (lf 253979)) (node (lf 35738356260913) (lf 1080980468466057300) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827019) (lf 9150539929242110165056) (lf 1827019) (lf 1827019)) (node (lf 16712114405) (lf 7674701293364533772296) (lf 16712114405) (lf 16712114405))) (node (node (lf 15503646887) (lf 1116999920173121560) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8855364980474223640600) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 122606686879756) (lf 7852597349) (lf 7852597349)) (node (lf 25636487230) (lf 1071964470836232204) (lf 25636487230) (lf 25636487230))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 7674593210272011567118) (lf 1204359)) (node (lf 128105521225897) (lf 927848736225869854) (lf 128105521225897) (lf 128105521225897)) (node (lf 119310502109321) (lf 1080956280149770270) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 17181597708) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3162419) (lf 1153035864822644772) (lf 7379382255801213173892)) (node (lf 106114751766697) (lf 954875276826345507) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192781) (lf 138550009200764) (lf 62128917192781) (lf 62128917192781)) (node (lf 13429734148749317144652) (lf 950373882396278832) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1243039678253408260) (lf 3514795) (lf 1153055656837546032) (lf 1243039678253408260)) (node (lf 16711622839) (lf 105564660170816) (lf 16711622839) (lf 16711622839)) (node (lf 1777815) (lf 1008919577772163150) (lf 1777815) (lf 1777815)) (node (lf 132507057856721) (lf 936823494652559368) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562897) (lf 11275468867) (lf 1153052359242137662) (lf 10671562897)) (node (lf 614467) (lf 9297870665461944008728) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 9298113886230101524552) (lf 1843421) (lf 1843421)) (node (lf 2039929) (lf 882783596853706764) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 1153025967741452302) (lf 2483200005)) (node (lf 130303739125925) (lf 105564391079971) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 7822239229252087496734) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 116008409333780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 147335430619140) (lf 3195197) (lf 7674638261661448142890) (lf 147335430619140)) (node (lf 16443187379) (lf 1117009268907638868) (lf 16443187379) (lf 16443187379)) (node (lf 114912724066449) (lf 1080973873006903368) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127590573) (lf 116010825252920) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 3309933) (lf 7674701319752812838968) (lf 3691241495)) (node (lf 4094058539) (lf 1135007171320184886) (lf 4094058539) (lf 4094058539)) (node (lf 6510288969) (lf 9298059833138968330294) (lf 6510288969) (lf 6510288969)) (node (lf 7852679219) (lf 7231862342004387381256) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 116561319952468) (lf 1153051260938453072) (lf 1351843)) (node (lf 125908377215173) (lf 1135001674298916888) (lf 125908377215173) (lf 125908377215173)) (node (lf 17248821457) (lf 9298167931624653324364) (lf 17248821457) (lf 17248821457)) (node (lf 141303956054201) (lf 855775192826560524) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 7674674278363839266836) (lf 4765048839)) (node (lf 16040583345) (lf 123156846370912) (lf 16040583345) (lf 16040583345)) (node (lf 100344827939109294114897932) (lf 8265042151815214858270) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 950357389050527782) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671497359) (lf 3342661) (lf 7674647272159237783600) (lf 10671497359)) (node (lf 34638441930775) (lf 900803498022076440) (lf 34638441930775) (lf 34638441930775)) (node (lf 942163) (lf 1117015864165466208) (lf 942163) (lf 942163)) (node (lf 13503521126143666995278) (lf 116011630624828) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 84628054252196339615170568) (lf 3408249) (lf 1153049060304551992) (lf 84628054252196339615170568)) (node (lf 4362592311) (lf 927853683088670796) (lf 4362592311) (lf 4362592311)) (node (lf 761939) (lf 9150485886046581620800) (lf 761939) (lf 761939)) (node (lf 13724936101522781798484) (lf 7674647250169005228040) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8412490009117514285188) (lf 878288798956634136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 7600959361861928157208) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 122604673400840) (lf 1925351) (lf 1925351)) (node (lf 1711436585126035516) (lf 104457765879820) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1188989884648439812) (lf 3211559) (lf 1153018272636338212) (lf 1188989884648439812)) (node (lf 1071961176731336846) (lf 1008913531800387648) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12322920480632667160590) (lf 9298113863140357341214) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449960491) (lf 950373881993625642) (lf 7449960491) (lf 7449960491))) (node (node (lf 14026940553) (lf 3391829) (lf 7674728336952530599984) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 1008893187614048286) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 1080969475228827712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695729) (lf 1071979319612260414) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579283) (lf 3506559) (lf 140751447654460) (lf 10671579283)) (node (lf 1441187619047702584) (lf 1117015862554853472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 9298167925027583557696) (lf 2056403) (lf 2056403)) (node (lf 16980549845) (lf 7674728314962298044424) (lf 16980549845) (lf 16980549845))) (node (node (lf 97318121824421) (lf 107213659291678) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 9150539907251877609496) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 122607358050316) (lf 7315693637) (lf 7315693637)) (node (lf 141304224751809) (lf 140751447654412) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155653) (lf 141303956250817) (lf 140753863868428) (lf 155653)) (node (lf 128104984289447) (lf 819744752982736926) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877768) (lf 9150666008041444212760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 14160461836) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499207) (lf 3162411) (lf 1044925280483246116) (lf 110510650499207)) (node (lf 167133284139057) (lf 918844288233209928) (lf 167133284139057) (lf 167133284139057)) (node (lf 8781650092566125265038) (lf 9298239963929923944478) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726059) (lf 140751649718314) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3359067) (lf 8560226095687728234544) (lf 1543675923)) (node (lf 1515577) (lf 100066833596470) (lf 1515577) (lf 1515577)) (node (lf 729111) (lf 954873083708735560) (lf 729111) (lf 729111)) (node (lf 132507192107241) (lf 140752455336016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 107214597963811) (lf 1099008059235991612) (lf 1302559)) (node (lf 141300197744825) (lf 756691609017630744) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956932425629850) (lf 7822338331533634011208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 991351) (lf 8781587002582412951560) (lf 991351) (lf 991351)))) (node (node (node (lf 1335443) (lf 3293443) (lf 8560081961807954444302) (lf 1335443)) (node (lf 8560081976655523119240) (lf 1080950779503992862) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7969930299079227113608) (lf 900814494077878302) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798631) (lf 1004399483456716814) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3359031) (lf 855775192826740774) (lf 1138699)) (node (lf 132504104607913) (lf 1008918479804039244) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573325) (lf 1008906383364194358) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057873069) (lf 1098994319367241776) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876933) (lf 3260771) (lf 8707718984583891894322) (lf 10268876933)) (node (lf 136901614297241) (lf 123156846215264) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023647) (lf 1080987067414872160) (lf 2023647) (lf 2023647)) (node (lf 141303419314385) (lf 6124958618387998687240) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1843353) (lf 100065222352950) (lf 8781695121958818873412) (lf 1843353)) (node (lf 46734412161093) (lf 954855490180513816) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810637) (lf 9298239987019668127816) (lf 1810637) (lf 1810637)) (node (lf 13872496543863466164280) (lf 81367887151116) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221568645) (lf 3293453) (lf 9002947934765865107470) (lf 13221568645)) (node (lf 129754184655018) (lf 138551552704636) (lf 129754184655018) (lf 129754184655018)) (node (lf 44535388921869) (lf 7379562407478526738462) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757368004680) (lf 1004399484933111844) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 147339658502148) (lf 3375425) (lf 1153022671085568042) (lf 147339658502148)) (node (lf 16443187365) (lf 1135030264486920288) (lf 16443187365) (lf 16443187365)) (node (lf 123709085524113) (lf 1080976072030158924) (lf 123709085524113) (lf 123709085524113)) (node (lf 8855504637150434525356) (lf 950373882933149752) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159251) (lf 3375473) (lf 1153025970560024632) (lf 12282159251)) (node (lf 1414164371881738282) (lf 1008911879311720512) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8120901657) (lf 9298113876334496874550) (lf 8120901657) (lf 8120901657)) (node (lf 16846315699) (lf 765686707470549000) (lf 16846315699) (lf 16846315699))) (node (node (lf 160531180961796) (lf 131951059927107) (lf 1153052362060709992) (lf 160531180961796)) (node (lf 7822338331541218279556) (lf 8264961083723387158552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827427) (lf 9298276019115222040654) (lf 827427) (lf 827427)) (node (lf 9445854497302006923448) (lf 1044931877552914444) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 8707800032884510294036) (lf 10134610055)) (node (lf 12819193999) (lf 927848737836482614) (lf 12819193999) (lf 12819193999)) (node (lf 990906280989769924) (lf 7822338308443889827870) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835670185) (lf 1004407181648838694) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671480967) (lf 3490121) (lf 8781478938181588418608) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 1080947483117223960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 918834391085056054) (lf 1728659) (lf 1728659)) (node (lf 16175194319) (lf 129749620514876) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715094446217) (lf 3219847) (lf 1044939574134423612) (lf 101715094446217)) (node (lf 4228309023) (lf 1135019265948090444) (lf 4228309023) (lf 4228309023)) (node (lf 614427) (lf 9150503900445091135552) (lf 614427) (lf 614427)) (node (lf 139104664576213) (lf 882780298319200264) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10847144912192639614982) (lf 927848735823216664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 9298059816646293913624) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 116007604027400) (lf 1925283) (lf 1925283)) (node (lf 1153060609606975724) (lf 130849266171916) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157563659344281792) (lf 6125057700878335901710) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 900806791724818462) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 819747501761806366) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 122608700391436) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 3309867) (lf 1153025969217847332) (lf 110510650499205)) (node (lf 11879686289) (lf 954873085252239432) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 109962706878536) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 1004403883784994864) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3539291) (lf 1153035865627951152) (lf 12013707411)) (node (lf 66524816023577) (lf 113260973129806) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 927853684967718988) (lf 581655) (lf 581655)) (node (lf 141303419363561) (lf 140753864646772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1288063580368977934) (lf 83572547936280) (lf 7674728344649111994430) (lf 1288063580368977934)) (node (lf 141300197695665) (lf 7379409281792660979736) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389402717) (lf 7822347338732888768584) (lf 8389402717) (lf 8389402717)) (node (lf 974903) (lf 8781695088973470040072) (lf 974903) (lf 974903)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7010591488410552565774) (lf 872488965)) (node (lf 1342130965958639626) (lf 1116999920575774750) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8560262142083443753096) (lf 1008900885134966814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 116008006680590) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3178809) (lf 1071947978161750054) (lf 5033271307)) (node (lf 12282388627) (lf 954876383787122766) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 954868685393788992) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091621) (lf 950360688390766642) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295408773) (lf 3228009) (lf 882806686598266936) (lf 14295408773)) (node (lf 12416524441) (lf 864791193677463606) (lf 12416524441) (lf 12416524441)) (node (lf 2023575) (lf 1135043457082949752) (lf 2023575) (lf 2023575)) (node (lf 9445818464107210014896) (lf 8781289765007005958152) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15100747921) (lf 107215269789760) (lf 1153052359644790852) (lf 15100747921)) (node (lf 55531042086981) (lf 819749700382408728) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826975) (lf 9298086866831360507980) (lf 1826975) (lf 1826975)) (node (lf 141303956300009) (lf 792723697592205324) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 882795696851320965) (lf 3244303) (lf 8781713106670514438158) (lf 882795696851320965)) (node (lf 12819243179) (lf 107215270019136) (lf 12819243179) (lf 12819243179)) (node (lf 44535388872717) (lf 8265006123018195828766) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 1004407181514620964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1215988393071165446) (lf 3522881) (lf 1153025969620500522) (lf 1215988393071165446)) (node (lf 134152768077988) (lf 1135039060579942512) (lf 134152768077988) (lf 134152768077988)) (node (lf 8855378520966094717072) (lf 1080977171541786702) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1957999) (lf 1071972722139840568) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 3178869) (lf 1153029269094957112) (lf 6715326495144419672198)) (node (lf 8389140541) (lf 918844284810657864) (lf 8389140541) (lf 8389140541)) (node (lf 14564368537) (lf 9150666024534118629430) (lf 14564368537) (lf 14564368537)) (node (lf 68727329415253) (lf 792708305234821128) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11611218085) (lf 136352529252472) (lf 11611218085) (lf 11611218085)) (node (lf 1630279) (lf 7600923333064909127704) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 9150666041026793046100) (lf 942187) (lf 942187)) (node (lf 138555311407338) (lf 101159096745996) (lf 138555311407338) (lf 138555311407338)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 7231871364596804927524) (lf 13356032135)) (node (lf 16040583335) (lf 900825489529700416) (lf 16040583335) (lf 16040583335)) (node (lf 1062970472298815684) (lf 7822347315643144585246) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150634525732254580904) (lf 950357389318963242) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956873) (lf 3457357) (lf 1044931877553012784) (lf 9731956873)) (node (lf 105015777091763) (lf 94568604368926) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 1116992774689718326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 130856849883196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 3506557) (lf 1044942872669356092) (lf 1269787)) (node (lf 105565935550622) (lf 1117005966950203470) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810635) (lf 8855365002464456196160) (lf 1810635) (lf 1810635)) (node (lf 139104933028053) (lf 1071931485487333384) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100616656707719) (lf 1008913529116033048) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 9298077831044803428376) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 122605076070412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609204256988) (lf 1044939574134423564) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1335429) (lf 9482761497348356702400) (lf 8781388847497343172622) (lf 1335429)) (node (lf 128105521160357) (lf 918823944785068062) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 927833892818894878) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 130856849883148) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 3244337) (lf 8707800041680603316260) (lf 110512261177481)) (node (lf 16174686377) (lf 1117002671837872200) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192783) (lf 123156846411872) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 950367285326413872) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46730922074117) (lf 3440993) (lf 8781713125362212110384) (lf 46730922074117)) (node (lf 12953526455) (lf 136350717313144) (lf 12953526455) (lf 12953526455)) (node (lf 1827033) (lf 1117004869317623884) (lf 1827033) (lf 1827033)) (node (lf 141303419363505) (lf 792708304429219848) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302673) (lf 86871082819614) (lf 1153035866567475262) (lf 1302673)) (node (lf 1597507) (lf 8264852997332330070040) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 8265096218100487585864) (lf 15101305045) (lf 15101305045)) (node (lf 16577880247) (lf 738668406630367244) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 1062927584633257998) (lf 1409392645)) (node (lf 1053936882281627786) (lf 100066833752118) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99740291179273090748661770) (lf 7084369466302363254814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 1071979316391034894) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3391803) (lf 1153035864956862502) (lf 11476885643)) (node (lf 1089971177395601554) (lf 1135020368882270286) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595473) (lf 1135012670488936512) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104396091565) (lf 1071972721737187378) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691192343) (lf 3195245) (lf 1071957873766400056) (lf 3691192343)) (node (lf 4228358195) (lf 1008906381753581622) (lf 4228358195) (lf 4228358195)) (node (lf 5973385289) (lf 8855301946572114755638) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 6125057697579801018376) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 319523) (lf 113259361976387) (lf 9003056057440805912656) (lf 319523)) (node (lf 117111747322053) (lf 1008900884732313624) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802136) (lf 9298113888429124780108) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905641238713) (lf 1044925280483049484) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764803079) (lf 3227925) (lf 7674593213570546450452) (lf 4764803079)) (node (lf 11879637135) (lf 113262785298510) (lf 11879637135) (lf 11879637135)) (node (lf 59928551661581) (lf 7527172388865490616350) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 140752454975524) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113809185431691) (lf 3227973) (lf 1153035865225297962) (lf 113809185431691)) (node (lf 1499191) (lf 94568201715736) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1080980470076670036) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 140752455139384) (lf 7584211023) (lf 7584211023))) (node (node (lf 48932092846089) (lf 3309941) (lf 9002947957855609290808) (lf 48932092846089)) (node (lf 4362592287) (lf 1080973871396290632) (lf 4362592287) (lf 4362592287)) (node (lf 14564270233) (lf 7822320312737077985344) (lf 14564270233) (lf 14564270233)) (node (lf 68727329300565) (lf 8560081958509419560968) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15369314469) (lf 711652306357305368) (lf 15369314469) (lf 15369314469)) (node (lf 5302181895) (lf 9150449835259330035736) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885)) (node (lf 1711436585663037532) (lf 1062950674377408524) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 40133852209157) (lf 3309861) (lf 8560081973902582349860) (lf 40133852209157)) (node (lf 1071961176731369638) (lf 954868685058244672) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12322785372643846045710) (lf 8265096195010743402526) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449976939) (lf 950363986388828202) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026940559) (lf 3490127) (lf 7231979457584931782704) (lf 14026940559)) (node (lf 135802102669479) (lf 918821195066474526) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 927847087897952320) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 17181597756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302683) (lf 3408255) (lf 1044949469739221052) (lf 1302683)) (node (lf 35738356228145) (lf 1117009265485086804) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056415) (lf 9298113881832055013440) (lf 2056415) (lf 2056415)) (node (lf 16712114389) (lf 8560145008904202862600) (lf 16712114389) (lf 16712114389))) (node (node (lf 15503515783) (lf 1135014318682636312) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745221) (lf 9298086838244058185752) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 116009885581324) (lf 7047258181) (lf 7047258181)) (node (lf 210014640652350) (lf 140750642249740) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 6494019603950962294798) (lf 1597575)) (node (lf 128104984289417) (lf 954852741804097566) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 1116985077168799774) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815079) (lf 17181696012) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454313395251101828) (lf 3195187) (lf 8781713118765142343716) (lf 7379454313395251101828)) (node (lf 97318390276241) (lf 954875282128011340) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192777) (lf 864791195288076342) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788193594314408012) (lf 1004417077924724784) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1220755) (lf 3539297) (lf 1153022671622438962) (lf 1220755)) (node (lf 106115288719529) (lf 109962706681928) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 1008922876307046484) (lf 1728711) (lf 1728711)) (node (lf 132507057856689) (lf 1044909887320064008) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100797081) (lf 13087604880) (lf 1153055657777070142) (lf 15100797081)) (node (lf 1614019) (lf 94569275523096) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 8855446071655795523656) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 936826793187459084) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 7674728318260832927758) (lf 4630683653)) (node (lf 130304007577765) (lf 107215269986368) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 8264961087021922041886) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 936830091924209684) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482449645572) (lf 3244349) (lf 8560081977201117233194) (lf 1207006482449645572)) (node (lf 12013838485) (lf 1135023667417153620) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353741) (lf 1117002670025932872) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307497500845) (lf 122607895019576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 3342701) (lf 8560145035292481929272) (lf 10671562903)) (node (lf 4094058523) (lf 900825488254632000) (lf 4094058523) (lf 4094058523)) (node (lf 8120967257) (lf 7822338321638029361206) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 7674584199774221926408) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 123154966773795) (lf 1153052360450097232) (lf 1368227)) (node (lf 117111478853765) (lf 7084369463003828371480) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191888) (lf 9150666036628746534988) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445854497302812360920) (lf 792726996127137804) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 936830091722719252) (lf 9597689991)) (node (lf 16040468623) (lf 123158389948512) (lf 16040468623) (lf 16040468623)) (node (lf 130305886871749) (lf 8855337962174994251806) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899561) (lf 950360687585460262) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113810124972175) (lf 3375433) (lf 828759092486406192) (lf 113810124972175)) (node (lf 65425170178103) (lf 918817896531591192) (lf 65425170178103) (lf 65425170178103)) (node (lf 679955) (lf 1135030262674980960) (lf 679955) (lf 679955)) (node (lf 132507192090831) (lf 122608700391484) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330573028832560988168) (lf 3424633) (lf 1153051259327840312) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 954875280852942924) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 9298059838636526469184) (lf 761931) (lf 761931)) (node (lf 13724936103172250566740) (lf 7010591485112017682440) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1368103) (lf 878301993096364056) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 7822320290746845429784) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 950352988990685192) (lf 1990887) (lf 1990887)) (node (lf 141304224768237) (lf 107756703416332) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 9740205143286557491204) (lf 3227943) (lf 1153022670682914852) (lf 9740205143286557491204)) (node (lf 1450033) (lf 1080969474624847936) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 8855446048566051340318) (lf 131405666967695) (lf 131405666967695)) (node (lf 7181262891) (lf 1044951123436044330) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844559497) (lf 3473749) (lf 8560172052492199690288) (lf 114910844559497)) (node (lf 9076653869361651925142) (lf 1080950781652107294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1116998272247857216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722499121) (lf 1099000917376532542) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579275) (lf 3539327) (lf 1062977062656868412) (lf 10671579275)) (node (lf 1441187619047702576) (lf 1135030261064368224) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 9150666030031676768320) (lf 1728667) (lf 1728667)) (node (lf 16443547861) (lf 8560172030501967134728) (lf 16443547861) (lf 16443547861))) (node (node (lf 101716168335525) (lf 94568603475998) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 9298113859841822457880) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 116010422517772) (lf 7315693605) (lf 7315693605)) (node (lf 141304224686305) (lf 140753058463756) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 90119) (lf 141303956119745) (lf 6493920524759159963662) (lf 90119)) (node (lf 101716168335497) (lf 878301993499017246) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 9298239960631389061144) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 14965768204) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 3195179) (lf 1062939679261163556) (lf 110511187370119)) (node (lf 167133284139057) (lf 927851487487967304) (lf 167133284139057) (lf 167133284139057)) (node (lf 8781650092016033906830) (lf 9298275992726942973982) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846282987) (lf 140752455024682) (lf 16846282987) (lf 16846282987))) (node (node (lf 3422724115) (lf 3391835) (lf 8707800048277673082928) (lf 3422724115)) (node (lf 35737953558553) (lf 105564391735360) (lf 35737953558553) (lf 35737953558553)) (node (lf 974931) (lf 1008916279237279816) (lf 974931) (lf 974931)) (node (lf 141303419363565) (lf 140753327775852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1288046537603203086) (lf 113262784528419) (lf 140753326932028) (lf 1288046537603203086)) (node (lf 141300197744817) (lf 774706007527112728) (lf 141300197744817) (lf 141300197744817)) (node (lf 1810525) (lf 8265060189303468556360) (lf 1810525) (lf 1810525)) (node (lf 8121147447) (lf 9002947931467330224136) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597587) (lf 3318163) (lf 9002803819577788989454) (lf 1597587)) (node (lf 8560118009301034123400) (lf 1080953531370700830) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 918828892587393054) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 950357387439915022) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3408183) (lf 882796790993616934) (lf 1006739467)) (node (lf 132503030800529) (lf 1080976073842098252) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595533) (lf 1116992774421282870) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639757) (lf 1099000916437008432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220741) (lf 3342691) (lf 1153025970157371442) (lf 1220741)) (node (lf 12953526441) (lf 131952939237488) (lf 12953526441) (lf 12953526441)) (node (lf 1826967) (lf 1117015864433901664) (lf 1826967) (lf 1826967)) (node (lf 141303419314353) (lf 6493893499862860808200) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1581201) (lf 107214598701110) (lf 9003056050843736145988) (lf 1581201)) (node (lf 55530505183301) (lf 1008898685709058072) (lf 55530505183301) (lf 55530505183301)) (node (lf 2072797) (lf 9298276015816687157320) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466033208) (lf 882786895388639244) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11074183301) (lf 3326221) (lf 1153035863346249742) (lf 11074183301)) (node (lf 129753983303844) (lf 105564659515427) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928551710789) (lf 7527136360068471586846) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196226605860044872) (lf 1004400584444756004) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1171471) (lf 3408193) (lf 1062942977796046890) (lf 1171471)) (node (lf 16443187349) (lf 1117024662070427760) (lf 16443187349) (lf 16443187349)) (node (lf 132505178546321) (lf 1117004869049188428) (lf 132505178546321) (lf 132505178546321)) (node (lf 9298240007368015970476) (lf 1004417078461595704) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546503) (lf 3457393) (lf 7674728341350577111096) (lf 10671546503)) (node (lf 1414164371881738266) (lf 1080969473349779520) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 15101272277) (lf 8855446061760190873654) (lf 15101272277) (lf 15101272277)) (node (lf 9224480056519836713138) (lf 7231889363602151653384) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 160535408844834) (lf 131954482741360) (lf 1153055660595642472) (lf 160535408844834)) (node (lf 8412634141899923931268) (lf 8855256894083166552088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 8855446078252865290324) (lf 876647) (lf 876647)) (node (lf 9445854496202495295672) (lf 1062946276330831884) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 8781587009179482718228) (lf 11208351879)) (node (lf 16040583339) (lf 1008913531129298998) (lf 16040583339) (lf 16040583339)) (node (lf 1062963875027697860) (lf 8265060166213724373022) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150666052579048063176) (lf 1062965521677123622) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13892706439) (lf 3244363) (lf 1153022671488221232) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 1116976280136253464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 954863188104085558) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 129756532932668) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393353) (lf 3375485) (lf 1062953972912341052) (lf 12416393353)) (node (lf 12953575607) (lf 954876380364570702) (lf 12953575607) (lf 12953575607)) (node (lf 1558296054108602394) (lf 9298077853035035983936) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 16980549875) (lf 936823494652952584) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282306727) (lf 954852741401444376) (lf 12282306727) (lf 12282306727)) (node (lf 57729259987013) (lf 7822338305145354944536) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 936823494854443016) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975708) (lf 134148203708428) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 1106053) (lf 1157563659344150720) (lf 6493992582353198022670) (lf 1106053)) (node (lf 97318121808009) (lf 900809546275553310) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 864783498035593246) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 122609505796108) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 3326251) (lf 7674728330355460833316) (lf 92919001325701)) (node (lf 16174686381) (lf 1008916278633300040) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434573) (lf 112161730134092) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224444023324234301610) (lf 116010288382000) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 8707908134668730171440) (lf 7748434236364146507923)) (node (lf 1405158271937331224) (lf 116559508013140) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 974871) (lf 954875282731991116) (lf 974871) (lf 974871)) (node (lf 132507192074449) (lf 140753864745076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12819095695) (lf 107212585435160) (lf 8560172060188781084734) (lf 12819095695)) (node (lf 17248559289) (lf 7526983234382605828120) (lf 17248559289) (lf 17248559289)) (node (lf 6241820749) (lf 8265069196502723313736) (lf 6241820749) (lf 6241820749)) (node (lf 16712130803) (lf 8781713103371979554824) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 7231952417295469838350) (lf 1409359877)) (node (lf 11611234443) (lf 1134996726899245086) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1080958479173025822) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 122605076447246) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3211577) (lf 140748628918310) (lf 2885804043)) (node (lf 16308953267) (lf 1008919579315667022) (lf 16308953267) (lf 16308953267)) (node (lf 114912858284177) (lf 1008911880922333248) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057823949) (lf 1004407182454145074) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3309929) (lf 936849882932019256) (lf 1237015)) (node (lf 16711622825) (lf 900819990696493110) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002143725928598) (lf 7600923349557583544374) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8892402629997261095088) (lf 9002650693891923230728) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15101075609) (lf 109964250185800) (lf 1153055658179723332) (lf 15101075609)) (node (lf 97926681079912863791333380) (lf 864785696656195608) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 8265096220299510841420) (lf 1843297) (lf 1843297)) (node (lf 141303956299961) (lf 90163980304396) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1105927) (lf 3293455) (lf 1153051256509267982) (lf 1105927)) (node (lf 11879669903) (lf 109964250415176) (lf 11879669903) (lf 11879669903)) (node (lf 51132727140365) (lf 8855301933377975222302) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 1004410480049553444) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1216014781350232070) (lf 3547567) (lf 7674728333653995716650) (lf 1216014781350232070)) (node (lf 134152768077972) (lf 1135043458626453624) (lf 134152768077972) (lf 134152768077972)) (node (lf 8855446076609906966672) (lf 1117005968560816206) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211051) (lf 1071979319209607224) (lf 7584211051) (lf 7584211051))) (node (node (lf 1253401) (lf 3195253) (lf 8560226100085774745656) (lf 1253401)) (node (lf 173731159212093) (lf 927851484065415240) (lf 173731159212093) (lf 173731159212093)) (node (lf 15101272265) (lf 9298239977124063477814) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867109) (lf 7010555456314998652936) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 95119098552453) (lf 138549405024380) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 7822284261949826400280) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 9298239993616737894484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 855785088431357964) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 7674593222366639472676) (lf 7305658333200028598407)) (node (lf 16040386703) (lf 900827140743299136) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 8265069173412979130398) (lf 1695823) (lf 1695823)) (node (lf 9150666052579047833768) (lf 950360687853895722) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316511015049) (lf 3359055) (lf 1062946276330930224) (lf 97316511015049)) (node (lf 101717107957927) (lf 819742003264143390) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 1135007173199233078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 134154579509308) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080595987) (lf 3539325) (lf 1062957271447273532) (lf 2080595987)) (node (lf 1581121) (lf 1135020365459718222) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 8265096213702441074752) (lf 2056413) (lf 2056413)) (node (lf 16980582645) (lf 140746615652360) (lf 16980582645) (lf 16980582645))) (node (node (lf 127005875314855) (lf 1080953530968047640) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 7822347312344609701912) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 122605478772748) (lf 1876069) (lf 1876069)) (node (lf 25636552814) (lf 140750239547404) (lf 25636552814) (lf 25636552814))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 6494001589552452780046) (lf 1597573)) (node (lf 128104447385737) (lf 918841536971112478) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 954855490583167006) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 134154579509260) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 3309873) (lf 8781587017975575740452) (lf 110512261243017)) (node (lf 16174817457) (lf 1135017070347386952) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 131952939434096) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 1004410480854859824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1243006692703223812) (lf 3473761) (lf 1153051258790969392) (lf 1243006692703223812)) (node (lf 12416639145) (lf 138549740568700) (lf 12416639145) (lf 12416639145)) (node (lf 1777863) (lf 1135019267827138636) (lf 1777863) (lf 1777863)) (node (lf 132507191877809) (lf 74770817318920) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1581215) (lf 107212988088350) (lf 1153049060707205182) (lf 1581215)) (node (lf 565315) (lf 8855148807692109463576) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 8855392028460266979400) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 747675606019325964) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 140747018305550) (lf 2483134469)) (node (lf 97318390292645) (lf 100066832965686) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 7379517371482252951582) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 140752454795278) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3506491) (lf 1153051258119880742) (lf 13624500363)) (node (lf 12416606373) (lf 1008922877850550356) (lf 12416606373) (lf 12416606373)) (node (lf 123709085556937) (lf 918844286421270600) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057627309) (lf 1098994319501459506) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080563219) (lf 3244397) (lf 140749836877880) (lf 2080563219)) (node (lf 4228358187) (lf 1080963975791640630) (lf 4228358187) (lf 4228358187)) (node (lf 8120901717) (lf 9298023804341949300790) (lf 8120901717) (lf 8120901717)) (node (lf 1990771) (lf 6493992579054663139336) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 113262785069134) (lf 1153049061915164752) (lf 352291)) (node (lf 125907840344261) (lf 1080958478770372632) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556802128) (lf 8855446073854818779212) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956185305) (lf 1071946878649925644) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 7674638249566820237332) (lf 2617368583)) (node (lf 16040468647) (lf 116559776604244) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939109294114947140) (lf 7600959365160463040542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388489) (lf 950352991003951142) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956871) (lf 3260741) (lf 1153049059365027882) (lf 9731956871)) (node (lf 31339772796967) (lf 819738704729260056) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 1135023665605214292) (lf 696403) (lf 696403)) (node (lf 7449960527) (lf 116011227922492) (lf 7449960527) (lf 7449960527))) (node (node (lf 10330573011789929414664) (lf 3252619) (lf 1153035866164822072) (lf 10330573011789929414664)) (node (lf 532543) (lf 1117002668415320136) (lf 532543) (lf 532543)) (node (lf 16711884953) (lf 8265042170506912530496) (lf 16711884953) (lf 16711884953)) (node (lf 13724936103172250681444) (lf 8781442887394336833544) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11611185285) (lf 734173610880778264) (lf 11611185285) (lf 11611185285)) (node (lf 13893181639) (lf 9298023787849274884120) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 9298276029010826690656) (lf 1876163) (lf 1876163)) (node (lf 1711436585663037500) (lf 1071957873766367244) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1188963496369373188) (lf 3326245) (lf 8781442902787499622436) (lf 1188963496369373188)) (node (lf 1071953479747289230) (lf 954870336271843392) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920481182758551566) (lf 8855392005370522796062) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315742795) (lf 1004407181917274154) (lf 7315742795) (lf 7315742795))) (node (node (lf 114910844559503) (lf 3293521) (lf 8560145030894435418160) (lf 114910844559503)) (node (lf 105015642742935) (lf 927828394321231902) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 954868685662224448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 17181696060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269907) (lf 3441023) (lf 1062963868517138492) (lf 1269907)) (node (lf 35738222010417) (lf 1135023663994601556) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 139104664461525) (lf 8781505937789120135176) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 127005875298439) (lf 92369580220446) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 8265096191712208519192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258149) (lf 122606955347980) (lf 7047258149) (lf 7047258149)) (node (lf 141304224751857) (lf 1044949469739221004) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 6789194530728616263694) (lf 1204363)) (node (lf 128105521160329) (lf 954870333990141982) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 1134999475678314526) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 1004392886386851854) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 3227955) (lf 792724797909237798) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 954875276826345539) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716473473078771784) (lf 900819992307105846) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13429788191944845590604) (lf 1044957720908464176) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14295408787) (lf 3162467) (lf 1062947375842558002) (lf 14295408787)) (node (lf 136902151184567) (lf 112161729937484) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023635) (lf 1080980470345105492) (lf 2023635) (lf 2023635)) (node (lf 141303419347153) (lf 1071931485486940168) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15100797073) (lf 11543904323) (lf 8560226106682844512324) (lf 15100797073)) (node (lf 1630403) (lf 819747501359153176) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 9150593976835685220424) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 1071934784021839884) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 8781532962685419290638) (lf 4630814725)) (node (lf 96768634470564) (lf 112163273637964) (lf 96768634470564) (lf 96768634470564)) (node (lf 13893197963) (lf 8855256897381701435422) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 1004393987374891044) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1207006482449645572) (lf 3277117) (lf 1153018273038991402) (lf 1207006482449645572)) (node (lf 16443138213) (lf 1080987066810892384) (lf 16443138213) (lf 16443138213)) (node (lf 123709085556881) (lf 927853684699283532) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104127393965) (lf 1004407182856798264) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 3162479) (lf 8707718987882426777656) (lf 10268893319)) (node (lf 4093992987) (lf 918839886764146752) (lf 4093992987) (lf 4093992987)) (node (lf 6510288921) (lf 8265060179407863906358) (lf 6510288921) (lf 6510288921)) (node (lf 16443662515) (lf 8781388844198808289288) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 123156242235488) (lf 1153055658985029712) (lf 1400995)) (node (lf 125908377247941) (lf 7379517368183718068248) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 9298276018015710412876) (lf 843877) (lf 843877)) (node (lf 9445854497302812360888) (lf 828759092217905164) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 1062930883168141332) (lf 10134560903)) (node (lf 12819194023) (lf 131952938975299) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323589) (lf 9150485867354883948574) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 1004403883113906214) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892722831) (lf 3408201) (lf 7010591507102250238000) (lf 13892722831)) (node (lf 31339772698647) (lf 927825095786348568) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 1135043456814514296) (lf 1745107) (lf 1745107)) (node (lf 16175194347) (lf 116012436029500) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122774184073) (lf 3449251) (lf 1153052358839484472) (lf 84122774184073)) (node (lf 4228309023) (lf 1008918476381487180) (lf 4228309023) (lf 4228309023)) (node (lf 761883) (lf 7600977398250670227520) (lf 761883) (lf 761883)) (node (lf 139104933028083) (lf 7674674271766769500168) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1324087979878400006) (lf 878307490654584856) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13893165191) (lf 8265042148516679974936) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 950357387037261832) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 114354578489356) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1188989885655097350) (lf 3260711) (lf 855774093315112996) (lf 1188989885655097350)) (node (lf 20401618993) (lf 1080971125838446656) (lf 20401618993) (lf 20401618993)) (node (lf 8781650092566125297862) (lf 9150593953745941037086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960235) (lf 1062965521945559082) (lf 16040960235) (lf 16040960235))) (node (node (lf 14027202705) (lf 3490133) (lf 8707746005082144538672) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1116979578671136798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1135012670757371968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 140752455188542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269909) (lf 10939924547) (lf 1071984262045827132) (lf 1269909)) (node (lf 1441187619047669808) (lf 1117024658647875696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056395) (lf 9298239982621621616704) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618513108) (lf 1153029265873731592) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 92919941079177) (lf 94568940027934) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 8855446045267516456984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 122607492284428) (lf 7852564549) (lf 7852564549)) (node (lf 141304224686273) (lf 1071986461069115404) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p37072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x78c02b8f2aa493110c06152478e0e3e22921c82110f9249e2e78829124d48ee36092298d021a0c2c2522590f2258c44841f78bda00a40fb85ed00521e5c90ec14b0601345e448828299cb21ec1c3c965110d0026004923b00120e1c457c3371ecd0e1e1258f4880133d9c4578f7300123e1c19a83869143208c45048af80123e1c7b3824d10a73d2415f9226885b226c4b188ac870f0afc7ad40099e8606d4914921d1ebe06ec21682d91ee600247c082110c16076c0158f1b049a096c7a48f850cf602ac170c0bb045a0b7e920883c801348a490e8f5f05b23dcc7b381b50c4200243e787d11f063e2430887210d8619cc3428f4904b23cac057920b10f62074443822c801348747af87a10be633947998621001219141f288530eba254c41188d70c820b8416f82d90e920e1c46888af1ef523461ce804b0c2e0f1a457cde707ea0f9c2888903105a25dc3f8489d84b23caa1c3cce51e66110c1c38f7b072e00f41d94387a43a3d7c16c8f7319ca37a41ce804b0c2e0f242ce84fb0a96151c3758f89070e204a429c4e709d63dec365c39d0096185c1e44009a43a339479989291256206440e887910a622ec7b38f1b069e00d47af8621036a0c1c08b800903c510b67a181b519ca3ccc90e8f5f0d9608447c085f30f42188421684e709d63dec1ce804b0c2e0f241f28645113a24a2216cf430d9608447c08621243a3d7c3d085f30e9233947998de911a23dec1ce804b0c2e10b432086450dd60f941e483c70b3a13ec2a585471a2e0c44457881d129e1d743e78f890722205268bc6eb1e863e043108f5f0f4217cc0da836f1f1220543e78d170eb910b60da89291256206440e887910a610b4000922491a31b2c1088f810c4248747af87a10be606d46728f33007a23443758641125224ac40c881d10f2214c216922580120462468cce51e6600f436582111f021884914921d1ebe1e840da889d11a113f62a584fc91a30e5c2f988d1125225341d986410eba110c34a87cf248d1b2e6728f33245248747af921b1ef60e5c2ff803d09d61b2c7c087a10c4248943ae87cf248621e440c88d112520ecc32084430dd61a54923c6c71f05490e3108859836a0782413c82710b1489631081b51a2f253444ec81910f20782365cce51e6648a490d8f7b09d617fc44e8f5b0e9206ec30581db00223c6c68b9245246e490c7a487cf01561b2c2219224a48b3c6c7bd8de91f06119c22a8d0f0b4213fa921d22924363dec6728f3309d6182c44e8f5b0376076c78d8d17002217fc0da92371e9202ac91284430d8a176c33986690f361d74116894d2483258c44252378d0a08d268bcf671e363dec3a4871d0e4e3e0c23387d108aa345c68785a10fd922760da8ce51e6648a490e8f5f020e1cec16b82ab11362064468894d113a486c7bd83970bfe00f4275875907621e6c3d083e51f023e24393866e913b48747af82d7036a1cec6728f33020e0aac44e881d10f608447c0862103c1339691481bb008e33947c1861103b6084415e82c91f023d9c7ad8f870be648dc3e78f890e421b0c342923f86763d2291ec965113948ee1298f72a47306e4004804f05560b540fc52378e7606e490e92371ebd339678d8047245248747af82bd05923d9c7ad8f870fa206e439d85f919ca486c91bc1fb04223d0c7c082d70f421d5c4a6881910f2226c2168009055533967c38f5b0d2248a490e8f5f03763dec2338455246e076c0fd82111e863e0416b87a119ca34543c982ff0a361f0a91bd22903aa323a236c51b0601119e236856d08cd48c68f98182a45348a47bd8617047a3e0c7b38f1b046e3d240eb922b06763d6c15f8f870bf23e1c3e88f33006a02ac33c8de924621a7c91ac0c3246724ec422c90f108948c61ce8443078e0f2c917c549245b168427d522b857a489a914cf1b046e3d24055823d1f063d9c2fd8455244a489e19d8f5aa44b00e41cb82bd057e3ccc7c384eb01860ecc911c8412443255c46a521f8156030a90ec2b71eb63d9c19d83351e9209347b9521b8376012c30b81daa43324dc90bc95710e148562fe803b0395484e34680b70469248e41089230b9d484634d888512c624ca907c61b0c81483613e8101163d1b1e36385d30d95482e0db805703c548264b988629f173e2c904849909162daa7c5d20916aa123c5a74f7d86120c345cf4f1d9efa3e2c22a8f1ca4132d6c5b084931699481e029862103c5481611382210c16199a901c1d7024e0b4a900c179016e16128ffc73f0c0e1dfa471c37f12ba257c46446719292238a337c6710ba219ba8fec5a909be151c29751e98b5647a28fdc419081614ba704ce091c1614ba8fcc6890dd105f60bd819102fa00a2216c62103c9109e2168517084d47de1ce84f50c260f2a344c6890d0e16128fac55502d547ce0bb8179005147c6489864992d623ea323c6490b7e191a8f7c96b122523d621f8486905f25ec239882f11e947b628787f0a3d716ac1eb8437094612028f4c3d70909479e1eb85a9095612028f2c86312e6216a8f1c173031647863f891df90d2246c4bd46b98c3619ec36d417b828605ec0c846a78d4e1ae42f651dd8d521aec2f651db8a8a0c2c3d351d986b247528ebc5330b1216d28eac13b0311474e7c28f830de23d4a8e8c53f0b61473e0d981c8a39b473401b80311e3147367d8802d1e75) (ReplayFast.packedGroup 6 0x3d7c4118f49036e3d4c16b82d91eb60afc7b38f8706ee235401382b10bda19fc7c187d1247e08b44429259903222e41a7523f9ee63e14411923f1e9123564118f5f0b7e171c7a186231f0a0b647b98f49036e235440c888524a708b491fc0af127923560048f5f05c2089c3058f4305ae3d6c7b382bf1f0e0b5445c892900123d4c1bb81bb069e1f4415a8f830bc2235291bc8892486482a44dc7d11f05205e40b800c904700247a988231ebe226c915c3771ecd226e9158f73113648ac7b9922710463d7c0048f53037648dc16b8f5b057e3d9c7c3923f046a099c33986851f06474c2fc87d124b548fe4118f5f036a00247a980b31e5609fc91285c4a46f48ac7b99227001248dc059810116360d9c58c5237836a48ac7b988231ebe00247a9826704ca3cac2e2887910322244140923723a548ae4118f5f2456206443c923f12aa3d0a91fd23f04c20b841008f81244e00247a98101164e098c37a8f84a47f48ac40c8879244e208c7af82e1001248fc059810112aa3d0c0f38361163148fe915881910f248fc91381bb046948fe4118f5f05c20024342868b1f0a1cbc1008f43036a0b6431181e0a45722449155237a44e06ec91b522b801209fc7a95227839a0b822e2c95500ae3dcc2e281e294bf21e44cfc963112209fa411c8230d16267a411c2e103fa3d0c0da82151f0200247a98f850dea073416282b71ece3e1c7ad85f30e76267c3428f830e5e1f4452f8822933f3d9c15b8f5b066a3dcc1618f33020e0b840e682151f0207f47a18621036a00240dd823515960994052887b1e56040478d881d00ae267c01a881b90360032907c6110d8548364ab88bc959706d40f081e305c6015c7b98ac984ca3caa2e2c6230b8925560da82d903c2077c31180571f0a09a4795494f8dea190246ac7cf0d863e2437587070e323e147c087a1241d226e12f8f4290c3253c4b2892a88c3489414243b3872e17fc27583b28797118422e858485c30f2c0258f6700220b847af81d7056e3d6c19d920d1e91214e4b1889a9063057434fc83110c10f2e7c488531f0e0b847af83cb0e761a7a1e5c2e11ebe0f2c34fc2b71eb50f2e46a869f10a63e1c7b38f830fa217e40048f5303720cec19a8f491ee60f2c30586171f023dec37d8397104617161338f8487973d9c2e28f33020e214c7c388d51f061f442fc8f1b006a24e427384eb1ef60e741e585a30fd625462bf846892731d6c08c882712a923561708f5f1ece06ec30881db04760adc45fd2271e911f9644f895711111a7e1708f5f1ece214c7c380091ea63e0c2fc87d10fca22fc7c086fb15962b2415b8f5b0e76208c34f8f84904719d430d8822917f1f944298f871ece3e0c3e885f905c23d7c004860b0f7219a415b86190c523d6c7c291d303721cec33a8acb10471a642e7893312c6247a3f2c8531f0e3d9c7c187d10bf2171479982e11ebe1bac3f28f810f721c347c282b70cea3d6c34c81b90e76041c49989371032208444d885505560cd416a8f73070a3c6c1998035029e045a3f2cf6705c23d7c004863d0e5e0adc7ad869f8d3e0cd47b9469f9ece099c91f45c585c20b0c7af44fd8fca15bc3f642e19ece214c7c38f1b0d3e0b842e085c50bfe3dec90d823b1e9202ac1168885103220f427e922b1e6513f678d80ab006a02ea170c69f10a63e1c6f48f8905c2012c0238f7b1e6613ac27e8f810e3237a44298f8705c2011c799804b1ef613ac41187cf0d3e011c02581d719261b1c2ce84fe89fb011c02587a103ae13f2170cf670d3e496411d8f4924560b823e9c62f03f219a4035806d0f6e1eb429742e19e361a7c92c823b1e9202ac0db8f671e6600d419b833f0fa60b82415c8851032494a3e9cf6710a63e1c41187d31bce19ec33e8567120e20ac4ba87f290471a7c3088f1b00123d4c7b3837710a63e1c49c88d524b208ec15e8f491e6606dc0558035069e22e445e88bf10322084411888512a2210c11680c30b9a110c3ad84e709d63dec922c39d0795235634f80091ea63d9c1bb88531f0e00ac02580471ef63ccc1cb84eb069e22f441088d512a20ec43ae83e50f361e847c08f890e3219ba49cc30510a63d6c49c9259008e0b3a49cc69f1ece08ec91f469fa4c2012c1ce80091ea63d9c1bb88531f0e3e0c3e8924503b217e434f844307962344273854912720af47ad873b24ba1d6a49ccde924591a7e0048f531ece0ddc4298f871f061f4492281d90bf20d3c45e88bf1042208c4a889390d3e1a842e69266a4d318a433552619ef63c6c7c1845510a63e1c0048f531ece0ddc9308f33057a3d6c23383351ee63e241c48caaa4cf1d5c37586fb23a61e6c7c092658c5219a246bc8d724c725044a9526188aa00e41cb87d10bf213ac1a783b3244222f2922c8531f0e486c92c8f7b008e3ccc2759244a4bf09b47b9525d92a2208445e834ea4b71a641409255126949660048f531ece0ddc4298f870376076c30586111f023e0c37d87d1192e322c64d87ff0e6913f664984fd1931214e7b3885300123d4c16282bf1ebe3d6c1bb83351ee6099412f81011e860b5c5828367160d495e41f925592ca224a906cf1b1ef600247a981bb066a08d47b9868504ca3e0c233920c90a7214c7b35253907a02ea928cf85127b09c47954829905224f2927c96310f1483622a920ca49b18a43d88668a497)) (q (ReplayFast.packedGroup 6 0x28a941c5990fcd1f1e31486050f8d4a0628285b4a4ff1d8c3b985eca4fb069c5815273869a1f627c3d2731f0d49ee4b98910a4e71d243ba8c930b2249cc64581ab192a14cc0cb81a30b6a302c5ce927992220d8c0b9813112e6218c0c452778b6a24444b9927590c625c47ad52738b220d5c1a687d91f0225a4287850312d6219448985b523a632540cc8c0aa4e33254937c1a9160549b61bd926b9232499e48d88ca9ebf154c32f87c491f73d7c47d5261a3ae497e925925d922249664b98970a4ab168c35987e8a4a71e341ad87f0a4a324448eb524b8f1a0d943f852478a7e16d291fc7f1245725c4913c973118a0dea906c58d0fb23e044b4850312d6481648985b4a3ef0f5c21551ef92d625a28e9c35502e6062246fc8fb12d6237a7c3c76f19353e0e26b853309e247c48eb4f818fb21fc44b48f5f92d625d27add1ed03113d0e3ec85b51e7b47bc4b4468989be1dc434485ec9e6706845814f2b8ebe1dac2f64deb923621a26f4c7a71bcf246448d896095970dec4aac863127b25cc462489d8a961f020e4c03f0391221e2a485a109f122162ce83b509f121e6186854502b921c603d887912c620ca31bc6390c6e14ba036c1bd0c7201b242fc2310bd920fe48d885e8b8b1814334438592ca20fc43e4059870a3dcc02c8f5b066a3d9a1c2c0091e7a06cc1c28f4304be09b41358f491f0a3cac496888912ae21c419f43858b8a0e147a445c580b23d6c1338f850c462b2c4aa887880b3002479e81b300b23d7c19f886d12c621e44428f43113a3dcc4438f4904ca17147954887913a3dcc4428f43070b0cfc436896300123cf41c2888724a1221644e8f73067e21b44b1888500123cf40d9825f04da09ac49e8f48913b0cfc4378965112601647af889d1ea60dd413f4ac984fe495443748d9816a161244ec89d049a3d240048f3d04a6096446c8f42933f4834438495592c621b419f489d9ece3dcc19b8f49067e21b44b188791139254e38e86050c5e0814334489d80b222747af493d9f0a3cac496c67b117d0cfe0048f3d03660cfa46ccf2b110f015c0d9888703c616fc2e381c7104622fa443c1b310f221ec4b1896510da221c0e385c1117d0cfe19f81c491ab019429748bf815e08b2457c793114f154c33287c2913b092c1268f4312aa3dca44dc5a70fcd208e920886c8fa7243c46c41cba49e21b202ccf6700b2072c7a145cd8c5617b202cc05904a6092c7b983371e91072e15c8f3300123cf40d982bb1f0e180401d81cb10da258c43c80590b9a1f4c31182511f091f4e0048f3d0366093c92545cd9e36221443c8f6700123cf40d98f49015608b42e38337241622747b944e98dda22fa0f0c3db005103461cb84eb0761016602c80d11ea6016417781c11bd237ac131825f1f0a3dcc7b385cd0dd6474c37a8f811f12181410487d281a33d247b381e110da258c44284e9015e3cac13580d08b9b07841b9886f24aa0a02274c0091e7a06cc116867b066e497c7c2405980b2258c43681e180123cf40f082bb1f0d0cfe0048f3d006e3c6a0f0c1b30c02071a02ccf43060a0aa40e080091e7a06cc43c888505720aec7998f671f0e00ec0e2887112ae24dc4118f49066e0cfc7b9889b00b21f3c7c481e11f0a0e16311867b11a907861c29247101a09c43dc8f2b1f021884905405980123cf40d9803b038a21cc4a089530c02379c457822d0b8e173433e81e103c61d5c3ad80590f0e13a41748567114e25ac48348af81563c6a44dc0091e7a18040d98f830fa219e4929892c9047002479e81b31ece00ec0e2887112ae24dc30088230d161a1444d892c9047002479e81b31ea63d9c01d81c510e2255c45e884110de25944498f1b10fa3cac0598235115e09241348f731f0a0dcc311828103c61bd40038f810c0a208a496cf831f0a474c45fc6750d3122be0048f3d00762b2443ec0a70175208e0048f3d007609947b98f1b1ece0dcc1a780c305021f3c22188218dd61b023e3c7050cd51efe0d985f7039501b603681f885c301248fb40d1866e3dca004c2e101a208047c080090c363e1441088231ee50c3e3df85190f8d00267b382e101a208047c081fd1ebe00247a98377061e0afc7c385f30f4220847b988231f0a1bd41408641109b2254416c9571259208e13680d09043208c4578f48861f208c45f40d181a20adc7ad8823061e3d22068c8231e9203447ad830f86763d9a068c8231e9203444578f7281a300247af8f5324560c3c4118f431e923d9c15f8f8701a23e0c33c87d124b22352068cdeb03760b8400482270c1620b4314867f0e0a489c361884d0d8a168c06888210fcd21362bf87c90bda1ba41cf82710901208611386290ff61ba413891eb2409034691382e10012089c41687050c1619fc4118629061e3d0c7a481bb149a17b413882af1e5602bc02b920b10fa0db43748821030a11bc42680d0905b0c3c0048f5f10463d0c7a48f531f0a19ec416899f11ab06dc43c888503c6001c116482d801248ac7a9481d84fe495c05d481992ca20fa187c2e1039a3d9c7a186231f0a171c4118f49036e0c3c11688af015e24f47b9430f80123d4c7af837711aa3d0c31186250c4e208c7a481b71bce22144438819103a22b443d8311061e077c2a280590a22240c4168977115e1fca46ac1bb05c20024113860b1e86188c7c286190b8e) (q (ReplayFast.packedGroup 6 0x173a484c91f0b9d241e49085ce8acf24342b349059212159a481c90b0acd239e4828566903f241c2b345119206144221ac8e70869003640f800ca6931e14646c17319194d1e31081e5836a079264dc5490b3a326a8edc78723b5221e26f8886876700f41d9492d836e24b2457c323115d23d62d588f487870e741e143c9873a0f223a3c4e30e8d043e272810e83b706ec0ed41f9837a07e22dec5a90b7913fe26f84fe89f3137c27c4441874211021e2c39d07890f1e1ce83c6890316ac24043e3873e0f8a11ac1bf0469120e2d5848288ff16ac23f44858b561212243c5ab090d0ad60e082b4a42706fc909417b8b5a05ea998d33119f54d160228464a68705241b581918b5a06423f1c5a70ede1f8c187534199ee13ee2a584faa67f169c2a9876f0f820c3c3f387910cb64c2a27dc5a109be04ac27d533d8daa1fca99dd1d726732444581c97316054cde0888182a66b126c34a91ba992f04440ac8131192d15960c3856508e94cce1eb84af08554cc624a92b101be33d2997c43108ad13ee3ba84faa65b14fc0ae92bb23a120c629f883123ad4cae21b8468906320c448e52a582624a9264bc19518451fb63fb85a70ede325c3f387ed26154ca694b87a6a64f1d4467b84df264b16843a4812b09f54c8e09a82eaa5cf168426f812b25cd1fb635687790fd94c8640887d90cbe1d243e1531f916a219298ec4110a5d4c6e47f896ca58b16a496253198d9a1c0298bc60b0cd525a60988968a62b04c40c452ef89224bba989c76f0f814c4649e837ea61f044494e530d918a0df2985c7cb0f9217b2984c571260f160c3f548e192be2382982c5ed1e561e3c3de53038d5a1a8c2f653018916344297fc7a912b24bae4b992ea913f255c44f52898f261dbc94452fd86c24bee3c687f0a5f30d8c93bd27725ef141428191e0a5eb1dbc198830ea5e71c0423992938d224a4a978c53d06c649da951c5ad07ae12bc9514c918f0e1ea227bc54d192113be26b84ee877713dc64d83bb0d894bbe1e7840490c7218c4b989590f5132562a58c94a5db0e941ff52b18936127424a8cf319e247ac67a527d859a49f41674825801a243c4124c918ef6324294dc6050bd94a2e0988158a503135c08884f0a4fb011c0ed48ff923623fa477c97311dd49be31486e8992b137c64a4c9b89be4a6a442c4df1109251e4a489469933146c29687c0992f1e4432587bc992b1db49404c938fee1cc2648c4df0b3e4a2a647c6b30b461faa4b4c78519190bee17d896892ab0d54098837b12aa474a463d1ef118d32361b191e090d349bc93e8868825b04b49584c8b8a5614a417e49718ffe0a5c1c9486990d2326464a8c8b0a7a1e141ab87f1173a25c464d89731222475c2dc85b5192612242c3858b09be04ac3bd84fb191e15246468491093a324464b84370d6611a25cec58d17394bae4b887f085f725ac4ad42f985f214b417d51e1a3c20622974c4d70ea213c2973c77b09f54b961a6837aa5c71e141ab923ea5c306244aa837e905f10c436a882f0fe94b7e49e837ca5bb1e143f852db8c92256a96cc7851f014b5e29e8f438b1a3d0a917c4df245d22d64b588b4a5ab135c1d284ec914b25cc45252d382b24b3c42d5297a4b22562480c97312021442467c359119e4a5a968d26b06fd48b626f922ca59f25cc4b8924aa59b137c091854d09f5489e2d484c30a9e16f2467c863069a489a466c8cf119949b62c6834d24d94b2e4bc88f3929223ca95ac6d508e549d62d286b324e313042344f878ef6167c3f34f3386ca4aca605c78706c22e763f8925d0b6921a6938927d10d12c0e1b1817324e916c629d849d0b6121a664588690aae152c5ce8c9323ae24444b9886316064a14605486999162c0c605835d1e662e7429f8869193616340b9927690d33ccc5ce853f19162c0c605835d10d21fdc64b85a702e63e1c93b84df0b12324a946c62f0cd53e1e7c3817324ea49dc4b985890b1624446498c8f0b7213dc24e83b5191921a693e88688fc7192c3f18c898f921f9a434d28d1f0e322c4348c950aa21f043c9819919124ad4605486990d2322a964c4b5090921a69468f8706ae2c0c605886902e6322493a879312e61f04488854b23ae324a963c7930f814b162cb84bd0b791f8e32a87e30bd94b0e28681568fc71a8c3e587e2a5674acc8ea52818b3e13ea48cc8c5119625cc48d886312324a040c452c1a48e04c448e818910d7233c435528d86564a3295fc2e91153257c45452bd82b24aee48a885d92be217295cc69523954aa63c8878f0bd94a366458b0318164aa41ae927110d33e1c925897112f625cc48d891110d24a342af91d4a56f166c94e52b5a52e4ace8ef924a9607065458152b1823e00a2565cacb03114abe4b589690fb54ab646288cb12e6246c431891903124aae2af85b4a4570d6c9159252927b24f44b852a986363222953c13506be4a9293dd27b10c54a9629f8173250f4a1c0c4526790d2499c1be52a381ba1202950c4df0b3a13ea94fc5a503054a7626f84faa5370ed427b528da3ae16d464985310a7e137c2d0928ca5331694254843708c94a5e09d91d2a52b1634462891112ce0df42db86fd0fb54a4e217846aa523137c27b528f92362462946cb9d2517048c27d528986361f02936d26d0b694a1e8f28158a50b04c48e940a387b614ba050c0a1001e) (ReplayFast.packedGroup 6 0x291e2d0854502563a643bd92e7122a13fc2a48183074633c42c1912f0fce1fac38f8cfa81932ebc3698cfd0a8a06546118131035233e467f858d0b6a245442e8159005e0f3414380ff01f603d443480c919c20c5c5238c97902a1c94525c1e7044d291e87390311fb225ce43e879d908a0f4644b827e81931514098858d0b6a245442e8159005e33dc64b890f122248242d084df1496291c3c391db0f521d2499284ff0a920e8c678912f00e60fbc67d8901096a158c26e8cf5030e0464064881710a10f363698cfd035233e42c48195127e308a19fc75123b50a1e4348a49149a0cfc2d0828702563c6c02c4287879a0cfc5d78195184604c40d48cf90da633f42a288690f3a054c185812b1d322444143877b101e41aa143c12b1c7a168467e9069253a1e7c3d085491202418c8358cf100aa0f4414387cf20ba0b4c1a78201117a41543a7d24303c90a1e67e8a4b148e33fc40a874f0e961bac15387190e1a415c8329067050e19d449388988f3b0f3419f8baf032a308c09881a919f21b4c67e854510d204ac74c879d0ef6203c8ab479d922a238482d85a109ce4a748aa84ff0a920e8c67889730a161e741ff43cd975e06546118131035233e43698cfd0a8a0c14979815d079a0562979cbaf19fa151442e92f2a65b142c1ff53218c7e1eaa979c9150b714bc690489110b7144be470890f0c7e0ffc28587a8879b0cfc08883cd19e20c142738baf032a308c09881a919f21b4c67e854510d20c5c670878712e63a662a285b892e7244448a890f0f5200bc31f83ef19f6240415384dd1d3204641438827112d0f362d081a919f22ebc3698cfd0a8a1524442929d19e61d242c585b3122a243c1e648bb886211ca1e6c869175e0c5c8ed8ce0867f2ebc0ca8c23026206a467c86d319fa15144348cf7067e135c2c480710b66244448989150c92243c42e8973225e13bc2788159074600cc3a8879f0616240467083cd00aa0fa403d8cf1106a109c212886f1176146428d81c5069e420c82e92c9857a080417f512f80e233dc2c48baf0a8a21a40a9802f225e1d2427683a3259233c41fb87aaa593109c31e87aaa25f044467b91550ea213ac8a3912f05a60d3c97888c1088621140628fd292e72ebc3698cfd0a8a06a467c8cf70b1216cc48a885d121e244490484d7067e0654611813110d20c140ac831719c21e1c480805512e60fbc3d44973975e04c45258a4712e605c41af8188a47301241e34fbf876a302a78ec1e705f1302e33284268da721a45d78a4b148e06540d48c2319f204c429f8c0b01ea03ec07f84fb19ee3efc2c491d1265a24444898915060a4824477864911c221740ab8113022a48e467992f30da633c41d28f191e524b2420046d399e61e6c5258a4707ca131c25785530cca10a467d8cf50a520f3421887c30aca11cc3a4876f0196032436984ed0d8e205c1d68f1d1252191291cca4b148e110c25d84a919e233d41e785650196032440b883d112202f413f8f149f7f2ebc29f88691496291c67b858923a2244448986491f7e33cc979932119e201cc03a83a509de054c089832f205e48e47e8532191de21a426384af0aa619942148cfb19ea0f3421892b4a5e721a419792f10452199430483c2a5e307540e992449f7f2ebc2c491d1122e251c4898649122223bc904853f0262110c2d284bb095213046788cf519f601cc03a83cf0aca03247df84ef07460fdc36a92f29f7f21a45d78a4b148e054c0898817065e20f444880bd04fe3efa605cc0b09f60cfe5d781a919f214fc0ca8c23026221a45258a4719ee16248e8891511c221740ab81110226045419f8cf300b203b40458095078a33c41d284011fe240f4964c3d3247321f4053800d10810cfe5248a4d0886169419f8f1b8106022c918433f867e3c6c43a9215908a0312605c1a919f2065461184fb18153e0e3c987c298172ebc29f886919ee16248e88911122648244778649181633c47c18cf3074a13bc276811102a61d24197914723c723441694f83975e302c678807500e601c4098886908863e0c27783a307d24a6467a8565018e0a4c0804f83975e04c44348a4b148e054c089832f1fa60314420800d02e2029c0c34c0b80e22ebc09888691496291c1f285530cca4ccc215842719ea0f341d1856509de03240658973805e044c03d881b106925ae1eb842292d3010402284f892cb018c2974963877e4a424afc5950b79257614c872e92af051401449498f9e4c82344c7610d110eee26f83ba8fc71fdc3f14943837a48e20bec5ad02f925060b98968927f05cc97849358b123e0a498c53d181524961b191e2924316ac96441c98c060722274c5f109d122fe0da88be923706cc90a41df836a077a155c1b90555078e0da81e2845b06dc11643af872e0eba1d8c3970761071e0d981c689e3135c27844ed89ae13b20e2c1b30389240e48d890291cb246c472400d92ae003242ac95710a920de4ab8836920f2594483481b92ca206a469c96511a522ee4b288ba90df2594437491f92ca24d2476c94911d914464af8510921f257c4ae481f92d6207a475c96b11d5239e4b988e6916725cc45948c39186250a486c8c31261236e46188da91ef243c47b484f921e213a41cc90f107122c64a088b090af250442b490992c6242240bc963102d242e4b1893e9093258c42445cf924a)))) (q (q (ReplayFast.packedGroup 6 0x1f62994d3290fe1379e6f385b2a7a31514487885d0f52143c0ac53cf8abe478214dc29b04914f368ed929725f9496e33a86f124b54afe3c692bf12ed0e1e1c38892a7970f5c256842aa79312ec0804887877a04a444353b1861e14a43b9842b2762108a9e3c8290d3549562cc84bd24a94bae9758910a78b192c187527ba4f64ea29e1c5a30d66118a9e0c7510f4d4efe2a9865f08450c76260810085230c7414853bda3de2192476c53511d902ce0598028a777181427e53b981d2121a907c685241d4ede39185bca7671ffc3b78393276613f24b8c36712e14ed62538482a7671c7418753b1808a49129d7c3a10b094eb694791d6867f0cfc6f391d6a75720147af53a98b1216ca9d3d27b23ad49e606481ab24f14e96329930aa74707c401453a191524e7e4bb924aa73b079c111539b83d208829c6c67f0bd949e60649279271941960089064a733488c1d7539583a601329c8c6650f8949e6064939901924e549c8927923ad0a461488392a6af05cc9ab5399834e2b529cbc36707254e560d3819715d94e4e9c98bb30a7e34729c9c5390a662ed29c8c1a716494e3e46d8876a71b069c591538b8cc20c3a9c4c60f078d338609d8ce0a70f04ec9c2d24b27071e342888976a7030e8c235537f8c260f0a9bec43b08d54dee94785b4a6f314a4215537787ae11fa9bac6950fa94dce4b69371a51e16da9b7c43111cd4db62c08468a6d7184c1e453698b1214cc24b83a520b94d9e06c8028a0d741ac27853658792183c234536383224d8607080e50051293621b8a4ca6bf4d3c3f552f982e64be2490c6e51241197632e85eca6bb185c92251ff859647fc1694b1b91e6245a064c0c903422c6a9adc35f02e647529acc67f0d894d5e1b19314a5971b9423f52c388e64b2c3f74407880e101427592c2a6ab169c9a9c12b03054d46286815ca69f15fc235534d83de1e5c31d534b808a026a9a0c0c7032133860b98ce0a66f1dbc187533380ba026a051c977026a1442032c06501454cc69858584a5031d24940532d8a521f12369c3170da54956359895124a94c9e21c85eca64b0dac36953218f2a0abc3a3495f8a8e4b9a36ec54712bd10f62f6843d0dba11fa987c6dd0bd9247e33a85f10c861a6c48f892aa5e71e143f752dba4964a5c8ed52b18082026a90ec5dd0efd402e20388df91be13b20a2c14520151a4e34987d4975f0d945d7924a8193032458d52058746119a8f8c749261d32461858c9099ff0f5c2404cfd8a924b9a67cc43b08c933de09a830b02b933d63c28b9c99e71904483892a99e301141e24c238c1a1b0a4abc14b12ad302e348872e975f25ec6f5818c819306a40644a498aa2200c2de46898aa21fe42de418781be120a064c0c919f22924679849719e2122443480951816198c2468cf5054e1a2467e8baf0a7e109c1d193330a9233dc8348cff19e6162c0ca8c230202031c2da81310b4e244448992090c92061c277816d266d478e90489110b6929260648cf923c633c42488cf518161a2467e8baf09122922526c6e50905292621b853f149229342d2929908d20e8c34886b319fe163483485b519ee244c1e091ef23e2120428b93270fa947c606c80d50052047c91851e390d2302c153868919fa33e40648489175e0254331842707460ed467b853f20d233fc359872f0d9a475c488878524b21fba8aac7490fd541a62c4875123ae33ee8f884ec981733e499880c88d1333e4064848910d2302c67d8661054e1a2467f87f70e6a1acc6798497091a33c48aa8cf49817127424a8cf119ea1abe04a86ae8d1333e42c68baf0a7e03242448869181633d4344906919f619848aa8cf1092e33cc21b91e300e203b424186cd0b6a244448a925910ba1fbc2878156a3c733e42c68c0b19ea0324434906919f621a415380c90912037c0805069a56212740768cf10d5f154c33293328d1316ac064848910d22924526811120d233ec330915519e2125c67984370b4a4a648f1846901da020c04586af0902120c8f983c90a2e0f7434492a0a3c710dc434866122aa0a9c06484890b4a4a6423486af268221a427383c903a60cbc1145155812a154c99950698192127424d8cf120d233ca605cbaf0a7e03242448869092212346788cf3012a302c7df83a319ee41a4897c4ef20d71924902506990d2025406484890cca154c21583db18160ee45248a4d022241962d2923091db0e94277845711da23f2831d2cb0fe541762778649122616ca481c90312f5050e0a18028a0b714fc2dc5059817200a282ac07102ad402e156810e9f53184c1e34f59a5b613b274cc43708fd33861af91e0992f10c423a4a478b6647c42784973a3c613fa40ec3ef12011b4e0f38300879b07b490e4287a65a1e8a064cbaf0da633f42a28869032a06a46118cf902620a1c07a80fb01fe0f3467b85a11d322454470885d019205740ab830506160444670897319f620743bd92e709fe15241d18cf10c7e101a4b9c4c7096a33c467a83cf080a18f4525481d902a3cc47ac8f21014e00d440e40c9975e1b4c67e81a9050e0f3467b85a101fe03ec07a886901920c140a9830b19c204ac4b9877b25ce13fc2a4818305a6160c468845f0fd525ce64b905920163ea4016897281932ebc3698cfd035233e414383cd19ee291c0644f1b8e92476a71ec90f225e4c841d1874909fd) (q (ReplayFast.packedGroup 6 0x388471f8e451ca6387c311805728ba1bd472594891ca1388601b882310da21d49278845017621f40038e21290238d2a5ed4ad0a4a149c17e82ff04a6097c11f54b98aee15a4a5c81829dab3b541bb8eaaa97716a43f08810a97316a42d68121036152de2d6836ca96b16a4407881329670a7c9f654b1803a17b2776c84501753b3e7768ea306ee3b3aa56c1cd0aee16a42d68569295a303c65794af830604ac99d8caca95b07340eb94ad037615dc2b985250b52149c2d685690306047409582c3057a0bf417f94a504be07c405c80291482290c99d89faa95b0734a5585770b5a15a41b68ed903060b0c15e8ebf1d5e0ddc19d8e93046e39daa55c5ad29530d5ca53c363181d529629285270b5a0db413582fea947014ca404e0d8b5a0db412f82d51c1a3962a50c7c3101d527e1b6825305fd527616c8858a93721bca4cc8930505525e057822ca92b014c0f2549387f6190aa3ac5750b5215a440888130ede1faaa05c37304fd398e731825f1db13af61b983751d79386633d822c9c231bac1414dff8bee1bd430d940b038d37de37a861b0c8537c637b82829bdb001c03d4ddb9bda09f46f88dff049237dc3758283112a485c6ed4df79c0e148c29285a90a4e16b428a8df7038e21bc4498e1d04fe0dbc1b9837710263824701831b06d937de2d485f70c02384470c8e1d0f621f844054ded8a46149429385151bda37ec6fb824d1c1137de6f88dfb1bda51d46ed886d2482493c6fb867b125a08b40039481292609641298e20a92738c412a8e64a92321b4927826504be099c7128e591d46523e02b94809be701840144ded9be252446fd8ddb10da493c1b0824b049e37cc6f6805703bd383642c81df0c46015c75182691c4937be1b083631819376e0d981c9038a071c018803b0bee18047088e0d1bb637bca478e18a92337dc19b8e06a91f13d4a28548d80ae078a6f8cdff1be1522e31485ab0cfe1c143745225800e4892a44c5a906ee392472a87b90e32204aa40c62303c551de3759454a4b71aac2f64e158d6a204a709c3172739383e02b862103c5382e02b945c9bff0734a4094770476384ca468e0703b216b411894891c3a382c7078e111bfe1bec3898c1a9c1f16ac2d6872518361bc49378e149c1716ac2d68c150ae615a47074dff9c2a52240dd8e110be2522c7058357066a496c6ff87d1057e3862a45c5ad13f615d4291852504be0e2431d836d181e17b4a4587672641522629185250a4e14541b18e0904ca097c1338ded1be6385402b9488a91b16ac29185250b52149c2d68515199630641b18e0904ca097c1338ded1be6385406594889c1f383c234848d1825522e2d483771c3a380c18d880ea913188c378945ca90f0b0c0c15481a90a0af4a4054858aee15a40c154838592060aa40ce071bee0cec6ff547f8f8a1f04325927ea75314cc9d4547d906e2252a3dc05d01d551e6586848d161551de11b8dfaa8eb148c29285270a2a37ec70a825b1c111ffe60d87ff183d51ce0578387870e09fa411c03703890b9e411822c85cb0b9c28782e4a8e3154c2ab809ea8df00e4911c3af244602f2a36c031239d48662fe946724321a6aa34c61b28d151ae0559462a8d317dca059467806e473aa32c41711a1518e33d8283070f0e1c116545f80ae517aa30c28324ae02faa2fc62128bb0a0c912d22503c5516e2df85c70d35516603d88db1075515e055822c9b570f3c24884749b2336446c484911b55360e24d8495093a360a6c8c48d092e3642a2ac67f0d8150f607884d282bf017c0af943ca8a7152c2cf876d25211b8637083dd08fd4cc62d19330a8a3107430480450791513e302860d0f79513629d84910b65512e29d85b88a03125436a85010fde140c28585b3163611ca280c97912f623cc94784730a0216caa24c0450c1210741e354478d0a184411d86c4a88b03ec23252978f0a4a5aa21c12309f151061f28666a87f183c30984fca87b010404f543b85a650e608682b4a86f1c142e25435958618fc548543382c60262a18c17f0b0950be01d803f006e3e9a45ec8bd242e473a866c33b2199291e2998a46a4f714cc93d542d894a16f26f3cde70f5150ae9f791cea85318ac3cc54278a7a16d29e5c663279550962c585b2a847162c24d85b2a8431cd423e872ca83f1684948541d82761e1c29e8365279f4f3ca0dd25f0b6947c6487885d23e1506642b8118a82f15140ac51f18a8a476c8f88158a82b47743f452978f4e4a5c3f75413887e00a2442c549110950463028224a81f034c06b8028a81b022c0418028a817190c9d3c90d10ed47569d391d4a8130f7c06c8480a80f17dc8e794058396078aa01c78d17394c7e98f8346a0d7162483554018f1a0ba29c7d38f075d37a66f485b4a7ff1afc3f453fd8c8601ec9fdc839125d4fe623e84ce88ef12342188476828f1b543fa4143828e050a95ac49908620f3c95a53f78d221f6a98cc69126314fd634a87daa7e715140388cf6a7e301c421253efa42e21029f6c6b504910426084814ca7d314f49f4528782624a1a9f5c04924894fa629b854517ed4f9e2c784f0a7cb18b4315852ea7bb4f7424053e38b1213c29f0c5330a7214d45ef53df97f614fc6e453dd84e211fa9ddc60727754f6e2518464a7b31e34975d2eb0b654f5e038863d04494f5609a8158a7a70e94277531ba636) (ReplayFast.packedGroup 6 0x40438f881329761f0a725c0fb00863b1c0ed86ff03fe517c72f402ba9720e1c015802d0072076c6f18ec3012a398c1e44e49a93e380c72594a11c91392ea4f8e0328ea392ca50c0372912208aa3ac0a706ee391401b8e3f1045381e1b794752969380e7018dfb06ee381aa3ad47529720e1ca5087250c160404a5bc217296d52862bb8569290615d429285a90ad214543f594a0a96f010c0ed54b586de52dca5a4e37841638daa5bd475070e15dc2ba85a90b5a15a41b688691c2619840c1880f05821faaa5ac36f070e149429385ad06da0bfc0f38868a93f3b64063836f296a527ca5c80ff01f215dc2ba85230a4a16a429385690a2a07040c18127023a0b043f5872110261f0c129806f0c0a15dc2b985230a2a093414980b90052177c1ce84250cd552d61b785a9296a2042a4fc5250a4e16b4a4f54b586de0a64a5c4ed9a95a393ca568ebf9d263afc1bb8ed8a95b0dbca5694b8a96301eca57c83910e952b61c3829310d152ae2ed86c4854f0a9c4345491846208bc74394b103f1522e13986350dd152269f7887ca88b00b405d53a3886214029a9c7190b893efe20f809c9df7180477cc037014e3b5671f91ce9d7300e443e4eaf81da52e2751d48b0e1a51d2748c2bd05fd3a1e2ef81f5005139de31781f89ce7018402e82769cd33b5477b4e59845e4e8a70ac7e71c2a1faa729c36106ae16b41b18c348e9f222431180570e9d391e3f282aa9c6f18bc710c06103f1383633c822c91830d3c05d88451181267e33a869a8d7311c435c47ff808202721c3c99f05161ffc11f8245039a38dc706838703b2075c0dd85250a4e391c7298e2101a6035ca2285db0bc619fc014827503f20ab417e4e538aee15a473b833b1df23aba723ce47056e39dc19d8eae9c1b16ac13982790cfe18d437487070726376e2bb8569290d0e1e71b8ddb133e0a2c3ff823f039a07640eb81bb06de3a4476c8e731c8e02ac2bb8573070e38843398e0d288938de4cf83891dee267c14587ff047e38dc2bb856903060e2415e8eb89c6f267c3ff833b07123a1a706c0d301711ffe4cf828b06de376c70687ff039a394c132825f04ce38dc7228e251cb23efc7514e539ca63a4a3ffce0d133e0a2c1b78ddb0aee15a43ff83831d26521c72947ff9c1a267c1458ddb0ffe39a47228e932922208a734c36f1c6e394e7298e4c9c6f0dbc132825f04ce0e2471b4e65a42e208a3ffce0d045e08c44cf828b06de075c0ec823b0ffe099412f826707123aac71bcf0b1c6e39a452f948e8fff15dc2b483930ffe399477cc2bd03053996292852705fa398c7328ef91db215dc2ba85a90ad2060c16487eb1dfa1f4499d8cdc9ccb33846514e638aee15a49a94ce18f1a33823ffcebf037e16ac2d485ad183230544fd8e63181a4bf44bd928f23ae305ca448eaf05ae399413082631c623bec23886d50b6e16343ff54898ad2145415e82bf2539398e29285271cc538361178231133e0a2c70694ab29120922a55c99f05160d447068e47072608c40df85250b52149c2d6851506c627ec1b08c0d05fa0c0415781f323ba17b430686b10c0a1f0c4055489837e267c0eb81d9288a391e1948e46a88b0d4429285270b5a0d8c4fd8361181a398e17e82ad055e07da723c5ad062a0cac1b08b9f181a25046534e218b5a0d8c5754e0d86a208bc4cf828b039a0a6c1938e631c1a388472585770ad2060c093811d03d20cd47234e638b5616b4130822101da51ea710cddb133e0a2c1b7882310de224c43a8845006e21f413f8e249c3f0f942644e0d8446522c13d499f9c4238341448357133d3836a55899f051a52e24cfce21133e52b46ed85ad047e387c1b6825f04ce09941768ecf288a38341bb8e4b1c5e3efc7314e0d9c8a38340e58822a88b39247158e5f1f7f208c75ec1cb291d387e710899f0aee15a47498ed906ee387c75f4e4f9d7a3a441b88e8c9c433efc4cf81c1295a376c2bb85730ad20a24124823f045e52e4a448183024e047409581e904460884a4580ed012a020ca288029288a388453b8a6f14e20e9472741e98382079c0f494390bce00a2a44c5770ad2387e15c8182933f387c4cf8fbf8b5232bc2d68c0f0aee15a4a57499f9c3e52b46ed94b9053a092411f8685037e267c7df85a914f60cbc166927f0ca651760f582229f7f52d47df499f9bb652b4a5c829d04921a4470f85a9133e1f3c2c68fbf296a20441978719059a08a43a48775012a1f544b6928f0b6a475c29d8d549f7f3aac72a8e539592208a4cfce5325f2387ca568ddb0b123efca5a8ef71caa267c1a74fbf865e0b343b787751ae9267e4cf88229ca752b4a5c829d04921a4470f85ab0a4616a42d68515189a31247298c5327da1afc6278c470daa12542c584310b6e2444489891711de23ac4a392b508ae1c0462283a30c7a02542144e538b1a394c489891523de21743ea8749059a0b441828317065a044461a8b8b0a7e4f52729c5b70b6a51348eb8489091a14f46228c4b188e314404a8fbe9ca3163497c4e1fa95a376c2d494b91c3e52dc146824906ae3abc7268e9310463bfc439886f24c6224c14186eb2976204c4088efd0f361f3c300873b0ead387ea5c828d297a0c5c6ed94ad1c3d38fe9f780ba9c3f08fc12485250a4e52ac70f8e4d060600dc411826110ea38c471ac84510f9387e178826704ca))) (q (ReplayFast.packedGroup 6 0x183c9f5551180c20272223d1ef0c92164c29b875109da111c3d54cfb892e0e9467d85b29bd31e146f4550f8906121c1eb84d28537073414d529d8b264be24b9c9732539111e22387d492e715244b9550d91a213faa7fc1a329fd542e0dd82caaa13125c5aa55058a9a5352a7fd4ff2a09541e2178480a9ff2504a7f43bb8a920eeaa82c1a715f9540e2d3812b0ef625caa80c58b248d53fe5ff893f8b1624faa7ec131191953ee1a68954918f231c1be54f98b76458aa7bc5bb227553d692c94f0a9e70d7491f415b839a04d43c3890f1152056c8ed82e902221d2415482d0a5a704d496952e182e60d5497054f186ba4b72a77c35726225332a76d1870b7645da8f2c355026239248f28878a9d7496496e54c78b36151ca6354e98a8a0c343d454e788aa43ea961c1e705120734865841f1c25449621883cf2585432e18b81cd0441430686090cb224a0cec8b350c1a9ce431c19a90c0a9cf0d0419b911ea9cb0e7c270852e9eb314dc7ac54ab8b8a1814a5554e39dfa15347d494d4a2bb45348ae84551fb15386126824b0601537e8a68fd9089a455aa6ec179087e02e2894c1c1037a0bfa715d0d522520cec8bd4e299c5638a429748df8936123c5b447ab89ae163c40f408191be0ffa03fc07f000202023d2c7a50a061eaaa6dc6e526ed3d667ac87aaa9b305cc4734a0785a60b2c39f82b491eb038c47a4a05940a281c01454d7945e28c401454d5824648b2a67c357069a533aa69c78506ba3e02a68c0df19ff12bc67f52c38f0a1b5496154cf8f0a163c3a88f80a7eb1d249e9c59b0a8e04ac94e52558b1e4f4a0adc1350f0e1514487885d115232440ad82eb0c7a01c40ee81cd044949362c993f49d7f1ff492a4baf82762eba743c6851d7d36460de8e869b07360c6c846078c0e4932a19c0412865291e2c48a46a86f17dc0e353dfa7d24f7a9d9c32b276541a629990689923151464852718b4a49c267bc54519ed10d61cd84349cd3184c734542d8c5250da67cc597285907262d28cf8836706cc0e4505d8a66162482e4e938a8e3a4a344c5990d1153361ab92dc9eb70d7493b48b7868e22dc45a8deb12ea3d6aa09c48509060f7ca0945b18b62127448b89470e05532e90491d302e6142447354c9873a1684a63c12b09f153161a693f4a98744cc7e684552259530624384c8a94b0e741cf85df0bae1524a5254bf8ff652f63b784fca977338453354b98a7e14e455b54b7873a0e842d284c108c950d62d294349dfb168477e52918a8e165494854b587420e7c25980df090152b61ce839f0bbe175c2a784c5294b108c21280950cd1527e25d8efaa8eb0e7477e54438f9a1612a1ac39d074211aaa0dd1b1220a1bc48d953c38f0a4baa9dfc4bb08c94b2610781daa4fb160c3f4527ba86a2b02903c4c71df544d614593969eb705cc1b18f5aa15b160c44d4eff89123b8477f8f0f9e1e123424b8a869e1f2a642488a849dff0e741d093c29dfb1534a214efb873a0e7c049855508493bc61ce83a10b461acc2354ee38d6a13f2770c39d073e4efa76ec55725113b662a58ecf8b4213e2764c55709c20e7c3c981410a5d3b1e93d81889d7f08e43624eafa26a0b5c8564ea794e20e9453b4ea3861a505a74fc1cd05993a5e06a843f090125ae256896a9d27165427c4e6989ea0f2232ec6530cb91a1e31486870bd9398e92e92fc9cbf18f47094e5390d6393e4be87f29c9b068c93c4e3181064e6a717c6e30dbe17b270ec1e705fd38466598cad0ea232d21c3c02b070e0322704c63b0bd9376e34785ec8aef06d490345698f72204a293c0610131148e956837e8a2b162c97c42b98a66506a015c515057200ac1b794ad0a46521475f8527057a5292293ceaf070e21a413582208a4738ac71783771c49145615c802b06de393ca5c80f31c560dc471742b980560ae428a83571c6114561c38e5f1bb60ae41b783870a4614942d485270a2a394c7048e4d297200dc0798e931dfe21a40e2832f10de204c4498e1085730dbc731402b86de16a40158e1d0572203c18d87b30b5a0db472985770ad2060c1618e688573387401580c706de0e1c2bb85750a4a16a429385691cc6060c16382b905861d1c3f58e691ca60c6c18181f3102606f439086a30e0e1ab42f68279004608d2734c5230a4a149c28a8e091dfa3bec7264e638b5a0db41c38e5f862e21a272ac0371da9387601585770ad2060c1618e551c3a15dc2b48e5f058e060a72fcefb1e1d00ae01594ad1cd1392e41b88889c9305cc98a4e078cc22042701c4912895378e30594b68057527c76c80c706de0e1c29285270b5a380c0538e071c9206ec308802b1bc61844a5c83870aee15a474f8e5f01f6010c74e81db012a060c73182c907923a9c7518e96805700ac0638ed9293e381c3088e03014e0dbca5c83870aee15a41bb8e4b1dc6397c07d80431dc2076c04a81831cc60b241e48ef11dba3a8e2f9844d07e251ba72fd4b90a4a16a428a8101290a1c7c16487c31025392e0638ed9293e381c30881bb06de0e1c29285270b5a378e38c94bb290a0af493e92c906d900ae0638ed9293e381c3088e0306de52e41c385a90056392c75187191d9e204ca5b8e03014e031c1c381011bc6014443485ab0b5208043328e5f099252042218ec390f63a3640c80be9c973a3430880c70a4a16a428a8ec91c96) (q (ReplayFast.packedGroup 6 0x32c2ae3c35f25814d162d28581268a47caae2c58124e1570e2d2858123e60f0423248d580d22352ae0c76926414b062c692c0a78314dc9e041238ea2048a9bac59326e956fe1158276ab6b50745e4552d96ee2d641d28b64a6cb0c24654494da6ca1192430c90912991d6e3ad88610c85532e1aa817323b239245e453d18b221d449394677aa5a14f4a6a891323de244445992090b1a05cc1aa834d0ced041608281072b691f9621b84a908d11d2e08893d08cef49cca6591d30692062c1a387db0e9619dc09b80af0fca0aaaaded3bd24e556ee0658adcab73031c0c555b78c06473a933d267031156d698f91d2ab6714f41ae8785026253d4955c91125564782ad8c53d29a956be1da8efcab5b0ed42a481e1010a1092ad4d2432901569e2c89272ab2b0c34943556b861a2552a96c309119d231e1a688c70fb149ae93594d491571e1c09d82e911564a3c6f5952c92c3563c4ac896124124a3ca96d2ab23b1541e35b8468a9ab16342da53cb843619ba3f2c7e504593c363c3830906b204ec17587a906fe517c0c641238932048a64bc309061a2f22481c48d192d032e48181a5019525ae1848b048a9b0e942a641238b1e0e9431f81228acb0cb4aad454d8a6e163c27643d5812e4f2a143c8151e1904e630783c28247150414340cb920604e409080cb19c22cd41908b108197032c0918139120613dc5b8858f02422d4c1d28537299a33844ba8b350c920c64276874905a62c940e68b108643050404b832123e9032e06581230a9a04e45be8b7116f2164c3a895a8827306844814123aa5a541c48140cbaa5a240c0a781232a0e1534a69855503422df44de89c116e2164c3c294f10a6e1d444ba897712f225ecad38649088e243c4798deb09da13c40b781710f460e8c01e844b022e18f4428896b102e2da409c83d501961592a69c1a116a51536a9689032a0e1534a6a874903422df42c9834d29a5048ea96890307ca541c091956b0a82240c2c9835d25ba25d432481a12b2a2dc2ab5c1a116f925a62c992728247110c091817303423ccc59a41238a9a1684a718969024654f60a0831902d5541e0d08b448ef31de43b385ec92b70a548814903aa5a54f4ab589412a0e06a4481895aab57490c420490395be10c44af8ae109ae163c0b98902ab4b079c112550792b625040d4950715ca05cc3c294cd12ea25dc4708c8d124a141428680c712be2b843d5842f23ce2b6c31f95a389324bb2a83c1a912b625042cd87fd09621b742de8ae10a2e135c2c7878502e6249448180c72a0d55aea9695a32a79256e4a095a52ad523f608882d28ce3153c25585bc850f13b447e86490ce2256c14348e391c61e9a346c68d088156960d495a312825694a678ae0ab531a54ad3c35d2a7556962c995a306ba4b744ba91ef27a61d2493955a3928206a456c54df8912537a95bc547256d56860e6833283c30e7c0f0559f8c1e090245ec8bd069d567640c8834a5874b0c363559b91920dfaaccc30d0a8a1e141ae9328aa570f5ca95505582224152a8ac2892a29565e1449582ab2b1d4496a5593851218f4a8a5591903e2192ac7c78706121e9aabcc0952ae31814333554f862e073414e954eaa7b25040b9952d2ae22f44a66897b1bd62ed4abc8c032a7a2f44a66897b1bd625dc4878975116a1e140b9957113d627b4ac78305174e07340f382892a2a18f48e989250a0a031c3d18749059a0aa4157834b0456090413b862923b9563e5e894cd12f637ac8e994ef0a0a09f4ab2863d2a2a2e9aabcd4cd12ea47bc45a84430b260d3493994cf068e1d245fb82a92af156363ca8e2eab0310c43d5415b8222056cac0558b8aee014c4385589907201eaac3c5a7030556169f781c4ab07079c86555818666476a3bec12b0ef955fe2b79520aafb1d443ec557b8b02060a3bec77d245955e6095950d05a1209641288808d5b1ddc35687eaaaef12bc8f4490392065332abac29d047d55ce2199462aae30d545e8556f861a53eaa96c1a32a59550e2e89542a887179c2f183a1288555b62eb85df0ccd55ae0d48ae8aa5b06aca96535d80964d72ab4c3c5078623440228609045124162888904aacf50fc1e155658f0a0d8c97f5563855208ac1a55561883e19baaafc177056955760db81b90695556e0e682d2a87750ec16645d38ba617543e655598256555e2d08182aaab1e5c3ca91dca2a71bd48a955538b4204ac4b955518d0a08d2aa7c08303da088222dc1bb037e08fa22cc4590aba116aaa6c1cd047d552e28c851b05fd55260b9834a917b180c45e55478c1e1a0c36055458d0a1b02aa1c5db0d81550602e80988bc3174c2f0877eaa7f08f4363522f8b420b14917553da6b62f12a9dd4eb12ce1f528afd0e722be1bd48ad55398c1a183c27f55378baa178436043db87b610aa9f3c74927cd54d62469424a6cf03549b3550d8b4248be917950caa6718343bf51db86161e1c48788a923b60ba43a482a9059d54c61ef8486aa5f069c57d4e5f9cbe1e8aa96c941034e2b8a0c3c4b50dca061aa95c8f5090a54a60738028aa4f0f7c06c8581090154962d084feaa47169c3f395218b06060aa8fc58b0b6954760eb8248aa371a942f6446d8a3211b2a8cc1770289545e1b192dc9cb309ec72c8278aa2b073470954db895a536aa7fd4ff032e06545a354ffa9fe313c49f8d76aa27) (ReplayFast.packedGroup 6 0x56cc67e8be1092a2f6caf98bb08ab753ac488440d825e06142d78f8703621d6c29e95b30f0a0d745ce8c07081a1fd44bd928f0b7257bc24a8bc32bb22fd2206c6cd0daa218c5fa412f830a16bc7c381b10eb6015429e938129aa475c2ad892524ea1acc2bc8573086e1304233853d0b6a157c8eb94b72b661e141ae89e717de478496e8e03025e25ec5ee8deb076e062c06382992792106ca28840d0e5e56342974925ab662ff22adc1850b5e3e1c0d8855b0a7a4e042dc94d5030a16bc7c381b10eb61304ad98785124a031c0958885178612445268bf4978756cc5f24a7da9ea244253ac63f0e0125862358467086e1342231c6b30972118a3adcf870a7a1d6c0d0938112c129b60e0950a92c353548eb8b4b09ee2d0a455c08723e91d6e02a95191f0e14f42d7818503621d6c455938123ae16e4af78a7514ee355424484951ad24a6421b83d728123a5c1dc8028915714f40958885270253542dc95ef1aba122424a8a6f14da4d54ae195271aa5218e06f84a90f3f10dc241475b830a16bc7c381b10eb64e048eb8941179d1d6eafe853d270253542dc84890eb61e7c53e8d7f1ada4d5421b94092b851e7e2ad894117ad1d6e09588851ab235742add2750b024d521f5c6bf0fd5056e0ad83090a7a04ec1ac92ad06fe1e1c92f85b50b72157c37f886323b1056e29e896106120d64455873b02764ab433b878702b616d48eb85b90abe156c8ec8867121e14443d483eb0be6187c3ad415b9222245490488a5121e3c3202ad41d24e206840ad8f870a7a338c64b811102fe04ac02a867719de244c48a864910ba33ac5e48bc30d7e1e7c2c48489240a13ba64bcce324e206840ad8d0b192e4ba48aa8cee992f14f44428ea3192e4554a6a95ef1a75455648892090cee532a751c77b260d342e93881a11f0e342a677d1d72b662f0a675c1311d450156221853d1a6a2ef4698858923ae244448989150c92217427884ef00aa0e8c24a92991a5d338e93881a102b63e1c29e8cef19d645548eb95ef19c633f46735155a4e20684953891124120d547248bac99df03245d6956f19dd3cf62c694d51e7a1f6a3cfc6bf0b4a1e7c523857f22a949c60c285af1f0e06c4090927116324ba60ad85a51f0e1e6c2d786bf253e160c40987e8a5c3139427182b4a54f3e1c06452719f0e2cb433b8b3a992f19dc6a7415ba83a325c0ad9271034249d42bf85810d6616949aa87eb03061d2408895b3126a2f0a949c299020149c60ad8f870b5e06140d884f71a6f4cec5994c97a83a3e1c64b81a11a1725045de4c979f0e2cb20adcf8702b6325c0d095b50cee14f4a6a891124124d6c5de4c97830a16bc7c381b10242169429e8c9716962cec184835912c222ac3a482a92a0a0b4459586b7253e07640eb8581255611a425c83c8992f06142d78f87036219dc29e94d5122248249ad853d29aa244c8f789110b1a169464b8d3109ae41a43a894d907464a4c3ea4c978a7a535448991ef0b1a54143a487d50d22327406481cd052a09220adcf870b5e06140a7815b03610d7e35b95c482b71e141af8d0b029e34dc64b81310f3649c48eb8d4529960d5497092a710ce348c13e815aa4e3053c4889209299534de69b92611ae9342e1af85a5025622149748183029e325c098853d0b0249c435b94cb10ce4824487885d12221ea40ae85b907f6342a974c53d1a6e35749ad88672412243c42e8911192233dc1fd85b886bf04c437584430a7a5354974891124125854ab7835f1c91585609585a5030605b42c092c124e21adc1ae80c8ac1b198c21153b5886e4ed272fc1e71cbe0be2974c53d29aa245448789130c9224443a892e90f45397e3a482bf1cbd576621b84a32c191d2e29e863f2bde127448a874b1c793e1e0d381a31f0e250497c858b15b954a60e68240a8b3038ca944f878a7a3e1ca6a938192220d8ca754f878346069c4a08f87283a2b5a7c3c9410346069c57492f90b123e1c57052ab8b4a4aaa983c5a50d7e4c1c94f4f878ef63e1a955c58108d54a2ea7592aa9f0f169409584ff2542146c28c8315059e0704169928b06020e24a908f86a51716949458583253d4a2e1ce87eb2bb21afc0f7921a8f3f1afc94f85a502224e0482e47538a5201ba02ac75309ae04c429e928b02ae41743cf803312020fa402a9459075d4ba62c6853d09ae4ba48348901007a17d430f83e70c860ebcb09c8d3125558464ab8300aa330474a8c5553862a554a9a2d3450305583e21b84a326ed0a461b38290abe710dc2d386bf0fd213f423484a30b0615fcaf98182ac1b16941da846489db169427684f107460444b05d57b08c958260958f870b06555a6b6c49d1ad9581eaff8974ac0b0f7429756038d7e57221afc35f1a6158060f38220abff22d41a455fda96e29fa6b6c4911ad94f9e16582cd02224f9aafdc60f248957e601895f78bfa473aafac071044d57ce2358e69809239a2af8c91906f957be24e85b8abdb53ac4ac55eb9222512aaf4c2690e5d345e9278d16abcf526c0e255e582820db2a4cc9072931578e21b9274abc3032c66155dfa6f6232a97fc78525fd57762d186bf0fc9576e098878506ba4782aecd3210d4e1faaaebc663102557560eb823eaba750fc92255d1a6762f72490c0df1241573e177827aab9b1adc1518248ab97019c0fc55c9839a0a741244cb18c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c18787c10c564c2ab0cc13506160562b0bcb032457065c57c4ee3860e48aa75fc93d25f91fd63c2830d247d01563fa8ee316ea3afc5b8805515f2064c57081970f0a2d0c1ab95ed25d21d24b0b4ee38fee586a3facb732c3a2dd43fa8b71034a0664b0c8ae08feb2dccb0e8b750d7e169c02a853d0fea2be42dc8197032624547718ae08feb122424a87f4ac3b58743b783eaac3b586c3fc8b710ff62d0c35f85a70afe11a42448357240a2be40c98ae10a7e16e4488925925fa1fcc5998b678daa0dac0748b66a40b4ce4902561b8d7e52f2771cb431dc62dcc487830d0f0a53a4b0c819916e253bc37f932cac331e14a7e8af89dc7243c5a1830d0a8a1e143d387491dc6585e5a1854516e2169ca66932d12f61224591928f0d6a16d43f5858b0afe11a45ae5615861a4b8a771c1a515c2066457c813103562d0c3fe835523a62c8c4358ee312fa1dbc96e8b74abfb1dcc302830ea46f48dc45f4ddb89c2138c2bc857b1bb5235e2ff88d6abe718241e454978cf2525aaecc44b07e60eba46bc4eb01a2235c3ae55c589d6034446b875880d718bc03555c38d6e119a035c06d03f201ac29755b9883a531275ecebd239d56d611d8de2ab5f00640088098ab5b1bc44cf558d8dde267aaa3c73d0e860b42075d54100ba064c07554198bfe473c275941910e5549e39d82aaa7c700cc9f1807aaa4302bc49680cf109e2232a85c011045e076a2e4c2d70b9153d6441888f29b3078c003822ca9970c1c93a53d5860e4f52a62c6090cd9221e25d8887110a0ed40e4811f2b5a04b2a57c3570fe503a60a480e9292b05d40c85491820e045aa3ecf6f07ee45caa17c5530aa2134aa04c6f50df64722417c48f105d486622a9218a7e7550c2e253f1a8fa01fa9f1d4af0365379e29e8de68b93493c42994950b920aaa9e7d3cf22261bcc88653cf8dee1bd48db53c98b4a10dc2539506a76b01449d7c02d00f54e5e2fa8577075e234c43d538184324dc60b38098a6ab14142868404877f16b40ba83bea66344cc16b911ea65b156c987c53d0b7111e6477925908f14bde1ae87f323be4c52978c7512b314ba62a2830d0f4d4b9e2ab87c0a42b1a6c90a893aa5cb029c05f505380c207fc04f4fa1a85e414c7d0803d1f61414e01a803920a50bae3c682eaa57b0a3c717872c88f311e4956c50b0fdd4a9e01685f108aa4a2e1fb83aea4eb0d4c97252718ea24b5a92fc17306aa062a6a9c35d1aa5491e0a08793248d49568f5960f04de09c418043eb8b4a0faa923c325225148160b992f70b71354e92c92091aa5258e3fb8f5e8ee31dc42a58962a3eb4bc472451f18a664f8a8ecc45d2a8d455629a92548c0f1c34303500b837a52427c3c30b23e1101e2a184069c7b150471e4f5b8b1a3d6a0f4c10d03d13c3629a900a9d2f164ca624e318ca21ef2704c73308be1cb2701c3b5110e22142a481c90222047c0f093f102ad35b628b932c9ad30c7c9cb4d5d86ba1b5467f475b8b6e475c3ad4d598d6e11aa6a9d1ed0319354635b84b908d134ee37384869a6f4af42dc4d0b8cc21f1267fd2590fe533be1ae88c5255a49648f64ce3922216da64bc65d04512fd60f5822697e719443e24bef978235425f0d28f29a9292e3308a4a8abf216c42e9209122a157a5edc2931c612f0e9478deb0abf491c2af9314978314fc09883650f1a4f3a4a4cf5f0aa6252253ec54b254127be9b8897a93cf01d408a8156939f14fca6a493f826214f43c2928a8d5b14ac18046a3824e060a27fc9cf00aa13fc0d084f70a2a4cec5ae44ff80aa279c2d7879b1f0e273c4f784ff127e4cec53e44ff8b4e58240958cfd25ce1deca8188130a2e1464a8684ff05a20e740e082af05de55fc3f586ad0d461c1c38c8e0893df279c4e7805513de068427b815b1a6d27be29e815b13de162c5d8c55b0b6929f6ad98be693df56cc5e049e79f0e273c02a89e709ee145499d8d6093cf3e1c29e805514fa162c9c085b48caf195c4f749cf93ce2ec40d08055139e14545f649cfab66273a5d8c677139f14f47c38055139d29f64a08bca949b4fcc11249e79f0e01544f386770a2a2d924f7c64d0bd9279e29e89cfa70253542da858b1acd1d2e186874a8eb712545b346e1887602e22b9c6bf048d0efe27093ae825f16343ed4055877e04bc0d0875b00aa15cc090853d14fa475c5b98b0f2bde0c845a845738eb615cc1df812f03421b8402a4925aa421faa370c1210d66169429e8a7d23ae16e424486e109221fd69958b668dc32d441908b0e8ae70efc3ad812f034214f43c2835d173a29f48eb8b76877f04bc0d0875b077e13dcad7853d0f0a0d745ce855b16b257bc5c0455b9222103692c94cc877f04bc27b812f03421d6c77e839d2a0a184c29e878506ba2e741df855b0b6a16e42af848909221fc44e78b6f12f610dc3708deb0316031c9da8769261d0efe29e878506ba2e74ad78b58825f1d6c7c385af030a06c409783bf081a14f42b98a7d23ae57bc5fc457386ba1e1429e8a7d0b6a475c2dc855f17f22f7424a87f117de25ec21b8cff1bd656e2206d5b30eb50efe7c3879b0b5e04bc409840d09be06142d78f8703621d6c29e95b30f0a0d7453e85b50b72157c24487f112f637ac0c580c70ae657bc24889f113de2fcc2d59299086e50241df83c1090247cc1ee93308ae71d6c29e8a7d0b72) (ReplayFast.packedGroup 6 0x2ac40d28aae95632ac4559819309fe286a558cab1156a593c539965114ca594e0158ec8aca30e7477e8aad0a66593c539835b28052ac6558819314352ac61ce8efd155a2ac499c93a8a0d714f4835549f8b521544a724ab19dfe2ac424d849d15322a1ca4f89b6ac9f069c4db564d8f26546e2d6814929c94bbe29d92eea4fb15c493e48c38d62546a447c8c3111d592e2f983f701a1589e11b92c8ab0719e4a2b5427a5ba4974a1353adac4e535245dc6d5117526ee24a86d513754b3629f837b118a232492c885d23da0562685d3ad12f52ee61838309177132460cc8d0b192206a46708b189a5b560c0ae4c9199222caa694c1ab019132460d28c9103522b52648cd2d192206a469181311a5134b669181a902621fe4694d3491651348e0cc8d0b83522bb2648c55125111d9e3b392cc98671e4c1918d0a97771e4c33083230f892cae595964b1a512caeb268c3316562eec09892f9269216246918d2c903b04d43c38c91103a33da928d62324a12cae0d08b2aa74304ec9d082eaac9b0654595564b83522caa685c5511006342a986cb032619592624786950fb61b5445d8966ac8f0d3497141cb839615da992c1490f264c929d8c551244e130c32f8f5f0b2a4ec2245c1bd0376088a21ec5290f1e10f2040c535074a122c1e78080ac8b2c7c24b8b1ca51700cc9455643803a009c0a694e4ac830484536563f897611a2691c4fb1a454c0603891e49a03340424893009a03341c2468d00a5774aec9ea563d819a58ee4278880ac7319fc38586c480fb054c017807cac5b186c321962d125158de48586da81a300f406845c9820e1722b1ac053268d4a3602781e2840b081494652c980864b22b19c045271158c629487bcac5f00b4226928aac5b493c2bb562b82565432b09c44d169953e6b098646a6c353e48b4417da6c205f27c3c1351f0d588e1ae8cfeac2f3e141fb91a0ab67538c1e251e18a12141c8f0550192ea21948f691d2a723154c3c98323272153be18694eea97b04b464a53a586ba2c0c1a6930c937726ec9d44dab892215746d588f312f24b722aec53d0f0a157497553298b122ec2935c34d24d60df293ac30924e94bee29b87510f0a4ca2752ce8f0fa23a92966c7c9264141ae3a8906a94fb1dd453e4d4f8b2e12942324d4da3ba52f26a3c557066205aa6a1c6cd0fe530fe3ba92cc978f4f943354b37978e30fc0ca8b369a6b1dbc27e889b2bfa4e941874bc7ac2e351cb158d431a9e2f1c97d8d352b66588c6a64d4faa0213dc6a7562bac2e4cec6a35623ac2e351c27d933b1a85585e0d48b36ab3704ac916558390ba566aa80cb3725f634d40d0819503522f1c61f8d4729b305cc1aa92c0a6f71414a6a535f82e64b0297dc1a7166d4b662d186bf26bd4ab60e081bd05f14a2e2fa928aa417188c33d94d8917f493c920920b0b8e22fa867c21b0cd54126824903f07ee3cb27a4d0cf07ee3d228e6c0332399495627f80caa457181436051fb8b221d4496c4e07913a381c3e148d9a4261a1446c82349e1b1dbc197938a9d7f19e40558ea7818633d616f822c8fff01843ff4c2395e2032c59f4b779d4e29ba5bac13f12c917862f08c2296e706f40df827696e3150c9ea4b5d8c564f948fd83c90a9619ba5a8d18b0f4246025a1c3a51e1910b6189842d2a4d2cce0b28041043203bcaa04af98bfa519a45dc8ef24b24ab445d4ae18a7e2e72445c14105f9041624d85b680ab04145a1805503562dc2403c551100e0cac2cc94bf0ede57f4b0e405580aa04140d18b4280ab04145a1805516ee1634445405595c204145a180552c2e2d744b1c9112a01222e97c922a8eb705cc1b188b6820b1d6c44581052c451d6e3ad891106ae258a4dcc6b50fee52f24b1cb331116041458189b915f11d6e599888b020a2dc42db85b50a7a14fc29d8b7515c22d443c983250282258c5b9875b093649545ae4b33911604145b8858b25f52c8e29e8cf4961f140c9bd486190c21d62445c10516ee2dc42c6888b25f22be2445c10516e22ddc2c6819315c214fc2da891d119a2c3c182888a961f2ddc0828b710b1a064c570853f0b6a244492c8b0f299a2dd2587cb77020a2dc42c6819315c214fc2da891124b2494c599814906d61e4c18081e7161d222e1a6882786ae0dea082c10516ee066457c85af19c22ccc02a8b5d019658845ba4105869a066457c8355160623141be827d10b63afc0b981a515c204c48f08b0f0a0604140ab80712b062c8a082c19915f20d5475f82d5034a2b84724834d02e6219445a834925ee22dc33d813123c21e2408282ab11462284413888b0232000c1164a4989622922a65c32f039a197411152fb80aa2d7275fcb3306a64bec4be88cd1d7e2ccca658ae119c2067457c4ebf96660d4c1a68b710b1a577c570962b1d7e49d41be830916ea2c3cb168b510a765892b16c27d0cca025c11481cd1645577e2c6853f2bbe532ab15cb7116660c1493a88cb251e5354ad8853f16ea0cc45704b67a6b60d349049294937711e448849b996e22ec45ba80552c462d744dc8b73093616dc5b38910937326ec4dc962986361f8a5d8c53d176133be4628cef24b2589e28187f0ac472dc402a8b5d0b162cccb118ae10a7e589673185b4ac472ccc0c98ce115f1015602a8b22ac431544b0fc7f925112d9e92c8b670fe503a61b580e8ac3b)) (q (ReplayFast.packedGroup 6 0x6545114a1b81321092502c549299127d63a88a7693df26b41ca8a81032a282c27f81a914f527a62a394c893bb16941ce83a11ab1260e1ce839f0a9e130cb0649818d7e52fa34fc53319f513e61ce83a10b4a4efa1cac395130626b427c8195141513e64c083951306277c27c869f14f5260e4c181a7136f065c4cb49858b26163c5394983930613e434f88b7834e270a34fc36302e614fc9609315241221ac488897d00564cf48eb85b9116e1a7a4c1c981034e263a4c0c1a303420e544d6493f93de4bf234bc49516a913e61ca81ab035226b21cac39509f21a5c0d4898e8d2f06941ca42df817e0b7c70643aba96e270a1cac39509f227b434b83ab2ca652ea34bc39509f2064c0cc89ec8b5b14d428843bf8b221f6a1d5c395144613e40d289da872b00ac1ca83ab077e0e742d68a3128a6287c8eb891124b21a5c51587cd86ae4cf234bc017004e008c00e87f725fa3b7450245ad86aa00ac1ca83ab077e481497c8495116e162434f43bf8b1a0efc1aa817324ed0efe00b8027004600741df891124b24bf4b298a04877f1634a2685b71426122477d899687570e5427c89db02e63d6c27c839513b60d5449f9204872b13e401585e30bce0e543e7858d0f9a064c1ab8175077e16842d289e913c614cc24684312a6a4f64975891113ba142c1b588ef14950e562d684f90bc6179c1ca89f50f9a3b2453592fd12f64a3c1d58587077d0eae015944d152e16dc2448495116e3bec5c0439589f200ac1ce839528a6064c4c089e906ae14cc2c4893f27524f64975891113ba1e2c3c492592c9a4cf43f9855313e21b5c4f087f706d646441d283ab13c6242435989330d2e466249fc02b092a27c445bc02b0922122477f8ee1152d1a7e1ce8ab928a62b3227cc02b0d3e26141ab834d1dc626dc3c984f9127e0c144c18173116e2c0c97b92c10552259c36a8a4303ce0bfc56084fb0a36198455b89870f85260e49f8305069a3b8c4db83570f360e544c18a2313f614fca6a8b9d241a244448a891d0f161e243a4925911c2233445787f3267a0df450986d7145609f47af81e70cc257d249fc357069a53ec1bd923f1446232c2818be089f3138434f87cf0b5200ac2cd944302da261427c84310b2629941ab950123c2207a27cc4e10d3e1f3c2d4802b0b36510c0b68551130a0e7449f8a1b143e05fc27c4a1ba5ee1b5450d84fb1571286e6198a63147d26de00b80270046007450d8a050f0253f249fc591136e285c49f8aa7186628fa4dbc591035226dc531c55110064b124dbc997127e271a4c2c02b0bce178c34f87cf0f9a0efc2d0859b0b4a0d341ce8357130a2adc5528ee314ce59342a98a91074a0dac8b0498586ae179c2f187cf0f9a0efc2d0859b2972161c1a6839529aa577c5ce920d1222244c48e878b0f1249648f788cd0fe64cf43ed837d0dae17e44db8985293126de48e88cd06f60c14992819513391a7e01585e30bce26dc1ab869f14621f340ba83bf0b0e166c2d085a529722b1455e8aab23ae1234218891127b24bac4778a6b0a160dac525c47502924d0234fc357136e00ac3cd839d072a005c0138023003a514c34f8983143e14e45328a2323ae244448a925911c221743f987f125fa4cf436c86d70f1228145158aaf14263d7c03889fb06460a54525469f873a514c1ab802b033252e434f897d123a4bf499e8a63155a299c54885532c992ab61ce945323ae2ab42dc4a63873a514c0cc94b900562acc24885b88d3f00ac0cc839d28a60d5c34f8ab3156a2a348eb891124b24bf499e8a6315260dac3fb8eff032a465477884ca956b00ac55a8f0e9ebf0f3c2488f5e9e1f0e74a298199297212442dc891124b24bf47874f5fa5de10042fa8cf29e1f06544d34ab5832a2a1c4ce4ab3833206544e14ab1826a4e0c97e469f8d3e0e74a2981992972179c01385532c9a0ad45588a6727aa04443b782d114ba07345214ab1873a514c1ab802b155e2ac44bd928f23ae16e424a8ab895634bf499e8b36955f154c1ce839f0fee3bfc32f85b90852244403892590fe247b43c0815d060a3d7a543c323264926de0158355250a21ac4be933d250a482448884fb136e52e454391d70b722af4556ceff15712a1e5628ac1137229724dbc5510b524a14435897d030a053c54396432c3e26da54cc5510f8129ce1ce8a72950f1e041ab87f094e72b14a298ab694cb06a44cb4a1b829e005c0138023003a0534a4f8a1b140a577c5114a1b869a0d540b9895525820c1c53349e582e647524dbc1a913a5261e3a495a6805700ac0d489b6927f0d3458193a502e61e9e4b392f70de21f6a015cab113ca593c5398987072a178c2f38aaf0a7e1e9c55a858d29aa24444898915123a49648f7890f11c223349298a6500562ab449f8a1b14aa2acc3c9951b0f9a154c1ab834d24e62a1c5ce87f306fa1f6c3aa874d0a161e2c33a86f1120e0efc49585a50c822a6478792ec94ab0c343c293c0927f1e9c55a8ab113ca2abc29f933929a900ae55889e52c9e29cc557802b14360d7449f84fb156500aeb278a7300561e9c55a8ab113ca2abc29f94d5122249649298a650b1a052452a8bb1156529562a5879329c91e9e55787a7155a162497c8a1b032a26da3d3d64f14e60d5c55889e5155e14fc1ce945315660c343c28bb12bda1e9c2c5874914aa2a6409593069563) (q (ReplayFast.packedGroup 6 0xfe41c88e6f1d0a0e3406482c71ce238e401d891b10da21cc4298857022e0d34648411784fa39bc742838d01923a0c16382bb1cda38e40838e710f66137c08b814f2726046419a837f1192232c487928f23ae349c471958f0f060aaa274c57d0ad6060a1fcce6b072239bc434832f1ce20e447378869064e3a142bd856b09d23a041fc8e830a821f3c3f58c910e0e204a2a0ce85165620343e887071cfd0fe673883911cde2b2473e8869064e032427485f7038e21dc486882913e61d247408e6f10d20c9c74287cf0fc2324473f88130df61a6438985c71cf6190c32083f9252d13a65648e7d0bee39c41c88e6f10d20c9c06481c710ee24344148e850dea186c6ff8641062e0cb42a084e913e51506738854113e70d3459545418a823a142bd84d509be15ac3e787eb19224c045db8d1f166e349409a91d7106224441f789f2a6030f9426f86b30e3e04e473d83f11cf113a63e787e109d239fa564ce85072239bc3dc8ac91cae21a410f83271bba00c49808e81272f528c43d886f03894c06386880d10261f3c6484ac9872239bc1048868872339c41c88e6b06ee2b24980538d89c61384302938ca5df03241c48e8487230e4473892ef1cae094c73a83710afa148412a819109c6139496a82b503ce529a96ad2d51ce94e3e3908e84a7071bfc141538180a201ea65ec3f719794d061378e80a5df4bbc16b8e6d09c60b5427282b4a5df4c04436924f25de21640ef862300ae3a041388e22a64b1f445955301904637d2977ce711cea147c182852103ba0c0427184e5056a4b5619a8e6c87230e4474252cd80ae11c4960d48f24f7220442780cea4ef1cac269522fa3ae31ea907c53525a9481e6a98910a3ef155404b91f6a40b16944a64fd59faa3fd48d18451235547fe1f99612a3c315e423f4fd59faa46ec22690009fab112c22a8ffa9fa73f4c7ea844b1fa1476e1f2938899cb19eca518ce5045917363ca85cc8a9b1d442a651cd87ee0ec28d9c71727f133be1ae8cee91af00f446b512580765062832c033272d414e1aa9204952f00fc54b4f5f8a8a5862040c58f01013c3e40193b09dff17ecaec488781f24e0227cc4f9110d3bee67e95028d3f162c34f402180460082778c23b241d130e0d284c2930b162c4c24ee180e24732068c5ff01a13a8e02190529cbf52d4015468d816e1a323b8c59d0ee1396618b8e5e92934eac4a44b7396e6396271ec13523b507de95681f69c1b127471e4d598a8a56524f3c53913cd33ee270944291db163c476402180424192671c12b1d452f8629d95ee96d704ac9174abb8446059c1124ab582e616341a695f0956707cc1804aaf8b4a16849224a978c064e3c0d94a9395262a569f78af8952700dc22880be951b17fcae24a85891a2daa539d1cf0b7e5232534c84910790f8e1f283e294cf314c625875118a129860e691fe946346dc8dd86ed2379286e3a88054940b1d4494b49f38f0e04d4480446388c62a324f7c47919c52686a2588b7ac4624423f7c58b27450eae2d781b0872b1b543c687ee80570eac1ca802b034e27321d5c02b035600ac45b84ff075511d655c87511599118e3a88a9687570eac01581a7132d0eae0cb802b8056118c23a83ab13de0e544d0839d073e032c4f9854f295a26cc25b81a5084a4c044c749f3938613e455249a19566288ca568996930706644e1402b930611d44f7802b08c64cb424a89c6930711d44f783ab005613e44f94463805627bc1d58475134228141ce846313a60d3496b87490ea2260c02a4463873a0e842d3846313e52816a5b89f38a7a0d5c3c2932d17622e742468589155633f455049a188ea0eac4d084c313da27cc3c294fd146127ce4d083ab0986270a4d0c3ab034a481c4e144c38352130a4c1c549283d130e1ce8017073e00742a789830986286a23ac39513422b0c0158475092a12344e68ac7296e2aa223ac39513de2684561802b0756299c4f98a051576475c4889209250a28b492c88ef0b1214cc1ab92eb0f9a494c2858ac714d205241b59495018e11d4530843113ba2aa2533ca051576299c56392071399299e5398ac293cb0d4c4f249a1872a06a44e6455b86ae4b321d5c9ef072a00ac1d589a11526156c5618a950a76299caf7455b93de0eac4d0855b072a0eacab689a124f62a12556ca2301962a922adc02b072a2a4c29e84950ab616e2549ca93158e2b04248932c950b178c2ef8ac100561ba440986d5238929ce24a93a914cf244492c87cc934306641d589ef072a26845158ac7299a25ec6f5935713e206b44e349a193de0e5401589a1145a1f344bd8deb26ae27cc0d689cc9343178c1d585df0dd20e54ab6802b1342284c249863f0daa44948d98a17097e265a4d0c9ef1342150431f81a9149e0c34ab249a1a99a25ec6f5935713c206b44d743ab875606a42cd839d0742268425e8464949f06944c749a1872a06644e689b30b5e032c4cb43ab93de0e5401583ab152a2a4429e94cd12f64a3ca9a8a8513ba293a1d5c3ab134200ac2c589ef072a29cc53392f9032a28b2539c3ab134200ac4f7839514ce2732535c1492929299e29d855b2a69268601583ab13de0e5453389b300560e544f783ab14ce27744d04a67892252dc9968aa8947f04aca9243ab947e0eaa532c4c12b850eae1d58aa494971674a3a4a3f872a270c56180cb1463) (ReplayFast.packedGroup 6 0xddc96a80c906a2073410480991bba2e845838cad02aa0cf40d48195195e303c2c491e3262902662be857909c2139404c42099cde39b428f85211cae0bfc101c2d719390596076954081330184014809901da02e2099c12109d1034600a8e4101a2073400a8e4101a208f473f8e711bea15ec2bc856b02663a0c3f587d1162e03fc73d846908a23322099c0151c8215f42b5948281a30054720857d0ad6520c06880151c8215ec26f851d0ad6144c74184e902ca07ec10682111cae39bc73e85f30f42080c9ae86cb0856117c09942039cfa18846ee8053002a390473c83f70c8a24a492781e505ae070e15e8e6c82cb005472080471d06377428e851f0a26486c16181db1cf239bc3058e7d0f8610a43d08cbc81a313a400a8e4101a2017410780ef2865034600a8e410af615ac27482c91d0603449648611026739c43f593251cfd034600a8e4109d20b247418117008606ec2be857b0af2138426f84e50ad608f405c8e710fd639fc01487d100c2034472b8e7f1bea39bc00a8e410af2147c290856b1cf211ac22a82bd05fe39b416b8d40822f005472082c309d103469ae86cb082e11a200ac3911cde04cc1018e7d002a38e40b2804101a2086459985e11c46395c3108057280a50da00ac0151c4600ec1018e7d01a2045c72b862100ae50140e24117826603e41c88e6f02ce0864050838b0406147428985e1008a108c2be852104a6064447181b081a3045c0e1823e802b034474181170386086c11f83911cde04cc0b38e790386045c104805d0406138c270851d0a3e0864443838b014200541f28df504ba0954147863b152e115473f8e8523ba1ecc406421b872239bc09980d11d06017401d84df008a4dac1f28887040639f42fb8e6b038a21dc24f890d1cae37dc9a0420981de08fa068c133041203b406841cb808a57ea068c2090076080c73e85f7239e21d43e981330396086c73c80d107e203ec73d421b826615f42bc84e109ca011424f8e57037a018482c41cb8396082601d82031cfa17dc8e7886d249e04cc1c88e6f041239e423d8e57093e086410d449f840639f4099804510ee243408b81c309be39acacf83c907ca105c12186ff1cf5086e1018e7d0c42086ca468e22843704cc0228391043639ba23dc133008a0e44737820700c24dc2121c5f70c42190a104c1170076080c73e85f7239e21d43e9887310ae04cc1c88e6f038613ac06883e50486086411f42038406082471c42438142053c08d4203840604cc26f94511cf2180c01f83911cde087c0b280a107ca107c8e78e7b10ea1f4c1d7844d1be9086e0b395408413044427442038386045c09980f9047d04ce24f847b1cf637741218e2300a214742bc8481040639ac1c88e6f0412086c0998031038a2c3458888750922562224fc11704060a3473542439bba080c7358031048511ee1018e6b072239bc1c58209040639ac39483911cde082409985691d0908261048e7c84870714436924f0d3108266ee8031040639ac0e288751072082473d886d249e045c0e182430f06091a121c07b00a21a64711420987f601ec02880531c46095472b42039bba00c40e2886f1126080c73d82091be23a02104cddd040639ec01881c510ee243443a8839041239f42fb86ff07f6190c9c086211c4609bc72b42099bba080c73d8031038a21d441c84df0c5208249c681bd002a395c029807b07ca0fccaf98e78841309f408b81c30485080e6ee8031038a21bc4498875107221b4927827d091208241f282031cfa11ec24f8e2300a201dc2a184d50942395a26ac27d022e070c26a948d0c4e18940ef8283026a24044a293190481127e6ee827d0412080c73e847b0e1e0f94099847d01ea134223dcddd04fa08241018e7d07ca11ec74042099bba00c40e28875107209f408b83911cde070c9c08e23048601ec0298e570c3239f4302871b041218bc24f86688c3339ac6fa826f1d021bd4a344203822e070c3c182428267080c6ee8e6b11c604ca250c70f072239bc104866f093f1ee4742447b80620714437889310da493c1c88e6f2946395c104862f071a39fc3788282871b181438d866a826700c40e28877121a21d447b8839108a21b492785af072239bc2bc84d509be15ac2898e7b0b7a04cc73e87b9071a0f941f98e790c120f0c22184691bea1c64ab880bf0c3218bc00381e31cad0e361c88e6f0f7200c40e2886f112621d441c938100f6388c0298e57041218bc13793531d0239fc3778282826700c42fb86ff07f64e043218647093e01ec03f84a10c36187c30e8545086204cc28888f108f5080e6ee8031072239bc1c687210436080c0e28e7d1cae21d4029883911c639ec1fd93af1be9238e2dd8e848f07137c1f283f71cf2117c09c438d80621bac1c68e7f0bfa1e0c73e81c510ee243474287150e563a0473d861b29251e0e2b585130e4e1ca42de472183963a142dd8ddd0062071473d85790a3a21b443a924f10721a64711848100a22c34589849300f51a6612e82551d02528c72b43f98c524e320e5c28d022f0e4473783f910d2080c72b821b1cfa1a646ee81170c0200c40e591ce8d330fe41c88e6f043221a22f0c4e109ca06f403080290afa15e404c80ef017115061fb9064822f045c1fc938f1d060e44737811709be3a143d987e10bc10e362b585130e424eda08bce7f1d06)))) (q (q (ReplayFast.packedGroup 6 0x495a9d1d63b03c93c363fb8f0c96371d249504477891a2c6c23b4e078f26152c1918e06a7271e4c18d87c296372c6c2db538f890200aa9c6c64b0e654dee18d817ca6e7326c33552cb89622db22cbc59725954dc6015940ea6c70e948b94e158ae2160c70a5281a5020b321eac55507a94c361ae930ca6a704940eb82caa5db125c9765351a55251fa9a0c7910f1e230a99bce2f07424ee401549278c8e4fec03f46d98dae1b64493488b8f26222a748c2450492097c748417d86d60bf418082ad03e205f2993c1d705a50ede92d846708d20edc9935325839a3a7c940d28105953a662528e98a63f0a24aa6531b8b2e091c2358469096e1b2a98cc24f21914c4e73191d6a62306f40dd8220a6034c6c27852ef83de088a92dc6bd24b54b9e8b48375226d4b562cb84a526554b2e25e95069d4f079c14783172a2a3c743278659055e17b41188ea6a56f1adc39752af8e5e16ec3964db592ce1f6a6d9c79505f936c62b6857f0fcd36be37990ec9003200489a486186ae0d344304da9864a1e4c9734d858ade15fc2324d6184d2040269ec28b0ff635a2196c8530b69023e19681d3011e0882687c60b0c2a1f0a660c487005511e624a847898cb1aac118824495430c543fd876f19322a8254fc32f0441067e54f8d61033e31945f3c19500a92a8618a87fb0f264a249d9876f297e0c3c1c983010aa657f41024a9f834e015254ec141064a53820cfca9f033e36d46608db117ce34f40d68daf06ba2a8454e8941178636cc4bd87f30d9a1b546d490531a1e122424e951906361dbc6c292032a5533065f38d3d035a36bc5508a9d033e36d4b1484ff1b65067e5f3819f1a792f9e0d68daf17822a7e5f38a9b834201520d6c1a900a9067e1ab819f17ce015454d81ad1b5d2a6e2c68a9b25f2319254dc357033e2f9c0cd8054833f015454f8a9b069a21846d787f51b66067c63293a52a0205cc13e88b525ee0d2466086cd045630cc0f382771b62037c36a8da8a53705cc97b48618fea163429f920d29aa2e7448889130f121e2c92c91ef0fe61f6c2fc867510c1495e9298307262148fe1b1933ca43b125ca254de788a23f4a3ccc7871bcd1cf639e8798a41f014c31093fc88c3118470751e38a2e146431d4e6d874239b2898c56d0ae202e2832c84d050941661fb88f09efb080431795ca9d4f38bc13a4e8d909e225a742c39f074211fc0154e83873e0e8401584b525953a061b18e7f86c230f273ec0fb044d39ee28b96309cf338bc3994e7586564cda686c58f241d340e39886290e69167e2cf87c90eca1f9a680cd011a36343424b8d029cdb0e7c736802a9c5f1b940158e2e9ce31dbc9e24e6f8bd21e5401482b30e8d39b625a848088b312641d284589cd714f42d94e5786c630aa720c793060138e60b98363263e4d5a711c64b1e5537fe290851f05f937d62e8921c9bbb182c3344d418b0615c49ff4d199626126c58548ab827e22aa676c6bf0b46258265ec58d1d2e126c9b9437d86fa23144658cada4b24a3c9d64bb990ba38f40888f5e975b44c487183732279172e2e58bb919d924660b9835512320dea5d4c14906d64d8a599c7792616226a587d29124724ada564c55706624c4a54bc54311c221749a88400933f1bb44cf4a5f8bf600e41d7491f8dda247a4f9c9f317423df45d449f393e632741858cb293e70c1c7be8ca69253184411e92c908be24a24a7ce8d106924a611e86cb2436084421540bf87f602fcace93ae92371d7c3a348f78b4611a2478c02d2b15238e2a583c8915b152c29748a38c16084433548878c1608443344853a7be4fa42998539180120ae9bd8188868345a41a09122902f06f40df827486830d0486447838de24aba390c1732b8d1a66009809c8c4b09bc857461f8c22504230ec35706f648fc58788ca8c33347c36a8d188bc3495c14145cb861a2ee45d644e18de219d422a869a89ab06fc27184e109a915a62bc84df0ad64d74365841508d11356342929a836b015c0da924f102e172ca4644a1908a228a24fd5ab1c1d11ee45f883c87a3137c28e85132bf604e4022842a8723186c2f987a1129d0cf6311885884131bd4a3541c39c3238d444641339056386208bc67b1d4d0346021821326e1026646d88470189005600a8e410afa15aca43857d0ad6060c00a8e41037603440e18869048a04cc1fc81c3002a390408b804301a206ec0908165013209da099ce6f0386005472081330a3e144c73e84e90592082474141c3822e04cc00a8e410afa15ac0e6832703fe085c0c18e7d1cae39bc00a8e410a3e148428982c9057a3a0c3e18e6d05fe1e8416b8cec822f04cc1b78e71002a390408b81cd09d20af473692ef066a39d208bcdf51bba00b4068813306de0054720851f0a2621a412281171cde13a416482bd1d0639b40e18e7d04131f0c3d081a71629070e00a8e4103b206ec104879b07f23a040e18e570c5e005472081bb01a239ac104879b0e76138c27088c30cd60f9419e8833115a01ec188804f05aa39da19ec853128601ec41c83d08387070c92794a28387014c00a8e41106622b403b831102a60b5c0e18e388413034473580151c8206eca1682091d02395c10dca5f2945082627184e10c5e230c3344133802a3904099815583ae074c434413381a239ac73880151c8206ec26f813309d20af41618e6d1cde) (q (ReplayFast.packedGroup 6 0xe0e15f82fe8643023c0d086eb06420e0c600817306aa04c49428389a6c6219443588b512fa4efc7f44321811e0684926408f8362023c2ab829717762c4218fc7491ac627ac5818d7b12ce0c7a047c991011d0a46af08cda811f0a5c0d88c4d18fe4b8c1828c1902420a440f38321185a14340478abb29c629821c1cd63019635e214bd3ab25863132148c2951831094e05b825305220a5c0d38d6903564a22148c1ab14462884633829705220e4c1b38c3d25fa25d460c91ef27161f8c3a48c81063f164c3ec4291863e39fc1c142538356094c0b981a31c9e0d8c95986c684a731fc0d18b9518320a4461e8361071102de05b8e391542094c49e92672c424b0e1b6836322d1499e93396212755499eb108a78927b02dc71c8aa104a624f493381a9258618e45b194fd12aa4f143ad8503060a2ca432482a9162a58240e693e700a94d8e0b993b6a5871e1431c830d29e5499e3688131035248fe9a48b48927b48fc0d483a795fe0d5ca66893d074d48fe0d48af0957f42244118fe894f30db461a836122d11b465e580cb17a918e6add8ae684a706c42d392c327420d8c8b4836d05aa1b44129813102e63924933886510d622d44be83490fe618e455f8ac11a6a336231cc7cd0dee45ec07a80fb206e3dbc028952084a70d8c8b48d7714f229ec0b98e4904a6219443590f3116a25f43b78349247e1fcc27e87e7045635ac36686f50afe1f243e580df2aee4604243865d04ee18e4a0249eb9aae358c3b6937f26c635ba368c9ed13d634d45d3425384b6093412c82532312432481b90af0da21b5402b80af2746033a9d0ca23144234d460c52c3836249341b18c011c9205cc727886519b622d4149834904565534693524d972a3134b0a8c7e980330045f44aa1835638e405b924d25860d9c55052c3834e54bc944cce1166949360d38afb1c9e33841b186c69c9f49544a08be89c7306940d180b71c72155c727836322d24a241b64e4f83422bea71cc1a115332bec4c8cb7b0e9f49545af46c7a2d20d9c6a440b7816e06940d0924d16f10e2618583888ba73a5c9de9284874f0dec57f830d15a102de05b81a9074d04e68c3813922e50e9e2e980b7074e0d5c1d383ff86c62bc21d3ca99074e2bf45b08e4f17010e9e8b4836d05aa2a648c3874f21e61b1c9618af5160226544c88af315a22baca0c84990a86079c4b3896d215e496447287f10fe6142c3c4878b0dea1b3c19e83ff10f60e9c48346c7a30e50b496190f3230e550c36393a103ce38e40658e4f170615443c9944f0d821a1498f4e3995ba38e4a7e895505521e0418293b1039a432c95882caa7432b4ca02929aa587166c2a786710b7a4b0c58b8b0d27422c2aa16cb3f1606259c5a594198b261f6a54cca992832504a54cc74f21e645a4a168afd15322d1a5dbc74912d12a66589869102e62c0c9e288c512ce22d41bd8349060a08aca948c91176e344caed94fd12d234ac3c08749153150b61b682d50de24624138826d04ce40dc85790c900ae525c444924303bd1d3e3a79169283f0d8c1ab8af0a8270d8ca09541986c62bd434a8b00a8270d5c627474f86da093412d825904a60b548649189206e42bc3a7892ca81f2d8c1d28b56a80b1bdc37a917b071a46022e9c1ab016f02dc2e981a70d225014926cb7d15f649345af54059b6e31f46ea8e4f8b262c0c6da45d3816e461c0d385d2908705ccac845d396fa2d7c34a8b78816f06c44218e4f0d8e0a347f494052a2645cc01c80b6888309948b440b78d8e0a347f48ef51dee05fc0c0923b2452174c30286110b0a460411f9089016e11040108e3581be21d471a9036a80b3fa43639061006a04cc11f86850d821834307918b22e613ac1698d6f18ea2fdc18289548267511c30890c928aa02ac09991889c9f16847f4812b20c254e401a86c10ce61a1486480ab19ea02ea421d1871c9e503ca0291871c9e503c0d8828d049204aca868775108650465f48b951803032c6004843a0c2543415f9123020e06c47f4803509ce0b1408c913710ae054c4218f6f10fa03b481b5405a80a06c2a07cd250d2a3442a02c28d1fd2461c122824904564d748b984551ac6319c9ffc35d278a05ccaff4e4f980632046ea8d7b06c64a14986886b0de2393a9fed2fd1885493692693ef9606259a559c79715650e261c4838387064fba1c4d137071244aa9f7c38f22d12016150880507254fa660587daa7bf1cb459b47a98f0e0c243d44abb839a52ca417d3890491143614f81cd157511e636a8478831311548c3414786ba051c417897b0a1a37ac0c44ab586aa2ad29d0c5932c912a361b293a0807b00f454653d99d0a504a54ec793153939c63fb8e70933f17c44cf533786de27ca8e6c5f523992a4e0538a92a36703dc8d946b98de61ae2528c45b14a14c461cf93368f7f00c43df4a5f88aa297a48dc78f12353c3e5318f0e9dff00cc77f40218bee519a00cc019004120762a2881c81d703bc0754b5d8ba22d7264bd311192d10f63c8843c9a6b0cbc69a53c586c6540248fc61b123d07860f0842aa55f0a3c35b92aea7674a148efd1df247d4dbe9d9936ea77f0d24a3587f2a77316ac3cb9604a66f175c2f3933699830e7c1d08cc0a76f0d5493353b38a0e1fc29d8c14b03da0bfa3c1c78325ed4eb629d85b49a9733846a553ab86da0d5c8b4525786b6) (ReplayFast.packedGroup 6 0x21f481b805d01e202740ff90af01764894141484b807227ac21e8841107a4884920884b230217d41f883ae90971c14ada9189104743240558e188e2f132c3758fe9016e43cca4d84e1a112180c01c91ce89970a947f480f7011e16bc2659447219213848bd80fb09a513860558039087a0a9c41e91812482086470c918889973fa401c808f0b5e42240d98875108a21f481b843d287a45ea21ec9eb01890a967f480f7016e0a948bd843d0e2e03ec8c385fb21e600e404785af0996208c81b887d108e20a427086e52311208e021805d2842085c04e4717854a45ec7f480b701ee092407d918708aa2c7a21ec2a522f63fa48c384550bf602dc879803901ee023c2d784d301e2031481b8841107a211c90b92411052525c27090c9231210f410c91810df6517c13190ae843318a410c443da39e4222152cfe9230e11542fd80b721e600e407b808f0b5e3bd477b86fd053203148c48841107a48844248a5f09220fc48c08629054a10f44118043042e068404f804f00ba1c5c81b482384921b94680443d89122944b2289b316b6092402182170c160284336809d0aae10f45ba42a59a26092410cc217262d03de7f48f6f005a03dc10c917b054a45cc46880f5206e522441142a5843245ec7b780b721e63fa4425918713221bac38d870923020a948c449919fd202dc8798f6f0432212c8c3917b01ee00b404785af099211bc4c89447219202ac05d883d2482212470c918908fa40dc530c051019d26467f48f6f005a42243018e35239d24be7f4802d2112180ca1580c4909745ec016808f0b5e17ec22a80c5108220f44239221109220a494584e12302462438784c908de11f481b80510e2f029c067421981ee3fa47b7802d016e023c2448101032a086438b917311a2208c43a88451072031405d8497000e4eba411c82321111c5e37583f3089a315427f8d8b0e2e4604a7c962e8e2f198465b421981be360a07bc0b721e63fa47b7808f0b5e03dc10c917b09a61c6c38486eb23024624152917311a24224245d49b00410a96a3590c9005a0fdc2fa8df7241e24bc8578839276a098481b4219a1e63fa48ff917311a242240a586eb0506399444a414b94c2126ca8440f79fd23dbc05b90f3011e461c53c86eb01ee45ec0a5917311a24224a4d95f88297023c7b78a79005a0e8c22a85fb169a0314a3e8847230220a438784e1231103de7f4918708a259145a6824907e6122a05bc0b7029658cc8b980b71fd203dc0a5872322f627ac38e9181070a00e41f885f52445052e07b86eb016e3fa404785af230e212c8bd80fd0e2e132c8c48675157642244c89173008a56cc7d480a126664d2c14f82a50432052c06491372716172a55dc20f0086028404e806300ba121c2b6858102c6060a4c8d2191fd1212e8c389eb132203bc81b80a710964604153917311a22a4c84442a787e20a9a4c8c9eb230e26448c08b4d07e245cc02295b301420a7c58f4aa184ba40da4c8c9eb10971c44a24918922e600e42fd8299818a48ccac640f7816e3fa404785af027245ec4f580f6827303f426940f781f2298205bcfe9016e03dc8c3829902710a9e22682958bea51ba09ccf6f0e4645ec38e918107f60a5458440f78dd63dbc04785af01ee45ec3948717231204e423784cb05470a8c15341398cea460430d8f6f027245cc46890892bf258dc43641398c3617c41fb92a70fa624bc32140f788a203dc14c8b4c81ef1144375802d07f60fcc8c091730e2223448c490890cea17f490a40b7811e16bc05b917b01fe134a05bcfe915420e1407b91811ede023c2448d8307f602dc24d844d02722d548b985a10c1e48e40c18581197603cc241829d26b102de01680bd1082485c910962f22e6234405b43858156029c4c840f79ede00b404785af0c0a3a1c10290c9215e02ac0298abb22f6134c26480f708de40dc067838510952aee0478abb0936125c5aa8cbb053a342255dcf6f0c0a08148578e87219202ac016808f017a20f453088bf01e640da550cf6f1fd2023c8c38a79154203fc8bd4aa1a30e114401680c51082485c9108eff22e6234457c908894f316bc269917b08a229865b0849d169927ae228844d230e58cc8b94991a63240da49ec45108aa45ec368c41722e51b1e13490368237054c08d450d8c5e4c5a245c8d122e50e9e91c818282970b54027814b03da0f7c857806f043a083c8c09089268e21ec4379436827311442268138816f1efc844408f811e06640478195016d0e26a2f90ae816f023c0cb80b706d645a41ab8b44816f023c1c480b7032e2d121c4c193011d0c86a3e9180831345cc0c48fe884a712645af40b795c63b8c59a408f816e094c047431f860e53ea047c08f034a06a414b831f06420e242a88c330f262b4c4aa9285060a21943e08b0b23de1d243b78969162d0e260478297063e0c840d481a50dd60d7431c8e49026205cc1c4432183520c846198b06864306a40d286d1026248fa18fc1a915e20c7c6198aea863f06a40d283a6852f4eac9618a78811f023c0d083210a1a0a5c1b1829921e60c7c3638793053219841918bbb2716079c245939d0a36089c30a8e1d01f61cfc73c46c782e61bac5d38cc3250a4f1443588b509f625f41a48cd30fe655cc3d5431f995e4e44191831f2715143614b82990f263064330832317764e2c0f3939d0a36))) (q (ReplayFast.packedGroup 6 0xb40628841107a211c422889f248620dc9208829112e560c864816f08ce185c0da8fe9005a013c22180c5108e20a441e8841248620dc42288972482560c864816f22f61bf4a2d8448836b45ec8c391890e625634a51899f0b8617e48579181231618bc10082c505920afc335913720c2448c1f2894300f905be22184ad23120336424802d04d240dc02880a704c642bc0ef81b500ee09fc066813502de0c1c1ac8aca895b56b4a51899f0bf617e4857918122e6462c317820100961054a62877526d5103e7b790f3009e110c8448031081e3fa44979173018a117c420883d108a45ec90b92432482225ca3685bf0b8237c48c48717089309a41319037291a42ba207cf6f211200c40278443230e57dc43a8845018a3fa21a1c7cf0422228c44381db24360f943cd876f008e45cc8c588d720c10b860188e3f0f7d04e63878218826720dc03c411b806617d49c093fb1bed02de394841f027102665428b60811f37dc426828280cf5464014404f9fd202dc1f2809922e6019c307804f0396105ca24917b2302023c09990c901561a0487986ff05062254448882d248208b42e085c70c85023e844809922e6013ca2491811fd202dc20b917b011e43cc37f848a811f17dc7f48037070a3b52027cfe9016e019c04c91730c1e0d0c025935d026643240558f6f023643cc55781bb005a0e741f2808f22f610548c080bb108220dc312807b0be6013c8c582e1246104ce342823b19fa1b22047cf6f1fd2046c879809922e60d0c9ae802d016e0f940478133112e103c062849b0505046e04c917306864d740258fe91ede00b4033860f047a076cb1581fb041a046a1a1cfe91ede00b405b83e506862afa099c02d02650ec601680f790fa56749c04067813245cc1ce80b707ca3fa48c38067082e0114a24893d22f6460437c85f101ee06ec30b935d155e0ec439a8b61010a172a1d8c6172c4e432409580ab0cf2418434d8035246903de8c0918722f61be47f49089076242bc07b82490e6a344a07bca9301ed0ec612193a715f1019e8c3809922e60e7405b83e51fd23dbc01683b10376012c30b935d155e12b487984cf206e11248bd841523021bec2f8920f00cd11267b78fe9016e02648b99187076211249ae411b8256046c8579137057e418442885c9224512b604c91731fd202dc1d8861700962abc9ae81bb1ede0e741f2808f0b5e12b48bd8415230217c4267903723664624376962d00cf42bc03385cb825648c2267c09922e64d747f4802d081e21f2256c09922e63fa405b83b126ba3dbc224c02d08a20314207c84110aa046e2738b6b025644dc08d906087633dbc01683e5211257e41a1c8750267211441c8ded0175026605b813307ca026433e8fe921e61b1c8c387d3083e46042fa8489011e16bc20790c901560d0c81b80f1099e462470c8889105a37da1a1c5f5015651bc224858b00723bcc43e8841107a490c91092411c1e0ec470c90af27524624488826d11ce0d0c8b4440f883e103c308804303761a14a23823b0d9212b438481db19fa3c34015809704262ccc89b934d0b9649e23e9cfe922f61c8e226803905ce03142e085f5107a460492095b50e2f515c86446c787ca132a33ec099026619f48c386c58c221a0611e92c88cfb04cc05b83e51fd224f433e917b083e460452f87d3127617ec04785af28de267c0539189236640da153c0a7054d19f652f87d3127617eca37958d0156029c07ed1890d8e432204cc1331fd200e405b83e5011e16bc84486030132461c07e90f305ce45ec20f9181004221d443b8845121a21f46fb9037231203c4267c70927f10b9e01c82a5889a4e6406240fd9fd202dc0998099230e0e14844860307ca023c2d7946f089a45ec07e8723081e133c15290c90cfa462433d82e7036519f68d98257206e42bc45f886d03650a9611c825111ea554204cc03907ca24f404c41339fd202dc1f282a521e63dbc01c8133230217d4312884110fa02ec81b8007015601ec864883b04d224346fb91888c4b20b441b8df700f64e048c4843d80a6189481b41339fd202dc1f28f6f087a1a0424484cb230e18440dd8039011e3bd47798ef70c7a1c6ca2381332192169c05580bb108220f4910924128ae38642e0867d23120ebc1d886290b1614cc9d489111226245c4738649128e05b43808183022213c43a487e7261647e425789c68d030f9426591870c2206ec01c83a322f6109c22680c5108220f49109241075e17042ff918b28ae4324342944704761b243268a530ef1132e01c84550133026452f443d9fd200e484481b327c621d40038eec854b3dbc7f48039016e023c2d78ef51dee10f4265823d0c2258e415287232a7e1b142d386810d0603fc91487e7099e05fc16282bf2a1e418412a9137224642bc0a985c910a25242152c23d070a0e8c1f2917b084e0a9438e82110bfe54fca55876f2315132e7f48039016e0f948c3845514be236c423887d018640dc0559318887b3dbc7f480392112180c1c280bb1082485ca3642a5889a51ba07bc255206d02de7f480f7016e45cc4688cf1008a512484494e3230200dc0108875108a21f421e903722f603c499940b781ee02dc8798fe9054a132c42587169323029c707805724f5212e375884b22f61c6c3849181231217844c84a5181e202724f5c2bf2245264630d80430072) (q (ReplayFast.packedGroup 6 0x14c0ce90c91fd2078c0af8841107a46049218837117e181431493af206e0f9407590cf226d03f606680bd230e03f40999180835f15048b9413384ae42bc3108251219219e491b8aa081fb461c05e80cd009e1c443148fe901fa228c09980cd017a094486480ab009e110c01682de833b033412880bc82673dbc09c841d08cd03ae029825922d20b640ef40c3817a095c06640bd819a013c221918901d6030c3628f6f017a42bc7f48385005a3b0ca514107805a067205ec0bd2302033407580c30d8a08f4027844303f6486c7f4917328fa0e1414a40bd819a03ac06186c51ede184411e9189009e110c1088fe903b6486c1c2802d008e45cc83081af219202f48578053020e21eca514107836e0e5c469881b0766041c4f5918a817b030c07580cd047a184410881db008e418400786c51ede3fa401683850e3a013c221825512a6081473b903706360f940289137017a054c0998840835f030c07580cd047a184410881db002255420afc04f08861efc0d78874818742248c480cd009e110c061815e835f21140f18fe88187033407590892312013c221824f206e092c85780571fd20e1401b80c3108220f442481af22e6117c8bd8471019d06be90b95b682bf3fa486483850cf633d40f140eba312461c33a80cd009e110c0af91810c361bb44cf89332482242c0da82351ede083c02181af219224b470c86db206e029423780ea835f083c0d74235a312013c221899f12762114499924f046a15dc8574235819a013c221824b21923fa4055802d018506d60da918883c700dc90f41b5809e110c4cf8937242e422457c8fe882bf461c8c480cd009e110c07e860b1fd2057c7b79627219202ac0da8e1882bf03347f4804f088600b40af8211035f08dc43440fda30e013c22190891fd200dc07e815f9d7e432207ed089009e03348c38fe9006e110c1279037014e2a5406140cda1e6057c8bd823523021bfc0f181af01fa033402784431fd20a5c86480ab0bc2030214bc611008608ec13481db206e07fc1c4423583c606bc0af917b01fa033410b87c71fd20f9420e872322e5078e844804f0886078c8648fe9006e0314420883d242e49048e785c128ad078e0d7804f08863fa401b80c51082485c9218269206e098c53990ae835f4624027844303c6057c8c481af046a1ccc07e8611019a010c0dd917b21e61bdc742804f1dea3bdc11d8ef103b6168c69a82131a5644dc5a887df11b108d607e80cd009e110cada81e3a19219ec7f49457015606d61d7888c835f42240af917b21e6462437b804f08863fa401b85e101890676761948e82bf03f40af80cd0086013c7f4845f22e600e422181b523121c2433f8139230217d40f190c90156030ca378841107a0f949219241045a171c11a90af1c1e216481b82d501e211f499984d1033a06bc14b4235808601840ff8635013a12a437441e3819a057c0da91890272460407e86110086013c7f4845f22e600e411d826903b640dc0ff887d093e42ba0dac0fd02be03340278fe908be45cc01c90f30886045c86486852b6a08ec8c086f5046a0294a3041178156045a0afc0fd009e3fa422f917302be210490b84e082bf057c8c480fd009e3fa422f91730072110c43e80c3206e02ac1c6415f81fa013c7f4845f22e600e422184e110da21d4927884510fa030c81b8007015643241309481215d03f6879804f0886461c0af91810df617c407e917b1fd2103c8c481b503c5103e2f8899f053224ec00183af908a03021c6c269219106d60da918681fb461c0af91810be243cc37d80fd019a013c221838d23120ebc0f1d0af0c42078c864826928be40da1d7c1ff10d2098c122438da30e013c06680fd02be3fa41c690f323021bec221899f126624ec414924f2482211444c83af215e383c905833d050240dc864835b08810ebe021804f088607fc1d79037014e03021c6c0cd0d8e1b420afc0fd03760334027860b1bc6085c122815f0c5204e43458467073a5144adc85ed0ec229f42a592a905861f020afc0fd019a085c3058043009e3bd477b9189071a1cc42339451083a19ac3378b5d02be29f21c6d18721e61bc406680fd042e182c021804f083e0e348578623075e382c81b43af80ba29421c6c41f00c218bc04e84c10cd504e620f813883c719e49e394f4836b09bc1319037219219e4908949681fb461c8448fe9006e43cc2fe804f088657dc436887510ee490442288292b0621f4ad680fc82df00b4053894f276903360b7840f1ede43cc0278443019a45ec7f4802d018a210441e9243106e49040da81e323020fec9d783b10879078e027840f02de43cc7b780cd1fd200b422180c51082490c41e9241036a0e3486494570b8e0ebc857805303c50ebe38286290cfe09bc10087c723d61ba21c6c16f009e103c8798f6f019a3fa4016844322f603144209243107a49040da8705109208ec1348ef1206e04043e78051014e324459283b10922033a0dacfe91ede4624a5190af104646248bd823b04c240dc080879f08e22c82066c04f0886117c8b98fe900660314420883d108a490c91088372482225c9459181036a42bc02994a323120334864827fa8ae171c0f141b58e363fa422f91730376110c3178201071a17141f284a3075e00ac2e085ff28ae462c864868524fd05be2078f6f21e6013c22191871fd2) (ReplayFast.packedGroup 6 0x5460a884fb06c60154299940286cb3434451936882a3065c0a883470346054449d858d06ca14fc49743659ca22e6214dca53253d05460cb829b03460d9414d8151062a210c74092dd12ee04ac71e484385360d860d18ce117290a6e14d84ff15dd0a6e0a8829b062a04ac1b092dd1c7a25da14dc1a309fe2b420a8c15116f6065c0a881a305360d9661e833f92822f1214dc15103460c5414d833f19020d94421433f82a2068c14d830b15f60d9497d80548537300c5ca8bf706ca1d442c8953b0d220a6c5d34151832e054459c805524c22bfa0a8c1970346214c49884ff067e310c61d878502a22e7219fc33f160124c60d1893109fe2e22498c1a312921634498494992922e6a529c6b708790d1e1a38c7e927724ec6434a05940a2f22528c36114a1210e5dc939e87b7210c724408981120f6a48fc3671d4d1446169810d0599054629f94d5122249649798785122a243c48991ef0c92163426b92710ea247c483493c106721f543d18151088e14441f3891e94a34b745dc8976940b33845cd49538f22154c5f9474f9a9632021c7c8c9178d0c560d3819706290cae2c58589033d0c561958314864f1aa48ee92a91c610c561938aeb03560c5454c84ff071714545b14315862a1afc1c7838b12a50ca63a78afa862b065c0d38327162e0c9c1948315035628145c28c0d183214fc6f79402940b39446708ca493d713fc5be499fa8462bd24b2d0cd224d20be024882e92a713f416282488a6f14dc502495188be09224a7cc811b76032c6eb4291852230624a4d41d18110cfe19f8054928704ec1b292bf249524f657780cb166124ee5f78c0889434b9425082aa8fdf1fbc57b49398cfe1ba2497c5b512222c0cb128c4090bf092412281d910bd1a6600d869892533b743b78ac90f1e50ec3c88c9911a60b3c6a382b51bc6009c6a6480b901644d248dc04300820b4a485d45910a923f63b386bf18ca5474124824503b208bc2f6895715651a4e3aa869291eb29a406748db8ee60b4a46cd195066e4352469c1c103760b32464c7ad263922fe376910891770b44ad082ce8e870cbc0e6876f1d3e50ec3a188a6905f234441748ad855e36ca451c74911f9227e24788ba913b163c5a148998a6a568a35cc30b0d71225e016887c911f1fec73a41b583fe06d2445c32511150a563c78294910f17ac98848778f92246a42ccf0f129105f6894817c90ab33045b944778b1611da428c5e71cdd1556494935c81231554048484d82623b1a1a3cce11a9104de1aa81730b1a14cc8eb91d51e862444489874d241222cc8f791d324be0d241a387db026e391ca4b46358c6a1cca425c967195a25b2415c4fb251e48ba411d1d700a914162c893f6885b0d1c2828137085a3d0a40fd28f1bd620aa3dec54b0f79206e3ba854b27251f963b193208fbf00bc49c47d389ae164440f47619f961d8488b4125a20611347e5409186320504092809102d51b0e36180548f8f23a422b479f9e063c1c22a8e1a810318f43a480808f073dfc79084551f211d8622a91028ea71e4c0a0832505fd0bee3a8859127820bec3ec46c786ae1b1a33ec1490cf91d1e97e8b368c8316443204745a25237cc0d746818d023022391d0df227e1bec89e471d845e537238bd48b04f11c4605894628e1f017c03191fc8d87151c361470b82e61e0c9e246db98462d22369cb030b2236d2363c3630d8d1b468ef93568b5b135c2d646c786c230d2361cf87119249d235cc78726451a863a8819e8d3b0dac59b4687a7ea2e4a340cbed01962e6a33ec36b0da519b61ab866c8cf304c49b1443b8876165a051c78d0146494a336d2df299919062c9819e8c73164498046258b2255f22ffc63915a117f601883fb29621efa2f8c3e50cd9171611d921a87130e242e245e18d46481204cc09916f1172e2ed81f88b9300cc8e642238446088431495788b8f29b493f45c5a2ea3d9c1fb916a8b874c2c3a391dc8b831694b0545bf873e0e849c745a38b4a4d122b8c5a70a8115be7d28fdd09d63f9a08dc11b0c7515060c18175036114b6100841f00865442293c88f0d71138634e85c10d4113462968752899f017c4b244ad80a64eba23ec54b0aa61b2a224c56f12a111062b7934e887b15c49b6440f8b4a1f921d9c2c9061d0ebe305926887130e248b683fb1ec90e36055946e87130fc41f98f68870b0c6c18743438c4217dc32093a728cd0b7e26f88ac82d31f249dd868682c305a40b0852e852f0adc3a342958ec2227211ac60b24c9067630b819c840b13ec9ae4191828606420f8c2af05fd078e1fb938083b71d1415a41b58086149a0d7c95705fd041e0538106818b3a6428b8cf8818304fc5ba8d468007030400180c4833b012c27d83c882bf2dac9ae4133813a02842ab8b748237145c3de40fd831e06c2075ceef1db613ac71d40cda482482a033c1f100cd030e30d8623215102fe1f283c6817b0fdc08d404f819a02f407e870b018608f4308867f0d8603ac8c086c51ede013c2218fe9070a00b412b90af00a604cc22f80bf22f504ce0278443019a02f407e80c3047a1b147b7870b0c2219fc36180eb2302095c0d790ae81d718a41a140c3a11203f405e80cd009e110c0618f6f033a43247f4803703c6210490b91cf036617dc8b99181043a10743e340c3a11202f406680fd0e16013c22180c3215e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4be457641d583aa236a0e9c1d302e214cc2c485b51222496497c92fd1842065458c41d382e2088c2d78619036221a40b882230192162497c85330b6a244492c94cd18620c8c0f38293044603241ab81710a6616242da891124b21fcc36692f9299a30c44ff8a03122647bc3248627185e1b5461480df10c61abc13b8c27184a484c9b48e9706ca121c0888b2b03a60f7c2d392308c4f1f8c3308b2b044e0d3407d93e88c33065430c81710a6616242da891124b2088c06494cd1651186654388688447139c1b78e4c82e305c46948619044605c40d48b28844705c40d48627044605c2313c62702e21c446488b270f4e13ec0d68591069a1c2a3d3c1710c4e4e9464847118aa2166c0d288030352489c3888bbb10d11c4656a8b190b363ccc967816d10b6060c0888b711639189e69181708c33189c0b88c910c324bc4691462782e206a4111c1a515a905c60b88195164905c6616817119c233a20b8c22310d1016e29c84d7060e2a3405192d31e662ebc02d8627022604540b8882529191ace1a6867884472c940ca81a1034e30b45da80c904462cac359956f1a4d1ace5928223165613ec0d68591034e03240d08bb5032a30b40b98b03274a0d343d386a786ba164426b8173278a4e941a683db25ee22d4207c7110691088e0d380c903422ed40ca8c2d14b629741118d1b1282349cb1493b31a49088e3b38195185a0c5ca8c8a5b14ba226469380cb1a2212a420784370d661a9c0f783dd090211fc9b380f303a6088a44cc1a1176a065461681a701920c5c52d8a5d09f658a435781ad1a4a341c1ae8e4929fa2c0c435850b11ba25f43f986cd10c6079c1498d112ad2126444c83a50c7a1bd473e90fa911f53ac42d8cea90870d8cb0392dc900f1bdc97b480586564be2400c58d069a24623fdc1752ab118660cc81ad034a06a40d58aed15aa03242f0d3d30e9256620d6c5e1035a34722f0c5e117ce30aa2f0c5e119ce2f0454d8bb28bc32a6c0c28e5709fe34845d992f926be2f0c581832b165625ec48887f30d9a17843fb8d1f0c322f84b078d048bc32ecc29f8b03122216e424492f90656161c27f8d2114b2295c3b7831b267e42b46d885e08a0f09f428385668fdf4f3c88c91c50dfe46f23b8c1f305fd1a4e3499105221e1bbc88846938d261be437991148d2722fc8834567a8361bdc37e91c08a0f1bd437f91b8888f03fc2dd92768727311c27f8d6487171dc49b9436989824ada1b3c58d10961f521a3c48f113e1b544a28700867f004c013810d035d0c5606f93708163069c058428b873a4a640154253895e52920a5c14b16a6094c5bc41f78ca62fd20a8cd41253d02c6058831502a21fec1458d3d07260da44c0833f09f607dc15cc9c3134e265c15c805483ef02c40a8876f0ff634f419f889b0f9252fc18a85a703ee548ca1c823b0d7636c4469888f13722604145839305564cfc31684d327ba3e2c715433fa97e1aec18a876f11a6223c4dc87fb0b32201c0fb85df00560734338866a85730cac15c41d7966a338457d41978af615d49f2930a82a302c418a81511002065c0eb42aba61650520ebc1d716f6075c57f8315016205441b392ad034625c457381310a7e2dfc97c8b030716162442d891100aa2f842dc8b570912380a0ebc1a303ae14f427f831502a20d9c956828b016225c44db8afd0f0a0cfc57a899f1222245492c889f121e2bac9798af71cb21b34155433fa55a23f20ebcae312822bea0a8c19703ae054457742ab839a480caad8e9f0a22516438e81e904f507de644943a83af05440eb819715fd075e0eb831514a1075e0d1844702a3068c0a88ce10356061419f834682a313fc59c81a309fe2f0457340b18356075c05881f702a2065c18a8367100a2bfa0ebc0b1032e2bec0a885070162065c18a828b06ce0aac4db9519255a1e4c0eb8339045e091411f81d928aa242c57e87ef15e90ce695683388557141c058828b18ca054418a8367032e26dc1558aea8a0f07dc0cb8aff0163210c0588b7c886b1994a8a41d783ae480c11f82490ee608c436042aba55a079c78e82af299502c642181f702a20c545bd89bf1386247c098817306c60d9c4028b7916064d5c3688c8d12ce21ac5b4850712fa1fcc36680b116be164c34a85670faa10bc3a4950f24065464a2c40b19086247c0fb8b7b062a05441b3880516f20d8c9ab886b12fa1fcc3678865116a04c464687890f161b44581896702e627044de82d5088613ec02a85910fa61a4c2e78923114210d400580b10556552248fc84303462b8a421c1f71ca22e0c405d2f90b12189627d80548673019cb0841f783ee2df40fb819709fe2c020fbc19703ee0ca40fb8151062a0dbc29e858d09fe535448991ef0c4a0ce4095955314da1d243ea869529fe05440cb89b7123e2baa19cc6250a7a5354489805506722c8a312c1f709fe065c57a4447832e2b4219cd1ef088e0ce431242a1822204ac835805483ef054418a880b05421adc4ee845b049209141b38c65045e5464a8e81d900ce07dc4ab87950601202e3cd8151062a202a0a8c1ab032e054459d8151166a05442c692f915dd0d8608a8113001905460cb836102a2210a451c177140d210e3c694fd15f50d860cb836102a3065c42181511601210e0a88197108614fc2c696249087068c5684151978205440c281a31409) (ReplayFast.packedGroup 6 0x1e9c011839d1dfa00744f481b0803b3a0c00bc1170f4e03740c6802b0bc6177c2eb86c1002e0074333812314de2a0c5388a7f093218fc34a91b10136470a091c017003a045c06e8023073a3bf42d089e9032a0c5427f89db14261d2c515409b8966205200ec023031a094c015401780460e7477e802313d2045c3d38023031a2054a648023031a0e7400b85df0bae00742a4809b0296199c26991b72346048c7c44117804616741ce802b25321e9c52589e9036205d42d58cfa81bb06340588acf00460e74a6489e90a622b0c2c68a3f0e921e9c54094d5122647bc93940b180460e743bd8a3e804702c401181a90b7e045c4e940b18056008c05881a9034a005c00e859b0ce2026c2eb85df01ba063433385e70b7e1dfc1ce91c71f2646bc091c3f7135d02c6058836f0b7e063406e880c822f063450d89cc816316fc05887a7150502c63d380b1031a27d454040dd8bd6008a058c0b101ba1e9c53840dd8ee6008a058c4430162045c3d380dc822f175c2df85e30d82008c01583a10956479c742825d0ff503760c68a8114ee29bc0918a7e8163008c0c6802b09623a1436680dd016220245408a7714de4bcc47d854c8163037401580230962110c2f3818d0bae16fc3bf839d0bc646bc8df844b23961b240588b7681bb130c011c5bf031a00ac1d087a701ba045c0118a83150229dc53887510d3e29bca6d85bf0f4e008c541818d150229dc3a8811714e2179c2eb877f0bc61b0440a92b914fd008e06e80230512221c146828b0cee118a145c02b073e2484145428d81ba045c0118289110e11d401586e51d0a1224385891323de1abc14687d488eb06345548677142d0a360c685bf0f4e179c2eb877f101e0e748d7845520090a26011811701ba1abc0c685bf0f4e179c2eb877f073a178c360881505122b1c55c8475154e14f433b91af2396112c2d98a2b122a064c4878a5513e10a260c687a70b7e20542eb81170bc61b0401185e70efe00ac1d08289051a446c8e586fb0d2a471c4d994d12ad90a360c687a70b7e20542eb81170bc61b0401184a70d2a0a32253c18d0d422aa2146c34d230d0a260648289051a2672013c2890191008e2df81170046175c2f186c10b7e03244e995c91489008e2df8117155606345678017004e008c00e888724aa535a231c751143d045e25394350d22110c015839d002e0e8494c85a50f76253424481170516179c0c685d70b7e1dfc2ef86670f4e20548e380dd0d5e14f42d9891323de118c53f8acd27a22ae2231c63f135d045e24485d70bbe063433387a70b7e205406e86af073a11d4145853d0c4e118c8c091a91ffa00e42d985b1122e251c53a86cd022e330486b8265232e0dcc4fa8a828d5f16fc2c4858d15790a2e0c689cc81bb16fc55b8ac513860634561802b07420a2c18a8aa501ba4a8c7368a9102462b02313c5bf0c7e118a23ac5bf031a11d456345eb805612c431345bf8b7e1abc3d3818d0bd62a043c294fd034a277a2f5c5bf0d5e17ac0c689cd2a2e25ec6f59285149d16fe2f585bf132d1abe3d385bf031a1abc5168a0b143e4ca451146af8d5e16fc40283148d5f1abc06445eb8f4e0a2c2df818d0352068418a8853065616d44889259031a2c0c51694cd141516fe0ca8185031a273402a85bf25ba25ec94791d7130516fe1ab89b713590c560c68aad15850ae614680c8831b1e9c15c818d0056005c1d080270bd60e7c0ca81a129a20c5424385bf0d9a122444c8985117e29ec97c8a0a917f0ae444c8985117e27b44ed89a113c122fe15c88bf2536288a45fd1d112224964a5748998f4e063414582b914e22a944f18899142d0ae672f818d85720634015886913850ae60c682b90f4e26b444c8887132d22864dc80c8913314fc1ae8bc312f61fcc3668e851982122406392070b710ae615c898e90d3166c524418d857206344c746af8d7e50d20c6c6af03321e9c4d686af132e06346709621134d063601586af138e0d74098818d094a26cc2e989d2831b16fc74280c70d9a394c0c6482587e23dd2357c6af138618943d389ad23ae24449049285132e593498989a68f7700ac1ce83a10b4a4f6a357c0c9073a152c2a989c7138601544d7849d104a26cc357942f0d3e0e940888749234626743dd955a904b154c4d789c70f4e26b415c89c317c2245442e8017003a026c06485a50a8204445b889a72b2e26723fdc26904891f8e07481b08f4f02c406442b98326068c0d280c905720484198839d1dfa00ac2d58ec9004e4a7c0b68a07039a290c51e89fb147229041aa91d4848b0914064477380560e741d08d4e8e230cc4090876f059d0ae601585ab073a3bf476482b88e170cac2db46af936601544e19369135d129e01584a70c4f1b947424247848e0322248c3232c010a4e3b98d0f05a5074e1a6804e835b4aec8eb417199de0d741bd40c98192074c0d6817109f60a4c27f8b2885270a4c57680c98526074c0b88627140227f40d380c90d5e12444308b2a89230a4c31381d3035a13ec61881a7019205c42d7960919fa204c6128bb1265a162c2488c272bc630a2357c2930c4e06845c3462782e2189c7288b2a8c4f189c0e981ad02e216bc64a81a709fe4be42c5877b2c123454409957f191d189e0e9812b0359186608f83148527074c3fd81ac844714f49e141d383a6064c0d081710b12)) (q (ReplayFast.packedGroup 6 0x6ec21d8a1b023a0b0c16482bd0092165c21c857f03324b140d58a6308860a3c1228a2d03c3078438684c3264227cc1b686c71f9e3d748a094f7227e450c01685f9053128b6531945100c226e413382f913e61b1c8514a2b8d6e0a3c1244a2384ce1cba50fd1e90d324f620e7c1cf0491286e093811d0051285ea8c83328ccf0cc43334a13823a049c01549df8c22277a505c59508cd281e029887129451c2e314870a940b1e4c08b4a0380ae4b02500ca010dee1bf48e44a01a3761bc48de49ff86464bba04fc3e5013d27f684883f71e7d27ee02a8b3d074a2cfa4fac3f10bea0b9a4f8c3df051527b607a81b092d32d1424a8b4091fb164c47e896712d127a63fb8bba848309040cf485f8f1a53ca349c53f23e9043e08780288acf144c271885e8a0f1a4c28386fb0acd0b7e2f582de93c74cdc5d690a3205a517c86f49e184ce06424efc60b0e5d277631d825293b717d41fb920e834f08bc05c41a393b624a45cb8ce116062cdc48881a3034e475cb10840e93b724a45cb87a717a6301c0b98f5b11b5274e09385709253065457248bf92ee22a445f47118b2a4b520d3cc0509fe236a0d1c8db034e068c5fc8711032631da388ce511b9d068e2d08711034654143a48c3f0326221c2c6941310962c8c3ec834d1af9221e6ec84ff19091c4627d8c0515ca065427f8b96834f03045fc87110b5e2b940d3838e8e23257c207438fac1213ec40940c1834603040a8c5af11b503060a888130182070438840c182a2204c2ab85a7070e1c44090876f0662202416989ad03b20e3c970878f01820a323c7c78f0f220e8414487ea871f1dbc09085570b4e0504a9e9393071e15f40c14151834a24a42078151110e36f42c592f90326320a443c19309fe221a0a8c12102a124a609092f5066224a2193c7f9064d0326aba80c890132024064474b8e96032238ec71d019105460a880c8876f0edc064436986d2032221ac435019120be41780c8939b3544064429b853603224e3d51d019125464a880c8917722ec06447438e8603221afc35f019110ee21d80c88b87170c06449c39c2a03224ded353019126e695780c8936f4c7c06449b3a636032232ec65d0191195e32b80c8935f3a4406449ada64e03224d3d61b0191165e2cb80c893433194064499fabaa03224ced5dd0191265e67680c8931f556c06445e38bc603224c2ca650191260eae480c893034b6406445998b3203222a6c54d019125c69e480c892af5734064494d99c603224a4d307019124eeaa780c89263565c064492faa2a032242ac855019111d623a80c89243432c064491fa016032248cd3ed01911afe90180c885130a2406446ab8d560322354c6a9019108f611e80c8839f073c064423b8476032211bc237019108e611c80c8846308c4064422f845e0322119c233019107360e680c88d4b1a94064429f853e0322147c28f01911ade35b80c88493092406446bd8d7a032235dc6bb019107460e880c88d631ac406441d983b2032211fc23f01910a7614e80c88b3f4c9406443eb87d603222cac6bf01910eeeac980c8864f1b742ca8547192a1db4a29859f12324a0c27e80490f96117c9c4832707750aae15580c8923350fc3bb929092171db4a29943f161d236e3d3840f11b606a446f48fda4b24dba47dc1c10376048419882ca91bf237c0d28ae491bf2d1c46f8b8109f60154353819915f9237e0cc8afd19c2588459b48db91b62dfc2078199034a2bf44a08ae491b706a420746c98d920322461d2f10bc2015244dd5fd0ede0e8444d440f8f4e103a3e9c12d2459103e6bb88c317fe236c63e835d250a05cc432886b116a25f4a668dd309f6371c46f8dd5274a0d343e9840f25ed237e4618bff1aee236c63e928510d625f43a38d7711b631f44618bff250a21ac4be94cd1ba61dbc27d8dc710ca1924064831b19b222bcaad8d9d022245545bc96031b6d236e0ca8b78918706845bc48bf86b650022b9c573019122663d38c4e910f068457e45658aca032242fc45b108717ac3e1480982421dbc2b247ed8522201460e47bb8c5e37723d0cdcd2676320a3bcd1330f4245f23b9c5a70fd5033692780cc8e97073418b82ca8e8b05cc421470b8d16094a0cbc79308c60c0200bc017032d0aae00b82aa876f005c1db4339802e0ce2193c017064d1b2600b885e8d6b005ca2c46af802e4dea350c0170e89170e00b85c282d3005c0b445c7802e171a338c0172609168e00b85a280cf005c03341af802e06ba0c8c0170321199e00b93508cbb005c9a04657802e496a0bec01702f9189e00b8e228bdb005c59945eb802e4aa22f3c0171751173600b85cc8bc7005c46145df802e4c0a2ebc017281916fe00b8d348b67005c3bc4143802e050a2d8c0172979167600b96288b33005ca65454d802e4af2261c0170cad129e00b8c9688eb005caaa4463802e255a22dc0170cb90e8600b930a873f005c3f6439d802e49fa18ac0171e5504b600b812c851b005c918428b802e47ca144c01723b9094e00b85ec8053005c014424198ea032c6e4418d87ca19aa091c63705fd045e2ab87c28133026446f8117092a2d7a08bc8df16b5037635a80c88167116c06440b18482032204dd09521321f8484d402b802e06fc0594023802e13f4afe85990aa2587200ec53f02620d64183855f02b9005e0588017110e) (q (ReplayFast.packedGroup 6 0x734164804707ca06ec28e851303863b9c44d822b0a3e148417f8dff0afa15e427283f904d602e4350890a8387147c3d381bb09be144c1bb833b1d6e3acc0e187c31c21070e28f852105fe37fc1fc8eb504d619ec49e40f1838603c400a41c3871a07640e687a709d20af4161804704763b9c7508ecb1d660ddc0e182031ccd070e27184e5123d03c61c681cd09d20af416482c3008e06ec28e851f0a42144c1158245108623f47008ec1015600e407883f91efa3b340e18e2881e314742898429084603c4030943291fb06ec274804705860b2415e81cd071a210c115824503b20f9428e851311fa226c0dd84e307f218bc7be8e3704a619cc4858377067624f6a398e2692173b6c7028de51dd638b401c80ab1c32392c9c048fd89d20af41c688c39d1e0cec744489b8852108c07881210369210e3d3851f0a26210c3e187fd10bf3aec19d8eac908708ac12283f9043608ac13b87e98242059210dc843043638147308de50fd23baa421ce011cba378476687e98156339210dc33b1d12377c72d8eb506ee086a1c6c4e9057a0f9411b823d002a0e34773833b1d650e363f48edb071a38123f4c7e906763ac23fec12113e51fa61c6833b1bf91f2e31d8dda8f831ea422a8f010fa23b6a3d4ce050fa2385a1c6c5fb08aa0e32078c57d0af2139404280f1017200a225cc7a9096e12e425d81bb0afa15e4271851d0a3e14842b585130f4e11ac2ca8657253e073409082c305920af43e584290f8606d43e047cb8a3e148431786510f830bfc40a89f31da51ea62bc856b08c91dae5fb8b9309fe2fea3afc06114351ab61778e208a2f1e5c356863a879704ac2a041f583ea18ea085c4e502160f2a258cd1916210f7e1ef80e709011186290851d09ca11821f6c5170a3601ba0f0c7290e36092208dc3ed0962192c37181e102350fb63af876b07da38bc9c64791891a4cba258c7e7096213f2313c53f2576273a2a6c5a70fee037427e87e90ed61d7c3e586270a991c7618392d0820b162c082470b8a764bb22b3c8d30acd0e3e4af838e82371e4408d4687860e217a0cbd2ad032d18d6469884280471fe4011433f803e0cfa2f0c65313fd177e01989da86d30a8c1b445c3837e1c2a0eac32f03a9038e071871c8383070439f82528b5b0a2c2c245978ede1fdc27e8e7111a6226a2b1c6bb0b85130e3d389c280cf06f4033417d829205f20dcc3732219016e29c8687060e250c1cc81b900b512c63e485de87db177c1f4c3a10fd1028e25880a30bc2166c91381a9033204742d784c307d22d945808b59019604c42a18b8310d230cc5b78b3b079e4e142b18f3287d31784258859b244e06a40cc811d0b5e0fa45798b4d01963c345ab43e98bc206a41f4960900a90fa62cb85e1014612c4261859b244e06a408e85ad07d22504a0743e98bc206a405184b10986165c26b859b244e047427395670b5a0fa40cc85af22e60fb4186893d062e45321f6cb39062e45341bb895a87d304c42a185e1060e4e7c9c2890f10ba0f3c0ae83e907de0fb43d492cb234516b62f0859b244e047427395670b2e028c25884c3035206641b785af15ea2bfc1d2830d229a0c5c49e835b06da46422cbcf0d0961130e2cd9227035206640d2811d0b5e2ba42ff8adb15a221a42a889e912162b7c56b8055079e1e3409d85ad273d12c625881a903322baa258c1a9014604742d78b17161626640658b150aa20e7a051c4c30b3612c42f081a9244e1e6c31a855110d206640d2859715a22bdc2a183cf0146020457740a38146135c31245978986166c25885e10352489c3cd86350aa221a40d2859715be0f3c0408ad71e66158c27d93870a6a01522cbc4b10352165a040c79309f60c6c02a87c101021f122cbc6eb0b2d130e2cd84b10bc206a4913879b0c6a15444348199034a047457a8add16b6150c1e784c316621a1e79985630145130e5dd8b0a8963178426186dd0962166c08e87fd06ba1a1c0d493d302561d240c1816d16c623f45b644c38ffa06a40cc81a5023a1bac2d784c30bfd1ff60d486810d0f1f3c0d48199034a04742d785ff118625c457a468183322bfa2f0c19903521a1c08e88030ffa17840d283570d022c0c9e2817312ce22d44dc834d274a50641a489e384fa1a44115824493731ff44018b828d0f047440187fd0bc206941ab8aff0d0316bc065878512e21a042c9834d299e1a1c7c049718b5e032c186964716011a9e2f1828f0d9117860d28199023a17840cf87fd10061a9c6348c6b171e0c341ab92fa8d4f04742f0819f0ffa200c2d786a712e22504340497186ba0d348fd46a7823a200c0d48b628bc3200c08e81a916c606940cc87fd100604742d786a718d6178434046a7834a066408e86a7171e255e18696468d4f06940d48199100604742d785e10bfd18d60cc81a516ae2bcc3758adb0b2f13ec261c6a700a912f60e68248823b069408e81cd145511860378028887726143658956823b12f408e854f0a8e28ac36582998d6e119a0f0c62f0c69047614c81dd097a0a6c35b8467145604ac16182bd087625c40cc81a90356298c375828f048a0474a28947b1372099c17c89f30d8e44f486f902d13c6118208ec4bd0d6e119c515829b02561b2c08e82c3059206ec0248597087215fc21d8199258a06ac531844303c10a6625e86b708ce28ac14d812b0d96) (ReplayFast.packedGroup 6 0xbec36140f181c203c459d8b392ade066457740f1833203c4580834d06de0d5c051880d22d103c607080f1069a2e0c8f2807112622c5a078c0f12ad62e0a078d28510ca22d40b983552ade0d2411589b71629038607087a715b103860708ae903862b8c05181a307562b5c1a28ad106ba0e641a6817301e21a4496a8adf0f9a25d445a8349045626dc56940f181c22ba41a6839903862b8c051836f08d2015427d94c7101a03c2234c0e115d20d340e18ae30146068c1d58ad7068a1b4c56843ab81c22ba41a681c315c62b4c9298975116a0d6c0cc89b715a208ac0b983488733038457481c315c6066456880a303462b7458189671d2d0396095929e81c3262c3d38ad908d22b5c1ab83ab02ea0e641a2934301d2068c06380e101ca2b7c2a68ae7284e36ac2c5858915b6286c56e888500a90eae3d383ab08d22b5c57184792c422b9a23cc79b0bfe2b4c2ca8473804e12f2234c469073211ca234c47915ce1e9c56c835b284e162c2c4846915b911e623c8ae325fa25ec94784fb104511e60cc847399c22b421a2c345073306645714391871e01521a2c1c315d205d44c580e92686039456f80c701c212544dd847900aa24442d8930f15cd070e0e18391068a163497c8aef06b6500c59185330c4a2bfa1a2c39909f60154192835710960d144c386be868b0e64090835709f601548eb891124b21fcc36681411a8e155c1928793052654641b78387248e212c23982a9055e13641a2929f0afa133c1454345a3ae244492c87f30d9a22cc2998b9d0a16144c1a6926b068a09f4adf451391de031c35a8d5315ee240c57a44d98b1a01841458029030655fc2b5856d0c6e094c119868f096f1a441a687da88e704840a08d472a320c943c9888b0ea61a8412f826b02f244c40c1439986ae2c8c2c692f915fd0e460e185af06de06c20e1c1c303262b5c1ad9403164614cc3128ae68387070c1c6819315cd0e362c68bb083871e4c2c681c3032626241a683570c3a13ec18d920d10960df402a874d0eaa04bc29991d7173a244448a850b0f16496447087f30cea1bc44838923125224ac49b885907222b6c143c70b0d35086e3b788d30b7d070e0e1821b050e202c4e54287843613fc0e1421b84360e344c6421b8f4e26ac10d89d1069a0d5c4ca8ee30fea26944e58a871335086e3d389ab050e26d40e1897f09b20e641c6898d0a7e11cc4e583571562269410d859d1389086e24a821a88e71e9c4d581c31762162c2c489b108d3253402a438d83262652143c995050e064c4c64287838614fc26c839901d22ac44d24203839a0d920e1c9c10386270410189cb12fe0a1c4e887f90b7e266a143c7a7138226ac0d2898d06ba080c4e584d907360f6c2c8862484370e641cd86d520c611ca101c9c1040606944c64203938225040e1c199132903c68c3845f0db900561c680f10096137c9ae81bb0a3e148428981cd0f4e070c2e280150436107410182c9057a1f0c143885f05fe1ff2143c57d09ca018401487e90dc1086e0e680f10386171400a84df26ba06ec271865708be15542be851d0a2610ac1fc862f253e0af410d41c381e21e9c0e187cf09be4d7430b85790a3e15ac289856908d2273425b820305921f0c40a82870bf6013a101c0f109be080a2aac0f10096137c9ae8617037615f4272851d0a2615542bd82370ad2105c3b8825704aa376c3708d908ee315f43b8825d0dc211823b8c51d0a3e1f2a143c4e309be1dfc14345fb8fa23c1a0e1c1c301e2137c164820283870e340e1457b89be4d742bc851d0ad6144c2aa8468871b03c426f935d0afa0b0c94f41c381e2070c26f82bd04074d742be929e8387080c11d801510be080c0e1827d071a15ec3d381cd0a3e144c3e189f302420b3a2bdc23b002a137c078935d0376138c32b945107f218bc10d438d89be03c49ae82030376138c32b851f0a421dc2101c38d040512e612f82448407137c078935d0af60fac3d384df01e24d742bc851f0ad6144c2b48469139a1f0c25b8202871b137c078935d0af60fac3d381c30af2147c2b585130ad258fc23489cd0f8612dc40a804f06ee2d2a0e1c0f1038612e47478e891d4208ec1c644b989be14742898555046e3b9c759838d867600520e1c4df01e24d742bd85790a3e15ac28986910fd6070c74587a7046e15a44e689b30f86080e40a8ed2838715ac2be8183039a1e9c2b5869101e2012c26f935d0af2147c28981c3046e15a4b1f89b30f8604843fe817d0361070e3d3857b0ad61fac26f80f126ba15e428f85131d5215a423489cd0f8612dc40a40f1897213a416481cd071a070c07882031d2a3a9466484551bf1080e42181c301e207343d384e9059212e410187c11955080e42183e509d20b0c164838d038603c4101869106ee0dd476d8ed70bf609143e087a928de029c1328e2c90870f9427482c3039a070c07882030f4e0f9465a83771db6132c70242039d82132c70041c389d20af416482c30af615ac3f5823b002a217c2bd84e9057a0b242b587eb0376138c14481cd0586070c28f852105fe1e9c10186510ff9080e3d3851f0a261f0c3fe41c38af613a4164856b0fd608ec0dd84e30512011c28e85130c5e226a078c4e9057a0b0c28f852101e237fc17f81c304be00520e1c4e905860af41c688c310be13a415e822b0a3e148416180f105fe)))) (q (q (ReplayFast.packedGroup 6 0x98c1224243863a42ac1218f6b054645bca24828f22fa43bc31086eb1c161d3a151d0ab054645f41218f6b0e9e17d431082431ed61bac7078883121a190c1f880fb22ed0a8e3a990ab054643bc7f191770dd6113401c91870e1a460c1e3d4610506001cad4889484870c741e3824307ca13d48b788d10e4e45f41fd9177230e1d9639582488e4f0c7446891870e4e092227ac6eb0bbe0fcc8be875322ed0f1e0168fe28487014c375807b107624341e3917d0486483c27a90870be6461416282bf26611d563939186878f281c1e347538e4a461a3a7c0ed20691c8610a81fd22fa42ac1af84ac8e1709bc81a43c7a3061c348c3435f87ca0fdc1e3916e863b26141af831d0e1645f407294508e170a8c877824509821bac31e872f04d240d4a2f86da863b0a8c87782450982461c7b5831d2bd21bac3868261230642ac377cd1729451bb613090aa8db7098c85546d389ee01522aac3771ea1147e28f855488f311e4585416b90061fdc3a787f702d64ff4415897a82d71fdc99d84fb19c2351209fc13f099e05aa198c331022d1b0e14790ee8d6b417c8c2803d22dd0a7e6b78d311aea2f3c3908c4a84530a7c114427f80a609fa350c0ab2889149e293892c8d371a6c8e291c30de2444a34dd409222e1bb437d9118874317742ea83a107d50b3618d839d055e0b322f2d0eb1b5e43c22ecc5d90bca1b04058468f8a324de233cc4c5097e0f1a335c5d50bba19aa333d1ab0df646a231bc6371ee646341fb91928c6f18dc7b883fb231d18de1f988248c4b2e846078caf178232722ffc7650eee094a2fdd0ef22fa1bd48c145c5a04e408427590068b3b475c5be43cd879a35ea017c02f241d15ee13081008ad73f4c2268de7229115a629f8d368aab147427189dc894b129427045218656509a289c325140913d602988712c6913ce27986f90de64272279d0950dda425a252d2330005128ea088beb09fe2e3a09ec13d2bc911ae33295d6806700bc0198fa687ff00b403b43cf84021eea1d5c7270f724f2a1cac5a508d50bb6176836c868f1a541a343939402445c88c86ef22190e4623183028717001c9f1436f8c02180c8d340b1837606fc058432783fe3882150c32f131d047608e805509f62d242b482a0823b02045a285330b1215ec040811d05420e4c0d8411d81022d142c48554810326a41ff808110d204741938b4a823b13cc1c5805507fe02044348b47023a2cfc34a859303322bc40d2836f0e924fbc3ea438b89f60ffa040cb410c4a154408e8b3f0b36135c1c583950332200c0d28af1244e038459e8539079e4e1c0408b2c87170694290411d935204741c58b41072a0c9c1c8438b823a12940d280e105421a240cc83ab15e2144c596941f262a21948f78625169616441c587d50e920dba1d5c19902e62bc21cac4a3168e1b542378b4b168a25a42c685b713de24440639259072a4cf45968351075629ac57844a3968e06640d284a315e113ce0cc856a89471b4407043ab969639445a2438b8d22169421b92d5265611ac5a28489094616dc59e89110a765894596838b16062bc21c5c3ab16921e4c408817502920e4c94f805509e613d426f93b91c0e0e2c3de456b965a144e6708af087ff06941504393935254641c983ff063626a435f876302920dac55986a687ff05d45a381990326144a1b7c36f1696164426b82a1063603844d48af107fe4be45a2859d100654645a3935707b61b44435842f168225f43f986bf0d9a038c1e5c6b52a6200a21b7c2a10ad61892150c2a10b8a0a841c8836f07950a8615080e11692250457842a1969203840cc8175168a0eac150880f0bf6555c02a45fb96962d242a294d5122a243c488925925e61b3448991ef0b1a1e143a887d50f461a4431e828f0e590e465a485690ad60e42193c327034a17162b580548b3b154496343cb8b4e0f2a2b5c52116921e14070856b29fa2bc22bdd625165915ae0cc8b4501c214e42c48b4513525894596951913a60e4a2b4c193034a2bc427f8b448aab2d1497c819315e11486290819915e23384b108b2c8a4306c40ba8521168e144e5a285890362038429c9625165a144c9a14521968a16240708539135258942ce8b2c8a27031c4dd87e316810eae1d5851316890eae1508b4707562cfc2d2854085432d2c1508b448a27064c27f8af089b31d9c14443ab9696164c34a879b075606640ba8b45020a244c8f787d50ea2556402a44799612125c5884469863639021e6c4ff18a50eae578925516910e6635a93d8872705d42f3436f833204742d780a30db50d2e1c98d62849f093c12343458aae199a18fc251048d0bee07083071609049e070813502622bba078c0f105f61e4c07081990b5e0c7c580928506aa05cc05193c510d6236c45a897d0f9a0c6c5b780e30672049c0aa82cb05520d2c11589b7162d0c7e17d80f103320c7c1ab834d22d21e4c5758323079a24c449781cd086a1ec495882d2863f0384078834d02e60d542d7916926c219e4401880711b50bee07080f103320dbc1ab82e9069a0bec57780a302e64c3446f880726c10bee1a6830722560c7c1978aea85d32cec6708b0081e30384078830705f60ba44678b8285d3038407882fb250a219c4548173060e04d41a982d506de1e1c6ac82e902220aa496d874911750bee18381990b362c0457f834d0f0e) (q (ReplayFast.packedGroup 6 0x6744a68814816f1c543898249053210f407286ca811f00dcac2800280fb000418f918280ef06940d14001811e000405b90aa800301dc05e8f6b0086023c7f1807d22ee00140008237041e431caa080cd107a000c14781a5088612c2000cfe300fa45dc87786f7050622544499243103252040008007017502f67f1807d22ee01dc01680bd2156030c87786f7140e0f1c1f283f3088623448b740c380ee08dc07990c6817b023c05bc0b704aa43ba05bc08f04fa02f2047cfe300fa45dc03b86cd000a40d40538471140642ac0478f6b00a25484863823721de1bdc1418e8d14c1023e0dd804303fe033a03ec08f1ed63f8c016807d048a43bc05b91330f4e00140618b0706ea459c12f8265215640d4a5195ab10f9030e3d38005023a02dc89987a7011e3dac03e90ef091201dc366837529da459c06185fb040242aca51805310f6220440c88391fc6001444b83ff206a053c07e40c380fa43bc05b913306ea459c24494ed230e1e9c0478f6b00ee00140618725040242aca518053110220e47f183ff029e0c1c34e81b0818701f487780b722660dd48b3808f0972089a05ec261048902de0478f6b00fa01dc36680b7042a07f42fd90ab2946493c44884a0816f1224a7680050f4e2c1c1828489162202dc070853f0b7224744668826816f00143d38b07060a064c0b88aea811f01f412280771fc6023c8558623016e030c81a948d014e21ec40c80bc8187001402e80d0811f01dc021807d21de1b3400281ff2a2214b41f2841722fa17ec8b785f5011d02de7f180b710f620640619035014e02f2061c07d00ee02dc927889121de44cc02186cd000a0174132916706ea0a042fd82171f7d02de3119133293a523c8b38265206901f603b823700ee431c05b820d041e08440fd91331ed645f485580c300a6528c440888310722434081810922de17d41fb864500fa1de4121905e821301dc0258617248a0d7c03e812b20bd040e03b90c7016e083c7b581fb2156084410684431fc6040c12c81072069040ea51887f116244cc03b916721820b6415f82bd230a417c3bc8153062502de33d8fe3015608b4444888d248621140818f6b021249243d38005230e040c7b5867b00ee3f8c055822d111220b42dd872b28ca49dc05b916f07ca45f42fa861b0c8a1e6c4094109800a000401a80392902417c8b790ab082e1ffa05ec0bd00ed040e33d8fe3015608b4446884501e642ac12a8897206903ce67280ab1fc502f605d80030072110ca32916e814324b44468845112d01de03b824f049101de81a90871fc60924123807701e602847b5872900a200dc0538005049642ac501948f08de220441c807b07ca13342218106814309240798729048e001420f821d0496028434c95610cd642ac0a7879b00ae188c1268a9d22ce0ad488f82e303ca21fc45880bd062644ca079c2470492092c843917d0bee3f8c01b8ebd2155033e50f8b0c817b0eac8c34077a06a3f8c0539177206a4b3412590aa800b0ae41248077215603cc81a805721de00148c1948f10f6220440c8839109e02f437b917701f63dac8bb80f3206a040c7f180a7005a4ed4a7680cf07ca11bc92484c8817b03cc81a80052306188c70590ee80ef03cc81a90ef02063f8c05381df021201dc65d850d22fa02f47b581a11d4502f601683f722de2344221946080ef077c122825f22ce03cc81a90ef000a460c0818ee503fa08040ff81e7226645f47b58101166e02f424482dd05b601dc8b783fd07de012c30b8679120257ac207410983be050c1008108828703cc002957707ca3f8c81a918302063334238917701f6050a0efcfe301e640d487780052306040c37b85fb22ee080428683e5083e050e1d88f6a82130f9400285fb22fa43bc081809503fa079c7b59133166e01de03b830906164fc41424077924e191c1839064800b001415190aa800b03cc81a8057049209140028833249e077c133916705c60b6488f82b7226500161568109048a09247f180fb1ed600b4877862901e640d402b8103270201dc1f283af042a44cc0a9905f063a0012084c2ad0c5202c407981031dce3ba40808249048a010c10c82170c161a2c1f28093010a1044210841d046a170c3cd85eb073a1cdc29786b5045e050c2318108800b182c079903500ae040c16482bd230a447c16b81df10f621fc440923d116220e4a938311000a1e6ca20938089430a0c87742ada2fa0ab47b590ef01e640d4707924f112203ec9c19176863b0dd41339166855b03cc81a8e0f110220e443d88191fc6092401680a7276a41641f2916f24922342121c2c9230903ce07a80ed1ed63f8c01680f3048a45dc121916f07e60ab2121c0ed1ed63f8c01680f3048a090c1f2831d2306281c376431d81e61fea121c0f3048a090c0798245049223442218fe301da3dac8bb90ef0dda1bdc01683c6855b098413490ab140e460a121c2692305040e361827d055a040c2508242855b0ab48b781031ed61d4c8c3917d0e561c4c8779183017a03d481a42ad8206090c18e82ad22fa1d54250c57b04890c7618e84c7230e23443b242ad8c7a090c156903504de2572156c103018e4a4a081c28f01f613d412181bd063a45dc397862f289238dc8b782d51fc60924122844d0072010c4ef825f04c208c41298855055a40d439b81030942447a27ac2430547) (ReplayFast.packedGroup 6 0x1de0518076839f073c10d81a9034a2b6a10dc2430452086c5f1424d84862e3462f81a50451073e121824d18be073c114424d928209340d48b56849f4154498424d8f4e090c1ae86eb019208a49af933b1b4e0e3c6cc42438f4e090c0ca8b3c84871e9c622824d09f61e9c12180c926763552126c7a70486032427f8d5a84974d5c1b18e5284871e9c0d48b3c846b1dbc19780228467165447b422984520684064823309fe2bca119c193045353344bd928f019256c45d891d70b1608a45f28bdd129a2f62114c0c91762162ca66897b251e475cad88deb12ee243c3c2879b250a4ba43a48233032a318462c822918a908ce3cd94cd12f603243c28977121e4ba43a48bb10b164a3c8eb95b116b201545a6822989860392113c661065e0734114421b83422d5a10cc32f0b3d061e9298307026a22fa064cb530192065462d40c98f4e355ca698bdf02e60d5c94289411e664f144358d9f1a7225f418d87f316a61b3427d8d95029e03240b98a8f0432361cac087ab036a10bc0c3840f0ba6368406f85a70ede121c0c189ad13e103265ef8b5302224a14435897d299a367c433885d02622a3c6468ce10a0634e418d815700e232e449d81cd053a286c06485e104660b3425342198f4e16945ef8541250a21ac4be94cd1b3e0d743f986cd09f610ec20786d110c606d2108d17b1fd211348b9420f86ba223a0fdc69716a506e60dc919483bf077c0e78c5a83bf0d343d381df0f9e16bc408804e83bf07ec0ef81b515e60d3462f8c3703422e344e7891124b2244c8f786eb0b1a283450887d90fb617e427d8c590e9a0d5c3f887f30f161b5c36c8c1119e6220c33081e7067a42a20fdcaf3034206a45c695df18b5077e0ef81fb071a316a0fdc1df032607ec1ab87a717be0c3497d820f1b2907ee0ef8193041a07ec3d3820f8b4204ac0ca8540841b1d44591853d0b1a4b5c1b88de883f72f745458a8910c107d63d38815009d0796a8c81750d46179a0efc1df036a0794186819918b2028c29b86d518b9077e0ef81e5834a06645c641df8f4e0c342a285470f361f3c0da80a3101a1b740cc81a9099a317436a929702562c6a0e7c1a915e506d65a781b50352363a0dacb4f032a315c27f8d93267613ec6c641ab827614fc1838522826f1c6438d8136833b3d9422a8f168323010c124418f85a21ecc1654171873a0c3a0b7c3e103e9050e117823e826f45cc7b783f322f504763d382ed2b9d043e145810e82372ff49428c7a82130d3409b410386ba042207ecb0502061e9c08d8b37160a03f46528c9d146a4be482985890b1612746518ca109f2327a08dc7a7160a03f465280d11952169c64e8a35051e065460684ff194e1fdc08d848920a50426677837e8207065460640d181a2329407ec1a9160903463d38c9d01fa30341aa935f01a22e7a07ec195160903ce3d38175193a0d340798ca725ae1d44aac8ca281e71e9c64e834d0b1a28cc51b879b09f6064c6518b9f0a66475c79e8f431222244c48a85f90e9a49648f788e10c3a0d5c3f9837d060a2b8433a86f10f02142c3c58cf3166e21644848c9f12660a1a068c1a11609033e87b8f4f07ee43d2061c32f043502de3d38bd71af6314c0b9884c8133451c8a884551fa5025e2988ecf10a502060bc86e080fb4aac94f40578f4e0202002c7a710190006002809700ae06ac03e80012306096c1338244812f066402b40878f4e0472040c0a30101015e3d3805680ff03840e18193160101f6a0f916680af01fc8c380012306001402b807d22ee1c4c0438b0716222bac5858b13116e0412043c0050002460c8c3807d22ee1c4c02b81b110222024409407d800a015c0d8807f230e122403e814b0962026423591f680fb001402b81b100fe461c00091830e2a1c348be807d08f2073cad994e322de01544fd83f115e649445a9407d8002460c8c3870d22fa1bac00281b1029e0f9403e808716220ca404b89271ed5021e1f2814f000a51e404b8f6b124e13fc57b848d15e901f60d8814f07aa04745888aeb09fe070c58a87f7162d015e0c98005010e05d403e8249036a42ac021824501623f8c0c28001230602dc10b917d00ae09a481a4057814e015cb1e8e0e816f5504ad789e080fb00048c1800500fa06ec021820f2a8256bc12d8190810f00048c180c31ed60014070807f010e417c2a081530b4244cc02a935d22de13ac1629184810f3f8c7b5802d0002460c0438841112e02ec81a80ab04d2431a043c001230600147b58fe300fe461c41b80870e2a095c85584ad07ca111c0674087906e011c0888f6b1fc6001407091870002460c122808722fa1c341619133016e080485584ad07ca134c067c14b22ed02de3868b07046a0bec3d6817c810f20dc9218f6b0002460c0028087160e2c44585858b0a7e16d448a885d27aa58d436d40878c7a3dac000918303a20d7c39093b50e16089a03fc0012306001422180b707ca033c2d28fe30006210490b9243106e0084843807f0362021c7b5816f095a40d413790aa810f00140da90ab0c424a3400280d122665234a4e9035031e459a03fc1bb07ca053c03f8f6b02c6010c043828c819f00048c1918722fa02dc00285a508d61c345898b110c0e326c02a91d7122e251c3808489092a4cac58640b7a30e00048c180050b4a02dc4b080bd01870c7c12440bd8d96))) (q (ReplayFast.packedGroup 6 0xee043896b00761f3c14780570dd61e6c06e8001049205540ec81c51f9a03442528443048649120e2c5a7058a0b0c49240d180023f34a6184a48077015c3cd803b06ea462a01dc08701a2015c3cd84a106260b1416382bb029e0dd48449061224600eca48885710e60712068c30901a24d92250c0570f3611fe1ba913688f3066402a81a501c2031423c830d0b3e4bea1ccc1a501c2255c062412f8a9e008a062c12f0d0212841ae812f034a038402b81510b362724942817319c24f14368886b167219248f78b6d12fa54643f986cd018a2d8c74b8b8312be1d9c02a87ab085e0e6425580231a1a45543a48b1502220a0a1ccc39926ee11fc351802307ba160c68682890e921dca0e7c489093208a2062c711000a0312097c1cf01c204bc57f8b7b0942070c99d86d31705073e097814f036104be5bd89c902ea17e429f812f1706169c0e796250bcd04be250834d025e17e60c980e0825f04bc5c185a71392128477185e783ca2ce20e7cb7b0b12162c02a80e516c504be0978b390f9e12841ba8357039d04be5bd84a11dc6070a048c1210122060a05ec12f01790976134825d047d15ae3018e54813315ac04c45d7843e0c4a14fc7a7053d0bb63d382ec879b1e9c1e6413d8f4e04f22dcc7a70c49167e3d3941e86971e9c1a5457b8f4e27ca2b8c7a7142d0e3e3d3838e8a8f1e9c4f645418f4e150229bc7a7117514b63d386c68a471e9ca54450d8f4e15c227cc7a7282513d63d38a6689d71e9c65844d58f4e28ea266c7a7195d13263d38a0883631e9c0d844b98f4e357a25bc7a7188d12c63d38d64894f1e9c6b144a18f4e2d22243c7a7165911e63d38af088e31e9c5a5446b8f4e2f32223c7a7189110ee3d38d2e885b1e9c6b5441f8f4e35ba20ec7a71ae50ffe3d3881487fb1e9c6bf43e18f4e35ea1eac7a71ae90efe3d38d8087631e9c6b343af8f4e303a1d5c7a719650e9e3d38cb4873f1e9c5e5438d8f4e2f521c3c7a717a10e0e3d38bbc86fb1e9c5d043758f4e203a1b8c7a710210db63d3881286bf1e9c628433d8f4e3132199c7a718690c7e3d38c4a863b1e9c62943158f4e2e2a189c7a706650c463d3836c861f1e9c6be42fb8f4e35e2171c7a71ae10b763d38d3285b746441f9919485b3070416540e781ce286a0f8c46303e10ab623188ac8547154c471429d865e18d2143c4df002a1b2a142c7a7070d024e04980228507073418b82d285030e749c9425b858a0e0a125c42700450246090964111560a2c048955f1379090e2d08cfd0ef628fc26183a684670c543f34229a6ee008a10dc3210e3e0e220fdc245047e07de30886c083bf1c7482d412f86b22d9a081c32f039a26dc0fb82d30462171a064c695000102f61aa8173069a20049af9295241222cc21691d281470d543494077892a1f3492e905a804701dc01188a1017a090c01180a30192475c081812e836b475c4889209250904be0da81950486008c051807709f6032412d8c608207244c8f7891124b206d40ca82430046028c064810304fa01dc1ab8b030fe60d3460881df0d9a04bc33084b5181506d60da82430046028c064853f00ee13ec0a780550b1207ea05ec2430046028c03b84fb019206d45458a8910c2366a01ec14922520a0a011c7a7048602f40d4828503320d5c0da80770f3613ec10d8b592c42008c3fc876f134e0db4182956702e653f48c8919d0a061e2401e9286843701dc27d81b504864a14435897d10ca47bc324810306ae53ec125834d0fe20c143ad85030552086c65d8d97039a1644940421b8de20efc02a40bd819202f40ca82290466090c1ab81b5029e4d7c10d4233832a090c1ab8c1118c2260c2c6884b096d08a6081827d032a02cc0da814f00ee1f3c10d8c11039a0cbc3b7814317b6286c16940bd8f4e090c05e881103a62d6205ec7a7020606d4064853f029e09f403b8571017a20bca29832b03f7589414340bd8f4e06d40a78571020609f44cb85951cd213f405e8248836b090c1408229053a06940d080c902e6414c7ad848903f6052c5ac81b5086e08ca14ec077045203840d484fb2ba20322140c0770486028c06484fb045257441148243014601dc27d80c90342155c47d839f050108a614e819304510a765c6819501c10a1e3d381b116122a1c5974285835206645794257835205f60d280e08207095c081828500ee1e4c2d3817506361a8c0be428582060664064819300ee0a145df84fb25fa342c5ee42858486040c0ca9257165d095e1218103033203240ca825706ae0df45ac425784ae040a141c36b04b32acc45686a684af090c0ca834d16b1040e03b84fb0206096412b42818386096e99d8d9a84b3068402a81a52676032212bc10304530684579410382062e341219257186e3044a8c8a0f039a009c49881430bae2bca081c1030451093626a84ce8453090c9d2835d00ee2c0c462837f060a086c06481a916b2008e3b788d30045086e3d38077048616bc99d905325f206c42c5821b092a06d427d8d9b133a0caa10dcda51b2e25346c4410380ee090c05180c902060c1499d8ab509f6165c6cd4077848601dc0cc819504522d5a0e7c36b22d101de12181cf00ee086c0518c5d1282368a10dc243019208a462f835726be4cec97c8da71b32162c4a68d8a80ef090c1268077019208a45f1817326763d6c6cc84f71b4d) (q (ReplayFast.packedGroup 6 0x19414641418e0e1fea09fc3690d6e358412241378352005a093c2490c1a03aa06bc0d7002d048638f837081e7099411f40058bd60012078c621280d038687590ed07e243a2068c137043503167b6917107ee45fa04ecf41214e0fdc8544091884e0e240114087898e008a02dd171089a3f9202acffb208e468c84d803d814e15aa01dd29f039a228a017c1cd0625005e01e8017005e031401d80550f26202433e81b080ab021c02d803d166a494c4bb885d002e00bc062803b09f60154197876f1012263c3a180e102224f849ea405b810e0d5c01d802f018a1dbc00b832f11a613ec02a85330b12475cb1289111226496432487f10f02229c011805b039a50ec1b283a11661016e0178017010e0d5c06284fb00aa475c488925923da245442e8533065e00ec3b78809131e093c070402f810e0d5c96e897b251e00bc01e803b23ae015427b809c805f1e1400b803d010e00ec3e7835725ba25dc487885d00b60384a7e830d25d253a4a778afb0be618f4048802f09ae142426d84dd282e1f7c43c4091839a09f44df879b0076169c06e86bb0d520db42f681e503d6293459a402f807a021c1ab805b01c21e14a7e8afb25ba25dc48794e925d217cc3a48545115221744df879b0076169c27e836d0dd6079459a8f5f19ee1ae455883ef005d016e01e808706ae4b744ba88b5002e00ec0c984f702422bec194805502e6338402d81cd0e96558c2b940178122005c02a8193007a0c6204ec12b0a19005e00b80c5007a021c1ab92dd12f64a3c8eb8b10812300f4163803d036213dc01d405b807a2bbc99d8b34802f00f4588801709f601549898b04802f03443c9803d010e00ec2d3828506361d9c2cb88d300b603c40a085570a26048414980172a7a0b4c4a480910d7e1fac04e86c5027d03c601e81b080b7034418d88d300b503463b7803a80b705f401d40578b2a092201ec03d00ae0694070813100764d2402d4057834a038401e803b1282031467089a3046a2c1201ec1a501c2015c043803b0332167c4c9803d15de049c18392fd24ae25dc13e838f10ba22a4575805505d608d40e6853903ba031497f93d702b900f601d803d00b75884062403d8332069407080870a8a0c342cf8aeb07764bfa01dc03d0076016c577814b029e021c0689285241224444e78b35062203c202dc14b010e00ec068835b24a61e340c3897512ee2b841548649121e016c57d80f300aa11e42c8853904322baa02dc14b010e494c4bb890f030e0aa402d8254829703840d2803d0076075c04381c301a104fe09f88ab09a6052c74d8edf06ee3b12075c2492a8a08fa03fc34d1e7900f6043803b01a200f403f8257069a167c07592850d6605cc432827d116a47bc1a4822b09f60154282824481d700ec03f803d01d615440d285a90f264e4c57581cd115e0a0c32980271262092411f824d256104ce18d88d30d7e4e4c09983a32be613bc3288111076e0abc16741339b0a119c0e484650fca195c231857927c903ae01e807f0076167c12b84fb00aa14e406885910e92021c02b8151069a49cc46380eb0c723e044b3896d12de142c92c88e5119a2bac3f9837b086a1bdc37a8153080a008a075d5bd250901fe01d81b1029e021c06881c301a200f427d8055007606c4090808715f60d3403f874927de569a03fc1411a8e0a1419285570f26144c6d4891b28a2159407588c9026500f604380d1018a00ec01e80e1034a103403f8afb29e225d48f7834d0cda1d144f187d680ff031401e808709fe01fa01ec03b029e06c4043839901a100ee04385f901a200ec929818724ae25dc154890f007a095602a80f3829e0b5427d812b018a3c6c29b403d860e04d41ad925312ee22a417581dd10ba09f43c68ae10a724bec0ae80c500e2066458881cd153d00ee0cc803b01a22cd401e84fb00aa064c0708487069a14e479e869108e603ca01ec03b007a06640c980e101a2031459a95b1123a2334243830d070209f448a890f1222496429e83750f0a3cf497994e90d221bec366863d27bd00f601d8487069a034201dc0d1032606640708087007a03141ba830d069a00ec18b9136807b021c0ba934303320dac0a480d10f260c6c234825507ae100c01e837088074b9c87943d7869a021a174c371009d034606882e901890346068878507ae2df40cc94fd16010c662d0831887af11c41eb932900a90f5e2d785a101a2053c18cc12b0a81034607081a516fa03440c2807f08e1034658082e9018a250406880e085d30f5c5808b0312220ba40708319034a167402a42e996022c0c42d88dd05d204c4a7e85030a1613ec58b8931086a24bc0389451004618f40ab8403080a0444a9684890b810f5e1eb8b3b25fa25ec94784fb00aa475c0cc8b7c87af2a1c58b431981c21dd4a8242bb87ae008a068c1a503260c6201dc03b01a20aec3a481b12a0a0b1a206c7490362541402a8751063327ac58042bb81a22bac04381a52ad603820bec5a703c903460c982ba807700ec0438b0501a22bac0ad868702fa2c42068c19300762c149e680e08077021c01d81a503320384ab58aea80770aec01d80870632064c068838f058d00ee043805700760aec18c819301a213dc163c2c700a90c263d2840d12b10b1e588933b15d503463cd80d108fd0aee043961501c103461868b171622038433b819315d5) (ReplayFast.packedGroup 6 0xaec24286e5018106b629981ac85ab0a3c06041df836a0fea0eac02703570734248415d857612120adca1b01064e6a09ac1cd03aa03aa00ec15b0a7e0d4c0608307026a06ac00e8d2d02ba09f442e891520b616d45f08587032a125405981df012a02140468c1501c6064a0efc4890202037c16a41ab82b603040388bc1032a077c16a905b12220e3c92c87cd03550b562d38195057202cc24484950936040463180d301ae165450d89c70519077e15c807101be04042448e6320b506ae9898c6c82b70d4caef80c1060e077c00e92a50356056c0518071022209f424484950202037c6e2810319a1077eaef8195060e04d45178c1f136e08bc0ef80710116020c41881930b4231ea0efc0c12bbe06540ef827d0a7e307c0e6824906a60b542098c6b024e03aca9b94230c3e50ec48881dd065e229435c8c868827577c0ca80c1082601dc639441388160dfe06f810083bf577c1a98307029e077c1bf8489093a125424d88c5119631cc6359209251e10dc2d2846523ae0ed408d441183460aec01143bb839a0d940d183bb0f8503060ca80c0826713b43a4813287b70aec240401787b6005a1ecc3d9002d02360468016810f021c00b4095812a005a042c085002d024e0498016881f130400b440d897e005a205c4a9002d102625a801686b312cc00b40f581ea005a07fc0ff002d03e607c801681f703ec00b408b8116005a06fc0df002d036e06d80168107020c00b40d981b2005a0cdc19b002d035606a801681a7034c00b40ed81da005a077c0ef002d06560ca8016802b15e400a411b82360f52081c027020506a60d483ae85af0b5c1c341ab86b206aa166c5e9059905463c98150843714cc10d433f8b161e42012c025067d101606e8c92806700b4019436f8bee0dba201c28f047d0f961f2855887870f941e143c987ca0f221e2c3e507890ff61f2866e804710ac01143fb8846008a1f9c42500450ef61de802287df105401143eb882e008a1dac3b500450ee61dc802287b712ec01143d9895e008a1ebc41900450236046802287a3102c01143cd8812008a1e3c66300450efe32f8022812b025401143a18c9a008a1bdc65100450c3e208802285c7108401142ab8cb6008a141c4130045083620d8022810b021401141d38a92008a0dac3d90045068e2a9802282b30d8c1ed40b181621b220a8c1490d5d03060a8840f0182068c0da815903a62894514886083a70564060840f29b2068a0dac40f036a0834060840f09ce06d40e986770f41074e06081b503a6103a0d1c1a10345083644c84ff061d074e1068c82818306d40608887081d06d6060837102b206d406081d3190906d60d081a309f6103c06084f9036a4d7c6e741b5881e06840d181b502b3103c06083fd0b1a4be444c40c182b2030446d838f26760b8a0d8c3dd1a7503060ac80c1034606c446d85af06da0e3c3b780a3100a12241bd83ea8363236c0ac81b10b4e1f9c06081a309f21f2427e85950d7613fca918111254a0c14469838f05561e844a985bf074106c646d838f02b213fc3b787a082b303040d1838f18ee226446d91d71222496427c87f3122249643a3891124b20564b1081b082b31b34488925909f205640d8d4cd190505660d8840f0a7e245442e891124b21dbc8f6815902220a0c60d41b1944e053c1868c8318361dbc1df84d9130606c21dfc5dd0bb6116c0f791e3272508267b48f17041208e411d8f4d1e721bd424542099ed20efc7a28f17047a08247a642b98572005a1dfcf171e723d140558e191cca22221ddc66500450ede01184c5002d0e866628cd526d2008a0d0c1a1002d0e6613081018202005a1c4c15f0712005c07c82488713072c67e963287031b9c129437b8fba11221b4cf4907e20fec7a3435ba1a643441f98f4a82fb109c011835b06d205f47a9436987e20fec7a8435b884e008c8828f5507e643f20afd35d02be3bea1a1d1c31f220fdc8d5432983ce009c0e682d90b32178416642d9846208fa0a2c64f0cb20b64288401f8f2a010c00d801f056606bc16282c310a2160c0a24325851e08ec511431986a214b478e852285d73ed47ca8e0f1f550b6e1488c1309fe331a16bc34d18050b3e84090851f5e27d484142c79a1a107a149c3cd077d095e66e921d199107c6188825f063607c212ac2db1ef1093e85c901f21c6439429390e0849b18b43148484802b147400a94c0846b18dc125421b8b1244ba10cc44100fa0b243b9837083cb2e944f28ba683af00040eb86f1213e436416b90dc83af3abc89041c382aa019a0d4c34d183d06961fb8f76833b15d41b8876d07d50666798904107ee412a091c7970245064e50d828c80df1ba4319806e830f05540dd85a50256039451f8ecf00320a3403e81770ed20fb46c8865682fb43ec1fb9104828345ec857903721e6460437f945e827f307c5c28627075d027621480228113169c2d6406580ca1c7c00087130e56092400b86eb0982131c4688023013a03140448f4d1e2e3d940ce8039078d0226029808921da177c87440899a2e5202032c091051e005c09f8065044a23449ae85490112012c30b810101662abc30c828c80cb0a3c09b8017012202cc080813f02821cbc1e8860f00ca03740ca86eb01e60dd4291879b214a45947ed834320fd052e27d837480cb012c468935d155e1a3c2a4812b050a))))) (q (q (q (ReplayFast.packedGroup 6 0x24c4334416f81ba0f1c38c852305b61fb48b492550351052e49885f082172abc14640db8a5a04dc07681a109d2521400880870026053429783d707ca51041e0824302961bac8cd8f7921661bbc87c40b587c60f42015c2490a3214942f5862b0b9a50a439e87410fa6551c0249513021600aa00dc13f000a036c13d4005827e006c025823f045e0b640b7804b047e06fc0088087008a514455783c9248a00ec28f820d00ae1adc05a85a90b7a00142678192816b0dc4102401b82de01142d0804b0286004404382d90166006c01480b5017e021205ac0b300960924008808700ae1adc05a86dd000a1c3a05ac04b04921adc02f80450022020c05a820509f60db205ac0c1076a137c0088087031a0ff45ae819d016905be008804b047e0994080413f8096004409f8045073208fa09fc1bd0022021c0258aaf047e098409f828d00c2040209fc04b047e09840088143037a1d7c08040878c1e182401d401180220edc04340c9869a032208ec13f1831021e02580ff049200440438017050e04743f083d9047e03d41f783cd07d60a0c244822f06da02cc124860f0d5217ac31a823f018206540d082d704c605bc124860f0d520a720b7c60f0d5217ac29181eb03c2244445281dd0ac605bc2d893eb05a107760ee830505520bbc17280fc85af089429181eb03c2244467f86cd04f618ec176856283d72e9c66586d118310786082905b174506c660a84ff199d0476025801107d60fbc07f8195023a060e29695a50a450476025801105060fac1e683ef010e0f6407f80f5002e0a1c0ca82490c1e1a4435480b3047e12241d183ab04ce097c188822508ea0b2c31d867080230ae409b804b12a2092411f80b30c1e1a1405f83c3001e004402280490b42060c07a8581023a03ac70f85b1036217fc261411d81ea16840c180b30342012c124823f0d0a183c3488951032a12241d1840903c21c2438f811d03d6089429184fb05970a4416d858b0b6e244c475833f08ae157466741eb87da0b2c3b484fb0bc607ac16b43ed83821cfc0f9955e823b0b4c16882ed023a14b41d5d08d1fde40ec8cb8f79014e0b821adc58102ee0f2a16bc1f306250a1e07f82490c1e03aa11ac4870bca1bfc37b917e840b38240afc7ef018102d67828eab0dee3c2a00dc01b023e0a32025c0b5040a012a0a0c71927e5012e05a935d0c2e012c05f81d302be07340dd8aaf032a566c0958749051a04dc04282b905b60a44072858b026e065424480870b6e03040fa8913035247bc92a937519bd039606b8100816b04dc05a81bb009607340d08617155e08ec072823508be08f40a0423582ca02140408192828306ec08080d30469039605a86b708be11742ca823b047a06540d0804b0c2e06ec1e480e509f60a2c0e683fd07fe030406b83df020201840a08287060a0adc715849d09260b5c637842d29f6370a143c3fd07fe03041438337221a46dc1bb84eb07550cde24e849319950a1e2389156816b065430b804b034207340dd82b9048a0a1c207801701f603d406083c901ca253427d828b016a0ffc1fe869b04c6099c1f684d1066e0ce4291857b0e450a1e122861700962abc14282870376112421e920101ca064c1e480d7010a040214bc2c5052d0cde16282c3254108d606b8192845b0f24042819283f319cc1164091849607e40488337046907e61b4835a817306f4145861103f2019c05c91310afe1a0c0c1825305924c82250c2610202098c250823b00751286021860b1c6e542c033448ba17643ac19d90da86833d8c1fb9160866b0cd41a044878bca45d437a9178890321dc1b6433592ca0cdc19a90c288ff1f442704471893a456c37f863f19b6009c873420f893a124c0ca8c6f085a37041078bf088d309a4080445b804e073416c82a10ec6171c22d945c88774bf421d441b8ba2175435341a789ca15e42be81a700510ab638d862f031908867c786f91f19086e34d872d0181080e28d852b07f507a6314818c83b71cd406041ad899e027a099c62f008638dc0de95b504be08bc15680b08077141c39780c0801300240d69369007611a461c403b8012086c1d189350e92475c48986490a6a04cc0ed832f0075076e49a874904360e8c4c081a90ab504ce4c085af060a00ec0d48c1f00fe1a44233840f05d100ee35f85a5050a073401381d500761444940823f0442076c970920103d100268eb89130c9214d4088841b060a0c1c0a980090536030401d813301f900ee0ea803a80130c14101800908d307546094009860a139c24b83a506ca4d740048f6501fe155220dc1110836475c4898649122a11a418d81d513f227dc6098497074a0d9454b8205228e03d42384469a3ae244c324931301fa0cbc101cc39040603f220dc53505360074234841b01f911a614d80c123ae244c32481d5026704cc2058077182904ce18d846902650a6e207829a88fb0aec1ec83f288f30efc06041df86f6077a099c5a509f60a14099447180e6054c7e8902f112e029c1b0884088d313b42e0874908fa0b4a220c56d2af510d61fd8389004510ae15c81cd1262050c0458083032510a635b8730884f01141e2442581be1082211d0e30dee453a210c2bb07b2121220dc32f0075106618d8339045e034c04044178dd60ba212cc31b06d6052412c4227844e030220ac0870495104e04380c086a7) (q (ReplayFast.packedGroup 6 0x277c060421d8d4e030210dc6eb071d086648c80c0841f197406040dd81ba0302106ce2f0181082668180c0840b1bac37441e58dd648ea0f0c5e30181077e375922a83bb228406041d78dd64fca0e4c6eb2a8506f637591d8835f1a9406041a5900603020cec70d0181062e38380c0830f1c1406041838dbe03020b1c6610181057e37180c082ab192c06041078e620302067c6b10181031632a80c0816f1c6c060407d8e320302037c6eb06e101a6375836c80af085c10e8248809b3c9c81083f72049011e0aa804c80330aac2f540178b760482002c00501fe005c0b18056802f01a400280110342065407f80f501f6006420780c1002e10342448443008e08fc037807d018a463c12f80b6818b031437a8ff3011e4242062cfc1011e41c203ec2490182041c1fb807d04be08940af80e5069a0824062407d80fa033a083c0b704be020205bc22502be03941a680c51ed23f848548107206502067f69039007a422a03ec6f5034901be00280ff008e08fc03480110342065407d8019002e10342448263044a099c0c1815f069a0392023c005002201bc1ca843900fa011c2d2937d01fe091403481a1032a03d407d8019081e0304206840b002e12241b882e90d36099c3748631039a061c16180cf067202dc1bb872280df00140ca85a501fe02cc07a80fb0816103c355823b01021c5c4cf81930622019c231806f04ed05be5d5816f183d060e1a0916482c7001400889810b2a0b2403e4069832a001407f80fb003201a40c14091832a148a034c351000a00440ca80ff01ea01a4139823b00fa0af4161831880d301a4002801101fe0064207840d0476098c10c821a80d3001407f89a106a203d4207840b0e2d006604881cd0122182c0ca80690572268405980050022103c060840d002e12241fe818d02c607a40d080f50c5e09dc13d822f04760d4403e8111057a011c16184fb035e02dc07e811d03ae00641a6816f8d26337205bc29f016e03961d7818b099902460ca806905720014207840d002e122412486910c0a024407282ad034203d413d835102be05bc29d807f1e7a06a40c5d35f06f905be266834d05d1057e66e944b122248245d58e49183d039604882b9000a092430285a5081e005c07294410c5e065415c80b308560c4407a827a81cb039415c800504920654034840d08860484248852d06223fbc047908c81cb03ec0024091857200144d0840b081e49ba034c2b9000a00442078017130216543b78249039a0ff2031cfdb22ca458c4fa9160800b0ae4002405f81fa04749ad813b10ce21740ab801983ca0df2002c05f0b82001400c80470082097408040198b4a017c23284370b820064002806901ca19fc031926f0166092c043c0851435018e2d2805f08ca10dc2e0800500d2039435e85950cfe02cc0ca844300c617ac043809104d249bc0af8165083214b20b2d03b232e3fbc8ca82a72321057e034813701ca16541b84091834208fc0af926f0121057e076827303fe018404f408788860014034813701ca165435e805f0b821694232843700c6099c138823f02020b0c04383710765021e31482170319018e08880c1026e06841ff806304da099c138820f216a3fec86a904708f6000a031c13707fe03040d0820f1ff645ec46c823b011e426a02fc137000a01a407286bd0cfe0304059819508ba012c11f8087290a099c13481010b4601141ef8063010a020c02f83c905be0db419b8523232900660e48087003103960328466800b057c002842901ca021c0e440e582be03041c9816f0476059473980e482df04dc0af80c10b4a0174232843702ca035c080808501060cdc02a41658166286c00241638bd618ac3344005800a1702085ce73143502d605a810b049d057e09b805d14160a641b8414d899e2354080414b8346077a09fd1a522021bfc8d0410b8dfe454a05ac42322b1021e02e80650096183c05985a504ba050c0808049025608b2034c40f051e0a6435b80658096092202ec2b90009016639980c0804709ec13b822f08c60c4200dc3a101810016008802b000a003e399815e800b012c16c8011010e04fc002881704ea00ac01d80b50a3e006c115827b001e101435b80590046068c2a583c280b313eca89402380960b642f580c7290a063c46a82a90216011411280650a4606a40b9818b10ca22d4aa4400f807609ec40b808709f6052c2918059001e017403483c90546008a02cc0c1029a058c2ca8689078610440d081eb00b2126c24a8cbe80b301648588feb11e2464a0b1c13706e10536022816502c6042a0a5c225008a0f2404a40b5802200ac01d80b501ba1ccc081c13706e902d606087ef026e0db2015c01b027e001413d8275045e205c008808700960b6412480d7005602d450d948509d2042c09b81a101da052c27d81030786148c02b86b706e205bc060414b802609241eb83d107720efc1bd852f01d613640a640b5827e001413a881704f608bc06b8a1b00960044043813f000a205c13d801b01ae037c1248691026e03b408580b50296193c060836d126214b40b7d19b21f21bdc8ca414b826e0e8c291814b07720e8416582db0522126c060414b826e0ff414d82cb01b70b6c24b8290816b00440438005102e04fc13d80d7021603b409b804b05b209d4117801b0056037c12480b501b6052c1de83b902de) (ReplayFast.packedGroup 6 0x1ee43d7816705aa03ec07680450026092401d815f0162017e161957f052d004e16a818b047601740098207017d004e16a80bf00c238842ee814b013e004c02082b5031d011616a826d048a084c0c58024805f007c07680fb05aa00bc0c5804501f603b400f802f019e06bc0c5807d05aa02cc1078691047608bc05f825f000a0b5405980bf03ba0244049805d034a017c3a4839d0eea052ca2e86410faa259c4b69259251e23fc0368063090a0d3421d944d058e129a05fc27b012f0654188405f80e20b4c2888635022e246c08880290a62152c041819500bd00be076801f005e0b541248191012e06740aa84790f6e1eb410b8e37050a02c413d84e3017e0c4204bc2d5016603ec00f82450462092401d815f03b20e742f58331039a0702048c19502d500be16a80b301f6007c076802f049209140c8822f0126024404b819d02aa11e43db87ad1c6e0a14058827b09c607c405fc19b0359025e16a8245049200ec13a826303a1024616a816303fe09d40e8402f81f601f40c5805d032a00ba022c26d04ee07fc012402f81260c4489d8fcf227227d489e402580ba0b54059820f04da09dc7398043064e01b40d39471050a052c0b081ac803f03b407d8025003e0374022817b005e024408191571fb2025c8a6409185aa012c02e823f04ce098c0484097a062029c16a90e700721134a304067812605ec0ca81a106220c4c8a24045826e00140128195008a0d2c0339255075d019e1af826b05f50116002819501b6059c182801f01ba03ec02281cb10a60d5c002837500ce05144a78c8726763742033c0052c8e14844a74045800a036c0b380250ae2065400f80dd06ea011418280cf05aa02cc07680fb02562dac2d0957f0286064cae08085041a02fc42a8059147e025c1a8863d0e920522022c06701b6059c182801f01ba1a4407680fb05aa010c022808d008204f40af827b06a20dac17682d10e9237d47498375012e016431e814102930c240028145129e36fc6048c87092e1a4a0a2c005069a49b41088db882830a4c97f836705f504f616a8043047e02340228067004a007c06780dd016603b407d81e10be21e54157813d04f60c0c0c581490a46059209ec2d50405019e06d8167004a0a1400f80cf01ba0b5405980ed01f601840f982f30d5a0bd409e8067013e010c116406785e2023409b806706ea08bc19a413d8be2023417181c481b7007c06781af004a0b5405980ed027a061c2e680db04f209ec11781f303c217c4046885508c60acc17e40db800a007c0d782d50166033c09e85cd030e009406e814128920dac06d82f703e607842f884e305c60c3c142852e81b7007c07682d504ee08ec002802501da03ec09b805505b60a4406d848d06a606c206dc00501b504f600f80dd004a03b407d82d5028a0aac09e823f0407099c105413d819e0b5405980430476012c13b8285041a138c3ca82af2a960bfc0a6813d013e080a155c01f004a03b4030825f03e609b402180b8828b007c16a80b301da05140f981e1055608ec13c82af03160cd2155c01f05aa037407d822d847e098c105c10300b1051600f80cf05aa02cc076827b05f20abc106401f85aa02cc1248245032205140af826704c6007c117846304160c043ca821c84170b5405982b7043a1e541c8402f82ce0c4a00fc02502f60b54076814502be007c122826304ce0924017809303a105ee0d0857a805f059c0174093832a14b200fc005048a098c1338191049202cca24860b0b8617c41178093010a00a40bd801f0a5a175c2bd913f2272132c7e7414585aa092401280fb020e08b40a241c5810a0c3c0d3852e828b091412480fb007608c40c880b301da065409b84a106ea09ec01181c50622173412d89af2afe1dca012c0fb05aa0aac012805700750096155808b01060b5405980ed01f603740ca813706ea06bc06780590416087c10b827b02860c4401485cd004a0512155c1cd000a0aac0458083012a0b5405980ed01f6092411f818b030e099c11780cf005202fc0bd852d02c90aae16a82ab0492061c70942ab842e24ba14fc2ab03ba0a7a155c13704d50aa62b682a3887e064a14fc0050a2a0ec2135c005030a14541a54091830e02440e841c184c6099c0af8183037e0b5413585b3073a15ec17c846d055e0afc0e0877d2a660922135c26304ce1b3448d8195026e0a7c291826a853f1b3427d819701fa16e41838ba7170a49445d2419784c6099c117819684d700142bd829105b611b42c58cff2b36244419641d1a14640b486f945f227906ee02581bb0ba2074430a8f83053d06ee02581bb0c6a3e0c3e185db0a520c9c04e41bb8ede012c0dd824b013a14a40da8d6d0f86171c1188017048906ee02581bb01f6052a0ddc1ff008601841518763057e012c0dd8327073a08743c980b104621f1403783b7025e322c13580b8854718d47c185ca853f01b4710809c825f04bc1fd429d8dd624e20f4c6eb03d10a6e3758480831b1bac0c642598dd6387a060c259018104d63758134803b1bac00e429988360302147c6eb28810a1e37583fc850710540604145828a0302093c6eb024d03ae37580ea83f71bac0fd4275864a030200ac6eb0029034606880c083eb1bac0fa41f78dd607da0b5c16b018109ce37583ce84e31bac2ec426d88060302132c54d0181093e1a280c0845b))) (q (ReplayFast.packedGroup 6 0x68c03441b5836a0aec0044253841a183c0af424f9bda39520cdc60f0336061c1144009853a00220f4c1e9001102d605a8008827f04fc004424394620022064c0c9001107ae0f5800884830e4c0044235853600220c6c18d00110016004800504b108be11a8008826b001409a8008803b0074004422d800a0f12113c005084d088600283c2843b0884004421b800a10d210cc28f0011083e1438008841b00141c441278012001409341cf839e0022105c00504ad03ae004800501d507ee00281fb0011082620b8008802b001400a800880ef01dc00440bd817a0022103c005100907d60fa800883ef002400281f6840b13cc00442038cce00220f9c273001107c600284a283cf0024002827083cb0d1c00441e1800a574a0efc00504810416082800883bb086c00441db800a253a0ebc00506550746002941083971b4400441c9913e00220e2c5d30011051e0a380088383116400441bd840a00220d8ccbd001106be004800503c906b63e68008835300140ef8008834f001434641a5801200140eb419f9aba00220cec009000a07220cdc1bd0011065e00289728327457c00441919d2e00220c7c5010011062e99a8008830f0024002947683074ad4004417b9c1a00220b8c6cf001105ae37a800882cf1b5400441658df600220b1c6f10011058634a800882bf0014410800882ab00145f44151800a36e20a4c0051b59051600284b8828700146dd4141800a30e209ec005033d04ce00284b682470014634411b800a319a08bc0051429043e0028d3e821300142534107800a2a8a081c6fd0011039637b800881c3123c00440dd8932002206dc6ff0011035e37c800881a71bcc00440d189360022067c7010011031e31f8008818b127400440c1800a0ec205fc005198502de0028c12816300145d14093800a0e7a048c00517d901fe0028b8e80df01bc004406980d2002203ec703001101b60028c6a80c700141cf84b7128212c202cc5a70d45011600291da8047008c19e403b81b204b2017c36f1df1008e0028059094d007e0d08386803704dc19e40138222055c0388100801300140ca81370026002400d84a7067a032c17d82270999006e002800900460b540598299002604dc0ca834d003613ec00f83c301a20924122804504564ffa00dc00500460d340048013026e06840ca941100362554ab78307052224c46a4401b800a00240d08195026e5044011895718fd002601187cf05aa004c09b81a1032a00ec1a68009005e14fc03f86910492012c00d828306ea0c82017c58d005e0014251817306aa0424400881f0ed60c144b6812b0b422edc4b94009800a0d342c682d501660a640ca822709f6007c1e1853b01a253541228911045648244598009170a05cc1aa8348801300249428c168077008c2c680130342065401d8227003e14eca6a89112412018c9ab83ae80c74be418a403b8342065401d831509fe0e3201dc13704d6001401181370a7e535448a885d121e244c4758911032a0d2c2c6801305aa0d7c01d84130202031c06f844708ee1b3402e801b050500ee24b83af12620734199824906161e6467b881d0d220fdc2b0845680470b540ca806300460a7c18e8219039a0eba011c00500c60b540598299026e065401d82650432008c12181cd0b162ec43f6403b800a018c00981a1032a00ec036807d18d6321c2c58bb080fb001494284ff2412258c6df406d973613fc604403b800a065427d832b003e14ec2da89112412046c0048805173500269428008803f0b54209803b003e0402031c005002604dc0ca8063129e089c66e4063800a0b540598137032a099410c81cd0521017e0388195183e02540458083039a125c145955918f60e941b28305152d016606582fa808b073460c403b88f20a0a017cbb11731008e00281dd04860cac4028bb118d1006e00982d50046104c00d80b30202087406980d71436011c01482b1021e146c29583f28047004c16a81950166008c03e80b70202034c06b8a1b008e00a4a8c809306220952011c2d501660a640d081950026271c1228249045e07342f8815f0c5a18bc315802f01ea118413d828500460c44297825b147e0f92017c2d5048a02cc104810101ae284c145958706e900962d383e8803f012c12e805c802703ec00f8013004a0b5418d803b031600ba01dc00501da007c16a80b301f6004c012804510360c6c14281a50f26077401d81cb00b217442ed814b03e6478c31d80c1065209dc28b851f1f0614ac11d835102460b040d08fa100c6017c07095e7059d017e02f81a880c703941d3405f800a0d344028cdc80b30b54076801f016603ec0098025008a00ec02c826d04ee39cc02181e728e206bc1404059803e0b54059801304761a1416681e0808b1e4c16a80b300fa06740aa87b9049209140c88133045e054410e81f104f5009616a80b3004a055423c80c502c6011408381af06360b54127839d04a6246c166809f047639ca022c31b05aa061c017c2450322065a012c2d500b20e140c1815f0739004e16a80b301f6007c0768013053200bc1368245136e083c0d7802502be08340c3805f02e100be002801f00260b5405980fb01da08c4049819509f60c448b4919520763fbc017944902aa38dc8c8839d04f63ae4226919d030e211c8cc882908fd00be00281db03960592009c01f005e) (q (ReplayFast.packedGroup 6 0x77c7ac81d102b231fa024cfd9089a01248ab4053a26e08ec862833b223a0afc15e95228093180c77c80f520610116b04927d00b207848ae402b801600ac0ca81db22ba034400891568057002c015907d032a076c7ec80d122ae004407a914d007a40c2015c1d9039a08f40c381a50325002e3e7837500160114015834d226d00ae02480450056065463f81a1038a0742024c04500560c34065819503422e52022c04900574a740ca859301a200ac735891323de002c0b087cf03221f543a484f50b4204ac0cb402b832a06c41af400b8f9e0114015859300a6002c273875105f6065497c84f480171f3c0158375008a002c0308053032a495427a40618b260c14acd85a10256074c06e80491cd605ec48a400b85f610740688a3f00220ae400540538b2605843ea896712da4a3c02980d12a3e4ea473585312b361072029d20900a60b740ca935b0679014e18d8049832a008a022c06f069a03240c8896712de4964466804506ae025c8b4404580de0c1418d8317034a46041ab87f302d60de2020c0eb047e09242f780031fc240cc77c9084807f0124116403182fe06040d7402d827e05ac8cf402b858a0ae409340258c1a057a00cc6050cfe061c31485a702d208cc10c4017848a092402587611faa005c1018ff52356058c8d6826902720064820878308de0086053812f112d005e124804b03123f543b082450166005c800816502c605847fe90030c1618a42e1802500320f641d281e9043208548ae829506ee0f5200cc6290d1606f200bc24900961e7c7ea8245016600e422a84bd01ea03ec8278783112e01444209243106e005c1a1807a802f3c243058017216e18bc0f9950b031a08c40d18019038601aa00bd481095a07a48e4400b800e04047fd8f89005a002c007909b047e000c34291b703521f3c00b91a3047e09a40154017917a45ea007cf890476435405586a1108220f4921924104fe386485a826f2379002e0038101048a09a4120400781f203ec00340098c7a000c007823f0cfe0b0c162952303ed001e00380ed208d001e7fd80072942426a003cffb221a012c8d1879d1d71000e06985f7009a000c77c816b0012001c7f28fdf00223f740d9886d249e383c1318fb8800f000c02680d30bee002477c81c710da21bc92788931c1e001ca05826704c63eea003c5f7038e21d441c8ef902d63fe40088ff3007e03ec0f18f1e8007000c07d800300220134069816b01ea002c003801707ee1efc436924f04c615dc80c40178006001c11c80f5002218f40cc823b00ca031c06985f71e223ca4797802110e6023c93183a50eba1f3c00b4007809a05ac0698003002203d400585f704c600c47888f25006e395400380f0806317dc3df803110ea20e4127807b00a63e5a005c63d1e5a40fc8248f9f07160b82001c04d01a617dc0b5800900060104010803710ea20e4005824f01ae3e12005c04d02d608e4004800b08d2585a005c04d01a605ac020802110e6215c2fb8e55001600dc004860f008a088402484e701ae046483340418012035c7fc400381a608ec3428239001206fc12980410106025404580ed018e17dc3488f9d208e40f40108e5500ca21cc43a80a5001602b48229263108a00a48928003201223b408687590e7640aa020c68504a6034c2fb823b04721a4400480ed032a04dc0d08f9d208e38cc81e80211caa0194436887310ea0294003800b015a02a4822924f24c6211489280032012114c0208087018e027c1f383f511da01843ac875d20361ce43e79347120a04ec08e4087837e021a069c68501a6094c026816b0476002406d90971f66423c131906f024203dc809412181da034a06dc0fb01a701340b5823b01a6036c00889fd01ea098c090412f80a223d2090c137000a11bc09083f71e463c4c4c88f34824341b47d889912021036e026816b0476002406d40d3809a05ac11d800901a6036e06b909681a7013411d801101ea034c13180db1e463cec7898f3501ef00e424f887c81b718f477080db1f2a403482c901081b74e044198835249e206443e82ea81a705ac8488f3f202a3edc01c80f6809b08ec11c8009009a41cc008907101a63cdc1fb83d9034e03d400890711e6e0fdc1db907b00ca41e47d68e431c8a403c44b88412442592c82880db030250c206dd07b0fba0482069c239009a08ec00480fb20e50136026823900123f0c06980fb1e29034e11c804d00123f0c0088fc107ee4f8c02880f51f31013611c863d01b601340be80d700b9013606982390022029c02680f52041013605380070c7a08e406d8011025e03d4026412f84724f8c07a8f2681b708e401b800901a6001c05380f101f6408c13090a081a717dc72a40658fc2049a004c0db0012019411c86850476034c1298fc120e217dc77c80ed2041034e032823b0472036c069848901ae3f2483b8f5701df0b8400385fc81af08e4234406581b6002406b80ef00ca43fa077c23704a2034c06b84890c7a3ffc10285f71df23954826800701de17f410e40098c7a0e8c24483f1049603e400480d701b617d41f882e71f8d00261f885f501b6034c11c82e71f92036c11d82390bea0fc409783a3091218f40da8008825f3f2c83d80370549002611c83f10746122431e8269043604bc0ce80088437036c7e582a7205104be15d812f00dd06d60da821b025e) (ReplayFast.packedGroup 6 0x37415c823f00063fdc8da90930c0201aa01bc6bb0c2201b2010c0130cfe037415c8019026e02cc0c385a7004208d41c04021820202cc01b8021047d00de002800304ce45d488283732325008602182bd0519006600982b90002065406e8137016616ac31e8053006e1b34314821900421a4433f83f90032061c06785eb0f6e252c0a6928f107e239407180df243a06842d8810118ea2e5403884071139008615c80370042091402b8468806f0ae401b803b8166015408f812927b2035401d4037806e015622080df090500de00980dd0572014c1108059004218f405985ab02fe060406f81010106015c10b808b035e08fc01b80550fba018a010c2b900a6037c01040538c0a182c124400185720004029805b00db004c06e8249047e1a1400180eb035217bc8498ff700d73be406f904280b70004124823f0006014c01b805b01be004c12486bb01ba08fc0018101041a00848498ff7005e410a02dc013000a0004124823f0006014c01b805b0fba169c06e86910166037c08080710116020c14680630d9a033c4a2894b241223949aa91d280c716ac02c9201090a14a4014810d07ba158a02dc013000a037412480b322f646dc0dc8db1003203cc24140378026001406e82490d2208fc059874900ca049c04d917b221a3fec8db81b906ee00dc00c9157237a1ed412f820f216a087c9cb8f8880a702cc06f810107b6021404682a880930924059806f046a0a240a58068808b092411f868504a601140804001809600042208053002604dc92a800108820f7cabf84e9016616ac0e680490112010c1bf4049802600d406e8049074a337c76c8cd6809301bc8d14021849a0632000c005002604dc0248063030202cc161806b0206039400083770132016c22680212295016e0108fd68003004c0c081370002008402d406b802604dc024806301ba0604059806d1f82114403590fe80db004c09b804900c603740c080b3089611347e3806b8042073c0ae843f01cd018e002801304220b0c03183770249018ea6f80128093004c0028049221a08441bb82c322ad0126003823b026e06040bf80b30b56012403787dd00b2161421f80df0216040202cc51d23c101260c08137000e02cc010c611030e1f84034878f057a1b9c2b14007800e0014009802106ee0b0c04c402180420002003c0071f850116134805c806b04dc01a87cf041100fe06c9530806b0d340024023a0863fdc77c90928043004c7ef845522d5007e0828012800f004ca739106800b068409b8013000a001c1c3858b00364be449f846b062a03a41c1401b8026162c218818e800f004c068801e800b004c00280d1026e03842168195067a03741b1935710d625f43f986cd084900160098195000a001c264801b0a7e509448881c9088e0ae406f80e307b204041ed808514361102003c00703ba004c0058005026e107c26b858f06c6072c0ac9357085a10bc43583d9045225f46a1400b8a2a004a003c0130042162c97c8021026e01bc00381950016001418e804500b100860098005026e065400581a300de001c1f08161009210b41ec847d033646ea002c013026e06540028021026e065401184fb0017004c0058292804700140ee8013032a04dc010c31f0a2a107a002c013026e139c1d2800501f603b40038227207a01bc8b58ff1014e1f3c03180351181001609b80050412013c03180690222561c0b680210ede4c22010c013022a04441d2858f09ce135c34886bb0fc201ac110856f073610cc7b280bb00e6054c4208361225a0cbc26a400580260e940ca8137029e00fc2a38011000a11bc011806f20823dfc0108ff48047004c0ca813700c60444ac3806d0d224c243a4869f0ede008a036c0130f9e018c1a788b9109206540a781370222561c0b68115007e001423780110a8e0e942c784d700d610cc4608f9b14c23c62035c01311ce1f1a01fc013074a139c09b803f1ef6468c7f8807500de01a43e780630222054cabf914711821ee43d980ab233e1dcc001836880c7004c1d28195026e455482e88f916060cf201fc04b044200fc304860f0c2655fc12382490ee60944037824280c3044409a40598092111a029c0df07b50126009859302c2068c21881e5039218f4474896708ae1f541d187491cf60272022c01303460f6423e819b0315004e02280490182065409981370212068404981310a7e0ae41b1806325f2072c349855f03ae05142448c9501be004a024c19500a6012409b811a80a701246708137008a050c083810f0b4e10ac05f404980920114029805906ba2f0c4bd87f30d9a059c0a480df08420314051405980a60774103405380a601640eb8bb10245014e024801d0282045c0294059808a07740364049808a012409e81a103ba0242024c4e7040e0122022c137008a0d343e781f500b201140d08061032a04dc08d81172bbe014c0a0406180b2065403f40598342011402c80610f3602f409b80be80c3016403080b080b3061402c8061026e07c2030c04506aa4d7cab7813702a101660b9804506aa0d3402c93150d6621940e688b504fa0d24115823e80b301143cd80bd026e0552029c329016d01260d0807e808b04dc084858d026e04240ca92f9026500ae768802b2c1201147ec805320fa01248a6820d03c200447b080590d7e455c0ba874901a2113c07784450342)))) (q (q (ReplayFast.packedGroup 5 0x8fc0fd867f001e0254076808d010a02e413b400f802e07ec33f823f009600340d08195000e00ac007824b01ea09dc13c835100de0824035819303fa00d2007c017047e06840ca8007005600542a3806f001e3fea00ac01703f619fc11f800704ee080401d801b009100360ca80170d22001c015800d0c7a01f44a2894b251e007c01080970089003600b8099002203d407d8025047e07ec33f80150c2200bc01c8dfb1f323f0478a8fbd006202bc1cb803300a206dc0fc8fa31112488441b800d0b92044c03c4039813203d407d8017002200940fd867f005e08fc00a8611009a40a471290211e4e40741ba8031007223c405581a30176405c42081bb24421ecc2e285c8809b005c04c801101ea03ec01281fb014e013441e924103f201bc85f404d814e225c05d80391ea100be85e90251f8a3d540509110804b1a1411d804d035200948128fc5005e41d204cc017000e00ac886837501321a1402681a9220902663cd8e9d1d3608fc025861121f600c42459057057e0264885401780de005a015c05300ae0112009c02b0025005e00b8012806b00d40b7405f802600d402f401d8776004a002c01d000902c601a820a8147028c002407780ee0012056c1b9000902a601a81da814b004c0a38004813f0704009409d9a1a004a04dc1ad0009026601a88d6812f067c00240938196004a048d1550025023ea6680048117060c0094089a6d2004a043d1d30009020e1d6801280ff0e94009407b8866004a03ac58f002501b62c5801280d70ddc002406586e60012031c3550009016e22b801280b300d43ab405781c2004a02ac0dd0025014e0688012809300d46684045806a370a021c0351b9500ee01a8cdc806f00d45cd402d806a300a014c3570009008601a8c80803300d460f4009806a310a003c3d900030ae401a8007032a000400480190166001c09b81950002169c022837f012a021404680ed051a0f6c088843f025a00a408680491b621d2460c8935182d0066059801906fe169c0038043010a03b415183da803300d40038195000200261bf8095183d001e15c837f057200040ca80090492010c00385a70031001e00980dd05720024124804b0166001c22083df0519006601a81cd183d002600980190002065406e82b9006e0024010803b04420dfc016806500a500b600980dd047600b48848fc321f642ec1d483a50156305c05d81ff107a0334850402d800a004c11780dd06ee00b41d280ed182e084c05a4009800a44348bd91b706ee00248ab402181be004c15c8001032a037401b81870fc2014c02586910202008404183df085e110451f811111da305a029c0130032) (q (ReplayFast.packedGroup 4 0x3fc05980fb088200fc023828a801b000c004801f1222496402980a3001a04440078a1d2b0e01dc01487f3088205e40bb8c6d0d9a000402e83cb01f64e5460b400f83ba000a006c00303ba002400f891510ba244492c8053014614fc047802918f247b40ab807103aa305a005c48900a6015c0008c6f01263702004c029001606540d080091722006c09b8b9480130004244800b032a06840068b9900122e540368222801b04dc0018195001606845ca805300362e44000801128a62e4c9d4891124b214cc036879b13ae038c01492eb0fe61e243c586cd02e20034088958706b603ec9ca8b84801b014c9d489130c9214cc036800b034206544ec89d520ba13c404185cf24c60162005c00b026e06845d38137034200345f88173013602944bd850f1bd6021a006c2b9026e06840c281d1000203ec67081ab178900261ac8000800704dc15c81e7001e01b400193ad1226192448a800d032a015405180050032002402f8930801f00340ca8003004202a49ab8865241213ec3248911008602c404882b900c1003600681a1005900360d08195006e01b400193392759000e09b82b9000e00ac00b81950342003400786850476000c0d4815f0bde183c00a854701da092a00ac1a1032a008c07d804100ca00d4112825f0102463a007c017033a) (ReplayFast.packedGroup 3 0x2cc007801500ea01fc048809d13ce04443a4957f0ee61a4404f805b073601ecaae80bb10820d8403983d308010056006801519a5005e0068c19001a288400c8c6f013625e4479808b002d00660068a21000203ec00a4017812a005600180270ece11cc49081ef05110036004800d003e244c324891124b2014c051853f00da01dc047802925d647b43c08015022202245238569000e1d241828c71003a305200ac009003e244492c808f00ee014c05180170002004400a401798e2286460a832308b5005600480032b0e00a400f891124b21fcc36680770b4e014c05180ff01f602cc00a9395051a07b44904015982a))) (q (ReplayFast.packedGroup 2 0x9c87c40078342001c0088069000203d4027806b00ca004c189819500d200040e683111fde40ec846803d2321001e034827d032a00048bd8311015900060ca81a1000600342d3800103d6009c059842a8003000c004801726ae219c42e88e110ca192447588b502e6018c0988001000e12242a180ff01f6) (q (ReplayFast.packedGroup 1 0xcbc00180270166169c142876f018607341508473047e1aec35487dd0ace48040ad4007800e06540054007800206540038311032a01a4000852d00ce) (ReplayFast.packedGroup 0 0x4dc0038001032a00140018c1919c203f2002c009000a001c00080fd0007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37072 : (runProg 6 (evenMask 217) (s37072,get4 s37072 0) p37072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R (R Z7033 u64 64) u70 70),(R u1 Z3 1)⟩,⟨Z1019,(R Z4195 u22 22),Z1019,Z1019⟩,⟨Z1859,Z5048,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z6062 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3505,(R Z7454 u94 94),(R (R Z167 u8 8) u20 20)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z4580,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2044,Z5305,Z2044,Z2044⟩,⟨(R u113 Z2712 113),Z6438,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3716,Z7670,(R Z402 u70 70)⟩,⟨Z1411,(R Z4782 u8 8),Z1411,Z1411⟩,⟨(R u43 Z2212 43),(R Z5473 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2861 u64 64),Z6646,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3898,(R (R Z7790 u64 64) u94 94),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4899 u8 8),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),Z5786,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,Z7111,(R u65 Z29 65)⟩,⟨Z1036,Z4234,Z1036,Z1036⟩,⟨Z1883,(R Z5210 u22 22),Z1883,Z1883⟩,⟨(R u49 Z2579 49),Z6116,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z3559,Z7506,Z192⟩,⟨Z1242,Z4628,Z1242,Z1242⟩,⟨(R Z2075 u8 8),(R Z5355 u20 20),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R Z2760 u22 22),Z6478,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3767,(R Z7702 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1447,(R (R Z4806 u8 8) u22 22),Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R Z5496 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2881,(R (R Z6730 u64 64) u70 70),Z2881,Z2881⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z3992 u8 8) u22 22),Z7820,(R u80 (R u78 Z814 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4942 u20 20),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5809,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3067,(R Z6902 u70 70),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R Z7157 u64 64),(R u65 Z63 65)⟩,⟨(R Z1143 u94 94),(R Z4292 u20 20),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1939,Z5255,Z1939,Z1939⟩,⟨(R Z2650 u20 20),Z6298,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3603,Z7584,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1343 90),Z4696,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2091,(R Z5391 u20 20),Z2091,Z2091⟩,⟨Z2781,Z6542,Z2781,Z2781⟩⟩,⟨⟨(R u107 Z548 107),Z3823,Z7745,(R u107 Z548 107)⟩,⟨(R u29 Z1477 29),(R Z4861 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u43 Z2250 43),Z5685,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2930 113),(R Z6797 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4031 u8 8),Z7843,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z4994,Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z5844,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3101,(R Z6975 u70 70),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R (R Z7264 u64 64) u94 94),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R Z4360 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1986,Z5283,Z1986,Z1986⟩,⟨Z2672,(R Z6366 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u87 Z340 87),Z3654,Z7646,(R u87 Z340 87)⟩,⟨Z1369,(R Z4745 u8 8),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5444 u22 22),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,(R Z6580 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u80 Z596 80),Z3863,(R Z7769 u94 94),(R u80 Z596 80)⟩,⟨(R u63 (R u29 Z1585 29) 63),(R Z4879 u8 8),(R u63 (R u29 Z1585 29) 63),(R u63 (R u29 Z1585 29) 63)⟩,⟨(R u45 Z2306 45),Z5762,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2975,(R Z6847 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4088,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1830 107),Z5025,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),Z5990,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3195,(R (R Z7004 u70 70) u94 94),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3310,Z7047,(R u1 Z9 1)⟩,⟨Z1024,Z4214,Z1024,Z1024⟩,⟨Z1864,Z5054,Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R Z6070 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,Z3521,(R (R Z7460 u64 64) u94 94),Z177⟩,⟨(R u87 Z1228 87),Z4597,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2049,(R (R Z5315 u20 20) u22 22),Z2049,Z2049⟩,⟨(R u113 Z2719 113),Z6450,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3737,Z7675,(R u65 Z434 65)⟩,⟨Z1420,(R (R Z4790 u8 8) u20 20),Z1420,Z1420⟩,⟨(R u43 Z2218 43),(R Z5477 u22 22),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2869,(R Z6700 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z3973 u8 8),(R (R Z7795 u64 64) u94 94),(R (R Z747 u16 16) u47 47)⟩,⟨(R u80 Z1661 80),Z4925,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 Z2330 45),Z5792,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z6873 u64 64),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R Z7117 u64 64),(R u65 Z34 65)⟩,⟨Z1041,Z4239,Z1041,Z1041⟩,⟨Z1887,(R Z5215 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2602 113),Z6130,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3575,(R Z7534 u94 94),(R u1 Z199 1)⟩,⟨Z1254,Z4640,Z1254,Z1254⟩,⟨Z2079,(R Z5361 u20 20),Z2079,Z2079⟩,⟨Z2769,(R Z6490 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z503 78),Z3793,(R Z7722 u64 64),(R u78 Z503 78)⟩,⟨(R u90 Z1451 90),(R (R Z4810 u8 8) u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2238 107),(R Z5501 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2885,Z6741,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4010 u8 8),(R Z7826 u64 64),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1744,(R Z4949 u20 20),Z1744,Z1744⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5817,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3077 u64 64),(R (R Z6916 u64 64) u70 70),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z7164,(R u65 Z70 65)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4330 u22 22),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1950,Z5270,Z1950,Z1950⟩,⟨(R Z2654 u20 20),Z6312,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z315,Z3616,(R (R Z7604 u64 64) u94 94),Z315⟩,⟨(R u90 Z1353 90),Z4713,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2096,(R Z5395 u20 20),Z2096,Z2096⟩,⟨Z2785,Z6552,Z2785,Z2785⟩⟩,⟨⟨(R u107 Z557 107),Z3830,Z7750,(R u107 Z557 107)⟩,⟨(R (R u29 Z1490 29) u61 61),(R Z4865 u8 8),(R (R u29 Z1490 29) u61 61),(R (R u29 Z1490 29) u61 61)⟩,⟨(R u107 Z2270 107),Z5699,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4038 u8 8),(R Z7850 u64 64),(R (R Z906 u20 20) u22 22)⟩,⟨Z1781,Z5000,Z1781,Z1781⟩,⟨(R u49 Z2496 49),Z5854,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3137 109),(R Z6979 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7281,(R u65 Z127 65)⟩,⟨(R u87 Z1190 87),Z4504,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1993 u70 70),Z5289,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2676,(R Z6400 u64 64),Z2676,Z2676⟩⟩,⟨⟨(R u87 Z346 87),Z3671,(R Z7653 u94 94),(R u87 Z346 87)⟩,⟨Z1383,(R Z4749 u8 8),Z1383,Z1383⟩,⟨Z2174,(R Z5449 u22 22),Z2174,Z2174⟩,⟨(R Z2834 u127 127),(R Z6588 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u80 Z609 80),Z3874,(R (R Z7775 u64 64) u94 94),(R u80 Z609 80)⟩,⟨(R u87 Z1606 87),(R Z4884 u8 8),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2313 109),Z5768,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u90 Z2982 90),(R Z6851 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u87 Z968 87),Z4100,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1841,Z5031,Z1841,Z1841⟩,⟨(R u113 Z2519 113),Z6006,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3208 u94 94),(R (R (R Z7008 u64 64) u70 70) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u127 127),Z7075,(R u65 Z20 65)⟩,⟨Z1028,Z4219,Z1028,Z1028⟩,⟨Z1873,(R Z5199 u20 20),Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R Z6084 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z3545,Z7471,Z182⟩,⟨(R u87 Z1232 87),Z4604,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2054,(R (R Z5320 u20 20) u22 22),Z2054,Z2054⟩,⟨Z2734,(R Z6460 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z459,Z3758,Z7679,Z459⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z4794 u8 8) u20 20),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z5483 u22 22),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2873,(R Z6713 u70 70),Z2873,Z2873⟩⟩,⟨⟨Z776,(R Z3981 u8 8),(R Z7802 u64 64),Z776⟩,⟨(R u80 Z1671 80),Z4930,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u45 Z2335 45),Z5798,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3033 107),(R Z6880 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R Z7136 u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z1072 87),Z4248,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1892 45),(R Z5219 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),Z6140,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3585,Z7540,(R u1 Z213 1)⟩,⟨(R u90 Z1290 90),Z4660,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2083,(R Z5378 u20 20),Z2083,Z2083⟩,⟨Z2773,Z6506,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z519 43),Z3800,(R Z7736 u94 94),(R u43 Z519 43)⟩,⟨(R u90 Z1455 90),(R Z4841 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2242,Z5666,Z2242,Z2242⟩,⟨Z2890,(R Z6747 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z828 80),(R Z4019 u8 8),Z7833,(R u80 Z828 80)⟩,⟨Z1755,(R Z4957 u22 22),Z1755,Z1755⟩,⟨(R (R Z2456 u47 47) u64 64),Z5824,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3089,(R Z6939 u70 70),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,Z7190,(R u1 Z89 1)⟩,⟨(R u87 Z1178 87),(R Z4338 u22 22),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1959,Z5274,Z1959,Z1959⟩,⟨Z2662,Z6332,Z2662,Z2662⟩⟩,⟨⟨(R Z326 u23 23),Z3632,Z7613,(R Z326 u23 23)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4734 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2100,(R Z5401 u20 20),Z2100,Z2100⟩,⟨(R u63 Z2792 63),(R Z6565 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z568,Z3845,Z7755,Z568⟩,⟨Z1572,(R Z4870 u8 8),Z1572,Z1572⟩,⟨(R u107 Z2274 107),Z5705,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2958,Z6822,Z2958,Z2958⟩⟩,⟨⟨Z922,(R Z4043 u8 8),Z922,Z922⟩,⟨(R u43 Z1792 43),Z5016,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2506 113),Z5860,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3176,(R Z6994 u70 70),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7427,Z141⟩,⟨(R u87 Z1194 87),Z4560,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,Z5295,Z2006,Z2006⟩,⟨Z2680,(R Z6414 u94 94),Z2680,Z2680⟩⟩,⟨⟨Z386,Z3683,(R Z7657 u94 94),Z386⟩,⟨Z1391,(R Z4774 u8 8),Z1391,Z1391⟩,⟨Z2178,(R Z5464 u22 22),Z2178,Z2178⟩,⟨Z2844,(R Z6596 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z633 45),Z3880,(R Z7779 u94 94),(R u45 Z633 45)⟩,⟨Z1626,(R Z4889 u8 8),Z1626,Z1626⟩,⟨(R u109 Z2317 109),Z5775,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2986,Z6856,Z2986,Z2986⟩⟩,⟨⟨(R u87 Z979 87),Z4108,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1849,Z5037,Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R Z6044 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7016 u70 70),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7088,(R u65 Z24 65)⟩,⟨Z1032,Z4226,Z1032,Z1032⟩,⟨Z1877,(R Z5203 u20 20),Z1877,Z1877⟩,⟨Z2575,(R Z6096 u70 70),Z2575,Z2575⟩⟩,⟨⟨Z188,Z3551,Z7477,Z188⟩,⟨(R u87 Z1237 87),Z4624,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2061,(R (R Z5324 u20 20) u22 22),Z2061,Z2061⟩,⟨(R Z2756 u22 22),Z6469,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3762,(R Z7686 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),(R (R Z4801 u8 8) u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2229 107),(R Z5488 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2877,(R Z6724 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z3986 u8 8) u20 20),(R Z7814 u64 64),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4934,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2358 109),Z5804,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3047 u127 127),(R Z6889 u70 70),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7147,(R u1 Z42 1)⟩,⟨Z1125,(R Z4268 u20 20),Z1125,Z1125⟩,⟨(R u109 Z1924 109),Z5250,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3598,Z7568,(R Z244 u70 70)⟩,⟨(R u90 Z1336 90),Z4680,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2087,(R Z5385 u20 20),Z2087,Z2087⟩,⟨Z2777,(R Z6532 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z530 43),Z3814,Z7741,(R u43 Z530 43)⟩,⟨(R u29 Z1469 29),(R Z4846 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u43 Z2246 43),Z5675,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u49 Z2895 49),(R Z6784 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4026 u8 8),Z7837,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R Z4963 u22 22),Z1770,Z1770⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5829,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3096,(R (R Z6950 u70 70) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3418,(R Z7237 u64 64),(R u1 Z102 1)⟩,⟨(R u87 Z1182 87),(R Z4348 u22 22),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1966,Z5279,Z1966,Z1966⟩,⟨Z2667,Z6356,Z2667,Z2667⟩⟩,⟨⟨Z333,Z3639,(R Z7634 u94 94),Z333⟩,⟨Z1365,(R Z4741 u8 8),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5408 u20 20),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u63 Z2804 63),(R Z6572 u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z588 u16 16),Z3858,Z7760,(R Z588 u16 16)⟩,⟨Z1578,(R Z4874 u8 8),Z1578,Z1578⟩,⟨Z2294,Z5757,Z2294,Z2294⟩,⟨(R Z2970 u26 26),(R Z6828 u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z927 90),Z4055,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u107 Z1818 107),Z5021,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),Z5869,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7000 u64 64) u70 70),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3498,Z7432,(R Z163 u8 8)⟩,⟨(R u87 Z1198 87),Z4570,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2021 u47 47),Z5300,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u49 Z2688 49),Z6422,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u80 Z396 80),Z3707,(R Z7666 u64 64),(R u80 Z396 80)⟩,⟨Z1407,(R Z4778 u8 8),Z1407,Z1407⟩,⟨Z2203,(R Z5468 u22 22),Z2203,Z2203⟩,⟨Z2852,Z6616,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3884,(R Z7784 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1647 u64 64),(R Z4894 u8 8),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2322 109),Z5780,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2990 90),(R Z6862 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z986,(R Z4191 u20 20),Z986,Z986⟩,⟨Z1854,Z5043,Z1854,Z1854⟩,⟨(R u49 Z2527 49),(R Z6054 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3302,(R Z7024 u70 70),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3307,(R (R Z7035 u64 64) u70 70),(R u1 Z4 1)⟩,⟨Z1020,(R Z4196 u22 22),Z1020,Z1020⟩,⟨Z1861,Z5049,Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R Z6064 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z173,Z3506,(R Z7455 u94 94),Z173⟩,⟨(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),Z4584,(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2046,Z5307,Z2046,Z2046⟩,⟨(R u113 Z2713 113),Z6442,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3719,(R Z7672 u64 64),Z406⟩,⟨Z1412,(R (R (R Z4784 u8 8) u20 20) u22 22),Z1412,Z1412⟩,⟨(R u43 Z2213 43),(R Z5474 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2866 u64 64),(R Z6650 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3906,(R Z7791 u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u80 Z1657 80),(R Z4901 u8 8),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2327 109),Z5789,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3002 43),Z6870,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z7112,(R u65 Z30 65)⟩,⟨Z1037,Z4236,Z1037,Z1037⟩,⟨Z1884,(R Z5212 u22 22),Z1884,Z1884⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z193,Z3560,Z7523,Z193⟩,⟨Z1243,Z4630,Z1243,Z1243⟩,⟨Z2076,(R Z5357 u20 20),Z2076,Z2076⟩,⟨Z2762,Z6484,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z498 78),Z3769,(R (R Z7704 u64 64) u94 94),(R u78 Z498 78)⟩,⟨Z1448,(R (R Z4807 u8 8) u22 22),Z1448,Z1448⟩,⟨(R u107 Z2235 107),(R Z5497 u22 22),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2882,Z6733,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4002 u8 8),(R Z7822 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1731,(R Z4944 u20 20),Z1731,Z1731⟩,⟨(R u109 Z2363 109),Z5811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3073 u64 64),(R Z6905 u70 70),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,Z7158,(R u65 Z64 65)⟩,⟨(R Z1144 u70 70),(R Z4296 u20 20),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1943,Z5256,Z1943,Z1943⟩,⟨(R Z2651 u20 20),Z6302,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3613,(R Z7587 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1347 90),Z4700,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2092,(R Z5392 u20 20),Z2092,Z2092⟩,⟨Z2782,Z6544,Z2782,Z2782⟩⟩,⟨⟨(R u107 Z551 107),Z3825,Z7746,(R u107 Z551 107)⟩,⟨(R u29 Z1480 29),(R Z4862 u8 8),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u43 Z2251 43),Z5694,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2934 113),Z6800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,(R Z4032 u8 8),(R Z7845 u64 64),Z883⟩,⟨Z1778,Z4996,Z1778,Z1778⟩,⟨(R u49 Z2492 49),Z5845,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3102,(R Z6976 u70 70),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z7278,(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),Z4480,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1990,Z5285,Z1990,Z1990⟩,⟨Z2673,(R Z6368 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u87 Z342 87),Z3656,Z7647,(R u87 Z342 87)⟩,⟨Z1371,(R Z4746 u8 8),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5445 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2820 87),(R Z6584 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u80 Z602 80),Z3866,(R Z7770 u94 94),(R u80 Z602 80)⟩,⟨(R u63 (R u29 Z1588 29) 63),(R Z4880 u8 8),(R u63 (R u29 Z1588 29) 63),(R u63 (R u29 Z1588 29) 63)⟩,⟨(R u45 Z2308 45),Z5763,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2976 90),(R Z6848 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4092,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1833,Z5026,Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z5992,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3205,(R (R Z7005 u70 70) u94 94),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3311 u127 127),(R Z7052 u64 64),(R u1 Z12 1)⟩,⟨Z1025,Z4216,Z1025,Z1025⟩,⟨Z1866,(R (R Z5193 u20 20) u22 22),Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z6072 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,Z3522,Z7463,Z179⟩,⟨(R u87 Z1229 87),Z4599,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2050,(R (R Z5317 u20 20) u22 22),Z2050,Z2050⟩,⟨(R u113 Z2720 113),Z6454,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3739,Z7676,(R u65 Z437 65)⟩,⟨Z1423,(R (R Z4791 u8 8) u20 20),Z1423,Z1423⟩,⟨(R u43 Z2222 43),(R Z5479 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2870,(R Z6708 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z3974 u8 8),(R (R Z7796 u64 64) u94 94),(R (R Z748 u16 16) u47 47)⟩,⟨(R u80 Z1668 80),Z4927,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 Z2331 45),Z5793,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z6874,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3331,Z7122,Z35⟩,⟨Z1042,Z4240,Z1042,Z1042⟩,⟨Z1888,(R Z5216 u22 22),Z1888,Z1888⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,(R Z7535 u94 94),(R u1 Z200 1)⟩,⟨(R Z1278 u26 26),Z4644,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2080,(R Z5374 u20 20),Z2080,Z2080⟩,⟨Z2770,(R Z6492 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3794,(R Z7733 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1452 90),(R (R Z4811 u8 8) u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2239 107),(R Z5503 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2886,Z6742,Z2886,Z2886⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4011 u8 8),(R Z7829 u64 64),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1745,(R Z4950 u20 20),Z1745,Z1745⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5819,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3078 u64 64),(R Z6932 u70 70),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R Z7166 u64 64),(R u65 Z71 65)⟩,⟨(R u87 Z1175 87),(R Z4331 u22 22),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1955,Z5271,Z1955,Z1955⟩,⟨Z2659,(R Z6316 u94 94),Z2659,Z2659⟩⟩,⟨⟨Z318,Z3618,Z7608,Z318⟩,⟨(R (R u90 Z1354 90) u94 94),Z4715,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2097,(R Z5398 u20 20),Z2097,Z2097⟩,⟨Z2786,Z6554,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z558 107),Z3831,Z7751,(R u107 Z558 107)⟩,⟨(R (R u29 Z1492 29) u61 61),(R Z4866 u8 8),(R (R u29 Z1492 29) u61 61),(R (R u29 Z1492 29) u61 61)⟩,⟨(R u107 Z2271 107),Z5700,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2947,Z6813,Z2947,Z2947⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4039 u8 8),(R Z7851 u64 64),(R (R Z908 u22 22) u26 26)⟩,⟨Z1782,Z5013,Z1782,Z1782⟩,⟨(R u49 Z2497 49),Z5855,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 Z3139 109),(R (R Z6981 u64 64) u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R Z7282 u64 64),(R u65 Z128 65)⟩,⟨(R u87 Z1191 87),Z4508,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1994 u70 70),Z5290,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2677,Z6402,Z2677,Z2677⟩⟩,⟨⟨Z348,Z3672,(R Z7654 u94 94),Z348⟩,⟨Z1385,(R (R Z4768 u8 8) u20 20),Z1385,Z1385⟩,⟨Z2175,(R Z5450 u22 22),Z2175,Z2175⟩,⟨Z2840,(R Z6590 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z615,Z3875,(R Z7776 u94 94),Z615⟩,⟨(R u87 Z1615 87),(R Z4885 u8 8),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2314 109),Z5769,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2983,(R Z6852 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u87 Z969 87),Z4102,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1843,Z5033,Z1843,Z1843⟩,⟨(R u113 Z2520 113),Z6008,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3209 u94 94),(R Z7010 u70 70),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u127 127),Z7076,(R u65 Z21 65)⟩,⟨Z1029,Z4220,Z1029,Z1029⟩,⟨Z1874,(R Z5200 u20 20),Z1874,Z1874⟩,⟨(R u113 Z2556 113),(R Z6088 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z3546,Z7474,Z185⟩,⟨(R u87 Z1233 87),Z4608,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2055,(R (R Z5321 u20 20) u22 22),Z2055,Z2055⟩,⟨Z2745,Z6464,Z2745,Z2745⟩⟩,⟨⟨Z463,Z3759,(R Z7681 u64 64),Z463⟩,⟨(R (R Z1437 u20 20) u26 26),(R (R Z4795 u8 8) u20 20),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2226 107),(R Z5484 u22 22),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2874,(R Z6716 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z3982 u8 8),Z7803,(R u80 (R u78 Z804 78) 80)⟩,⟨(R Z1673 u94 94),Z4931,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u45 Z2337 45),Z5799,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3035 107),(R Z6883 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7140 u94 94),(R u1 Z39 1)⟩,⟨Z1078,(R Z4265 u20 20),Z1078,Z1078⟩,⟨(R u45 Z1899 45),(R Z5220 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2613 113),Z6145,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R Z7545 u64 64),(R u65 Z232 65)⟩,⟨Z1296,Z4664,Z1296,Z1296⟩,⟨Z2084,(R Z5379 u20 20),Z2084,Z2084⟩,⟨Z2774,Z6518,Z2774,Z2774⟩⟩,⟨⟨(R u43 Z521 43),Z3810,(R Z7737 u94 94),(R u43 Z521 43)⟩,⟨Z1464,(R Z4843 u8 8),Z1464,Z1464⟩,⟨(R u43 Z2243 43),Z5667,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2891,Z6758,Z2891,Z2891⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4020 u8 8),Z7834,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z4960 u22 22),Z1756,Z1756⟩,⟨(R (R Z2457 u16 16) u47 47),Z5825,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3091,(R Z6940 u70 70),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,Z7195,(R u1 Z91 1)⟩,⟨(R u87 Z1179 87),(R Z4340 u22 22),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1961,Z5275,Z1961,Z1961⟩,⟨Z2663,Z6340,Z2663,Z2663⟩⟩,⟨⟨(R u87 Z329 87),Z3633,Z7618,(R u87 Z329 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4735 u8 8) u20 20),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2101,(R Z5403 u20 20),Z2101,Z2101⟩,⟨Z2793,(R Z6566 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z579,Z3847,Z7756,Z579⟩,⟨(R u29 Z1573 29),(R Z4871 u8 8),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2276 107),Z5754,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2960,Z6823,Z2960,Z2960⟩⟩,⟨⟨(R u90 Z923 90),(R Z4044 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u43 Z1793 43),Z5017,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2507 113),Z5863,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3177,(R Z6995 u70 70),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z150,Z3493,Z7428,Z150⟩,⟨(R u87 Z1195 87),Z4564,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2017 u47 47),Z5296,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2681,(R Z6416 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z387 80),Z3684,(R (R Z7659 u64 64) u94 94),(R u80 Z387 80)⟩,⟨Z1394,(R Z4775 u8 8),Z1394,Z1394⟩,⟨Z2196,(R Z5465 u22 22),Z2196,Z2196⟩,⟨Z2846,(R (R Z6597 u64 64) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3881,(R (R Z7781 u64 64) u94 94),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1627,(R Z4890 u8 8),Z1627,Z1627⟩,⟨(R u109 Z2319 109),Z5776,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2987 90),Z6857,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u87 Z980 87),Z4112,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1850,Z5038,Z1850,Z1850⟩,⟨(R u49 Z2524 49),(R Z6048 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7019 u70 70),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,Z7089,(R u65 Z25 65)⟩,⟨Z1033,Z4228,Z1033,Z1033⟩,⟨Z1878,(R Z5204 u20 20),Z1878,Z1878⟩,⟨(R u49 Z2576 49),(R (R Z6098 u64 64) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3553,(R Z7478 u64 64),Z189⟩,⟨Z1238,Z4625,Z1238,Z1238⟩,⟨Z2063,(R (R Z5325 u20 20) u22 22),Z2063,Z2063⟩,⟨(R Z2757 u22 22),Z6470,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3763,(R Z7687 u64 64),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1443 90),(R (R Z4803 u8 8) u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2230 107),(R Z5489 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2878,(R Z6725 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z3987 u8 8) u20 20),(R Z7816 u64 64),(R u80 Z808 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4935,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5805,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3052,(R Z6894 u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R Z7151 u64 64),(R u1 Z43 1)⟩,⟨Z1128,(R Z4273 u20 20),Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5252,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,(R Z6198 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3599,Z7572,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1337 90),Z4684,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2088,(R Z5386 u20 20),Z2088,Z2088⟩,⟨Z2778,(R Z6534 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z531 43),Z3816,Z7742,(R u43 Z531 43)⟩,⟨(R u29 Z1471 29),(R Z4847 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u43 Z2247 43),Z5678,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2902 49),Z6786,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4028 u8 8),(R Z7839 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,(R Z4964 u22 22),Z1771,Z1771⟩,⟨(R u80 Z2481 80),Z5830,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3097,(R Z6951 u70 70),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,Z7251,(R u1 Z104 1)⟩,⟨(R u87 Z1183 87),(R Z4350 u22 22),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1969,Z5280,Z1969,Z1969⟩,⟨Z2668,Z6358,Z2668,Z2668⟩⟩,⟨⟨(R u87 Z334 87),Z3641,Z7637,(R u87 Z334 87)⟩,⟨Z1366,(R Z4742 u8 8),Z1366,Z1366⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5409 u20 20),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2810 u23 23),(R Z6574 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z589,Z3859,(R Z7762 u64 64),Z589⟩,⟨(R u63 Z1579 63),(R Z4876 u8 8),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2298 45),Z5758,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2971 u26 26),Z6833,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z932,Z4056,Z932,Z932⟩,⟨(R u107 Z1819 107),Z5022,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R Z5956 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7001 u70 70) u94 94),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3500,(R Z7433 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨(R u87 Z1199 87),Z4572,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2022 u47 47),Z5301,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u49 Z2694 49),Z6426,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z397 80),Z3708,Z7667,(R u80 Z397 80)⟩,⟨Z1408,(R Z4779 u8 8),Z1408,Z1408⟩,⟨Z2204,(R Z5469 u22 22),Z2204,Z2204⟩,⟨Z2853,Z6620,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z657 109),Z3885,(R (R Z7786 u64 64) u94 94),(R u109 Z657 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z4895 u8 8),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z5781,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2991 90),Z6863,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z1016,(R Z4192 u20 20),Z1016,Z1016⟩,⟨Z1856,Z5044,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6056 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3303,(R (R Z7026 u64 64) u70 70),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3308,(R (R Z7036 u64 64) u70 70),(R u1 Z5 1)⟩,⟨Z1022,Z4206,Z1022,Z1022⟩,⟨Z1862,Z5051,Z1862,Z1862⟩,⟨(R u113 Z2549 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z174,Z3517,(R Z7456 u94 94),Z174⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),Z4592,(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨Z2047,Z5308,Z2047,Z2047⟩,⟨(R u113 Z2714 113),(R Z6446 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3733,Z7673,(R u1 Z408 1)⟩,⟨Z1413,(R (R Z4787 u8 8) u20 20),Z1413,Z1413⟩,⟨(R u43 Z2214 43),(R Z5475 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2867,(R Z6672 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z724,Z3926,(R Z7792 u94 94),Z724⟩,⟨Z1658,(R Z4921 u20 20),Z1658,Z1658⟩,⟨(R u109 Z2328 109),Z5790,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6871,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7113,(R u65 Z31 65)⟩,⟨Z1038,Z4237,Z1038,Z1038⟩,⟨Z1885,(R Z5213 u22 22),Z1885,Z1885⟩,⟨(R u49 Z2590 49),Z6124,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3572,(R Z7531 u94 94),Z194⟩,⟨Z1245,Z4632,Z1245,Z1245⟩,⟨Z2077,(R Z5358 u20 20),Z2077,Z2077⟩,⟨Z2764,Z6486,Z2764,Z2764⟩⟩,⟨⟨(R u90 Z499 90),Z3771,Z7708,(R u90 Z499 90)⟩,⟨Z1449,(R (R Z4808 u8 8) u22 22),Z1449,Z1449⟩,⟨(R u107 Z2236 107),(R Z5499 u22 22),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2883,Z6734,Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4003 u8 8),Z7824,(R u80 (R u78 Z816 78) 80)⟩,⟨Z1742,(R Z4946 u20 20),Z1742,Z1742⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5812,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3074 u64 64),(R (R Z6908 u70 70) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,Z7161,(R u65 Z65 65)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4308 u20 20),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1947,Z5268,Z1947,Z1947⟩,⟨(R Z2652 u20 20),Z6304,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3614,(R Z7596 u64 64),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u90 Z1348 90),Z4704,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2093,(R Z5393 u20 20),Z2093,Z2093⟩,⟨Z2783,Z6546,Z2783,Z2783⟩⟩,⟨⟨(R u107 Z554 107),Z3826,(R Z7747 u64 64),(R u107 Z554 107)⟩,⟨(R (R u29 Z1488 29) u61 61),(R Z4863 u8 8),(R (R u29 Z1488 29) u61 61),(R (R u29 Z1488 29) u61 61)⟩,⟨(R u43 Z2252 43),Z5696,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2937 113),(R Z6809 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4035 u8 8),(R Z7847 u64 64),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1779,Z4997,Z1779,Z1779⟩,⟨(R u49 Z2494 49),Z5850,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3103,(R Z6977 u70 70),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z7279,(R u65 Z125 65)⟩,⟨(R u87 Z1188 87),Z4488,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1991 u70 70),Z5286,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2674,Z6372,Z2674,Z2674⟩⟩,⟨⟨(R u87 Z343 87),Z3658,Z7649,(R u87 Z343 87)⟩,⟨Z1381,(R Z4747 u8 8),Z1381,Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5446 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2823 87),(R Z6585 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z605,Z3868,(R Z7771 u94 94),Z605⟩,⟨(R u63 Z1591 63),(R Z4881 u8 8),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u45 Z2310 45),Z5765,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2978,(R Z6849 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z960 u20 20),Z4096,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z5027,Z1837,Z1837⟩,⟨(R u113 Z2517 113),(R Z5994 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3206 u94 94),(R (R Z7006 u70 70) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3312 u127 127),Z7068,(R u1 Z18 1)⟩,⟨Z1026,Z4217,Z1026,Z1026⟩,⟨Z1867,(R Z5196 u20 20),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R Z6076 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,Z3524,(R Z7467 u64 64),Z180⟩,⟨(R u87 Z1230 87),Z4600,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2051,(R (R Z5318 u20 20) u22 22),Z2051,Z2051⟩,⟨(R u113 Z2726 113),Z6456,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R Z7677 u64 64),(R u65 Z440 65)⟩,⟨Z1432,(R (R Z4792 u8 8) u20 20),Z1432,Z1432⟩,⟨(R u43 Z2223 43),(R Z5481 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2871,(R Z6710 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z3975 u8 8),Z7797,(R (R Z749 u16 16) u47 47)⟩,⟨Z1669,Z4928,Z1669,Z1669⟩,⟨(R u45 Z2332 45),Z5796,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6875,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z7129,(R u1 Z36 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4244,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1889,(R Z5217 u22 22),Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z6134 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3581,(R Z7536 u94 94),(R u1 Z201 1)⟩,⟨(R u90 Z1283 90),Z4652,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2081,(R Z5376 u20 20),Z2081,Z2081⟩,⟨Z2771,Z6494,Z2771,Z2771⟩⟩,⟨⟨(R u90 Z505 90),Z3795,(R Z7734 u94 94),(R u90 Z505 90)⟩,⟨(R u90 Z1453 90),(R Z4839 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2240 107),(R Z5506 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2888,Z6745,Z2888,Z2888⟩⟩,⟨⟨(R u80 Z821 80),(R Z4012 u8 8),(R Z7831 u64 64),(R u80 Z821 80)⟩,⟨Z1748,(R Z4954 u22 22),Z1748,Z1748⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5821,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3083,(R Z6934 u70 70),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3385,Z7167,(R Z87 u70 70)⟩,⟨(R u87 Z1176 87),(R Z4332 u22 22),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1956,Z5272,Z1956,Z1956⟩,⟨Z2660,Z6320,Z2660,Z2660⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3619,(R Z7611 u64 64),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R u90 Z1355 90) u94 94),Z4716,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2098,(R Z5399 u20 20),Z2098,Z2098⟩,⟨Z2787,Z6558,Z2787,Z2787⟩⟩,⟨⟨Z559,Z3842,(R Z7753 u64 64),Z559⟩,⟨(R u29 Z1523 29),(R Z4868 u8 8),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2272 107),Z5702,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2952,(R Z6820 u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u90 Z920 90),(R Z4040 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1784,Z5014,Z1784,Z1784⟩,⟨(R u49 Z2499 49),Z5857,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3153 u93 93) u127 127),(R (R Z6992 u70 70) u94 94),(R (R Z3153 u93 93) u127 127),(R (R Z3153 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z7404,(R u65 Z130 65)⟩,⟨(R u87 Z1192 87),Z4554,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z1995 u70 70),Z5292,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2678,Z6406,Z2678,Z2678⟩⟩,⟨⟨(R u80 Z384 80),Z3675,(R Z7655 u94 94),(R u80 Z384 80)⟩,⟨Z1387,(R (R Z4769 u8 8) u22 22),Z1387,Z1387⟩,⟨Z2176,(R Z5451 u22 22),Z2176,Z2176⟩,⟨Z2841,(R Z6592 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z618,Z3878,(R Z7777 u94 94),Z618⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z4886 u8 8),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u109 Z2315 109),Z5770,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2984,(R Z6853 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z970,Z4104,Z970,Z970⟩,⟨Z1844,Z5034,Z1844,Z1844⟩,⟨(R u113 Z2521 113),(R Z6032 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u94 94),(R Z7011 u70 70),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3316,Z7079,(R u65 Z22 65)⟩,⟨Z1030,Z4222,Z1030,Z1030⟩,⟨Z1875,(R Z5201 u20 20),Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R Z6092 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z3547,Z7475,Z186⟩,⟨(R u87 Z1234 87),Z4612,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2057,(R (R Z5322 u20 20) u22 22),Z2057,Z2057⟩,⟨Z2748,Z6466,Z2748,Z2748⟩⟩,⟨⟨Z474,Z3760,Z7682,Z474⟩,⟨(R u90 Z1440 90),(R (R Z4796 u8 8) u20 20),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2227 107),(R Z5485 u22 22),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2875,(R Z6719 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z3983 u8 8),(R Z7807 u64 64),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1678,Z4932,Z1678,Z1678⟩,⟨(R u109 Z2356 109),Z5802,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3041 107),(R Z6886 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R Z7141 u94 94),(R u1 Z40 1)⟩,⟨(R Z1093 u93 93),(R Z4266 u20 20),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1913,Z5248,Z1913,Z1913⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R Z7556 u64 64),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),Z4668,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2085,(R Z5380 u20 20),Z2085,Z2085⟩,⟨Z2775,Z6522,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z522 43),Z3811,(R Z7738 u94 94),(R u43 Z522 43)⟩,⟨(R u29 Z1467 29),(R Z4844 u8 8),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2244 43),Z5668,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2892,Z6779,Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4023 u8 8),Z7835,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R Z4961 u22 22),Z1768,Z1768⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z5826,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3093,(R Z6941 u70 70),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3415,Z7209,(R u1 Z92 1)⟩,⟨(R u87 Z1180 87),(R Z4344 u22 22),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1962,Z5277,Z1962,Z1962⟩,⟨Z2665,(R Z6348 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z330,Z3635,(R Z7622 u64 64),Z330⟩,⟨Z1360,(R (R Z4736 u8 8) u22 22),Z1360,Z1360⟩,⟨Z2102,(R Z5404 u20 20),Z2102,Z2102⟩,⟨(R u63 Z2795 63),(R Z6568 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z585,Z3848,Z7757,Z585⟩,⟨(R u29 Z1575 29),(R Z4872 u8 8),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2277 107),Z5755,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2963,Z6824,Z2963,Z2963⟩⟩,⟨⟨(R u90 Z924 90),Z4053,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u43 Z1802 43),Z5018,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6997 u70 70),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z156,Z3495,Z7429,Z156⟩,⟨(R u87 Z1196 87),Z4566,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2018 u47 47),Z5298,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u49 Z2682 49),Z6418,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z388 80),Z3686,Z7660,(R u80 Z388 80)⟩,⟨Z1395,(R Z4776 u8 8),Z1395,Z1395⟩,⟨Z2201,(R Z5466 u22 22),Z2201,Z2201⟩,⟨Z2847,(R (R Z6598 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3882,(R Z7782 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1630,(R Z4891 u8 8),Z1630,Z1630⟩,⟨(R u109 Z2320 109),Z5777,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2988 90),Z6858,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u87 Z981 87),Z4116,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1851,Z5040,Z1851,Z1851⟩,⟨(R u49 Z2525 49),(R Z6050 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7021 u64 64) u70 70),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7095,(R u65 Z27 65)⟩,⟨Z1034,Z4230,Z1034,Z1034⟩,⟨Z1879,(R Z5205 u20 20),Z1879,Z1879⟩,⟨(R u49 Z2577 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z190,Z3555,Z7483,Z190⟩,⟨Z1239,Z4626,Z1239,Z1239⟩,⟨Z2066,(R Z5353 u20 20),Z2066,Z2066⟩,⟨(R Z2758 u22 22),Z6472,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3764,(R Z7696 u64 64),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1444,(R (R Z4804 u8 8) u22 22),Z1444,Z1444⟩,⟨(R u107 Z2232 107),(R Z5494 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2879,(R Z6726 u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z3988 u8 8) u20 20),(R Z7817 u64 64),(R u80 Z810 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4937 u20 20) u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z5807,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3054,(R Z6895 u70 70),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z7152,(R u1 Z44 1)⟩,⟨Z1134,(R Z4276 u20 20),Z1134,Z1134⟩,⟨(R u109 Z1930 109),Z5253,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z6209,Z2628,Z2628⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3601,Z7573,(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1341 90),Z4688,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2089,(R Z5387 u20 20),Z2089,Z2089⟩,⟨Z2779,(R Z6536 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z545 107),Z3817,Z7743,(R u107 Z545 107)⟩,⟨(R u29 Z1472 29),(R Z4859 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u43 Z2248 43),Z5681,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2921 113),Z6787,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4029 u8 8),(R Z7841 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z4992,Z1772,Z1772⟩,⟨Z2482,Z5832,Z2482,Z2482⟩,⟨Z3099,(R Z6959 u70 70),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7259 u94 94),(R u65 Z115 65)⟩,⟨(R u87 Z1184 87),(R Z4352 u22 22),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1975,Z5281,Z1975,Z1975⟩,⟨Z2669,Z6362,Z2669,Z2669⟩⟩,⟨⟨Z335,Z3652,(R Z7643 u94 94),Z335⟩,⟨Z1367,(R Z4743 u8 8),Z1367,Z1367⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5410 u20 20),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2816,(R Z6576 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z590 u16 16),Z3860,(R Z7765 u64 64),(R Z590 u16 16)⟩,⟨(R u63 Z1582 63),(R Z4877 u8 8),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u45 Z2299 45),Z5759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2972 u26 26),Z6840,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z936,Z4076,Z936,Z936⟩,⟨(R u107 Z1827 107),Z5023,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),Z5978,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3186,(R (R Z7002 u70 70) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3501,(R Z7452 u64 64),(R Z165 u20 20)⟩,⟨Z1201,Z4574,Z1201,Z1201⟩,⟨Z2032,Z5303,Z2032,Z2032⟩,⟨(R u49 Z2700 49),Z6430,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z398,Z3712,Z7668,Z398⟩,⟨Z1409,(R Z4780 u8 8),Z1409,Z1409⟩,⟨Z2205,(R Z5470 u22 22),Z2205,Z2205⟩,⟨Z2856,Z6624,Z2856,Z2856⟩⟩,⟨⟨(R u109 Z659 109),Z3886,(R Z7787 u94 94),(R u109 Z659 109)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z4896 u8 8),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),Z5783,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u90 Z2992 90),Z6864,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z1017,(R Z4193 u22 22),Z1017,Z1017⟩,⟨Z1857,Z5045,Z1857,Z1857⟩,⟨(R u49 Z2529 49),(R Z6058 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3304,(R (R Z7030 u64 64) u70 70),Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3309,Z7041,(R u1 Z8 1)⟩,⟨Z1023,Z4208,Z1023,Z1023⟩,⟨Z1863,Z5052,Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R (R Z6068 u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,Z3519,(R Z7457 u94 94),Z176⟩,⟨(R (R (R Z1227 u8 8) u20 20) u22 22),Z4596,(R (R (R Z1227 u8 8) u20 20) u22 22),(R (R (R Z1227 u8 8) u20 20) u22 22)⟩,⟨Z2048,Z5310,Z2048,Z2048⟩,⟨(R u113 Z2718 113),(R Z6448 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3735,Z7674,(R u1 Z414 1)⟩,⟨Z1419,(R (R Z4789 u8 8) u20 20),Z1419,Z1419⟩,⟨(R u43 Z2217 43),(R Z5476 u22 22),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2868,(R Z6698 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z3946,(R (R Z7793 u64 64) u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨Z1660,(R Z4922 u22 22),Z1660,Z1660⟩,⟨Z2329,Z5791,Z2329,Z2329⟩,⟨(R u43 Z3009 43),Z6872,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7116,(R u65 Z32 65)⟩,⟨Z1040,Z4238,Z1040,Z1040⟩,⟨Z1886,(R Z5214 u22 22),Z1886,Z1886⟩,⟨(R u49 Z2591 49),Z6126,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R Z7532 u94 94),(R u1 Z195 1)⟩,⟨Z1246,Z4636,Z1246,Z1246⟩,⟨Z2078,(R Z5360 u20 20),Z2078,Z2078⟩,⟨Z2768,Z6488,Z2768,Z2768⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3774,(R Z7711 u64 64),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1450 90),(R (R Z4809 u8 8) u22 22),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2237 107),(R Z5500 u22 22),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2884,Z6736,Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4004 u8 8),Z7825,(R u80 (R u78 Z817 78) 80)⟩,⟨Z1743,(R Z4947 u20 20),Z1743,Z1743⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5814,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3075 u64 64),(R Z6910 u70 70),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,(R Z7162 u64 64),(R u65 Z69 65)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4329 u22 22),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1949,Z5269,Z1949,Z1949⟩,⟨(R Z2653 u20 20),Z6308,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z300,Z3615,(R Z7601 u94 94),Z300⟩,⟨(R u90 Z1349 90),Z4712,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2094,(R Z5394 u20 20),Z2094,Z2094⟩,⟨Z2784,Z6548,Z2784,Z2784⟩⟩,⟨⟨(R u107 Z556 107),Z3829,Z7748,(R u107 Z556 107)⟩,⟨(R (R u29 Z1489 29) u61 61),(R Z4864 u8 8),(R (R u29 Z1489 29) u61 61),(R (R u29 Z1489 29) u61 61)⟩,⟨(R u107 Z2269 107),Z5698,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2942,Z6811,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4036 u8 8),(R Z7848 u64 64),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1780,Z4998,Z1780,Z1780⟩,⟨(R u49 Z2495 49),Z5853,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3104,(R Z6978 u70 70),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7280,(R u65 Z126 65)⟩,⟨(R u87 Z1189 87),Z4496,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1992 u70 70),Z5287,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2675,Z6386,Z2675,Z2675⟩⟩,⟨⟨(R u87 Z345 87),Z3665,(R Z7651 u64 64),(R u87 Z345 87)⟩,⟨Z1382,(R Z4748 u8 8),Z1382,Z1382⟩,⟨Z2155,(R Z5448 u22 22),Z2155,Z2155⟩,⟨(R u87 Z2832 87),(R Z6586 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u80 Z608 80),Z3873,(R Z7772 u94 94),(R u80 Z608 80)⟩,⟨(R u87 Z1603 87),(R Z4883 u8 8),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z5766,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u90 Z2979 90),(R Z6850 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u87 Z967 87),Z4098,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1840,Z5030,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6005,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3207 u94 94),(R (R Z7007 u70 70) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3313 u127 127),Z7070,(R u65 Z19 65)⟩,⟨Z1027,Z4218,Z1027,Z1027⟩,⟨Z1870,(R Z5198 u20 20),Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z6080 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z181,Z3525,Z7468,Z181⟩,⟨(R u87 Z1231 87),Z4602,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2052,(R (R Z5319 u20 20) u22 22),Z2052,Z2052⟩,⟨Z2731,(R Z6458 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z455,Z3756,Z7678,Z455⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R Z4793 u8 8) u20 20),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2224 43),(R Z5482 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2872,(R Z6712 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z758 80),(R Z3976 u8 8),Z7798,(R u80 Z758 80)⟩,⟨(R u80 Z1670 80),Z4929,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 Z2334 45),Z5797,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3028 107),Z6878,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7130,(R u1 Z37 1)⟩,⟨(R u87 Z1071 87),Z4246,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,(R Z5218 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z6136 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3582,(R (R Z7538 u64 64) u94 94),(R u1 Z206 1)⟩,⟨(R u90 Z1284 90),Z4656,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2082,(R Z5377 u20 20),Z2082,Z2082⟩,⟨Z2772,Z6504,Z2772,Z2772⟩⟩,⟨⟨Z512,Z3799,(R Z7735 u94 94),Z512⟩,⟨(R u90 Z1454 90),(R Z4840 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2241 107),Z5665,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2889,Z6746,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z822 80),(R Z4016 u8 8),(R Z7832 u64 64),(R u80 Z822 80)⟩,⟨Z1754,(R Z4956 u22 22),Z1754,Z1754⟩,⟨Z2435,Z5823,Z2435,Z2435⟩,⟨Z3085,(R (R Z6937 u70 70) u94 94),Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z88,Z3388,(R Z7169 u64 64),Z88⟩,⟨(R u87 Z1177 87),(R Z4336 u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1958,Z5273,Z1958,Z1958⟩,⟨Z2661,Z6324,Z2661,Z2661⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3620,Z7612,(R (R Z323 u8 8) u23 23)⟩,⟨(R (R u90 Z1356 90) u94 94),Z4724,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2099,(R Z5400 u20 20),Z2099,Z2099⟩,⟨(R u63 Z2789 63),Z6560,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z565,Z3843,Z7754,Z565⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z4869 u8 8),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2273 107),Z5703,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2957,Z6821,Z2957,Z2957⟩⟩,⟨⟨Z921,(R Z4042 u8 8),Z921,Z921⟩,⟨(R u43 Z1789 43),Z5015,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),Z5858,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R Z6993 u70 70),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3489,Z7405,Z139⟩,⟨(R u87 Z1193 87),Z4556,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,Z5293,Z1996,Z1996⟩,⟨Z2679,Z6410,Z2679,Z2679⟩⟩,⟨⟨Z385,Z3680,(R Z7656 u94 94),Z385⟩,⟨Z1388,(R Z4772 u8 8),Z1388,Z1388⟩,⟨Z2177,(R Z5452 u22 22),Z2177,Z2177⟩,⟨Z2843,(R Z6594 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u45 Z631 45),Z3879,(R Z7778 u94 94),(R u45 Z631 45)⟩,⟨Z1625,(R Z4887 u8 8),Z1625,Z1625⟩,⟨(R u109 Z2316 109),Z5774,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2985 90),(R (R Z6855 u64 64) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z971,Z4106,Z971,Z971⟩,⟨Z1847,Z5036,Z1847,Z1847⟩,⟨Z2522,(R Z6036 u70 70),Z2522,Z2522⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7015 u64 64) u70 70),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7083,(R u65 Z23 65)⟩,⟨Z1031,Z4224,Z1031,Z1031⟩,⟨Z1876,(R Z5202 u20 20),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z6094 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z3550,Z7476,Z187⟩,⟨(R u87 Z1236 87),Z4616,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2060,(R (R Z5323 u20 20) u22 22),Z2060,Z2060⟩,⟨Z2755,Z6468,Z2755,Z2755⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3761,(R Z7684 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1441 90),(R (R Z4797 u8 8) u20 20),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2228 107),(R Z5486 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2876,(R (R Z6722 u70 70) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z3984 u8 8),(R Z7811 u64 64),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4933,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2357 109),Z5803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3045 107),(R Z6887 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R (R Z7144 u64 64) u94 94),(R u1 Z41 1)⟩,⟨Z1122,(R Z4267 u20 20),Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z5249,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R Z6168 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R Z7563 u64 64),(R u65 Z239 65)⟩,⟨(R u90 Z1335 90),Z4676,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2086,(R Z5382 u20 20),Z2086,Z2086⟩,⟨Z2776,Z6526,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z525 43),Z3813,(R (R Z7740 u64 64) u94 94),(R u43 Z525 43)⟩,⟨(R u29 Z1468 29),(R Z4845 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2245 43),Z5670,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2893,Z6781,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4024 u8 8),(R Z7836 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,(R Z4962 u22 22),Z1769,Z1769⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5828,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3095,(R Z6943 u70 70),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7232,(R u1 Z100 1)⟩,⟨(R u87 Z1181 87),(R Z4346 u22 22),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1964,Z5278,Z1964,Z1964⟩,⟨Z2666,Z6350,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z332 87),Z3637,(R Z7626 u64 64),(R u87 Z332 87)⟩,⟨Z1362,(R Z4739 u8 8),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5406 u20 20),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u63 Z2801 63),(R Z6570 u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z587 u16 16),Z3854,(R Z7758 u64 64),(R Z587 u16 16)⟩,⟨(R u63 (R u29 Z1576 29) 63),(R Z4873 u8 8),(R u63 (R u29 Z1576 29) 63),(R u63 (R u29 Z1576 29) 63)⟩,⟨(R u107 Z2278 107),Z5756,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2968 u26 26),Z6826,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u90 Z926 90),Z4054,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1815 107),Z5019,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),Z5866,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6998 u70 70),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3496,Z7431,(R (R Z162 u8 8) u20 20)⟩,⟨(R u87 Z1197 87),Z4568,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2020 u47 47),Z5299,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u49 Z2687 49),Z6420,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z389,Z3694,Z7662,Z389⟩,⟨Z1403,(R Z4777 u8 8),Z1403,Z1403⟩,⟨Z2202,(R Z5467 u22 22),Z2202,Z2202⟩,⟨Z2850,(R (R Z6600 u64 64) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3883,(R Z7783 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1636,(R Z4892 u8 8),Z1636,Z1636⟩,⟨(R u109 Z2321 109),Z5779,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2989,Z6860,Z2989,Z2989⟩⟩,⟨⟨Z982,(R Z4189 u20 20),Z982,Z982⟩,⟨Z1853,Z5042,Z1853,Z1853⟩,⟨(R u49 Z2526 49),(R Z6052 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3301,(R Z7022 u70 70),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,Z7108,(R u65 Z28 65)⟩,⟨Z1035,Z4232,Z1035,Z1035⟩,⟨Z1882,(R Z5206 u20 20),Z1882,Z1882⟩,⟨(R u49 Z2578 49),Z6112,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z3557,(R Z7503 u94 94),Z191⟩,⟨Z1240,Z4627,Z1240,Z1240⟩,⟨(R Z2074 u8 8),(R Z5354 u20 20),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2759 u22 22),Z6476,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u78 Z492 78),Z3765,(R Z7701 u94 94),(R u78 Z492 78)⟩,⟨Z1446,(R (R Z4805 u8 8) u22 22),Z1446,Z1446⟩,⟨(R u107 Z2233 107),(R Z5495 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2880,(R Z6728 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z3991 u8 8) u22 22),Z7818,(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4940 u20 20),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2361 109),Z5808,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3056,(R Z6898 u70 70),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z7155,(R u1 Z45 1)⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4284 u20 20),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R u109 Z1931 109),Z5254,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2645,Z6296,Z2645,Z2645⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3602,(R Z7577 u64 64),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1342 90),Z4694,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2090,(R Z5390 u20 20),Z2090,Z2090⟩,⟨Z2780,Z6540,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z547 107),Z3818,Z7744,(R u107 Z547 107)⟩,⟨(R u29 Z1474 29),(R Z4860 u8 8),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u43 Z2249 43),Z5682,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2928 113),Z6790,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4030 u8 8),(R Z7842 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z4993,Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z5835,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3100,(R Z6972 u70 70),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R Z7261 u94 94),(R u65 Z116 65)⟩,⟨(R u87 Z1185 87),(R Z4355 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1981,Z5282,Z1981,Z1981⟩,⟨Z2671,Z6364,Z2671,Z2671⟩⟩,⟨⟨(R u87 Z336 87),Z3653,Z7644,(R u87 Z336 87)⟩,⟨Z1368,(R Z4744 u8 8),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5415 u20 20),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2817 87),(R Z6578 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z593,Z3861,(R Z7767 u64 64),Z593⟩,⟨(R u29 Z1584 29),(R Z4878 u8 8),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2301 45),Z5761,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2973,Z6842,Z2973,Z2973⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4084,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1828 107),Z5024,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),Z5986,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3189,(R (R Z7003 u70 70) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3503,(R Z7453 u94 94),(R (R Z166 u8 8) u20 20)⟩,⟨(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),Z4576,(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2043,Z5304,Z2043,Z2043⟩,⟨(R u113 Z2708 113),Z6434,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z399 80),Z3713,Z7669,(R u80 Z399 80)⟩,⟨Z1410,(R Z4781 u8 8),Z1410,Z1410⟩,⟨Z2206,(R Z5471 u22 22),Z2206,Z2206⟩,⟨Z2859,(R Z6628 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z3895 u8 8),(R Z7788 u94 94),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4898 u8 8),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z5784,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2993,(R Z6868 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z1018,(R Z4194 u22 22),Z1018,Z1018⟩,⟨Z1858,Z5047,Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6060 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3305,(R Z7031 u70 70),Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37072 ok37072)
