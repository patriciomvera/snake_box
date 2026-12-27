import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s32372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 114354578489400) (lf 57349)) (node (lf 57728185999399) (lf 92368641425448) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 1008906378532012078) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 107756703383564) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 3449251) (lf 8781713142954398154832) (lf 110510650499205)) (node (lf 33538124849165) (lf 7084324427007554584600) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285802479684) (lf 8265096213702441074752) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8657952817) (lf 1071934784022216718) (lf 8657952817) (lf 8657952817))) (node (node (lf 7748434236364146507923) (lf 878294296917508126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 7600833264370896437278) (lf 16308953267) (lf 16308953267)) (node (lf 974871) (lf 639585917903945736) (lf 974871) (lf 974871)) (node (lf 17114816755) (lf 8781532974780047196196) (lf 17114816755) (lf 17114816755))) (node (node (lf 14765211796) (lf 107214866972730) (lf 14765211796) (lf 14765211796)) (node (lf 68723839311917) (lf 8264961092519480180776) (lf 68723839311917) (lf 68723839311917)) (node (lf 2089183) (lf 8781505937789120135176) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 936842186350624810) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3440973) (lf 1153049056546455608) (lf 1335435)) (node (lf 97318121824393) (lf 9664692270) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 954876376337989678) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 1153025966801928204) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349391) (lf 6863008534118911098904) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297862) (lf 1008922873085821012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380159482652917808) (lf 81367887446036) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1237015) (lf 878296496611885096) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 8707601867903835865096) (lf 6510288921) (lf 6510288921)) (node (lf 115457138711704186634747998) (lf 792724797909237798) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1335331) (lf 1008916280780783688) (lf 1335331) (lf 1335331)) (node (lf 34638576148511) (lf 1008898683830009896) (lf 34638576148511) (lf 34638576148511)) (node (lf 942187) (lf 747675606019325964) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 8781451916583824146480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 1062963868517138492) (lf 13221568645)) (node (lf 58827831877675) (lf 105562780958784) (lf 58827831877675) (lf 58827831877675)) (node (lf 99135164195684672269221896) (lf 8265006136212335362102) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8389500973) (lf 6125057700878335901710) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105864873598982) (lf 107214598701110) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 61026049777679) (lf 7600923333064909127704) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 1062965521542905892) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007283) (lf 765702100633337892) (lf 2007283) (lf 2007283))) (node (node (lf 1253401) (lf 94568939749420) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 7600959365160463040542) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007691) (lf 765686707202113544) (lf 1007691) (lf 1007691)) (node (lf 8658083965) (lf 1153012772662345766) (lf 8658083965) (lf 8658083965))) (node (node (lf 11342749829) (lf 139651063988348) (lf 11342749829) (lf 11342749829)) (node (lf 105015911309471) (lf 819749698503360556) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 1044925280483049484) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 1153018270220517424) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 8707800055974254477374) (lf 13355835527)) (node (lf 26941055131685) (lf 7084261376612771282968) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 9371810782835944980538) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 792711603769704462) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114910844559503) (lf 878288798956634136) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766673) (lf 9371900836136794882072) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 140746078969916) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 1071946878650089508) (lf 17249001717) (lf 17249001717))) (node (node (lf 1269787) (lf 123158389325870) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 7600833269868454576168) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 882780298319167496) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 9445795906519405789222) (lf 3195139) (lf 3195139))) (node (node (lf 127005875314855) (lf 86871082647582) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592305) (lf 9371846803936382615596) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 855777391849848844) (lf 16443613413) (lf 16443613413)) (node (lf 3227955) (lf 8781695110963702595632) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 134148203708472) (lf 155659)) (node (lf 57727649128485) (lf 837764098355052588) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 927843783054671918) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 140746078748684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 3391869) (lf 8781713156148537688168) (lf 110512261177481)) (node (lf 90673421238059478307651620) (lf 8264916047727113371672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 9371954901322555981888) (lf 1695823) (lf 1695823)) (node (lf 7315726385) (lf 7674728318260832927758) (lf 7315726385) (lf 7315726385))) (node (node (lf 1243006692703223812) (lf 819744752982736926) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12013838485) (lf 9371720695450234617886) (lf 12013838485) (lf 12013838485)) (node (lf 1777815) (lf 6272559592575707807752) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 9445669804630327558180) (lf 16846250171) (lf 16846250171))) (node (node (lf 4228112399) (lf 900825483422752832) (lf 4228112399) (lf 4228112399)) (node (lf 1564735) (lf 9371783751342576058408) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 8781532959386884407304) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211535) (lf 1153014971685634090) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 1153055653616320568) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 1008906381753581622) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 116556554731566) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 1153029265336860684) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 89620399390744) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 7822239225953552613400) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092016033906830) (lf 936823494854443016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 1153002877057728532) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 107213659013160) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730988573316399126) (lf 7379535385880762466334) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777877) (lf 6494001586253917896712) (lf 1777877) (lf 1777877)) (node (lf 115457101795695841518534718) (lf 8707655927592038826022) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 69823216705567) (lf 837764092583591980) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 882783596853706764) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 936845484885475376) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1062977062656868412) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1008919575893114958) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 900819989354315830) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233580) (lf 7674584203072756809742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87420906365063) (lf 105564056191040) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943849737030778894) (lf 9371810764144247308312) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123159329751240) (lf 116010288382000) (lf 123159329751240) (lf 123159329751240)) (node (lf 8523800679) (lf 792723698397610020) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759285257) (lf 100066497314862) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 8265069173412979130398) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810643) (lf 6567833598545164107784) (lf 1810643) (lf 1810643)) (node (lf 8658083905) (lf 1062940778772791334) (lf 8658083905) (lf 8658083905))) (node (node (lf 8412490009117514285188) (lf 83572547764248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864796144299327646) (lf 837764097012875308) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852597349) (lf 792724797103849484) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 8781505959779352690736) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3375473) (lf 9445795919713545322558) (lf 1122313)) (node (lf 33538124898341) (lf 8264852997332330070040) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 1008908579434659898) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407344877774) (lf 8781442890692871716878) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 936845489248256136) (lf 107212584632344) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105564995944592) (lf 6346436652957855711262) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704738771141) (lf 1153044114113036368) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248985305) (lf 1044925280483246116) (lf 17248985305) (lf 17248985305))) (node (node (lf 1269907) (lf 878304194132918326) (lf 1269907) (lf 1269907)) (node (lf 105015911276715) (lf 9371720700947792756776) (lf 105015911276715) (lf 105015911276715)) (node (lf 761941) (lf 1071931485487300616) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 7010555475006696325162) (lf 3260675) (lf 3260675))) (node (node (lf 1035920284480454790) (lf 900806796556959774) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575921) (lf 9371873825534146887724) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 96760781733900) (lf 16443547813) (lf 16443547813)) (node (lf 3473719) (lf 97860561862706) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1062953972912341048) (lf 1204357)) (node (lf 31339370061833) (lf 1008900884195442732) (lf 31339370061833) (lf 31339370061833)) (node (lf 6778691653) (lf 1144016568389681198) (lf 6778691653) (lf 6778691653)) (node (lf 13282128667113555558440) (lf 127550328635404) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 9445831971600308535400) (lf 7379454313395251101828)) (node (lf 130304007577765) (lf 837753097467314200) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 1008916276016054344) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657903697) (lf 9002947934765865107470) (lf 8657903697) (lf 8657903697))) (node (node (lf 10268876947) (lf 900827138461597726) (lf 10268876947) (lf 10268876947)) (node (lf 11946721428) (lf 900806791724908574) (lf 11946721428) (lf 11946721428)) (node (lf 1630359) (lf 6125057697579801018376) (lf 1630359) (lf 1630359)) (node (lf 70926889558077) (lf 9445795905419894161444) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823350956091) (lf 8265006128515753967656) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564942040) (lf 9002947931467330224136) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178773) (lf 8707746001783609655338) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1062953972912341052) (lf 1409392645)) (node (lf 1044931881915957412) (lf 900822189719748666) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893165191) (lf 139646433460270) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 1153035862406725644) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020005387) (lf 86871082819614) (lf 3020005387) (lf 3020005387)) (node (lf 34637770743847) (lf 7084387477402337886232) (lf 34637770743847) (lf 34637770743847)) (node (lf 663631) (lf 122605076070412) (lf 663631) (lf 663631)) (node (lf 2007157) (lf 7010510435711887654948) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 107213926809644) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 837756400431480862) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 7010510420318724866056) (lf 15101272217) (lf 15101272217)) (node (lf 140204578824383) (lf 91263492096038) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 69823216607263) (lf 1008900880973807660) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 1152999578522468364) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 1098975073886732336) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1099008059235991612) (lf 2617368583)) (node (lf 129204227498123) (lf 123154967003232) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035269) (lf 1008906380411404342) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906668716) (lf 747675607227482126) (lf 15906668716) (lf 15906668716))) (node (node (lf 113810124955783) (lf 123154966773795) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416622121) (lf 900803496679899160) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 129756532932664) (lf 696403) (lf 696403)) (node (lf 2089207) (lf 8707655926492527198244) (lf 2089207) (lf 2089207))) (node (node (lf 84628054252196339615170568) (lf 107215269134382) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 1008893186271871006) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 7674638242969750470664) (lf 1826971) (lf 1826971)) (node (lf 70926889394241) (lf 8707718977986822127654) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 56628540153895) (lf 900803498022076440) (lf 56628540153895) (lf 56628540153895)) (node (lf 1144019871287656606) (lf 7822284272944942678060) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 882796790993436684) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 8781532981377116962864) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205152083657170950) (lf 3506545) (lf 8781587035567761784900) (lf 9740205152083657170950)) (node (lf 59927477723179) (lf 6715371531134182948888) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772278987) (lf 7822320312737077985344) (lf 15772278987) (lf 15772278987)) (node (lf 7449976937) (lf 8781451897892126474254) (lf 7449976937) (lf 7449976937))) (node (node (lf 1204243) (lf 878307490654584856) (lf 1204243) (lf 1204243)) (node (lf 32439284424723) (lf 8264898036627138740254) (lf 32439284424723) (lf 32439284424723)) (node (lf 9003002018649834406036) (lf 74770548883464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753999134936) (lf 7231979450987862016036) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10671579275) (lf 1008906383028650038) (lf 10671579275) (lf 10671579275)) (node (lf 855786745484361882) (lf 927833887449923624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843421) (lf 936823494652952584) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 8707664936990316838954) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663461) (lf 86871083286558) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657575993) (lf 1008900882853265452) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 936845484885409804) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 1062947375842558002) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1062957271447273528) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 102264245534766) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 954873085387358340) (lf 105561438289966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241449) (lf 882809985133166604) (lf 15638241449) (lf 15638241449))) (node (node (lf 1138699) (lf 3408255) (lf 9445831974898843418734) (lf 1138699)) (node (lf 129753983303844) (lf 954846689523777560) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912858300559) (lf 9371900865823608832078) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380159482921549904) (lf 8781713106670514438158) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 14295441557) (lf 89620801880094) (lf 14295441557) (lf 14295441557)) (node (lf 1499191) (lf 86869740470302) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 7010501413119470108680) (lf 6510288981) (lf 6510288981)) (node (lf 114852675792889672658419804) (lf 8781415882289246978086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362330137) (lf 107215269625920) (lf 4362330137) (lf 4362330137)) (node (lf 35738356146207) (lf 9371846801737359360040) (lf 35738356146207) (lf 35738356146207)) (node (lf 876645) (lf 8781713103371979554824) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 8781713122063677227050) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 1044942872669356092) (lf 4630683653)) (node (lf 1044931881915941000) (lf 900825488254632000) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535120437257) (lf 9371783759039157452854) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1153051255569743884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 107213927612460) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61027123585067) (lf 8264979098121896673304) (lf 61027123585067) (lf 61027123585067)) (node (lf 6510223433) (lf 129757338238988) (lf 6510223433) (lf 6510223433)) (node (lf 1675403390463279188) (lf 8781397866791225835556) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671546503) (lf 954857689941966892) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161174) (lf 7822284265248361283614) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 8781397851398063046664) (lf 761931) (lf 761931)) (node (lf 9445881521099197104318) (lf 1044926379994841126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 123158389555296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117051) (lf 7084369473998944649260) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990891) (lf 90163711868940) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 936845484885508144) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8560172060188781084734) (lf 11208302727)) (node (lf 1053936882281627786) (lf 6346391613663047041048) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107668971721) (lf 7600923351756606799930) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735087) (lf 9445480641351349747726) (lf 8523735087) (lf 8523735087))) (node (node (lf 927828394321764486) (lf 9664692291) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477609) (lf 927825094444171288) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 122609505796156) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 882795691481956388) (lf 16577880247) (lf 16577880247))) (node (node (lf 118757524684948) (lf 116561319460910) (lf 118757524684948) (lf 118757524684948)) (node (lf 33539064487963) (lf 6715389554328785485864) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056395) (lf 9445525674049088651272) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 9445615762534310641702) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88859811084653856798556166) (lf 83572548403224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356260913) (lf 7600959372857044434988) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709733) (lf 1153012772662198284) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 8781587024572645507120) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110510650499207) (lf 3228021) (lf 9445795923012080205892) (lf 110510650499207)) (node (lf 59926672416805) (lf 756688308603781144) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315529797) (lf 7822347334334842257472) (lf 7315529797) (lf 7315529797)) (node (lf 8657952873) (lf 855761998687207438) (lf 8657952873) (lf 8657952873))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 6715389548831227346974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729111) (lf 1062924286097981448) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 8781505953182282924068) (lf 2056315) (lf 2056315))) (node (node (lf 1261716) (lf 878307492936286266) (lf 1261716) (lf 1261716)) (node (lf 1126002723126591642) (lf 7084369471799921393704) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1040479) (lf 1152996279987961864) (lf 1040479) (lf 1040479)) (node (lf 3211529) (lf 1062942977796014122) (lf 3211529) (lf 3211529))) (node (node (lf 31339370061863) (lf 864783497096069160) (lf 31339370061863) (lf 31339370061863)) (node (lf 17181450430) (lf 864791188308672558) (lf 17181450430) (lf 17181450430)) (node (lf 16040927463) (lf 1153018270220419084) (lf 16040927463) (lf 16040927463)) (node (lf 3178813) (lf 8707746006181656166450) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 90117) (lf 3211583) (lf 127550328635448) (lf 90117)) (node (lf 57727112241161) (lf 1144006673993547816) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 100063880069166) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 114354578456588) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261111941) (lf 3187075) (lf 9445795929609149972560) (lf 110512261111941)) (node (lf 59927477723173) (lf 7379472332187444281368) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124497688330010636) (lf 954868682440998976) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7449747505) (lf 1098956382189092878) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 16308986035) (lf 7822194193255813709854) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038938879508502) (lf 7674485120582419595272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816747) (lf 9445615761434799013924) (lf 17114816747) (lf 17114816747))) (node (node (lf 1802388) (lf 1144021520219095098) (lf 1802388) (lf 1802388)) (node (lf 1423172670715281452) (lf 819747499480105000) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1826975) (lf 9445588724443871952904) (lf 1826975) (lf 1826975)) (node (lf 3244301) (lf 1044928579018129450) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1071986461069115448) (lf 1597579)) (node (lf 128104984289447) (lf 139647641436206) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 1008919572671741998) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 936856480001851404) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 10939924547) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060971) (lf 7084369463003828371480) (lf 61026184060971) (lf 61026184060971)) (node (lf 8191291231262545068174) (lf 9371954912317672259668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380158383141290032) (lf 1062930883168108564) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 2080579607) (lf 92369915854888) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855654) (lf 819742001921966110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 8781388844198808289288) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 7231916401692590342182) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 109964250021960) (lf 303139) (lf 303139)) (node (lf 69823216705591) (lf 9371954888128416448552) (lf 69823216705591) (lf 69823216705591)) (node (lf 942147) (lf 792711602964119564) (lf 942147) (lf 942147)) (node (lf 3408159) (lf 96761050234928) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 1071971067906097212) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1144019868133081152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754491495030974873608) (lf 864791192335286326) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 892973) (lf 738668408241160206) (lf 892973) (lf 892973))) (node (node (lf 81605370723245044522893318) (lf 102264245608506) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61027123585039) (lf 7822284261949826400280) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858284177) (lf 1062972118612672548) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007269) (lf 7674611236765148987428) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 107213927448620) (lf 3825410071) (lf 3825410071)) (node (lf 35737953558553) (lf 8265042151815214858270) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007643) (lf 765686707470549000) (lf 1007643) (lf 1007643)) (node (lf 70927023841377) (lf 855775192826740774) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15369314469) (lf 711652313672171544) (lf 15369314469) (lf 15369314469)) (node (lf 140200551866551) (lf 9371765739143089799212) (lf 140200551866551) (lf 140200551866551)) (node (lf 1597603) (lf 1062939679260966924) (lf 1597603) (lf 1597603)) (node (lf 3522857) (lf 7231979457584931782704) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 8781695118660283990078) (lf 11208417415)) (node (lf 33538393350187) (lf 7379409281792660979736) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 8265042167208377647162) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773452495) (lf 7010555459613533536270) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114910844559497) (lf 774708756306296856) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751733905) (lf 1008889887736987672) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632900) (lf 140751649374268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896681) (lf 1153011673150717988) (lf 16577896681) (lf 16577896681))) (node (node (lf 3959676955) (lf 13087244334) (lf 3959676955) (lf 3959676955)) (node (lf 32439015923739) (lf 7822194198753371848744) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321749) (lf 936823494652919816) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 9445804913718660546598) (lf 3219847) (lf 3219847))) (node (node (lf 127005875298439) (lf 819742003264143390) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738222010417) (lf 7822347323339725979692) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 936842186350477324) (lf 15906676933) (lf 15906676933)) (node (lf 3309875) (lf 8781713125362212110384) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 140746078781496) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 864785696119324716) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 954865381221548078) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 104457765879820) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 3416479) (lf 9003074085033454960744) (lf 110512261243017)) (node (lf 97318390292645) (lf 774702707113295896) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806735) (lf 1144019866925105216) (lf 61028331806735) (lf 61028331806735)) (node (lf 8657936465) (lf 8707745986390446866446) (lf 8657936465) (lf 8657936465))) (node (node (lf 1243039678052057092) (lf 878301993499017246) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16443138213) (lf 819741997224280094) (lf 16443138213) (lf 16443138213)) (node (lf 1827015) (lf 666607515668217864) (lf 1827015) (lf 1827015)) (node (lf 1144052310303654074) (lf 8707908128071660404772) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 86441664369572064459407374) (lf 900827140743299136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 7379562412976084877352) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345474257) (lf 8560226073697495678984) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244303) (lf 8707718980185845383210) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3457359) (lf 882809985133166652) (lf 872488965)) (node (lf 128104447385737) (lf 100065222819894) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503794375) (lf 1144030862041055278) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 1044949469739221004) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 83572547936280) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 8264961083723387158552) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 950373879711924232) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 6494001601647080685604) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 1144006675268616232) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841255) (lf 7600896314765679738910) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 6567788562548890320904) (lf 14564368537) (lf 14564368537)) (node (lf 141304358985967) (lf 8781442903887011250214) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 34638307647519) (lf 864785690750468140) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 936826793187459084) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 1044931877552980016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1071984262045827132) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 1008922874427998292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035271) (lf 8265069186607118663734) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 8707601871202370748430) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113809185431687) (lf 105562780491840) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 7600959361861928157208) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 96763399077936) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 7231916400593078714404) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410057) (lf 107214597963822) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937331240) (lf 927828392979054622) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810635) (lf 792708304966385672) (lf 1810635) (lf 1810635)) (node (lf 70927023611969) (lf 1071947978161750054) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1368103) (lf 819738704729260056) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689398) (lf 9371783753541599313964) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7047258181) (lf 91263223513100) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 9445588746434104508464) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 9003083069142965534782) (lf 40134926082057)) (node (lf 24741897609229) (lf 711652312329994264) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9371954898024021098554) (lf 1663051) (lf 1663051)) (node (lf 139654017663182) (lf 9002803819577788989454) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 114361021636750) (lf 819744752580083736) (lf 114361021636750) (lf 114361021636750)) (node (lf 105564995911824) (lf 756691601904173086) (lf 105564995911824) (lf 105564995911824)) (node (lf 134704470204565) (lf 1153051255569743955) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248887001) (lf 1062939679261163556) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269899) (lf 864791194952532022) (lf 1269899) (lf 1269899)) (node (lf 105015911211163) (lf 819747494782418984) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 1152996279987929096) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 7674638261661448142890) (lf 3285391) (lf 3285391))) (node (node (lf 8486322021408760414342) (lf 927828394321231902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8657575997) (lf 8265096202707324796972) (lf 8657575997) (lf 8657575997)) (node (lf 15369543845) (lf 96761050169356) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 1062947375842525234) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1071961172301299768) (lf 1335429)) (node (lf 57728186064937) (lf 94567664681004) (lf 57728186064937) (lf 57728186064937)) (node (lf 5704818693) (lf 900825483422728238) (lf 5704818693) (lf 5704818693)) (node (lf 15638257865) (lf 129749620326412) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 9003083094431732973676) (lf 7379454317793297612932)) (node (lf 96768634470564) (lf 864774695634190360) (lf 96768634470564) (lf 96768634470564)) (node (lf 100949364644900102929465358) (lf 9371954905720602493000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657903665) (lf 9445669792535699652622) (lf 8657903665) (lf 8657903665))) (node (node (lf 1220755) (lf 927848736225869854) (lf 1220755) (lf 1220755)) (node (lf 16376021156) (lf 927828389891784734) (lf 16376021156) (lf 16376021156)) (node (lf 2023575) (lf 6493992579054663139336) (lf 2023575) (lf 2023575)) (node (lf 70926889492541) (lf 9445804912619148918820) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459918) (lf 1008911880586788928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356211759) (lf 864783495753891880) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564942032) (lf 9445669789237164769288) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195157) (lf 9445615764733333897258) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1071961172301299772) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 954865385248292922) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486430125394151096454) (lf 7084387493895012302902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943787) (lf 1062977062656868364) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206988890263601156) (lf 107212988088350) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 25841409253391) (lf 7379535382582227583000) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 122606552645644) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329415253) (lf 7674593222366639472676) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175639) (lf 837764099630121004) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 9371783745845017919518) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777865) (lf 7674593206973476683784) (lf 1777865) (lf 1777865)) (node (lf 140204310388927) (lf 855775192826708006) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1351717) (lf 116561319788628) (lf 1351717) (lf 1351717)) (node (lf 96111964126363120197550110) (lf 94566321864748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1990887) (lf 747687700647411724) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 1153018270220484656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1153051255569743932) (lf 4765048839)) (node (lf 129205167022219) (lf 1144037460319125600) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912455598217) (lf 9371954895824997842998) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 747675607495917582) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 123156242235488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288719401) (lf 9371846792941266337816) (lf 3288719401) (lf 3288719401)) (node (lf 680003) (lf 129749620613176) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 9445525689442251440164) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 109964249595950) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638710399027) (lf 9371954882630858309662) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715)) (node (lf 8657838145) (lf 8781505954281794551846) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724199943) (lf 927825095786348568) (lf 30239724199943) (lf 30239724199943)) (node (lf 1144019321196298398) (lf 8265006130714777223212) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564549) (lf 936839987327189004) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 9445615768031868780592) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205152083657170948) (lf 3539313) (lf 9445669822222513602628) (lf 9740205152083657170948)) (node (lf 59926403964941) (lf 6862945483724127797272) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 8265042170506912530496) (lf 13893197963) (lf 13893197963)) (node (lf 8657952877) (lf 78069352562702) (lf 8657952877) (lf 8657952877))) (node (node (lf 3422724115) (lf 900809545872900120) (lf 3422724115) (lf 3422724115)) (node (lf 63225878470707) (lf 756691607138664478) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002017000365523092) (lf 74770817318920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306680024) (lf 7674701308757696561188) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 12550660251) (lf 1008913531129298998) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078634) (lf 1008898681950552104) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810645) (lf 1044909887320457224) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 8781451913285289263146) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 1144001176435408926) (lf 31338833174565) (lf 31338833174565)) (node (lf 96718788228421268288241712) (lf 9371954890327439704108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927719) (lf 1044931877552914444) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 1153019369732145202) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1062963868517138488) (lf 1335431)) (node (lf 97318121824421) (lf 105562780467246) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 1144019866924613678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638012073) (lf 936853181466918924) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 129754184655012) (lf 1008889885857529880) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912858267791) (lf 1008919574550937678) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380159482921549872) (lf 9445804900524521013262) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1220741) (lf 107212987924510) (lf 1220741) (lf 1220741)) (node (lf 34638441930803) (lf 1144001175226794014) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 7231862342004387381256) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 9445498668943998795814) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509813785) (lf 1144021520621748288) (lf 6509813785) (lf 6509813785)) (node (lf 69823350956079) (lf 8265069178910537269288) (lf 69823350956079) (lf 69823350956079)) (node (lf 942181) (lf 9445795890026731372552) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 9445795908718429044778) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 1062957271447273532) (lf 4630814725)) (node (lf 1400875) (lf 927847086018904128) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1153052355081388044) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067773902854) (lf 9664225326) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026049810447) (lf 837753101896597528) (lf 61026049810447) (lf 61026049810447)) (node (lf 663625) (lf 1004399484933111844) (lf 663625) (lf 663625)) (node (lf 13724936101522781798484) (lf 9445480653445977653284) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282224791) (lf 954870334929666092) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 8265006123018195828766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778315) (lf 9002758780282980319240) (lf 778315) (lf 778315)) (node (lf 9445881518900173848766) (lf 1062940778772758566) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773348921001831055364) (lf 1144037459110920227) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691372703) (lf 7600878308063751618604) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925315) (lf 90163980304396) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 1044931877553012784) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 8707746012778725933118) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 711652307095502872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 7822284280641524072506) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449731119) (lf 765690006005432334) (lf 7449731119) (lf 7449731119))) (node (node (lf 927828394254614662) (lf 13087408252) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11215908654132681343016) (lf 9371873814539030609944) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1990867) (lf 129756532932668) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 936838887815708708) (lf 17114783975) (lf 17114783975))) (node (node (lf 972861642219094152) (lf 123151745138723) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 67624059232307) (lf 6862963506918730334248) (lf 67624059232307) (lf 67624059232307)) (node (lf 1663131) (lf 7674647250169005228040) (lf 1663131) (lf 1663131)) (node (lf 17248821441) (lf 9445777892120896274470) (lf 17248821441) (lf 17248821441))) (node (node (lf 88859811120682653817520134) (lf 1143997877900525592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592317) (lf 7822320301741961707564) (lf 4362592317) (lf 4362592317)) (node (lf 16443580645) (lf 792726996127137804) (lf 16443580645) (lf 16443580645)) (node (lf 3309873) (lf 9002947953457562779696) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110512261111943) (lf 3277173) (lf 8707908152260916215888) (lf 110512261111943)) (node (lf 33538393350157) (lf 774702701878804504) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436383245) (lf 8265069192104676802624) (lf 5436383245) (lf 5436383245)) (node (lf 7449944145) (lf 882783596854083598) (lf 7449944145) (lf 7449944145))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 10403094675) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 6862963501421172195358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 974931) (lf 1152996279987568648) (lf 974931) (lf 974931)) (node (lf 8523849851) (lf 9445588739837034741796) (lf 8523849851) (lf 8523849851))) (node (node (lf 14765211796) (lf 900827140340645946) (lf 14765211796) (lf 14765211796)) (node (lf 35738222026797) (lf 7379517376979811090472) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 7231979435594699227144) (lf 778271) (lf 778271)) (node (lf 3227913) (lf 1071950177184972842) (lf 3227913) (lf 3227913))) (node (node (lf 26940786663433) (lf 900812294115098664) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441922736) (lf 900819985864507438) (lf 140750441922736) (lf 140750441922736)) (node (lf 16577798375) (lf 97860561813516) (lf 16577798375) (lf 16577798375)) (node (lf 3195197) (lf 8707800049377184710706) (lf 3195197) (lf 3195197)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 129749620326456) (lf 90119)) (node (lf 31339370061861) (lf 94567664042028) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 1144014369366392878) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 129749620293644) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001391241) (lf 3219847) (lf 9445804936808404729936) (lf 92919001391241)) (node (lf 59926403915789) (lf 7600833261072361553944) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802479628) (lf 9371900858127027437632) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8657936489) (lf 1152999578522845198) (lf 8657936489) (lf 8657936489))) (node (node (lf 46730922074131) (lf 878296495940796446) (lf 46730922074131) (lf 46730922074131)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 1777863) (lf 8707502788712033533960) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 8707800041680603316260) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 900825483422728227) (lf 1302559) (lf 1302559)) (node (lf 11658900736126696767532) (lf 9371765736944066543656) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 1062942977796046890) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3359055) (lf 1099008059235991608) (lf 1335443)) (node (lf 128104447402121) (lf 864791193677463606) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912794631) (lf 113258019799086) (lf 6912794631) (lf 6912794631)) (node (lf 109412288176133265261412394) (lf 1062957271447273484) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5033517067) (lf 13086605347) (lf 5033517067) (lf 5033517067)) (node (lf 34637904994343) (lf 7379517368183718068248) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 1144030862041382996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 936830091722719252) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 107213658374184) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 9371765731446508404766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 9445471630853560107016) (lf 15101272277) (lf 15101272277)) (node (lf 115457138711704186097745982) (lf 7674638259462424887334) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 319523) (lf 1144024267454660680) (lf 319523) (lf 319523)) (node (lf 34638576082975) (lf 1144006672785571880) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 78069352218636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 855780690384846896) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 1098992666072973372) (lf 13221666949)) (node (lf 90068884532267570048622626) (lf 1008916277358231624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877768) (lf 9371810780636921724982) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389500973) (lf 7010501416418004992014) (lf 8389500973) (lf 8389500973))) (node (node (lf 87420906365067) (lf 107214867136570) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 8265006119719660945432) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 116010288349232) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007253) (lf 8707628904894762926116) (lf 2007253) (lf 2007253))) (node (node (lf 1677893641) (lf 1144008874291871788) (lf 1677893641) (lf 1677893641)) (node (lf 31339772715033) (lf 900806795214782494) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608356753915930) (lf 7231889363602151653384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023841345) (lf 936839987327369254) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11611185285) (lf 756688309945958424) (lf 11611185285) (lf 11611185285)) (node (lf 140200551866527) (lf 7379535393577343860780) (lf 140200551866527) (lf 140200551866527)) (node (lf 8929278100447367282850) (lf 1071946878649925644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 8560145030894435418160) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3359083) (lf 9445777905315035807806) (lf 13356032135)) (node (lf 26941055131661) (lf 7600770210677578252312) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 900822188377571386) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1144045712696983758) (lf 7231916388498450808846) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 96766755192968) (lf 878296495538143256) (lf 96766755192968) (lf 96766755192968)) (node (lf 105564995944616) (lf 9371954879332323426328) (lf 105564995944616) (lf 105564995944616)) (node (lf 102762089264516544363790356) (lf 140752454680636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001705) (lf 882795691481989156) (lf 17249001705) (lf 17249001705))) (node (node (lf 3959644179) (lf 139648916504622) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 8264916056523206393896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794717) (lf 1044909887320424456) (lf 794717) (lf 794717)) (node (lf 3227907) (lf 792726996664057898) (lf 3227907) (lf 3227907))) (node (node (lf 819747502366670982) (lf 837756401773658142) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362575929) (lf 8265069181109560524844) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1062942977795899404) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 9445795912016963928112) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 882809985133166648) (lf 1106053)) (node (lf 57728185999397) (lf 900814493138354220) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 1008908577555300398) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 107756703416332) (lf 7047274569) (lf 7047274569))) (node (node (lf 6198790635083801870468) (lf 3441021) (lf 9445795942803289505896) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 9371720692151699734552) (lf 130304007577771) (lf 130304007577771)) (node (lf 43435743043599) (lf 8265069196502723313736) (lf 43435743043599) (lf 43435743043599)) (node (lf 8657936433) (lf 8781532962685419290638) (lf 8657936433) (lf 8657936433))) (node (node (lf 1243039678253408260) (lf 878304192522305566) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16443138197) (lf 837756396002197534) (lf 16443138197) (lf 16443138197)) (node (lf 2023647) (lf 7674512142180183867400) (lf 2023647) (lf 2023647)) (node (lf 68727732084797) (lf 9445777891021384646692) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 105014031999119) (lf 927848738507571264) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244527) (lf 7600923341861002149928) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345441489) (lf 8707800026287440527368) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293455) (lf 8781505956480817807402) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 936853181466918972) (lf 2483101701)) (node (lf 128104984289417) (lf 1144014370574942262) (lf 128104984289417) (lf 128104984289417)) (node (lf 13490512007) (lf 123153624596526) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 1062963868517138444) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 107212585435160) (lf 13624500363) (lf 13624500363)) (node (lf 61027123601455) (lf 819738703387082776) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465225) (lf 936823495659749384) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 747687701855387684) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 1144021519011135528) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 7822257243650597011486) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 747672308692598792) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953151) (lf 9445525690541763067942) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368227) (lf 113262784905294) (lf 1368227) (lf 1368227)) (node (lf 69823216672815) (lf 927836086473179180) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876163) (lf 1062927584632881164) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1062946276330897456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 1153049056546455612) (lf 2617319431)) (node (lf 102815948431499) (lf 116557897236564) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614601) (lf 8265096208204882935862) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906717868) (lf 8781388847497343172622) (lf 15906717868) (lf 15906717868))) (node (node (lf 113810124972175) (lf 107215269789760) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189365801) (lf 7822320290746845429784) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159329751184) (lf 1062965522348212272) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986798647) (lf 7674638258362913259556) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893705) (lf 102265520603182) (lf 5972893705) (lf 5972893705)) (node (lf 1405154423445192728) (lf 8265096195010743402526) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 2056413) (lf 792708305234821128) (lf 2056413) (lf 2056413)) (node (lf 8658067553) (lf 1153012772662378534) (lf 8658067553) (lf 8658067553))) (node (node (lf 30239724216359) (lf 837753103238774808) (lf 30239724216359) (lf 30239724216359)) (node (lf 9371810785588751548574) (lf 7379562415175108132908) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047258149) (lf 91263491948556) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 9445804926912800079934) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 9371657641756916432920) (lf 59926403964965) (lf 59926403964965)) (node (lf 647243) (lf 1144016568390221882) (lf 647243) (lf 647243)) (node (lf 139654017630414) (lf 801718803024461838) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 936845489248256136) (lf 878301993096364056) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 864788446778294416) (lf 6715371534432717832222) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9003002018649834406084) (lf 738665108095467528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153056760913527000) (lf 1071946878650122276) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1532059) (lf 878307492667850806) (lf 1532059) (lf 1532059)) (node (lf 138001528610987) (lf 837761893560336424) (lf 138001528610987) (lf 138001528610987)) (node (lf 1024093) (lf 855758700152324104) (lf 1024093) (lf 1024093)) (node (lf 3293443) (lf 8707655929791062081578) (lf 3293443) (lf 3293443))) (node (node (lf 1035927981061849222) (lf 954849992085504030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 954857687324721196) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 855780690384781324) (lf 1892455) (lf 1892455)) (node (lf 3178809) (lf 936846584397135922) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1098982770468175928) (lf 1597573)) (node (lf 57727649128457) (lf 1144008873016803372) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 927847081589604398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257833) (lf 130849266171916) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 9445804952201567518828) (lf 7379454317793767399558)) (node (lf 1062946280693907620) (lf 900803493190025240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929432590) (lf 1144024264971616328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047094321) (lf 8707908115977032499214) (lf 7047094321) (lf 7047094321))) (node (node (lf 10268876933) (lf 954870333990141982) (lf 10268876933) (lf 10268876933)) (node (lf 16376021140) (lf 954849988058660894) (lf 16376021140) (lf 16376021140)) (node (lf 9076798002143725928598) (lf 738665109437841416) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926889361469) (lf 6494019617145101828134) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 999903581552427150) (lf 1008913531800387648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356211743) (lf 9371810772940340330536) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214564909264) (lf 8781695088973470040072) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227925) (lf 8707800044979138199594) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153025966801928252) (lf 4630618117)) (node (lf 1044928033423917192) (lf 1008908580776837178) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 7822257256844736544822) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 1153049056546455564) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 92369916657704) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 7600896311467144855576) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 14965768204) (lf 5436465225) (lf 5436465225)) (node (lf 68727329300565) (lf 8560036937906308562980) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671546515) (lf 878304193461829676) (lf 10671546515) (lf 10671546515)) (node (lf 855784546461073558) (lf 7379562407478526738462) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 8560036922513145774088) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106334) (lf 882796790993584166) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10773096719422698307588) (lf 1144030866671910996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115691405495) (lf 1144008871808188460) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892547) (lf 765702099425329164) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 855780690384879664) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 1153052355081388092) (lf 9597689991)) (node (lf 837764100167843978) (lf 139647641436284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906181) (lf 1144014369366966326) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735147) (lf 8707610878401625505806) (lf 8523735147) (lf 8523735147))) (node (node (lf 927820697673220230) (lf 123154966773827) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477615) (lf 7822347312344609701912) (lf 4362477615) (lf 4362477615)) (node (lf 679955) (lf 130856849883192) (lf 679955) (lf 679955)) (node (lf 2023607) (lf 801730897652367396) (lf 2023607) (lf 2023607))) (node (node (lf 84122707067016) (lf 113262784528430) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638710399019) (lf 1144001175227432990) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 8707655911099364409352) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 9445588740936546369574) (lf 17249067233) (lf 17249067233))) (node (node (lf 88858040197222780681601030) (lf 954846693550620696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1581121) (lf 864785694777147436) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1062940778772611084) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 8560226095687728234544) (lf 3178801) (lf 3178801)))) (node (node (node (lf 84122371432583) (lf 3178869) (lf 8781713136357328388164) (lf 84122371432583)) (node (lf 33538393350181) (lf 7084306412609045069848) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436432453) (lf 900825486912454720) (lf 5436432453) (lf 5436432453)) (node (lf 7449976913) (lf 1062927584633225230) (lf 7449976913) (lf 7449976913))) (node (node (lf 3422773267) (lf 900827138058944536) (lf 3422773267) (lf 3422773267)) (node (lf 11289668611578869858322) (lf 9371702681051725103134) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 729159) (lf 882780298318807048) (lf 729159) (lf 729159)) (node (lf 140753999036632) (lf 8560145024297365651492) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 12550627475) (lf 107214598537270) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 92367298609192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 1062924286098374664) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 93462515351594) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 774711504548495400) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744817) (lf 1144008871808827436) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986798631) (lf 1062946276330831884) (lf 7986798631) (lf 7986798631)) (node (lf 3473723) (lf 8707718984583891894322) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1153035862406725688) (lf 1597575)) (node (lf 92919941079177) (lf 116557896908846) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 1008916274136809518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 1062953972912341004) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 83571205586968) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 9371954909019137376334) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577299093589848621104) (lf 765693304271880212) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 14295408773) (lf 1144021518340046878) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 6863008537417445982238) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 7674584199774221926408) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672121417788) (lf 6567833615037838524454) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092319) (lf 954873085252239432) (lf 6510092319) (lf 6510092319)) (node (lf 69823350956063) (lf 9371873823335123632168) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 9445804897225986129928) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 801737494722134064) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 1153029265336860732) (lf 10000343173)) (node (lf 32438747504683) (lf 954868683783176256) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874249) (lf 7600923349557583544374) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501029) (lf 666610814203101198) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593105863866925062) (lf 13087408174) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637770711055) (lf 9371783742546483036184) (lf 34637770711055) (lf 34637770711055)) (node (lf 794705) (lf 116009483075620) (lf 794705) (lf 794705)) (node (lf 1675407238955302996) (lf 6494019616045590200356) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220062870) (lf 864777998195752990) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 9445480638052814864392) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 1071947978161717286) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923200854310916) (lf 1144037459110920259) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200686117047) (lf 7822239236948668891180) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925283) (lf 882795691481792524) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 1062946276330930224) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 8781532989073698357310) (lf 10134610055)) (node (lf 1053944578863022218) (lf 6715326495137909162008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107132035209) (lf 8265006138411358617658) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076637231) (lf 8781415869095107444750) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 97316511015049) (lf 139647641436227) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766697) (lf 8265096191712208519192) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 129757338239036) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 1044925280483213348) (lf 17114783927) (lf 17114783927))) (node (node (lf 118757524684936) (lf 123156241842222) (lf 118757524684936) (lf 118757524684936)) (node (lf 33539064422427) (lf 7084324435803647606824) (lf 33539064422427) (lf 33539064422427)) (node (lf 2056347) (lf 74770817679368) (lf 2056347) (lf 2056347)) (node (lf 141304291655872) (lf 8781713119864653971494) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 88859811120685952352403462) (lf 756691608480841758) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356228145) (lf 8265042159511796252716) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 93462246801420) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 9445669811227397324848) (lf 3162419) (lf 3162419)))) (node (node (node (lf 84122371432581) (lf 3309941) (lf 8781695128555888640080) (lf 84122371432581)) (node (lf 59927477755949) (lf 6715389545532692463640) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315529741) (lf 927847084676726848) (lf 7315529741) (lf 7315529741)) (node (lf 7449944113) (lf 1044913185855340558) (lf 7449944113) (lf 7449944113))) (node (node (lf 12013707411) (lf 107212585271320) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 7084324430306089467934) (lf 12550856883) (lf 12550856883)) (node (lf 974919) (lf 6051171642093026263048) (lf 974919) (lf 974919)) (node (lf 8389615675) (lf 7674728330355460833316) (lf 8389615675) (lf 8389615675))) (node (node (lf 14765211796) (lf 927848738104918074) (lf 14765211796) (lf 14765211796)) (node (lf 68723839311931) (lf 7600878305864728363048) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 7674701293364533772296) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 1153014971685601322) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128487) (lf 927833891879370792) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441922736) (lf 927841584031383598) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638257863) (lf 4026990604) (lf 15638257863) (lf 15638257863)) (node (lf 3244349) (lf 104457765879864) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 130849266171960) (lf 155655)) (node (lf 26940786647049) (lf 819749699845537836) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 864793387331960878) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 130849266139148) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 3375485) (lf 9445831958406169002064) (lf 110511187435657)) (node (lf 59927477723149) (lf 7822194189957278826520) (lf 59927477723149) (lf 59927477723149)) (node (lf 12249124504285802430476) (lf 1008911877969543232) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7315726417) (lf 8781505941087655018510) (lf 7315726417) (lf 7315726417))) (node (node (lf 46730922074117) (lf 107212987285534) (lf 46730922074117) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 774706005648179230) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 9445372551661757775880) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 8781587017975575740452) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080595983) (lf 900825489529700416) (lf 2080595983) (lf 2080595983)) (node (lf 1423205656265465900) (lf 8264979106917989695528) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 8657838161) (lf 8707745983091911983112) (lf 8657838161) (lf 8657838161)) (node (lf 3162383) (lf 1071950177185005610) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1153051255569743928) (lf 1597587)) (node (lf 97318121808009) (lf 954863186225037366) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 1008922871206674478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 1098986069003108364) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403045515) (lf 10939293742) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 7600878297068635340824) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 1144037459111149664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 1062930883168141332) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175955) (lf 1008913530189774888) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 7084387480700872769566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 6272640657369000624136) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711701987074490430) (lf 8560081975002093977638) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 69823216705583) (lf 819749693805674540) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892581) (lf 855761998686830604) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 882802288551723056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 1153035862406725692) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1144024266179592264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 8265042165009354391606) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906717924) (lf 7231862345302922264590) (lf 15906717924) (lf 15906717924))) (node (node (lf 113809185431691) (lf 105562780467235) (lf 113809185431691) (lf 113809185431691)) (node (lf 91277957943850287122137102) (lf 864774699660869656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085524113) (lf 96762593771568) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 792723698129174564) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 1144021519279570988) (lf 3825410069) (lf 3825410069)) (node (lf 35737953443865) (lf 9371846796239801221150) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 7674611221371986198536) (lf 1827037) (lf 1827037)) (node (lf 8658083937) (lf 1044926379994873894) (lf 8658083937) (lf 8658083937))) (node (node (lf 15369347237) (lf 774702708455473176) (lf 15369347237) (lf 15369347237)) (node (lf 140200551833759) (lf 8264979109117012951084) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 1153011673150554124) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 8707718983484380266544) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 8781713133058793504830) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 7822131139562495524888) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 8265096210403906191418) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139654017663206) (lf 8707655914397899292686) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114358941237384) (lf 89620398587928) (lf 114358941237384) (lf 114358941237384)) (node (lf 97318323159184) (lf 1143997876692549656) (lf 97318323159184) (lf 97318323159184)) (node (lf 102762974726248130400632852) (lf 1153037517043269712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248985321) (lf 936838887815741476) (lf 17248985321) (lf 17248985321))) (node (node (lf 1302683) (lf 139651063988270) (lf 1302683) (lf 1302683)) (node (lf 94905178124557991190806554) (lf 774711503206318120) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402717) (lf 1062924286098341896) (lf 8389402717) (lf 8389402717)) (node (lf 3252619) (lf 792726996932493354) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981128999074) (lf 864777999537930270) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 70922862567481) (lf 927836089560449068) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547845) (lf 1153014971685486604) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 9445804919216218685488) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1044939574134423608) (lf 1138821)) (node (lf 57727112224777) (lf 927836090902626348) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704851525) (lf 102262903357486) (lf 5704851525) (lf 5704851525)) (node (lf 7047028777) (lf 114354578489356) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 9003083092232709718120) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 819738698689396760) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 8265096218100487585864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315529777) (lf 9445615749340171108366) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268876947) (lf 878307491057238046) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 864777994169073694) (lf 16443023509) (lf 16443023509)) (node (lf 2023623) (lf 8707529810309797806088) (lf 2023623) (lf 2023623)) (node (lf 70926889558125) (lf 8781713118765142343716) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 999886538786652302) (lf 954868685058244672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244511) (lf 7822284270745919422504) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 8781587002582412951560) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424531) (lf 9445588743135569625130) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 1044939574134423612) (lf 4630585349)) (node (lf 792726454291169416) (lf 864793392700719162) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503843527) (lf 1144037459110920238) (lf 15503843527) (lf 15503843527)) (node (lf 16846282987) (lf 1098992666072973324) (lf 16846282987) (lf 16846282987))) (node (node (lf 909820593553129611) (lf 89620802043934) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026184060943) (lf 9371765728147973521432) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223439) (lf 1004417075240370184) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 747687702123823140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562903) (lf 94568939110444) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322675) (lf 8264979101420431556638) (lf 135802505322675) (lf 135802505322675)) (node (lf 1843417) (lf 747672308961034248) (lf 1843417) (lf 1843417)) (node (lf 141304358887615) (lf 8781451911086266007590) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1400995) (lf 1144027568137027662) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 954857684640055340) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 1071934784021839884) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 1071953475719856176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1071986461069115452) (lf 4764803079)) (node (lf 129205167038635) (lf 1144030863249358932) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013061) (lf 954863184882860086) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 9445471634152094990350) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113810124955787) (lf 113259361976387) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719405) (lf 8265042148516679974936) (lf 3288719405) (lf 3288719405)) (node (lf 123159329702032) (lf 129749620514872) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023667) (lf 8560081973902582349860) (lf 2023667) (lf 2023667))) (node (node (lf 5973155865) (lf 107214866432046) (lf 5973155865) (lf 5973155865)) (node (lf 1405158271937216536) (lf 9371900839435329765406) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1810587) (lf 7231916385199915925512) (lf 1810587) (lf 1810587)) (node (lf 8658067521) (lf 8560145025396877279270) (lf 8658067521) (lf 8658067521))) (node (node (lf 30239321546759) (lf 864774701003046936) (lf 30239321546759) (lf 30239321546759)) (node (lf 1144019871287689374) (lf 7600923344060025405484) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852630117) (lf 855775192826560524) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8707746005082144538672) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 8707800059272789360708) (lf 9740205152082650513412)) (node (lf 33538124898317) (lf 6346436649659320827928) (lf 33538124898317) (lf 33538124898317)) (node (lf 876619) (lf 7600959383852160712768) (lf 876619) (lf 876619)) (node (lf 1144045712696983758) (lf 7674647253467540111374) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114361021636744) (lf 878304192119652376) (lf 114361021636744) (lf 114361021636744)) (node (lf 1466419) (lf 7084306415907579953182) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 792708304429219848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753999134952) (lf 1153011673150750756) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10671579283) (lf 927848737836482614) (lf 10671579283) (lf 10671579283)) (node (lf 138001260109995) (lf 864783491727212584) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305045) (lf 882780298319200264) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 9445525692740786323498) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 1008893187614048286) (lf 1384489) (lf 1384489)) (node (lf 70922862534705) (lf 9371900847131911159852) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449944167) (lf 882802288551657484) (lf 7449944167) (lf 7449944167)) (node (lf 3211577) (lf 1044932977064640562) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 936856480001851448) (lf 1138823)) (node (lf 57728185999369) (lf 100065222246446) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276696404162) (lf 1008911876090232878) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241481) (lf 140746078781452) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 9445831973799331790956) (lf 7379454317793767399556)) (node (lf 129754184655018) (lf 927825091356901400) (lf 129754184655018) (lf 129754184655018)) (node (lf 131405666967755) (lf 8265096221399022469198) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657707057) (lf 9445777878926756741134) (lf 8657707057) (lf 8657707057))) (node (node (lf 1253525) (lf 1008913529518686238) (lf 1253525) (lf 1253525)) (node (lf 16375906452) (lf 1008893184392413214) (lf 16375906452) (lf 16375906452)) (node (lf 1777753) (lf 738665109706276872) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 765703200144965670) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140077751713934) (lf 105564056027200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 8265042157312772997160) (lf 69823350956087) (lf 69823350956087)) (node (lf 843877) (lf 9445777875628221857800) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 9445669807928862441514) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 936856480001851452) (lf 2483200005)) (node (lf 1044931881915957384) (lf 1144016569598197818) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729796874309) (lf 8264979114614571089974) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 1071986461069115404) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863667727) (lf 107213659177000) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743823) (lf 7822257240352062128152) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510223439) (lf 129756532932620) (lf 6510223439) (lf 6510223439)) (node (lf 1675407238955417700) (lf 8707610890496253411364) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12282159251) (lf 864785697394393132) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161190) (lf 7600923336363444011038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777817) (lf 8707610875103090622472) (lf 1777817) (lf 1777817)) (node (lf 9445881521099733975230) (lf 936839987327336486) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10773348923201055662114) (lf 123156242071648) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691405471) (lf 6863008545114027376684) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 792723697592205324) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 882802288551755824) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 7674728344649111994430) (lf 10134560903)) (node (lf 1053944578930204834) (lf 6198817661073102192664) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595131529) (lf 7379562422871689527354) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735119) (lf 8781397854696597929998) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394321764490) (lf 123158389719136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477613) (lf 8265069170114444247064) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 116012436029500) (lf 1745107) (lf 1745107)) (node (lf 17114783987) (lf 90163980468260) (lf 17114783987) (lf 17114783987))) (node (node (lf 972861642219094152) (lf 116559171977262) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064487979) (lf 774711497971826728) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 9002803816279254106120) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 8707745999584586399782) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120685952419553314) (lf 1008889889079164952) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356260921) (lf 9371810775139363586092) (lf 35738356260921) (lf 35738356260921)) (node (lf 6778560549) (lf 1071947978161569804) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 8707800048277673082928) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92918464454791) (lf 3195253) (lf 9003074065242245660740) (lf 92918464454791)) (node (lf 26941055082509) (lf 8264898033328603856920) (lf 26941055082509) (lf 26941055082509)) (node (lf 5033730061) (lf 9371846814931498893376) (lf 5033730061) (lf 5033730061)) (node (lf 7449976881) (lf 1071934784022183950) (lf 7449976881) (lf 7449976881))) (node (node (lf 82814444134824463330082835) (lf 927848735823216664) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920815357227327522) (lf 774706000413687838) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 974937) (lf 936823494652559368) (lf 974937) (lf 974937)) (node (lf 140753864818904) (lf 8707718976887310499876) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 12550627467) (lf 1144021519950659638) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 1144006672784932904) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 1071931485487333384) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 936842186350592042) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 819747500822282280) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953567408) (lf 837769590141796398) (lf 12953567408) (lf 12953567408)) (node (lf 6912794663) (lf 1071953475719790604) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 8781505960878864318514) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1062977062656868408) (lf 1204363)) (node (lf 128104447402149) (lf 123154966773806) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276495052932) (lf 1144024264971190318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1071961172301299724) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 1143997876691910680) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532684431) (lf 1144027563506499662) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380159482921353264) (lf 7674638249566820237332) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1745045) (lf 774711505823563816) (lf 1745045) (lf 1745045)) (node (lf 34638441930791) (lf 7084369466302363254814) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 792724797640802342) (lf 2089087) (lf 2089087))) (node (node (lf 6510092313) (lf 1008916278633300040) (lf 6510092313) (lf 6510092313)) (node (lf 34638576148527) (lf 8265096200508301541416) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 738668406630367244) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 7674647272159237783600) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 1044949469739221052) (lf 11074084997)) (node (lf 32438613270539) (lf 1008911879311720512) (lf 32438613270539) (lf 32438613270539)) (node (lf 99135754527527676485877828) (lf 7822284278442500816950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1024109) (lf 7674512145478718750734) (lf 1024109) (lf 1024109))) (node (node (lf 9961593105864873598986) (lf 100065222352950) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61027123585063) (lf 7379562404179991855128) (lf 61027123585063) (lf 61027123585063)) (node (lf 6510223433) (lf 122606552842276) (lf 6510223433) (lf 6510223433)) (node (lf 16443662549) (lf 765702100364902436) (lf 16443662549) (lf 16443662549))) (node (node (lf 6715326495144419672198) (lf 1008913530458210348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 9371810767442782191646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007699) (lf 6494019600652427411464) (lf 1007699) (lf 1007699)) (node (lf 2105473) (lf 1098969576328593446) (lf 2105473) (lf 2105473))) (node (node (lf 11611218085) (lf 1144037463741677664) (lf 11611218085) (lf 11611218085)) (node (lf 140200686117023) (lf 8264961094718503436332) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 936838887815544844) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 1071953475719888944) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 8560226103384309628990) (lf 11208351879)) (node (lf 1417261) (lf 6862900447727854010392) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 864793391358541882) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438094895) (lf 6567833601843698991118) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059465) (lf 139651064135806) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390276241) (lf 954846692208443416) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 130856849883196) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1062939679261130788) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757524668552) (lf 123151745310766) (lf 118757524668552) (lf 118757524668552)) (node (lf 67624059232299) (lf 7379472340983537303592) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956932425629850) (lf 855758700152291336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 9003074048749571244070) (lf 3187075) (lf 3187075))) (node (node (lf 100616656707719) (lf 774706006990356510) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592313) (lf 900814491796176940) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 93462515236876) (lf 15638241445) (lf 15638241445)) (node (lf 3195187) (lf 8707908134668730171440) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 9445777915210640457808) (lf 92918464454789)) (node (lf 59926672416781) (lf 6862963498122637312024) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315431437) (lf 9371873836529263165504) (lf 7315431437) (lf 7315431437)) (node (lf 8657952849) (lf 1062927584633257998) (lf 8657952849) (lf 8657952849))) (node (node (lf 12013756563) (lf 1144021517937393688) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 7379472335485979164702) (lf 12282388627) (lf 12282388627)) (node (lf 581655) (lf 639585917635510280) (lf 581655) (lf 581655)) (node (lf 8523833403) (lf 8707745998485074772004) (lf 8523833403) (lf 8523833403))) (node (node (lf 1802394) (lf 1008913531397734458) (lf 1802394) (lf 1802394)) (node (lf 68723570860077) (lf 7822239234749645635624) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 8560145008904202862600) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 855777391849996330) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174537) (lf 1008898685172187176) (lf 31338833174537) (lf 31338833174537)) (node (lf 17181450416) (lf 954863182198259758) (lf 17181450416) (lf 17181450416)) (node (lf 15638257831) (lf 104457765847052) (lf 15638257831) (lf 15638257831)) (node (lf 3277117) (lf 107756703416376) (lf 3277117) (lf 3277117)))))))
set_option maxRecDepth 524288 in
private def p32372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4a885cd470072354486a82a12216017c681510b9a8e00e46a881ab21aa0a8c0f486031b1d44263bf80b2a20f220c3db51059b1a3544344868d1b161b9c6c947bb8ece1eea24fc40900c2127c3008432a2031a4c333872f1b2543ee314862b0abd432e01c90cb1aa143de6a38d5121aa0a7c1958d7ca1d7171401481e30b8a00a436f90e7827a0cf2865ccf7013e09941214d458f7221d644287c68edf086c0d586510392169c2d490ea8ca3003400781e90b62096201cd0e70072086c871865121c9168e3168258807300e46b842f581e60bd2234c2b121f6351a01cc5a31afa00e46c8846906a61dba234d0e70b4635146a380391b22432c69990e71ac6168c6be831f007236442f481a521ee34340d5800f0152072468181ef04520c2c0288d8b1ab611a40798874a19706ac12a90cb061605b41ba50fb857e0af48494d459ac6168c6be83d71a660694158835510fb1e4c67b4875a1f60bd23c9c09f04de0e0c12191030ff1168e01c8d910f2635c46c685a31a8e09c43108d33034a43dc6868d630616356c079831d06ae0bd43f087670f921d8687082488b4700e46c887930bd234cc0d290f71a1a439c6b181ab10ea07240f782290616362c6ad80f3063a21f404c80a91a0633dc028803108d21ee43b187610fbe002c2d182f890fb34346ad80f30be206946558caf04b209542dd86370c660d441b58d8f05ea1f7c3b187b903ae11a416080491a0600a40808511031a128406d48759b1a011c8788cf68f271e4c6b8485da14204223c9c0391b2217a4873879321fa351c1378cf68f27439c01c8d910bd243fc01c8d911a6643dc8738d630f2642840aa830b1ab60c741ab8a7d076a29fa3c9d0f721ce1e4a3b7c30b1ab500e669990f71a1a439c6b18039063e35f43b78d8b0452177c8718d8509c233dc88083f505c9216e05982470f33440c3bf476fa1ce358c18f8d7d1ae243dc3b787170e2236346c985e507ea19243168d470f27358c67b90a102aa09bc1f28a808edf358c2e490f71a1a08042f887930c2210d442d86bd10fa1dbc3cc885c90bf101c02385eb0835217687b8d0d19ee00c4850810c90b7137c2708d85101f101c02385eb08391e4e2e490f71a1a21743b188770d7a137c2708d85069b101c02385eb083d00e669990f71a1a44140f782291b1617242f8803909be13846c28407008e17ac20e84350c22217c3b587f1069900e669991050452362c2f885c903de43dc68680391b0a101c02385eb0f26184421a841a8f27069442d885d0ebe1d8c3db879308d20004003810a807343dc6868039081a100c88282291b1617c487385c903de069443a875f0f6e075c1a687ef0ec6203c43b84151a8a1af21a6c34d1ac535168738d451b1a1c5c6b84d458bca1924313862d1a8921d62e488752211441687b8d0d21ce358c8718d850ba613848828d8b220e442635e863f0c9a3632883c20110ee1d8c3f7834b07aa0b92328c5e521ce1942882d0e721c6177c32890e599ee43946c2510391061f12880cd710ba6364c84787110d7a21e43b387fd070e0a1c1378d8d21ff351c87ec62d0c950d36850834ca1ef439c6b181ab008643dc6c685e5039207bc10d822906120c3c6998d8b1ae2356c6c881a50be20c7435386490c4e18b46c78d47056a0d5c0eb82f721f71ee487cc8850fbd43de67b90e71ac60c241878d711ab6364438b81a90d4e173c87890e303de086c1148d331b160c7435b88750ebe1edc3ee846921eb001c17c50f188fe3612875c1e921d3005c12c50e7a1ce36142f582911b1a35c467b828b1a8e071404f862104be43a468690eb1ab60c2c65590f0a1e7211c3c250f1880e106c20f90ef8a4e43b62b984f0a1d700c4203809f034e0d5c07982490f8a1d7c3c8810b09be107a874c621034e0c241878d5b1b220d5c2e787170d4e09243e2875f10ea1ada873ccf70522439623f8d8c902321fc40850e38356011c2f581c8a1c3027c67b50df90fe1eba86ec637015a096a42ac76710aa1692849cd031b1e02a43198258a12315bc292858e8c9b19342d486508f43069c02882b303b1036644b87a081af035c00b80d8a11f35c46c983e71ac5422e8479093211619cc848508fa126423a84cc6851b19425e02685f103b1424e84986850ce24262849d0930cf2425a86dc1c502360c5a86cc0ad0abd435e054862d04b943566998d51053a351a869c57d0a5a131c2c74d89819242ca6a2cd45056a363c21b8d889a8b351c21b8d44a1a307f40f88d1ea167059c0c744558afe42ca224c45508921452867c6330cd143361b483070b720972865c63504b143261bc87098e121c1c2e250a9a152065c863c171005111a62f881da88c711a42828462a18b101c27585e7083d430e318862f0abd43060b4816b005142fe4458832a17b05c405750bb9116212a85cc63f18a142de23984a8a16b06ac0d68234905b195c44f848f0ee71dcc41650b38852129a858c7050e7142be1dc8b1aa15b34a46a582011aa519b6319825c8cd719b42d8866aa1571b741e743738a6e05720afc25504b205b431a86370abd05560af850902a90dc61b9855d06e142a609a816f032d429e0b98190a14b19ec33a9048a147059c0c850a19a1a051c6b1509f9b1e363433b8d50a13b069c15c83550489426e0d181b89b7b36f4019802d19e936f66de802b1a35) (ReplayFast.packedGroup 6 0xe1a89fc1a303e60afc0eb50f1808a43c289ec0311a3a068c2e880331ac606f43d7887f0ffa0d441b48d7d07ae0e0a89dc0a904b107763db87c503b90ece0c483b2a273440c3d55137806234741408d709953191c2d385e10cce36443978ca8a26b00c468e8033016544ce2ec86468f0b211c3c280b2a24b17546c85123a20e1eaa88ec1a3037943d605790c58a9605fa861c5f10c2142760188d1d050233da0eec2b106aa0914121859d000a0772849c1b1006234740d1825d003e02a41838d03063201440ed4d5b8ce2363a656c42d005132a63888d9290fb362c2ff81e68ff309143e4887f0f5e06da3f6c669030a122406147df836216c42dc81ed00320c1a3cfcd8f1afa1e06311909c8ee306c43b8435f83620d7c3b8c017003e07b42d9830686bf06c43b881ed0032017c1838d030b720a841af47718b62180c12e8d8f0546351a3b3c0311a3a00cc67b4763834617540db475f813602ca37bc7c50f6e0914121859d000a0762377c3d907051b8e3d7887f0beb1ff41c1435f84ba351a18dc09f0062347401981a30f560c6c123859903790c6e3d580311a3a00cc0d187c90ece1f8418d8d33036a07cc6b1431b8f5600c468e80331afa0d7c6c5831b0662356a2d0c5db0c390cc62ff81ad006234740d18cab195e06f40da85c70baa175c0f78d911b0a187437184490662018c0f5431b8f5600c468e803303460d840de859b05ee0c6c6b1435f8f5600c468e8033034617340de41c5808a4312018c1c5037e00c201cc6ef0a0e1bda018c1c5038600e46a88031043e362c33e86891b1e36340bac6270c9102960bb8175005100c6849803921aa34cc6a381a70f3e07140f78d63014a00c46ad831d03ae1ee43b187c70fbe35c41ab911d0b420912018c0391ac6354489280a5212600e486a8d331a8e1e7c0e281ef1ae20c2c6c880311b1a188438b8771060900c60e28039046e177c018862722461922018cd8f0072424c86a81c50f3e07bc6a38d33014a188c0188305834e1edc3e281d9000a091a07fc8850f0102960e281bf1ae202940e280391a6616746b1909321aa351c0d3879f03de35441f180ff048e001488581d481ff00e46a88d6307c602940e28d33212643546a381a703de1f143e3875f0ec61fb43dc834903aa001487a8d5b06124282052c1ab038a00e411b85df1a6617cc6c785f50bda16746b1909321aa351c0d3879f1aa232ac657831d063e356c1858d711b220f8c43e835f06ba44cc013830501fe171431390c31b1a158438b868d014a091c3e287718ebe1fe41c340a59afa363c6c9872f2126351c3cf8cad195202942a288450ee22ed444c8726a267424c01c90d51ac6071411b8d330be6363c0d5831d1ab635c443e83511aa20f8c18f8d7d06321e7c18385b9223e0ffc5d5487d807235441f190931a8e069c43e51318b721922018c75f0efe0c240188d0ca1eb424c01c90d51a66351c0d3879f038a07bc2ce859f048e1f1c3e487630ece358c3dc87e1063a43d40ea512f8f921eec3d0512ba1420d22849c0391aa2358c849912587c635c2849d1230f3e00e46a881ab212635f48928d332256005c05480e91a06281450582af1b1e18cc3018257076a07b2895d125225e34ca892d0931afa448c6b181ab224a0c746ad836904aa424c6be8d63224a0c746ad83690632448c0d5801f060e16e412b5125a2461e7c01c8d51224a02a40748d03054e2812892d0931afa448c3cf80391aa206ac12a82590c66363c1548bab076a2e9a849d1231ac607140f780391aa206ac892875f0f6e44ac69981a5054a0c7c0eb81d50be60144849512ba25e02a4895512f838a087c6c59123007235440d586890b463632896c05f04b216c40f6512ba2461e7c01c8d511a0603a41558a04a2531d8c3c080b2a24b1f54892879f038a07bc01c8d510152340c893c2ab05b5449601c9125224e18cc84f51278ff2448c3cf81ab04b60d441c18d70a24b07140e190fd224706fc0e2512186a20e0a88fc5f9223544760d2831d05ed442e3db88830faa0b6a87fc5e50c91432e43f87fc8fbb0634069479f807235443ee80391aa21e7c67b825f0072354413290fe838b00e46a881c510b733dc13d8d708fbb17943cfcd8d04fe33da0e2c1c51ac51e4e44187dc8eeb0d541c142f58eea1e7a018ccf7013e00c405941c58f260bd40e2864c8f2735c417a80391aa20f8c3c9828f1a8e442c0d3885b0612356c1ab90cb0f8a1d7c3fc8382a1cb17fc0f5806300ca1bac372851490b733dc17a8793051e351c04f81a72216343401890e510b544263e2875f2211446626f84e1220b107c6c250e585ea179430f864690f3101c20f45cf80ca145217ad0e5008e101c01c8d511ae20f8c17a8d911b1a1c5c88281c70b9e107c42f84df0a4e44641848d5b0d4e21e435d511b8e5e199a88cccab21d9445e2fc861c8ed71dac43d86b6a22b219c43d5105a1c6439243cc8790ece1ff41c34793807235440d581c90bbe17946c586891b190bd66b8879300720bd41479104a227017c0f45111910a1f5a887cd8f1a0602a4336510d83ca079c00b85b104b919462ff8d8a85eb1e4c2f480391aa206ac0e4830f0616003c6868d631ab60f8c0d4910d07061fe43af86510fba34cc18e82f4a21b06ac1a882548f2700e46a88d47034e442c1858d631ab635c467b83e306ae)) (q (ReplayFast.packedGroup 6 0xc468e81a31ac6174401981bd0f5e21fc3fe83e70e260e1a061c25f1ae2358c0188d1d018634cc0f983310f5a22143f783f10476000c0a0824b056a363c18d8d93060a0cbe313829886370f9c1a7424b84be358c0188d1d03e60cc43d588830f8a068c12590e1048d092e0188d1d0346358c0f9825f06621eac44186f706a21eb444287ef0f6e0fc42ce862303ae363c18c824b07960f541a7424b84be358c19887ad110a1fbc397908f069d030e6b180311a3a35c412f81b103460cbc061820d1b1617fc35b86bb1a0635f405182b70635030e001814104be0cc43d587ad110622143e287ef018606c40188d1d03461e7c0f3801900be16cc30183071a06363c1a880a30c460aec125432f806234746b8825f034607bc19887ab11061f1419786030ec2363c68186518c460aec0518246865f000c0a08d7103de097c0188d1d06621eb444287ef01861eac44187870f8a0b740d881a303da0064024805f1a06028c1978d7d0ca20aec6c786a506a2092430f86210cce363439787671b251a9601881b1060e0f2c354872f062e1a946c94651814600c468e81a30486091c1a8861f0c460f243f68d8e865f028c1c482b70d79030e6b1831906560d241eb8d7c800706c40018d330186017c328832f1a8e097c6b18d7106621ebc43f87fd0ec207b41958d7d07ae1dd23b0c05f0f3e194419887b110ce1e5c3d588830f8a16cc0f086031b1e188c42e81b1006234740d1830706a21d823cfc65106621eac44187c5036207a40f2860306561e7a35bc5ff0446444a328cd63036200c468e81ef041a19440f440c3800634cc35b832f1a8e340c06182b7057635f46c786030d7607bc11186671b161cbc6b88d9321321d9e12f8d6306621ebc43f87fd07ce32a41c340c3865e351c05180031a661adc12f81b1006234740d18d710ece1af419583310f56220c3e28787048e090c31183511b1e180c33486bb03da122416e8049018606141e44331806234740d183308d7b097c0188d1d03461af23b3cd63006234746b880031a660cbc6a3825f034607bc1068d8b0bfe1aec35ecd7d06370d5412187c511060c6c67b4003865e351c12f8d63006234740f983f10006340c2cbc0510566068c35e81d90b2e16740db913921e11af60d187b70f72220c44287ab0f8e06dc2cc90f087e300c468e81f304be068c6be831f1ae2077444187ab06631d9c0da40039ac600c468e81f307e20cbc6a380031b1e1adc182908f006234746b18cf70066441419843058e5e199c2d386470531000e6b180311a3a07cc12f81a30c460ad42f9830503ae220c3dc87ab110a1f1c123800306610fc689e81cb0d6e00c418c83f10ffe44646c7911f0e5e08d433580cd0d7944666b180311a3a07cc1978d4704be188c15a830511061eac88c8a9307ca35c288cc0311a3a068c85081b7061a44923ffd13d1ac600c468e81f3065e351c1e8872f1ae2363c1f282b516de0b7c50d43f19b2644f418c8d63006234740f9825f07e2450485086a506a235c488c87630e221ec41c2876b90ce1ffa352c0fd036200c468e83070d4a1aa46c88d710baa1d8c388876b0f6145066b183f1006234740f98a7505be273a89ec3f505ba0b848a08d931ac600c468e81f30ae244f28a0cd63006234746c981f3195e164c89ec9ff0e9a2802895c5f90ccd44661868d90a20b0d2c3d688850fdd1ade35b8cf6a1e3028c1598246a127364438b838690f7358c1f28382860b0ad4182485d81e203f442e43058be60c1242ec0311a3a343401b885c8d7b0fd417546bb83620cac0f346b78c3e0cbc6a3825f006234740d18033013e1adc6c686271ae2363c19887ab11061f1412482470f020d4415a8d7d1a660cac3ef433184be358c0188d1d034606f40da85cd03e6362c1988d328d6f00c4197863b053113a636a841f8a66186c379432f84be06c40188d1d03460a346b88d8d19ee174401981bd0f62219c3cb913d0d6e34341978007060e007c008802701e2097408585a909be11fc882432f806234740d185d1006606f43d8886710f606c42d585b90b7e1a94354825d1b22003c38b91190d75001e18c8cf7006234740d1825f051a36342e880331ac606f43d588830f6e06c46558caf000e003c0118251062e11fc6c285e7083e106c2e284e90bda1b7c21584670a2a17fc2fc832d1a66363c89f8d7c800f0c6467b8d711ac600c468e81a304be0a346c685d1006606f43d588830f6e1ec443387970f5a22143f781b104ba19b42d485bb1b1e0cbc38b87131b22364c0038d7d07ae1af410686e71b151af68958d62800f0c6468680311a3a00cc6b181a3065634cc0f985f303b6001c42e432f806234740d185d10066358c6b881bd0f62219c43d87af10fe1ff46558caf070e19c41eb908f08fe362c6be8d85065a0cbc224841709be1b9c35e8d908d6f358c0188d1d0346097c1468d8d0ba233dc0198d71037a1eac44187b7227a1ec4433887b036203f41868d910e2e43c48a08d7d228634cc0f986b706320c04849825d0cda16ec6c780290be601240ed50939ac600c468e81f30346097c1468d8d0ba233dc01981bd0f56220c3db81b10046094484985ed0be217146c5847f0bba361235bc0fd03620c1c35286b6a28706c41958307219a16cc00b81eca2831c5c0188d1d034617440198d63037a1ebc43f87fd07ae) (ReplayFast.packedGroup 6 0x1cda2cbc12f02b111a685d888887e304cc0ac43e790a61e9a1eec897100d0f5e3a286fb0e350ece09790a6870f15f484843858d8a0d7e29486f0837300ec0dc434f8e7e1d545b38b690cae1bec392434980de0cc63db88830eed0cb630386050a290c7e3198666855b1c140f5c6dd0e6d07562de85b100b207a20ddc28d21f9030e0d181ba8007358c0188d1d0006354410280c3045e0cc40ea90d505262d5a0eac1d5063e340a0eac0c31a660cc40ea87ab11061edc6b180311a3a000c6a8820503460a9c2cb80511a8e076415685f30be235f46c78d8b0c66447c6c98cf707de0cb2061c0c3066207543d588830f8a000c6a881b1006234740d181eb1afa0cac1af87df0ee20d2412e8d031a8e028c32882471b1e18843018d8d03ce44cc11c434980be092411c81e48663000c42d8d50865b358c0188d1d00063544102832c83d7000c6a882ad1a8e0a7c6b183dd00623474130820503d50ab66b180031aa20f740188d1d040a0ab467b832d84ee07aa18fc0c3000606c405490d70cda427a182d1110f590ab606180031aa206c415682ab221d030e6b180311a3a000c6a88351018635f41ee8d7104ea1b8c0ea42b7863e17cc89f42498bfe0c120f5c1d50f5a22143eb82da83ab358c0188d1d00063544102833081870d446b180311a3a000c6a8820503460da46a3826106621eac44187c50186363c15186230489030e6b180311a3a000c6a88d4704c2081419887ab11061f140ea8293018507560018d51006234746a382610362068c12482450146435487b832c8187000c6a8861f0c42363432485a70bb244046c540038062347467b803303d6030c00181a303aa0d441b491371a8e06d404f87ab0f5e220c43f87c50ffa092430f86210c4636346c78d711952192c1c285a72236423a0eacd71213a07ac19887ab11061edc0ea82b71a8d07560f580c3000606c40188d1d0346095412b801f015216e431983072286340c6c783191a660b0402881d4856f33dc04f81eb1ae2427419887af10fe1e0c89a424b8156157a0f5c0c31ac600c468e81f3041a34cc0038d8a81870d2406182fd03d60f540618351049607bc15b431ba1961eba125c1eb07aa030c1a8824b056f35c437183308497358c0d880311a3a07cc12542438a6614520f5cd7d0006358c0d880311a3a07ac1218d7107ae2ee45ae831f0497083443e8d3284870bf406141eb81860d446be8003036200c468e81a303de07ac6a382431a6611a412586f6848707bc11180311a3a362c2e681eb1a8e030c00182fd06a235f40d880311a3a068c12181ed0c06363c31182b90ff1090e6be8d6300be340c15b8bab07ae35c20f5c0c31afa000c6b181b1195e0dbc6b883d705fa2ee418f8d3317560eb45eb81091b1e1cf4161860506350426301863321d207b2061cd7d018635c40f781b1213a0cc43d7887f0ffa358c1eb8003021236340ee87751a8d04260f7909d06621ebc43f87fd0212351c1aa887a821304246c580030362095c3198d5a83bb18b412b410983de088c6998d710362000c2348d63063e00c468e81a3213a0cc43d588830f6e07740eb8d470be6363c31982568187030c6be80031ac606c40188d1d034607ac0f9820d021234cc6c58d470d6e340c15b80a31ae20f5c84e835514fe090c1a287c7110a200c1d941eb9afa000c0f58d471ae242741aa8b5a83d735f40f58349a13a35c20f5c003036207aa125c8830f560cc20f5cb5704aa095c23480170b6207a469940c39afa35c484e80c303d6351c12581098006358c0d88031021234720f5c1b1213a358c1eb8003006234740d18cab195e0d545ad81f3041a34cc6c585ff0d6e340c15b80a304861f1c442880303d60c641d941eb836207ac00c806500c60c1c29b86ab0a29030e0d88d71213a358c6be83d70282000c0f783310f561eb444188850f8a1fbc1a480c306320c7c6a38d3306aa1e045d48d8f056e0cb6301831b9a060c1602f81ec84970cc43d688850fde030a084c1f304ae34cc2d88108837b14dc0adc6d10de5042612a801703d1030e0a08d7d0006358c0d88caf04aa095c00b800f003e008c05485b90c660c1c6818d8f063204cc161834921522ea41c78af6800f06c419585ff0446079a001c00304be00c468e81a31ae2030c6a3828d1b1a33dc2e88033037a1ebc43f87fd0496363c0038d910e2e19c46c5867308fe364c6c2810906a20e1c6b18cab195e0f541eb8d7d0dca056c097832d0791056e2ee84070892105c20d852b008a056a084c0311a3a030c6a3828d1b1a17440d1825f1ac635c467b8033037a1ebc43f80071b221c5c3fe83e50709001e35480311a3a068c12f8d631ae2030c6a3828d1b1a174467b8033037a1ec44338797000605040d88109060a0f5c6be8369000d042635480311a3a068c12f80c31a8e0a346c685d119ee00cc0de87b110ce1e5c001814103620d44003c30d1a1a001c08480f1060d0c160618d47006234740d1825f1ae20a346c685d119ee00cc37181bc8497030c6a386331ac600c468e81a304be35c41468d8d0ba233dc01981bd0f5e21fc3fe8caf0496364c1828d7d07ae424c12f8d710186351c1468d8d19ee00c468e81a30ba200cc0de87af10fe1ff489086a90186351c0d8825d003e0c1c1868006860b18cc0d883690e5e0974333866b015202b430084a28497))) (q (q (ReplayFast.packedGroup 6 0x15e444a87228fc321fc3f051198dfe15e41d186cb0e45444636a86f49a8f160c21484c31a8d443e1698baaa20b160c49b80750322063c1e3872f019203345dc8bab05ca07945e782d30cb6073479541eb8b060f1c0f54817904a205a272c4d109c944062be85908fa321bc3e882c6a1ef06ac18950ef8da21bc2870c31321c20c523b6c00b108e1db2156c581055943b610b8d24a1d3134408184e6a1c3010c0e4483990a620e2412c8971049360e0358d828b4706bc2d1509d875a427286ac85d10d1432e2998bdc90db21bc43650bb8a12144c37843b3878a16041d950ad8b060eca853c583214d427e793821721591f4e40687d2a13b0734193509990de1f426c8c79f10110cde089811b00510cd619a8513066d2da62a6854f06e91c6e2c1871a855b0f0c1564b5d82662d725b3c4d721dd1fce44587f296cb15c40bf4b5f8df61fe23f2c8970fc91ffe2b987fe907b225c41e850296b71b5c36d85c496b315c443e4b5789ae43b2405c80d10152ba6081817c94df2274415c86f10550d3e2c183c5214d01d603a8b650f360d3a37bc57907621bda3d7c3b507ed01d63d7807516b2025c574819b14de27d608b87b6812f059c1eb407580ea2d9c2b3809716d21bec39f857913ea2ba45ab8b5b112a14cc44b8b5f10922d824fac07516ce159c04b8b690df61cfc2bc819b0ff229bc4fa8895112e21245b08b5f1b13021c5b1c11702a92d8628f84bf0b112d6e03a8b670ace025c5b486fb0e7e15e45ab8895112e212484c8a6f0a4212f42c4491f8bfe1872363d0c102fd01d63638ae9123e1e6c5b28075033629bc490c5370de2144c5ae46c793ea247c3cd8b651b1229bc290809716d2059c1eb8b590d96160c490857900ea1b1c37885090a5214cc84790b321462d8c5af8b5b019a0e242b186ff16c21c8c2598d908d8f247c3cd8b651b1229bc29085831242025c5b485790a261b1c8598895019a225c5b0884916ce159c25b8588a13304bc5aec11702b1248648f879b16ca025c3a38b68923f1ebc5b287a78afa14bc3d347af96ba247c490819d033e2ba43d78a6ea1271b5437850918fe21694433885696af15e43658b570e451b1e04b8b690af21b1c36a850d16b22d6c37f83a30e45423e2c1908e8a1b1434289908f876e429a3d4c80d0f51364643d858896af0eb45ab47e791021f9a681c84d0f3b22043ce482d8da61b3c2e2434f96ba20b4574809716d20e740cc819d14de2d944fa85370afa15c42c8834f0b1d20b65ae809716d2160c681908f1b222d942b8858f2122428c09d8b59072e20b2848c389105b27d41a7c4ab012e2da42bc84c521a62d845af834f084611b441643dd87ba2252847c5831b221e9c5b24d9196ba36240cf8a6e9b13247c49087af93ea059c2c1812f031e20cc3d7409780ea1b4404b8b5d0eae1bc428485370a5e29bc5b28d891b1b16041df87370aba06426c5c581077e428a6c4c19b15d1361638187010b89358e26d87010d5d356e15d8fbe9aa3160438283c50e79351e06684a2812f025c3aa8b6513ea0f542c0891f124206740cf8ae914de20cc0978537214642cc39780c5019a2d5c17287c516c20b540ab84b70cb6037c7ec4d338bb21922276c4d709d934364298850812f025c681c5370a5e29bc0cf8b64812f1b4403a86f0812b02540068096995f176430e407d8d821b0c2e2407580fa2da42c0807516ca14bc3aa87a68f8f0bf41b8407580ea2ba465787c716b932be03e8b6919571d5c444c3bf07f11f1e03e8b690b02247c490819f14de27d4097883302ce42cc3d7c0c50f8a05e203ec07d16cd1bde32c872487af160c1dd813b032101f63d78b5b0d8a2d8c2b586b107ae2d743cd8b650e861bfc37b863f0e3101d648f8921033629bc4fa811702aa05e403a807d21811bde35887af16b61b145b183d716ba1e6c5b287430a3215ac26886ff0af22224448888b10a6212c44c88390b12139c27181030dee2ba43fc819b16b229bc3dbc53707e11bde255858302ce05f42a5840f095e27d45af8b61019a10a425143d78ad613441c8837d07ae1bdc44884f710a620e427381030ad61f1c5ac87b716ca0674574819f027629bc654c53702b121f60b3817e906704e46c447ed82e203140c747af8f5e2ba44198b5d10fa29bc0b681170fda15c40be487d90662d743d7819915d11fae40687ea90671e6c5b2816d0f5e2ba40cd8a6f022e05e235ec6bd10651e6e2be852f0f3521ee424885d912e225242dc2fd0671200e2bc86cb072e1c8a3d7cb670f5e05cc0bf47af8d8a2d8c3d7857116ca1d0c0b984d10d621464401884b111620cc2738835820605e2401c5190a9a1bec26885790d62162441a8803112a225c418888709c611e438c483582e60dd41868178900715e41c483c10e461b2c5ac47ff823205f23fcc5790d960ebc39147ed833a2d923e3c6cb072e1bda3e2c115021e00a23dbc7af0afa15c4297858f0b221d545b38b690f6e0e241cb839d16b22ba409d90a28f6f1d545b483d71122214c41c8889111622642bc84d10dee0d3c27b8b6109c613042078b5e8f5f15ac5b347a78ae216423cfc88b11111e6e2b8875b0b211e0622387759066222c40c47678a6e165a3b0c88110691c6e1e0813b214d1bde2bc86fb0e8a0f5c39188890d7b222c44c46a59066222c3cd46078e0a1b442c087570772) (ReplayFast.packedGroup 6 0x4dc8a2463d8c7a1c62868c42909451246211849097af010420c487f8bc21922210c87f084212ec5e68bcf8ae2434a431c13d10c521fe5e984bd0841111604485330c364502210c87f084213145e784c7179a11145ea4a8194de123a41ac40f09ca1204411c823106d111631f856d0a5e11b4211857122021cfc3aa8bd70df6195c2478827103e1e7c2408719081a103c35884ed17a11086540887f08421114044883517a614845ea84f117a244ec26450a9892a2bf65378724884320d45408bd303362bf4290887f088a2f548688bd322762f3c2368bd30ace13243a685330c361624424884b104a207c89f8511084242a4859513b8ace130c89d8bcca29f453c272483595022f4c0cd8afd02ce20d28a7d0bf229b212c2c4443f8ad2103c21f84e48ee71dcc438514b826a00a2391c6fb0e4544de299861b110a119243fd10d15022f4c43f9136a293182c379514585fe0402850c5e7083521fe8508bd315021484222887f01122f345ea8563227744b485f884b0e9a1622896c40f09c921fe2b1887f22961622850d0a1028e2a02850d10d2141446e32d8494a21b14bc878c5710b1d439e2368490a1434284868c4f117a142be09a8100a1432f4c8578a8121422f542b385210e9a1624426879d02a245143ae901ca143137c2228a810206428403f8089179a10642079016a15f01a45408bd30a4211140a2819b215e2bf2866c60303d942be0b38bd317aa159c8a5858910fe44845e8487f909642fc43f84e4a15302d4248435b86b615123b6c76d102942760ef90e6a12f11b424748978612087c19d488b85fa0cd2442c50f0de5220e32c83ad0e4d21fe206840f10fe2f32440c657091d21fe30d846290ef1bec37b486f8bba105a433c05b0a2921962f085e30dda143c22f4863826e00a242cc4b10c7e120424788251039205e29b881690af160c854415f835e057a429c6cb2139211e0d890cc8373175c0dc4845835e4432421c1af225907760d781dc908306948784109835e0422406c1fb21a10bee101909685f30edc85741a983520be217bc1a905ed091e0d482fa83b306940ec41d7834a075a0d3c1a7048d09160d38244882b100c20a41b7834606da248c5770921139e26884e689c7134427145898aea1622391c5790e45062e2bd818a8e4b15e439247218af21c82394c5790e5112562bb8494891f15dc24744938aee124a0dac1a303691fde40687f68f8720343e1478f90a61e3a213c87f084d1d9643f87648f2b21fc3ca477b90fe1dea41fc88510ed1fee44287fa8f5b22143d6482390de208a3e6c86f0f991f0643787c08a07220428140f7910203da409c88b1025207e445881e8c4b225c3124545912e15123e7c8970f9d201640288628ed3211c3b4478d908e1e323bec8470ef91fc643387f08f2f219c3cb478791061e1a312c8650c49169642b85a4902b21642d2454590861512409c8450a89140e41f85028f1f210428144279026109a3b4c815084d03de3c780f680171da400547658eca002a0edc1a503b52d862ba8b60a227059c888c12f03211c9e2bc8726a21f14dc88851058a6a446a124c1ad049119460d38650a1cb06bc89d50dd835a444a419c583106542ce2c190b2a1af06bc86b50b78c06433a858c5812161358e2bf90b68cdb06bc3364417880e105a20ec40708391abe26d86ae8203137408041c9835607220f6c1ad03d909560d782548b2715f42c9458f8afa163a0f4c1ad03d1079e0d681e683cb06b40f244f389ae13ca277c4d709dd106620384188837101c20d44a38afe128a2cac57d0b2910ce204843284bb06bc12e4257835e095a12dc1af04b509660d78258894b15fc25244a18afe1282253c57f094d12a62bf84a88e7b160439e47358b021cd239cc5810e7134760188d1c860f06c41834cd182660dca0cac5830329063e2c1818e8323160c0c847378b021cda39dc5810e751b5e36b8d628d6f06b435b4851835e43723b7c28b0edd055e01487c5025a055a222c44510a12ee62b885918afa14b42c84bab8e7e1e9a49bc57d0a5e1642222c52f0ae215f454080750b221d545eb8a0b0af215f42c784ab21a613145e68bcf0a4601ac307844490a32f4c8a58a8117a6066c57e8583141601d442883451772449409d875d216603345d582e50cd62f3c169865b1fcd2146540807510a22f34035893690a3452403a8851126f282c5ea8bd3097a193431f901b1ace038c8878fac90a32f4c505819b15fa12f429085750aca162442588511116214c40f887117aa2f4c03485650a6612f40b3858300ea24dc31f875d0c9a334489291050a2244fc30590e50c9a18fc35181fb1e75065e2c18196a2971d345ea50a38b06428a278c52909e1452603a82e5221e3eca278c57309ae047c27851478a9a05f28a2c123024a2bf48928bb8885710ac28a5143897a18fc841513fa2822f3c232840d227d450621484c308cd44fe31f846d090113c636284f0a27b059c0bd51398fda00a20c9c583032544962c09124a26f2f440cd8afd226b059c890512582760f1c85151218ae605fa448c57f0852145240bc15902aa144c03486f30c16111a222c42308da195c2228817091d1fb62c187ec87830f0409d8338907320e444847758bbe187221fc775087d447e06280c900510f761ee83f29037220440d511b825e021c0ab4895912e)) (q (ReplayFast.packedGroup 6 0x2bb295ac2e107ed4ace21a84c8a563448c94d435b86b20d6a957c51f18e14ab61ce839707222c72955d1dd01654aa61d783a3164d4a9e0269292a54b0e8463052a38c0607a2950c7530e921d3c653529f809a076a94ec623034d4a6e02882c125254a6602c8028a52f189c3325295829601b2949c5f303b14a462f881d8a51f02a433647bf900a1efa946c9dd13fe066c4e251bd81460a848de82daa517045c0bc5289861e05f2943c60321b94a1601981b48aa315442a3817ea507017c06d43238a6e1bd2190c3230a020c82940c5330a6e024a93fc15323a549f6016909aa4f718b414690e4a4f3189c301849d0cd149de019909aa4eb114c42f51bda37a069a939c09f053a069a938c65f0e4949be32d84b7092549b60cd819d158549ae28987350e6e180c19981eca4d3189c3235267894212a4932c0df099d450e3a69142a4c7015c0a99238a4c3033c85e525f88ae1774020841ca4bb17642f086ec81f7147c2598588814f03ec0538028a4b7147c92cc5670b11469e37f91a6a4af017c909525582760eec0ca5253896e195c928d24f0e4213dc27e858922ee123a927c89d113e20ac686848f09ea16228b5c65711021b2c8b5524d8a3e12fc44a524b9bd63b241428fbca4930a6c12b52478c321bca922c0410bba115c20d52438c5a1794920c28f0c9548fe08c84ee9a3f48fc76e8eb503fe347a91fd23f03e6082c69a523f9aca07d479c523d90da213a910d221041207f410a8d10a443488410781f71a5148869108d12a4773b4c1408df8a47300f40495237894619a291ad2351dce09ac707523584de09a46df4ec39f02378c1408ec2a44f0c5c07e830684db48d49138ddf04da36ea913c273244d48d67098eeb04d63e12919d23304de0a0476252339bca09a46e1523183ee07f4764522fa45e48c47c5826f1c3948c613882871bc148be8188f7f04e6382a00dc01b003a2d6a916c4bd134212d44d5522b946a27340cd89e4a4533b9c70782771f71489e1428ec0a44b18cc12b5223839a3d02910c2031d552f363018bcc8e7315bc29291008db71ce439d86db1b09487e2b28588a43b0efc88f521b8aca12f42c4521981a2033c01452178b6a16ec33452158b5219a2909c1ed0db6180c39e52118ae613b2907c16d02fd48362a0848ea41715342a78376a413144409c84a3150311cc0144183875a2a0208ec573023a060a540c65f084611b45408728a23f47d488f5207a182448288fd11f218f47d40ca81930272431a902cb5b0e75480e03f8077005105e60bc854f0305013e29e846d08de20f440a804f0ed1480606680eaa3ff12dc44a51fd8dfe22528fdc173032547e6284851108c947de21880cb094547d60b78135032147ce3658324a15f05bc857450d8e0a143439b51f1893a13328f7c46d0925452e09c914a910312ec2368423110147b616e83fa8b2713142c951eb8eb247aa64ccc990cb630aa8f5d15f220247a628385091b19479e14d90d70525457e2a7854d077e457c8f2c3bf0e6d478e29684c70b29478637e863f0e3946be8d7818aa3bf1c0c39e51dda1be1e0a8edc6450e3947568ea91dd23b63d9c1408ddaa3bb098413b82751bbd476e134826b1bd547568ea8ec91b6e09bc75e51d5a3aa36d413d8ec0a3b3098413c82751f09475e134826d1f79475613282631b75474e07c813ea3a3011443c51cf8d964736393887b0b11472e2b484e688b3116422585148bfb17f42fd8514a393158c27351c789761e028e2c5190a3a146c567431b863606da8e1c4bd112b22542c451c18b0616041e951bf849e17123f5c7eb1141451e2ae9146a37b21d43eb51bb876a0bf45b44895912a21228dcc5ff03d946de007808e906b146c41a51b588ee15128d9c6590e4d46c60548028908702a442151a3876a1b548d182fd0de60cd418a83130086177c10f81c8a35f454424a51ad8816157a8d5c619007146a637a87370e761b0c2fc8d84a34f0e9c8a251a59b0a1cd28d1c5090a0e0ed442d51a1838608c28cfc75721dd46760b6919ca32f1b743319196a33b0bf48cdc70506e9466630d86f4a32f0ef46c28736a32b14c48b751938cc619842e251918bc6106a8c7c171019e063a219c4330a2945be2b89100884345bc210518d8dfa1512210c4210ae2060a8c5c12916be462636591878a06226a3fbc5e7082d138e3fb88928843138c2109185823215cc0c151838e0a1cf28c0c429094145fe36786ae97ab108c84b4bd38ac6146425c840f229d2f460658028979b017c0f64a0b825e1fb441987c4902f1b4439a44e397a6282c5e684bf17aa1d345e8856316c2212c85f8519109a206c207842109ca138c08186b1102d45f63658722a2f718642e25179825e42ca8bbc82b109d45c62579096941745c450541578262055a8bac429099945ce42e88250df6195c39084fd092945c6210808702aa45be08b8420a2db0f1c0c8516b905622743934781881e15a43c084e4a2d3047c0bd5167823e13ba8b2c4e3107320e438c478f8af20494365878f113e1c82210c4211415458e2478a6f0e41458606890b2a2bf144c0c8515d8da21d728adc055011d45661e291578e0a1cda8aac89b024a140a8a9c4df081e2f5c83c515190561e92874c6b121d1451632c8724a2831bec39046d98a1e1bd2180c6d906021aba89fc5410e4144ee01e808e826f) (q (ReplayFast.packedGroup 6 0x18b412d453980ee077c1174487835606bc1494483890614e42434d0f9a1e3a8a9e0c5070a120cea9aac2d30d450d9e0b186fd06cd223e9aa888ea77f15c490753bd82da1c141bb53bb86a648aa9dcc5e30c56191a9dbc2dd07fd4ed63168646a76716c432353b18c5a09729d7c05501192e2637e86fb1711407e80f8edf041e359a687c1470296343a9d6c2910c994eae36e873aa75316ac2dc86469d473a8c0a28d66a74f0dfc55c518d8af646329d2c46d095e197c9d1d24f0e4d4e8635891ca97a312bc90f40ed819603b2063c0c717a12d9e5b383a9076230325b3cc6b074a30ba279c57316ce13ca9cfc4310951157e2b9855ea73b1bf49ce413782d204da9cec37f23b54e6e05a9364a20b282c8825399819a42ca8bac46522ea118a9cbc0b509514e5637d889496bb14d45ae53938bc647429c8c429262d4e3e110938d80b202429c5c4a5095210a42675389a4d2477c32350d98b021c1486c837689e7217c2795387895603ba9c2d36709c94e0e11e8364a7030b8c3d7535d86c2106261cc395071e30e2956d2ad26ba2cca3b9c65b23de1dcc34f51ef8cb647ba9bfc00d001e034a9b5ced104c23db27f5d0051ef20d5c7f54f8b822e4daa1b0c11b02f10d560b5817e86a70d4c7c58ff506ae40c21a9c3551f0a0d4c7b8435586c20d547f8537d8812136428a53698c861a7a850c56516c114ae91f852b21424da20abc50902ad4dee0b58473015d4de60d881ad06753ece7d983e507da3f027d9cfb307d2402a7d2cfa507ca0f7c1f68fb49f4b4de47d283e91ff94de61f083db1f454d761c7935ca6ef119c23093758bba21e29b9c9ed033a292a9b8c4bd09622922039c4d10ad2204a038c071000201ca537c6570e4e29bc8f7518d82c646329b7c31706221aa4183490b9212242c01449199232246c014536da1aa1a7a9b5c08b02a94da608c8b56a6cf040c0bc51698ae605b48b45365898643429b1c52d0982163a9b0c65709621a7a9afc4c50b1e141428484a30ab6063a896c569225903e609c80f900514d761c5839116494d3e4e192c1833a275a929c74724a547862b691e0a38f146c8e351738e8245ca3c0c51b0f0110fe28d843e90cb176443252a9872e4aa2939c3b12581475e132927291071b2c4414877826a063a286c3c50a19098613091d689ab1d0443b40f789aa03da3b4c4050ed1109e2028426a62716049a745938ae2164a2f3c563262513ae2f384ea90071bec401526b80c649aa93fc05724fd49862399260a33b0f0c8ce516d827645b20dcc1a303714d6e14681dca6b304bc84746d786061b5a906c657241a1c92540c4a7094a10c4540535796c212fc427935590da1a8a9a9c4b30846123a42cc46d0ada21629a8c173031d4d3e26c84090a6e4d363688514a6971bfc929534985c20a5a9a3c37d23c13ffe8028dfd08fe3ffa9a2c0eb01ca0224264490591ca066c48253439f2a3f5c1319040a683148428e89b0a67f18fc3218942a42314a4908523f8ae648fa99ec5250ade13b2998c40b0b7610242da84c52661459e292856f22cd4cee17083fea6731b443ab8322a66f1c2c2af5333a66605e299ac537233d4cce08b9234a0fb1bfc37d8980a0f721b434c4677a0f63f5433b907ca663199c250532f8cce12a2996c227039148d646b819b1159363632d865712cd20369108d8d101a3ad41038d349d87101c204853508c90d8e91a8ec286b31f942a28327064a0d641b181f51d814cae0d9826d050648ca994c36b0abd4c9e9248294a47f14ac91f5325880e1024043853508c136369108d531d9e07d479349b58e7e17144da874d0ea61d1c6c6532384524382990c55d02fd36364cc89c10da24c84284853711fa066c6c6891aa643160436884d9004e102400e851511120fe41de928b027d4c7e29b84d908121b540998514936b17144da89950e9e26e298ec607077a0c1a4dac5c5263a181c4da531da61617144bf802312c2097498e893f05c2235a98ec23d04be26e4324837f0c823e124dac9bf0e8226e24d3c9a7081e26d298dc2851bf94c660df8312a62f031c23984a2a62b49a432386290e694c4e28c8588907315ac41c84e689d713ac20e48038e8a200a8bdc61522f54c46320869ea61f02a4986c63304b14c2e39f83fea613066c4e352d1a5a2243a983c37f24554c160cd8ac0a607003400780da86eb0c241ba5301990e4bc659e819b158d330e12a8257001e4bc265ccaef172232d60cd8a749967330c65a8cb3050632e297fc1b1035e0de217dc6390b8906960d282faa5fb0bf41e852fb80b2023297cc19914ed4bde0cf8a56a5eb2ad40cc8b2aa5e717a40e452f18b520722977d2d901854bb60ce8aaaa5d7067c52c52e98332067454452e788ba024a972c5ff03cd4b8e3538246a5c300cc96952df8bbe08ac96ec03f0391330e66182850502337296dc06f25b31df43d952d78b62192a661ccbf050e330a8eec5810afa1d723fed1dd0ebd1f863cc865085ef1ff43f082f6a5ab00cc04d92d3a5564472968c19b11e14b3e59c840f16694a969528b3ea59b0ea4619459b8b3606a2965cc2d1632066c54e52c98cae3092963c60303cd4b1602f81e4a5870ec463052c1873a0ebc5fc52bf80b207a295ec05903c94aee02c92b98bfe07a25b8c6590cae2dc295bc04b00d92bb65768af507562e12576c3b1075a) (ReplayFast.packedGroup 6 0x4a2ca5454b388d2487aa54d4a913a952c60cd89eca953066c04b89eca94b4dcc51e819b29494e0e37e837f2705451637d9144a49f197c236924f24e107ae0f5855d22d94dcea549372a95f06fc8bd823090b71b5442d54ad82e62d92a55c06503d152a694589d503322d644f6537394964dcc0cf94a799522752a52c79b149514c629890f0995304bc08b8ca8a947124c42454438276428a958c6c30bb200e2919c6fb0e821c82897d12f108136d6368873a8f2f1cbc33544db8bfe437217dc4d909b6154c2aa82fa8ba7510c6448741190d10ae2d8861c880704cc29a842a84db4ac406141a3802e003c048410b802e003c04640b184da48cc14382711b69002e27081a30ba6100c3cb911d0162042c005479789c21ec4085c797021506a635381a8a90b00bca42806e8147028c32880bd0f1a1f2aa50c5cd0185167e18e859ea93f076400281a6a93b1d148d7549b875e45aa393c89d0e4d483642e88250cae124c0c4920ca93318fc16a8772a6bf13149af4a6f896229baa4bc9c70332277a796c1f5040e3cb2a4ac421033e2842a49d48f22ea133a9a7d34f139d52466bc843b2079523e299852f099d523623884a8a9170b6450d54898cae124aa43c63f15e54d2e236934aa90b4b640dc40ed898603b2a41c65928c55206054825ca8ff08e4118947d80b207b2858c3c502e6455c8588513261e065a2cfd1070f264a7c2cf81a8a8f702a412a4ae995d21f7aa3cc16302520e840c55477809636de015806e84f309e46db525782e61c146a8930f06ed484e90992570272065a89ec571227951d631a825aa8e7160c0b391ac8927209442e8492a8e33f7480e82051e1116562978594a8df1284252843101a549de1049276a8db014415381d8a497016410e80929d8f3b1c76e81fd1d5936ee0b3819284f309e46dd827504ee384a6ddc2791bea0a04925427985060a1413c8dea9b6f51b46dd8db7050e492a6ddc27d1b7551b67688dc304f63baa219c32d086551ae3658326a8d318d412b54678d961d2c44a51b3873646ca24ac6dd0e79124e24a849309fa44faa32c2ad0dba097431a8734a6bf03349af854b0a9e128c288818ea8c70eb40e68f52a8c31c1439a4cd18a6e04cc66887b70daa443c849830d045a4aec19d545d8f3610845d98bb516ca059c0b68af717520f3c1ce837d28b9517e297875522015176326863f206118de31b8258a8b74a2c0cd8a7aa8b3016411081e8a8af03345d654558a5e1d548b75453827a0ce2a24c74d18314f0e3a68c42a73b04cc36a9378a68f185c3098d8498c3195c63052ada8921d0c3a88c76a3a701748e951ef8ace1d349ce51c9896247ba61ccc39255944b63a7934690cb14cc43248778a3247223efc51b225905be0b788768ee318dc9e1453b86560da43b887df04b9013e29d804ea2a710d48a9524d8e8e49320c1c6cb0305481e08e9206a41304d4904518b8af2462a9a5c74726954d1e2b69346a8a31c5c6ab46d98a0a1b623e8c603063d1e963e887a4a89f088c175544d872a0e64602544b8ea6320aa24cc750e9632529abc60f26ad36ee13f8dbaa88f45ec11c51af8df61c72393c7250e4e150c28084fd235d483639384fd2419511637d8724a8871d1c3a68c8aa8831d1c3a68ae690a70d144295431897e50c244bc6d5062600e437885df0a1214cc19d8897123d50fe26a8a8e902b1acc35a88148303046c0c0539189864e42619c3a5186546b626c91aca87b159c38e543b89ba136c18354398a1e019aa1bc849243d04de0898136a86b1b741de873aa86745dc07d5431896e31ba9d2c565274950be63d9151182d046608c8154a85b0bbc19448299052206ca0b542b8c161a6229fc4bb1102195c23684231052458c29f8502a74306c40d583110626040c9d054298bc621e2a13c19b157d50960b692fea847103c56e44eb808a13aaa03c395280d45c64129170a84306c40d6833e98730e7461c541fa47a1a82a0ec1b1035e0dc2a0dc199159d506626290f0a82f108c2568440a82b12c463d54138bc61784276540b896a108c05b940aa82306fc16f829aa81f11ac2a2540d874a306a1b2c1630dfa0d92271c55b02fd0d961d2823d06fe19041b284e30e39502e1d2865b235d446e211911aa81300b4061540787322fdaa02c5d72239500e02f80d2a7db12049f6871897ab12b45ea540185aa27229cbc56d0e3a150424050e7895e439a966c3af25991b7e2078c4c88571b7c21540d981b204a40b183a1231a062c2359396a7ff1b741e19182882f178c20b53fd839a30b26c8cd9107e54fee21484c326ed476e2b6838123b54fe63dd8782a7ef0bf498c53f5a06e11fc70753f38c7e190c5094cad881232b29f8c0ff0ef14fbe8c98734a3ef13148fb53ed881a1ac499e53eb808a46429f4c46d00e54f9e2b6939c834b06940268348a7cb0b5416b8bb0a7c70b5416c8b72a7c30e741cc8c2ea5fb0de497e8376a7bf0ec460b53dd87320e5460053db898611529ecc4b1016e47ba8a8c4b1016e062c8a891eea7af0b7c14953d583322ae29e9c0ef093a03929e8c3a5182d4f3e0f6842f0c0612a29d9c5a727654cde2df85bb08164cda124c22f049208e2997c5b5081216ec205932ea79b314c1d58c2ea7970a3432653c980aa034a913d22706254f1e1698f1ea78b07940f3806306594f0e056825c9d47))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd43d3875b08420e741cb8b070e362f02507c45d0de50dce0458372941b12c431f86fb293a195c39088868b234a2c2c8879b084216143d28bdf0c7e28349f98aff26be2f6425885fb0cb60b54507869f10d221ac412885d0f3e425c89684fd178a48cc8fd83c517c14fce2c88a830f365352506c5911419283e25887a5016a1dcc2fd45918f3614b42b8858f09564d8c2c88bcf08421e9450993f3141e15b43aa8a150df6195c3908869110e4d841f4949ca9d318fc84a54e58a0e1cd23d2cbab0f4910ce2e78432a6471b5428a47a58f4a4c8c3a6874717e9534e0928852a6471e945f8874117e54c261d683a3175147a69918312a353066c5434f1d876a0fe26afd30913bd1e966af87a51e3a25044a1873f0da2534c58383bf23d246a487754d383364a2c5454d5f97e21e963a687a490ff0074013813f26f91e9639f8a110f4a534c43f84208f4b1cfc3d290ef0a662f7436890bb00724a2c54485fb00ea01aca6984210c0e47a45e38b05074a357c1a28bbf1e7f0ef41fc4d5f80ea3cfc2ff81e703d20ef402c8d5e9e7f17ec79f81cd177e0ef419e4f3f9e7e1c447985479868a3c7a3d2c7a514213fae3688533268e1bd23d2c7a51e3933fe6b48d41057633fa3d2c73f07f21cfc3d2807510ff0b8c1ff47a5877a2efc3d285b10c0e095c5e3928b151217ec39f8345039a21fca3c88170a9a15740be830d0c7e3faaa3cc5f90c063ce43428f3a8f4b17ec49f893d0da21cfca7280750d861b046c294d3102e1cdc21082d30ca6464c1c483bf077a181c5f28b05177e2f1c05b81cd0f4a51e2a73cf3904123c7aa72cf1d05c64c2aa71cf7d1a5d53867908e6105663d9aa6fc581258e4f14a6ec555102d3c76a6984209e2b3c5479083571e39240e471819b1205536e0cd8b02a9b3067c21051e5833629f20cac1950326144c2ae91e4a9af079c96281e50b6a0034863412994fa04a452c46a58d4a0542a6ac1990841534e3a7875317e151be313887e8b3f51bc06b40f381e6167aa68c04d0be2080c0ed54cf8446247aa66c4df0d714cb601f932ca99701048c846ed8a1e1bb2279c11f09e5532604283729b1f363c21d9070a98f14cc36a919888e711cc9b254c5a98a1f7aa51d14b0a294d4e36a8537221e168437850a98cbe42a2417d4a30bcd1f4e3e9882e81f703ec32f8849104a217489fd13f26a55316418882517a9530e3aa91578da2455a8acc6d122b1530616583f6a97f1b4420f54bd87125112a5dc6d10eaa4562a5cc75b126d52de13f8d74a96b1d2c1cd93a496af047c5ab53ef8a661b448cf86f50d861b049a393eea963523c25154a98a661bd2a53c361223d52962998890a49f1594257924e82af055c0ae4729874e197c37f8728a93f1274335520ba416483aa2eca030e822802a04c1b1035a0cd2a03c7470e822e829b9c1730e0a0f141bb48418be6188c15a949e8f43441c88187a10b3a21029a8cf831e8e0acc73e4dbd805e36f299ad0551f120ad47a652d785a6196c163516182624582969c8510c5a092c12d4fc9825e063a7e3c5b9060d2c769698fc7163a0e345854fc787160e4c5864fc59f8a3f243388fc6a5a70e3ca0350098136334614285d125a52ec62d392d6949f1754a044a4d980e2c3c1d08bf88bf72ec4a2a945c88930ab4a3492250e6910762fd85fd089214a420e42438c3a1b5412146a98d521b16852903f0ce24102354d04320961a1c82742618d5247641308f668d533b2477582671d81001e3548007181a0ee461783f504be30b4362864d0e82190481346c5800e30341da8a4d16e630041a29350800f402460083bd185e292c00393731762293c8048c01077a30bc37f83f519a22a6c358900b028e053c3628c2d184e190441c5009a6a24cd4616900906fe1aa2804c00707ea402c9b98c2d1762190480285e120114d469458a9a800f0fd400380388e1f00441834007800e08a44ae8a1f05c21c3a814c3b707760c1a387c5df21c21aae1848178800f1aac003870f0d534dcc5d8400787ea00e43558313062e0fd400386a91dde3d340f98b73045a35e40a5811715351aa618986a9062e03f49a84f7d841607fc75749219e8a07cc77346aba6e624841fa900b0d563df480185d9201330b432487410c52189c40b8c2e8d571aac8044921a0520c4c1fa9373176224843888c2c9efb182c01c49219dc609a41418f7d1242409a9b9c2e1143d40a618986a9062e03f41fa902926a34c746178a4b8e8230b2490c36903b91c3e61683f506fe30341da8c0112424cd454d46aba00a1c3c61646a98d521aac2d985ab07ea1bc42998a4aa66b0d145268b72949f0dfc6164a4b949629361718a1e94970fd430e8038947b08a430e4a338646176c99a4a1d825e4d42390c82510ba425c0c8c4fd0e4103e60b981911b76046c07c817f0152482a4f6c24d005127563b783f6878328cc9b98a3d143a0ed417e86d510b60f0409989ed294a275250ed373147a28cca538a4b2516275450e94b1144f0edc1fc4a1d9466529c5258a27251627542909373147a181c52786cb0e7e293437d8567143a0eb48e14a339466292ca53d3730f3628f2519d373147a28cc52794a90eae529aa54ca33149e4dcc51e83bf2969529e9b983f9147928ce3a38a332952289c88c889f1a1a52d490d8521294d52d64f6819b25162752a54d373147a) (ReplayFast.packedGroup 6 0x26fc4bb813b088120860cc8821033e515448b4821904251540cf912512e5208620385bb0b5a0d0c410837d0c8e3ffa410d4550edb067c4dc435986b226bca2a876c8d4b1c14286c57d0ae205b48d6435986b226b2220c6d50a190d663b6928b11ee0d644c686a5110e2174401896f0daa14bc22046a586b226343b686a506fa4efc4be46a58d4a26a42b58359131a18fca4e46a5880e459c3b6444188821a923b6d28b11ee0d643b6898c903714a436a937c8edb067c4d546a58332244a1e6c16d0799146e2c18173235914362be852f26f910062da801d0a190d664d6879b135610041ac8912880310044be8607135e13c44d4879b1356158c28c871b12de1b2c28d83ad12a9146e3a186fb2385100627889a90f3626ac2b185190dfa1004489809712de32ac4d786cb07461d0c8e144018f3610021fec5b5003a1b5409d83bb067a0ff4286c2e303d111ce36a84418b0604ec9be440193560d660cd928b11ed0c9e617838d18d50c9663f865b18350bd628e863f0ada11b42588423081e20d424088211036051422042f38846103c42c41a185164cb2009c0130776285c1db801314320efc0098a2300261b2c0d08ca91391068617981a10e861bf42b383890a42470a179cb590026287a0d0c0131441009628d86a50fbd004e00983b716b230341dd8c01077e30bc0128741223222643cf90bf0dfe001c4b0895d1066481c1b08c270c7e15b438c86b102f2040c08987df00520bd460e402580261e6c616401383424a2c1db83bf00262a746078c310a421d1c120911880274a2c0b380250342004c1ff873f03420bcc009c2e305c2004a179c3b7077e0c941798c10864b0d8489a88330ace0efc37e82f312ca259c615921b0c7e212c3cf87190d6205e4081811317a600a460f82f58fda0314299851301d6283c07242f383420e24163d17d0483227c686921a847f43dc87041a187760efc60287470776300c2b3928b07762a3c29083610342252c4a4858917a212ac2868bfc83430eec89a8bff06c220cc1df8c05076e2fdc37f894b12920e24424885d0e4a05e4081811317a600a432b8bfb018a11cc5fe404f825e4e62012c5210a32448454c4013876e0efc1c4823f058e16bc00988a7124625944a685790d961bfc945913511ce255c43c85690a3a13441a28125035e06ac0d0802506324e849b788311076040c3f282f5064a0c9c0a882f303a201ac1ac81f5009e104476c423f863220cc0f282c50b5a005449281c9076e253c94588e9004e16fc814913512b208fc1bf8962847f0d140118255129e229420384011fd20bc417989411d5e3b0477281d1039e090411f841308221db24a0c3450b7616b498d864f20090b1e9458361058e0edc60782c7128220cc0b383b7226a30a42b48179022600a40bf87ed018a152c2b88511217a30b49128d63269630924a0c3bf18610b1e1db83bf06c20b1c37d86fd18210b1e1df82c70e9a1d043cd8c2e858f059c4199121076e0efc1c482c5058e0dfc5488b6d1822302c09283450c8a15b436587230a3a226444d889f0f3e1f9c6868719064a1e6c35882ef181a0c541898bd10226330c604926100510b1e41982c7018a00a40898178925f146444a455b8ab63a840a58d0a8ab7051c0a28d5c858f0c6441981e502ce0edc16290b3026a452c0bf854b217a095c66181dd0b7209e481483f51e9a3fcc18e900a858b1e94945892f058a0b1c1c483bf076e2ed42fd893114f62ea436585210dfe0d843ff8567112a12ac2578bad0a1b4e640669208858f0b144978931294d0b16497928b00ea0c640e682c529ae0b1c799850d058a24bc1d68757128e529a286c075058a0c6449794d7039a1e947aa839f075a14345e591fb019a2fa432d866b1ec514362868935294d0b1e1a283f90eb61d5c5448941151a159c32c86fb0d960eb49269463150619ac0668d470ab6064a162c075039a4a2c3d28389077e0edc5e28bc1068a2a343659119113622743f39099058a0ca409084f917b20ffc1658659058e02d48594bd98f4a0efc5469119113e34343ad83f5151225042b38589095612dc9008a84858b1e9403a928b07120efc1db8bc517820d145469119113a42640e6831905de2f641fa82d30cb20b1411d83571e2a4b1c7df4bd9877e2a341ff83890f4a0b2c32c82c506ae2f267a692c720a92f163d28a7f1796049442987e7113645f43ff4bc180ea07343d2831917823d041fa93c6978320cc0f2492f80ea4a2c5e288e3068a2f040e6892e978b16f40d685b70eae25145e283b7125e199ca414bc591c604943d289332232226c3f38853125d2f060d687a51e812ece11791b904712c1e09794c895d329bc5f24a8b8cae1c82509c1f31f55250e1de86dd0eae3fac39b47ff92822f049458a8b12862c1c3ff8bf1033e025c2104943a516250c5454941a5162a2c4a08b071287066c4a149419282250e3ff8bf092834a2c54589431282067c2108a1315d22fd41b0921c95d32ecc9458a8b024a1e9436583ad15d22f2488c889b113e1f9c686885300ea0b8c89a8bed0bce4e94255920117cd2ba65d987a5076e47ec06693a517cd1ffe50985910a5e1e943cd857121e21084a2f84c517ea2f9c5e28657110245ac413882b178242fc44e87250dfe2f2438d816d160e2ba45f681990ffe2a2a5e2cbc507222f225e2c3892986)) (q (ReplayFast.packedGroup 6 0x159427b84fd0b1245dc84b4027804e01cc42985ad0b76022c01386470c0e0d64011801d01b6485c40d819d1331206e31f819d12a202dc32d8e988f5321242f3408b804e022c0cd88a081170d643d1819b11ed009e0398359121a22e41ac890f004e196c4834027a42e009c00a801d00461ea44858359095e16142dd85b50b5a191c40d890703da42047ae84c9033e0734470808b12011ea62dd85b506b201cc48688c1121e1ea4332858111b51ea69ff87a891b74c7c0cf88e091830d64039890d1173181c3d448a1a51623fa429c19b251623ba417c56508da494240dc63f12351ea648e87a312351916299846487fb0d6403988c511b61e8c46f8607119a01cc462864507f91e8e2b2846d0df6494a39cc3b50266216a322c023003a19142b383590a0222b446685210c0e0edc46f91fb0e8602d425b858922e62122394c6cb0cae44fa385c6d1242e3542322c0d5143914060cf88ac89f31ce44d344b3833222ca1fec19d11650d761c4911286b7058ca0541438a664662039c07302860d6c46f8949251622b4011801d06ba22cc1df80d51b750d760cd88d686b701cc0a1835b06ba0d442dd80230b5a191c12e934886bb27041a885bb004616b412d89470c9e0dfc3228f85047a259a1adc757267616ec1a8802304ba16ec2d6864f0da21d5c2c0928b129216fc0138cab07f20ef498e933f10fe14cc91684c91f2a41041ab8ffa80e701cc385899906b2262c94588f105ea0b26278899080e74a2c38588f112922654290835106b215dc2dd85bf004e170c01185b50b5a14cc4da84b713321bf42b385891092212c3cf864708da478431f819b09e2243c4c8847309a201cc183835b06ba09747b84143a516252438583590dfe050c4ca88f10a420b2448783fd12da1b2c1d1899506b216ec2df85c30b6a16b42b284f888030f2c85143fd932a1bfc2dd85bf0b8616d42d6813b08e614cc4c584230966428c8598389016a25444da90a885934a2c385814311e225240cd89948287050c1fe82c9120e025c4a542c982860ff4164840107461b2c29086ff12920d642dd85bf0b8616d42d68501002636ec05a89b5096e195c41784f112b114062dd85bf0b8616d42d684f90ace255227cc9b523fd10060a1894912c10ff616481431292066c4b042c982864a2c47441438e3e4a2c4a483590b7616d41d3865f0cde22e40a188fb0802160c27c80b5059204ec23983fd103614cc39f88f911ea12cc41742c98cbe0e9c1a885bf004e16d400e830711da07b43658729113a4264164823d11ca0b842808f2f06ae3d2a280c29d1f420c747d742c98b760d44011825d059214047b944f98b760d44011825d0b7e009c2da801d24aa0c1c47681ed12de13e47b98f190a030c747bd44f9847a0acc15088e505c23caa200c5b50b7619bc1a8802304ba4a2c1ac801d11c2036c05b84011d0e397411e88e505c239a414e8e57065639c41ab8e8082871c7c2da85bb0cde008c1ac8949003a214c06d8142880316ec011825d0b6a00740f683d31d0e3d4c1598f8c8287197c2dd8351004609740a181471cee3dec15982a11e7a10047d741438286214c2789341074e1bfc00a80270046007427c819b1182246227cc65f074e1bfc48b89b91362058c05b856b03163a043d187a9217e2284273871124e1050e429865f074e1bfc00a80270046007409084f90a02048c092891712161b54488881b02863352488c9150ac61544488853326f9214e04b8853024a25d2429c9750d961ca444d87e710a61b2c39488990f3e16ec1a8802304ba16b44be892713720b8c1ff873f27ce191c9a4893e92fb0e9c37f85bb0b7e170c2da85ad136a493a4bac973074e1bfc4ba88c18e86493a45cc8c1117222ca460c949266522e64a488d706b20e9c37f809711721cfc92748b99292235c94588ad06b2230409286cb0e52226444d879f0fce214c45b93b7117247bc46d496f9ce239dc18e8e5681634cac05849659fea404418e8f508117022c30d8ec292af1d5c6da4955802a009c011801d1231244600a802700460074488891909661d0c44a49498e1625243cd83511282243a4a4c70b06b21e6c23681630aee26644668949104e15c45e7945f131622044cd49498dfa101c0398859a2ce2642385c8590e1623de94588fc90b321644a488f70e160d64945874f06fa16ec2d6846d0ada191c506912d0c7e23fc443875519d6463242cc8590e16253694588fa929321643858351195223ec4a0c52f0b0613642b8816722de1d5499b49238e921d3c4e048f78e164a2c4704859a5162162473c87b0bcd216642c870b033a238242cc70b06b2216447388a711fa229c27888f911ee212c489c79f225923de25b85e691cf2164385835911ce1bf465488ff0722493c47448e790b2160c38589c111fa4c7c4ba9119113e34341ac84b7080e179c91f89b290b31d44385885911fa229e097931290b31d2c2c1870b07aa0d4447f931f10530f2c889482189e226c2385c5bf0b8616b438585bb0b6a2eac4da476d881e1474a628bd5028a20a2385c35910421db41be870b10b215b4506485983322472385c5bf10420d442dd870b28e615c442c8359104216fc1a885bb0eda1c2ca39856106fa28323b6c82106a216ec2df819912361c2ca3985710ed922960929189223121660cf89be90771bfc32b87248883) (ReplayFast.packedGroup 6 0x1d345194a4d873e2c5a519c4bd296647824d5c9ab1a5d0cfe219833e88d311a438c4a1d80220242509c32d0b9d270614989b3a3aa1e924d5c9ab1e8d26be5e68f4c8bfb0acc15d8f4a8aab3c841608fbe82671c0438185550b0204cc29b910f1fd645ec2fe9352935b35341018fba9357083c757488f8c7e223c89649a997c6195c5f749a796ee0ebc57541d78552075a4cdc45317ad264613f8cda92fb0aa44be497583fa25d23fec7fd036926360fe93f912e9260e24e87968bab175488e498187d20e0a4bfc21d257d25f60fc831d03af17cc0eb497ba21225e6151929c92ef155c2a4928892eb17c4a36496f808250a24b6d09325c925a60378967800a02ca4b1c7ad29412586313866892b3052c4804955809601ba4a9c5570a9205fa26bc4d708312546245894fa53625363de878d0179252e1318e12929325244a58ddb04e237aa4a5c28704e63d9a4a4cdf51eda09bc7de4941861e02c249bc5a70b52199a498c1c70531157e26b855e925b007401180d2924b12f452247338a1e1ccc25049238152034a48dce031236381248ecc75081e320a48dc4791c010cbe333831f065d246621a9190922f42ac1e449158c460ad49538d45034d24461b69328920f088438548e985aa287a45ec1732335013e45e9455009d22f602788b91179013e4b088bd12222544013819f033a23a40278906922322f44b08027122a241c48884c3264a066c47449118b6a16ec4b08027117a102420589110cce128446080df122a245c483491192a624544838961004e102c204891124ce245e0cd8b6311d1244632985b50b5a16ec2e185bf136a2584850884f10da212c3cf84bf12c649a431f86990d3e183c16589250c0e244248ac8bd004e03340098dba92232584011866d129e47bc49881bf0529028e15d80a2806f2c74526400b806e002a487c03319a12436019900892170f1492b490180564ada0cac3bf0329112636e844891ef1b4451940ed80f203b247ac27724ed23be3a491b291db082c52748e18c4e34ca46dc0691b79231601f924a91834cbc01348b9a662009a31bc0ad0c6d229e86e85b121c92286a0490ea8a7f15e429f477389621dca43fd1972869136626c933682ef05dc86c48358ad220d242cc39d2599214e350923d0bcd173e8e081ed00c6173a417c6d30bfe0c8a40dc57310f11c2e02c92a28df33b741018eac8d4b1a9437c909f0426084469a46f98d4a34b478f82151e711a9635286f903f607f46b246f98d4a352c1018faa8d4b07e410081ff1aa519be352866f1d8e07e41008ece8d4b1a94a738205041a3c9a352cead1d56084c75a466f83e207dc50945d1897a275a28dc1af001e008c05490c682e351ec12a8171032514362e8927c89f3280c4fe89ff0f462802277c4ef1eba0abc72a44ef85520a9c74c44ed84fe13b415482a71b5d13b66eb82af1b41124e6e48df70582368a239cf291fc60b04733444181d64b9c07243fd940627fc3a18a00872b1e1c3bf43598bf20efc18f434f876e03348fd42f58e9e0e6c8a24183805232b403340fb89da0c3c27740739aa2144c1a7402781f601cc01381831219009e013839507fa0bd41ac86a513350d663cd802685eb009c2b88395004e0d6422084730e7e2664466857d05ea4c7c869896d2936262a17ac40710b223c45e782f5131511ce49b8026888352e401343fd872a009c039879b12f10e560138073072a15f498f8199277e23ba1cac02700e60e549df8968872b009c07d807306b2060c1fe898113060e5429787450ae2163c46284c722d625ea1fec52f0afa1b443aa919510fd060e9df802781f6009c039897f07fa26fc48b8607030626521fec3fd0b761c7c2da86650882009c07d891706b2008c00e896101b602dc23943fd8b7e170c2d685bb0b6a009c4da83fd132a03ec48b807312fe0d641c483b512c225cc05b86cb14dd11ce1d88e868883195c1ac43fd804e03ec48b81838332253207dc02701f6235c07d8073295a231207dc02700e60d642dd85b5003a03ec0c1897f132a05cc1db860707ae26fc4b989610cde07b432f9463124e0b8c1fb418380e6060c1fe899b297625e21fec5ad0b76191c1ac84070b6a47ac3ad86651382478c27c8d8d0c7e41d20c1c3590a5e11cc3cd89410a1a2f3c878896d0df2262c255818312a103ee07d93bf128103ee1ac802701f61c7c2dd85b512c219bc32f871f07aa16ec2d689b90e8a191c3ae94e881f7009c03980fb0e1625044bf40fb804e01cc1ac85bb0b6a16b400e89bf1306110418c866503da12c449189c10c8e259c6c6863f05aa0e4c84a90810ee63d74833858b0566146c1b68f98804f0ff401380fb09261c2c40d849306b216ec2da86651b1a259c2da801d0e3625dc0f6819f11fe2c1c4968341039a3cf240dc49302e60d6423685850b7616fc2e185b50b5a1c2c4cd89b526b20edc0c988ff12ce02d4290926f22ee486a249c0731306124c4bc83bf0eae485c6da4493914e067c47740fb81f60d6424984af0cae41f441740fb804e0d6407d84938b7e170c2d685850b7616d44da40fb895e1594236849301f61b2c32b93a281f703ec38d894a89270e2407d84af0aca47ec85688e9016a14842c49489109103ee25785650cbe20bc37d808b274a03ec1c483ad23f602d4249884913462f44299852108e642b4476408b895e))) (q (q (ReplayFast.packedGroup 6 0x178c70b8477207943868298417207942d62b691aea15b18fc59e50a98f4e42a485690b521b34cec32650b594a60ffc9d9864d275a2524197903520aa196400350ada152414c797933b215718fc528497b8c9a097c92185e51f1249a404f897b20a942a61e789492069427e2d59130832311b432b84b1032115de37f8577113220ea0c8c5791026209c44c8191091d42666fe8ed704d63dd284bcdfd1dae0a14802509183f63aea83ec6571845402612f9008a0530eb48be501d9dda38541358f86a01309e48ea941321f9318632c865718291c266308c5886ef1c241bb4ffb874e0eb461b4edd8c8e4c9a29ec4b50a461b2c29e472189621c8229ec657084614f227bc4f71dba221a768d3e11da22d4a4d7d055135e3a127fac027019a23027f4c0b521cd3eae8c8829a85ff04ec3f682fe9f430e6c1c88b0c9f33179493448ef85aa23bc1cd83dc86ef46fc1bb4f7389623dca506c56d14192a065b38a809ef71b0c9234be781c247c22e9d2a10ba51c1e0168be68d5f1c1c35748f78eae23da47ac5cd11e910762d3841c81f3507407c4e9d9d3a511a7b9c74f29311ca63a38728941b1d1450644258eae4fba193c425064d03ce0ff80f29ee306b4a6b4f6d805602ca24dc49b0a291246a19846d0921354e204840b1aa53d8e8038f75057639ca7aec2df01c9077e09e81df06753d5606393da9d9f3b1c7678b1a9e2b297c1c68a5a892312b42484e579e2a395a7a9c6e721693ce606393649e5f190c31f87fe8cbf111464d408b8cbe022ca5a4f2b8daa1bca793c0b10f493c6e0e68ba09e33128c0134f1586860d1c5c04c998c7e3262772d0fb0c913b7642e87229db3103c81e4ebd9d7a0c4a768c39b073a2c5a763c39b1d8d1d966298ba3039a30ba281d03f1dce07dc7a2442587360e44606412b8eca215409584250a05331666293c51e3d3b3e1cc839316493b1e1ea839724e62c2a762ceb506753b0e0df93191d7b43a41884eb58a2a0cb4a554eaba2921a8a750c6bd0fbd168637885a10de93a760d681ab045d39de30791c69acb108c256843e867312d46b242ffa8420ce417f82389ce303748fd4e6984b2003c0e44e5d97fe3f026adce611ab63d9a2aac5551cc1395e72b8aaa8a03140446b4e57868229da6efc5b31bbd0b6616a82d915d538066c288169bef0b644ff4de59e8e1a147a44ddf8b7219a26edc7530e9e31426ebc2d5097a1a82588cbd31621326625e869e8d3718fc34d40d1a31e03440144c219932195c32c8c209b7b1b446d1d25d262936869c584cc9b1b072ca1642ff85fe480a6c5c67b1f75359605b911a9aa712a40134d45812a35aa6a0c6d10e7934d63a6944a9a17342c69a8ee9050e370269ac283050a3842685ce331e160a048244d0983ee34b2675c29b0526504c9da478f8776447a07dc85f01f514f68b1853d0f1d1c8632b86fb0ada18fc2368721103a221c9f6483b875220ea64fcceb193e196c6184ceb8cb24b2266ac5bd0b5e1922668cd791dde083c8264cad9c2e414c1398f88986711f448d4c2b972a1d0c5c84c298a9e0de2612d2c5257a039260fc5050a0e1822607cf87055e396a605c54b0a9e02ba604c36103912ffe5ff8f8904f6379a5ffc26504c6385a14fcbff1eaa0a7c78d4bff853a0a947c74b678812102c250802684c309845b38bff04c609f47624bff9da209c475e4b6784c24764141936a9297252c5b38de904fa38125b3c28704f63eb24a5cfa31bfa09fc80246ed8a0a1bb213bc277247609d413d8dc684ef385c77782771f8125265ff8b67162e0e9c5a945778aee4fa2133c94904ce3024132894a9813099c7c2827b1bc9099e13e827f04ce377a601c2a71e2d2ffe5b38b2e93f712ec2078482938b27140a281471a812716684814b1d39239e12a947b0156063a45bc627225522d6236883489f3033c1fb43598da252a20acd4e5278904b60ac812d26dd0b1e848834a8273239c8d340cf98062ffc17084f9099e033c08b8c08819f2ffc60182e109f21334267809706c244d416e88b7116a04e406880cf0052452c8fa8d8b07120b1c4e241398852059c17082dd1b76063c1df8139229602346b1926102f224dc1ac91d123f113e65ff816706c2300c17082dd13f636ec0c783bf116e22d490484f893f74a2c4fd4c098a6a165a4fdcbff13f60fe41df836118060b8416e93af13fe51744e284bd180b40740a58d9293f72ffc0b38361226a300c17082dd0e7e0fd488890a3275e1424288937702f2040c4ff83c117a627ea601cb5917ff1e6c17082dd25164a325fec51904812bce5798b7507622e925b5cb7315e20ec45d14a0183ce07a436e945287fb1b4439b42c787fa27dc4ff8a01140614841634aed8e9a2e924d3caed134e2daa5fdc5590e6212a2357c3030d5d05ee0b388330fda0cdc0bd4bf78a5e163a5d9c00d05c607045d94bf5811244da58ec39728cd00de58e803717ea0e7c1d58b2697eb30cc58f417784ae05dc12c4bf1a2f600e25f6d34f17da067c0cc89ee97db28fc0cd89e6917b0f1445e4be981520352198c06d06624a9a5f3c5cd041e426a5efc04d03ea01ba5ecc623056a069a5e6c5810afe19aa0d2c02b03492f160ce8bc1833e296a5dacb6d182e1d3c616469d90da1a725d4c30f02f128f62ef8a3c8fbb01743ee4b778a6611825b6c75328912c1e40c84469467) (ReplayFast.packedGroup 6 0x1a2482647758bf208ac3ba4417900e40f420b8d79023a3f04403903d10be3bbc10382771c2e00ac6718ce520a60a6c28687b321e602cc04c809f1f124d742b9815e900f385c08e8fc11af2201c23f9053208e00ac0978585099212244ae92431f122ffc04f80b30efe440c3c3897920aa1274742804b054202f24aec40d1c2e35e40158fc11dde09dc10385d721361ecc879877d0166001404f806f1f12524431691332099201e403811d270d201e0978585097a43aa271c54b09c5047608e812f0b0a0e4c25e90468727038c267411d9af2385c0978585100e2574826811d208e133c07081791d0a012c1c993eb20790e4e9d68d79087635e47778393290a14e612f864c823b385c403847b0a72047481e449f813e026c24f8f8892bb35e4015812f0b0a17640dd94cf1f123d3404f804d0b6e411c26784c901c2122474282b3017a1e2407f875f04be09ac5d88a3d1ddd105e20b811d823a4642403ce1720a605e423f903d023e4d7236fc687209916de25e812e892f11f482943fb88fa11ec82994cb20790e5623e847f208e114c81e43939af23bbc66881f50bb2533c7a6410d829204320a6c5ff0ee904be0a693bf025d0dce763944d1d9d0c9e6208c17039a2e420e9c0c5181504be1c9814d0e360534874825f07260614097883322b2483c70b91450a9615cc24480cd1a8e4d7474293cf207a026c7a6832707f600d40e98394825f289c2db86df025e0dcc24b46df8dbe402c514834313ad1b7e5138a3e8b6f0bac4ae8fc08a7311f423d90e0893f49ec74243fb8dbe311a1c9c5b7100e0e4c7e083fb19c2053470b816d02fe15cc85494c71f6614e424f4393900e16dc1fd814d07260f446da814d0e0a3f041fd90e902da05fc0bc8df70ae626bc7c488171f82385c8548bc90536411c9d98e57893a433a6fbcfb3182d36d60a68fc107f633840b68e851f8205fc07580e50a9615cc044807717ae13249e7903d1e9a0a9c1934ce1a7c62e441698c1687f73f040a690e91c2e05b40bc83fb02fe0ee41da8573228a4edc6128f4d179242a48238eef0536130c0f88417173e3b645cb48078b6e053470b816d100e03840bf8179208e15cc5e4c47b08fa40f49c99052900f05342db90e905c20e4c0b6880717920ab48a2928b02fe152c2b9936526ba40f4895819917f732042078c72979343a417083931d0a201c1e8870525162f2417083d105be205c9638f4d05663e241469053217218fc78d4bc9a1d20b8460b8a1383322a6a403c38905be0b841658b1716762bc450982ad16a64a2c534834707e6201c42e82f516a1284e5788b1719c633941e88b21039a3d3496393c50a0e51822dbc5b7029925766fb8a3e8b6f16dc4ae8fc111d228fa1c9d0350726284c1568ed127be3222509d3dd24e6455c6444393962e2cec7688393055a2c824aec5b705d62fb47c584968b6f43a41ff82dd019e0fe41dc83b5000e294c5148659039a2f2224bc4cf0f8a411a193cc1d081e309a176c25f05d90536670816716ca05320f5c6352901053667090fb03d6053489b85b7208e059c1938833004e50542cb8497018a224619b81788b6f16dc0d681af0b7a25743349334892f42cc8bc85090a26125a2cbc4b10976323224bc59720150536670816703d60534193d16d228905360f5914503d6338489b8167029a038470b817f1f8215cc87490a923cd05360f5913719c213240b390b322f2064c28485130712125c2cb8327029a3f049f193e501123d720a6c5090596038c1f98e1702f205fc6bc8809020615842b98dbd029a42fc829863f08fe13946504327864e2b8a24bd0fb190e0c9e31f8dbd20a507ae670816703d64e640668511218a128c67081eb019a059c0c99399027643ec0c28497064d127e4c9899518e6481c9ae9110892f130c74285130a2212246728bfb24d61cd47a6849700a2157c9ae90e9207a097c70b803501360e560598395017507ae24f90470f8a07ac87d8a3f11d23f04a6382ea83d707ac87d83268f8b12ec4924597a332395a24fc1eb21f6059c193813b031e44d450f4327879640d4193913f1ff6305a0f5d0fb093e165c82385d103d628fc51483432015165e36884cf19c6523c4488a1f0b2e36ec8f88db48b2f0634267842902ce3a140c78bfb24d63d3415382b31f823e249ad90ab20a5127e6718ce5222604bc8bc9161078e463c29b86d11426224428a849f143e45e499a81af290216ec3e28596a28b19ac82a907da28a196483e5145993a196c61750fba1f622245298a35143e469c44c879f23c2294289fcc6b18a60e7c6175137899a4dc48235135a3e2415432c8a52a263272405b89d2a257508c567511b8a9a4c82888ced9190126be14e82a1054626ba87ec62d0ee2092c12e4ce1a5163382873c5371b7942a61a6903d006a11fc4bd905299c3439c670879b21f627ba670d0e721521e6c67090fba67643a63268f2f20a533869158a5119c215b431f91e120a6221c874918ca1d7133c8234da38da2523c6d150e98da24c5492e85e3291e40f423a9046a1cf42a487394551c2e05e40818b510c7e414c36893150bc2178c92e903d242214cc23d8477169a20d45a150e7a1d242a467081990f4e2ae457186d1225a18fc2b6888721ce414a874d0e90f4e2cea874d0a90f4e33846438c5d0c7e15b48f09053110e1b44873d18d262a)) (q (ReplayFast.packedGroup 6 0x3ba46b981f51e8d1cee39d8ce51e960ac47c3473b9efe40cc15a8f428a0f53742c093ab0e76141c9e24db59e8e3abc1068f3099cb0afc15c8f1699a311ec81d4be99b9a0a1475740d38c6e51ec05480d300ba0184250908f01ad257614c8f268c43410477382851c1d11f69fa847d08f23832069cbe901a61284288908e8bfb17f47a58f170576394a2fec6210bfa0ad474046219f0e0b0472d43ef8e821d2456340fb8a4a03ea13bc0f307de3ef44ae80f307de18846f582771f792db69568c9092bb1a147dd46bf802e003c049435f8d7e0d7a346d12312e916de2db81f103fa3ba22dbceaf04123d1a1f7cce528aa33942db80f307fe0fbc6708b6d0ea61d341698b9287df51541ff895d0c421a3434b8cd1208217e410f8e57200a3d2473f83ef054e2db460b4d8584be095a672c5b719ca03ca6bcca430e822902672c95d19a2338e2fc831e99a31a34607c6932091300e4ed89d90e86275a5ffc4f10699160e2c194a297cf452c85940db8152063406d46ad802e0962150c44902110a761508e5b053a394a150c2a118050dbe118860328fd0c1e1b786ad060d2f7e01f92fa8b6f16dc7de80f30ce63efa5e4c863067509de23f847d1f6e09dc7dc4bb98e0a1c0c6c2920503c20f225abc817228e0c3c01c497ba236205a4b7d2ad18e51f7605487dc92d333cc6ba847f1add257614b82670f4916de2db80f2893315fc24c8911290120468ca8bb90129201e10a81fb1e8d1e5688188408f231e446b9821120051e4610a82131ab91e160b690c88547303c15182a11d011c2e3858d17042a3ba2385c209040e35ca36fc5ef0be63d1a363c4350835188613c829b0f4916de34685998d02413a295c1b92075149e14890fe8a1b1884139912e807700ec86f940489e70a1470b449f845a4aea24bc22509b5105e02a897a872711743ba432d805a14aa13bc45110bd04be977806e823b48f490d410d88ba0e4a079c11d065a40f408685e301e6114c9229047209a04bc3c28276825f0cb481e80f3248a413408e8453208e04342f18eef025e097c0ba867b20a904be196903d01e64914826811d08a6411c086896f0ae60104203812f04ef1a547e0412f8b9a385c019849f01661e0c86f909b03ee3d340d680590d8d03ce196903d021a178c09780f31f8209dc5ff8e17023a0434196903d0bc604bc13b8f89013e35e40798fc1005610d42db904708a2413405985990f0509de316924081e70cb481e812f069a011c70b8d79005604342f18291039213cc10d80f2825f385c6bc802b065a40f4086811d086a3bbc0978fc104ee081c3858eef250a385a20ac02b082d0fee01583338ebe4fc44aa412f9c2e35e42f18435025e3bbc13581bb1f1104be70b849f1dde00ac059878321be1dec383904d025e3a1435b8bdf1e9904be7778e1707f651da086c32d207a0474829810d08a6491436f9046821b414c196903d023a04347e0812f208e1144403412f892e385a086c11d065a40f470b8415069a149c2f580471af200ac097825f0392086c5ab80f3823e04347a6900b06163aa43c880f31fe504be196903d1c2e047420a8d79025e16143ca904708a24134286833282bf0a2c054815e8a1b0cb481e834d1c2e00ac286875e8f2b11f470b450d8f061e54086c4df023e402c0868ea8882b35e401584351dde0a1420a8fc1040e1434385c7b3082f43cc3be8968882b3bbc1428d79005604bc2c2847d208e114482687070f6643cc3af83339d0a2f9c20b432d9c2e0cb44ae847f20a6204408e8415065a257470b8fc108fe414c5e4845d209a04bc2c292431f120ccc04f80350ebe1e0c3bf87bb220625d44bc8f4d20aa08743854bc99792385a4aec95d065926be2f2878585224cb2311c5e900710e56145930e865b105470b8035023a04bc2c28eef065a3f0413b847b208e117482688f50f6643cc3af83338cfa3a1482a80df23e10cb670b811d082a0e548298eef065a09ac9e58f88865b385c08e8415072a414c24f8eef006a04bc2c2847b208e117422d904d27963e243c29055065a3a148848650865b0cb4106900a865b188c6718ce503721eac88391031082069c7a682b904424374962903506660cb23c2cbe7120e3a147a681f70f421eac0dc44178ce2415220ac11d086a385c6bc84170f0a11fc82984151023490c72e44159c2e047421a84171f8235e423f90530f0a00d45e48415209a16643c1875f01663a1404f8f89051e4c3c33e90548b3308543bd867d00de255482a804d1d0a49e47a644159c2e047420b8fc1086a35e43c28bc9095611fc8298035025e182c9218f89013e02cc3c1877f1022440c4d789790b3210542f3907b109d2f2623d9046935f027c8eb81a71e9a0a842ff821f21ba3a123c2ce171f8200d47778277040e06e4a4287b3000a1e1220bc41712bb4eb44ae491f845230222ebc04302f1105e6bc8e17006a3bbc2eb847f20a614e420b452ba5561c1a20bc49f01661e0c86f927d07f7082c805411d9c2e04747e08417123e40f442f8bd70082491477782770a56413401988f50f6643cc3af83fb1d0a411c06f915a929b026c4ba8051129925ee06f8090923f257470b8035082e04747e0897b1c2e00d47e0812f0b0a3bbc13b891f0f6643cc3af8e8507f64994823491f837223d40f781f1209a3d342ec891e92bb385c23f9052900f) (q (ReplayFast.packedGroup 6 0xc8e6ae87910b0d04364e0810d105e0c8c17087a516ea17f40708362864720bc086832284d719e47748e1104d63e0a086c9c1021a30aa33fc74d0e8e2952086c8971a2e043433f8920912f3d2c77681f3200d219e529874114a116de2db8f2124623eea417c82f052626cc417c82f05d62ed407080dd1aba3e2c33f8d768b0f161c51f482f8bfa2ed21b1c3630cfe40723c8c74f0ea629423c2ca3f0e9a290239dc5df050b0a1497242a38546356a39bc7911f763e8c10b8d4c8e171c2c7648d4d041e3eea084c109076a4892381c21f08ba00fc9c642858bfe4ae403282848d9f4ae4972801728ca174a356cf87063d1a162d385a90d5a07a2201c03f00b22f7c20180908c634a0437a41eda21e20bc0f6462f8a2650e2311d29b0f7a160e3be89588aa717e472b405780ae219a14ec29d29c107f64d681fd03f635ca238c05b0b05112e0268db68647033c17342fba65a4b7c311427782aa3c9a0d1c1ff2009060e31b866b063e4c3c76340d184ee03cc06881830446086c6da8f1712ba180c18f86d105421bd416f948e830703440798277030625740d182fb0c064b1c31781e9179a1b54006806500c60c8c2998a3d099e00e417092f2864725b44bb851485f703cc0c1895d01a206b413b8f1716da337c2ef85ff147a0bec22592b925ca0a160318242834703cc0c1895d01a2174c3688736830703440c18ed90fa209dc07980d1030618bc78b8cdf0d6e4ae4972801700c61b540d182e11e3a09520d1c4cf08b2154c6d041839fe6034613b81a31cb6068c13b80d105163df2068c1a3050a0c8c76a832303460a1413b893708e2068c079835f01a2379476b820117fe4124708847f2071034614281a3064624dc33585f9222e199c2dd80d123e20e4c9bd81790356010c18790bb0226060a068c5f90cce16ec3358937222e14cc31883f9035605e4021830f2176424c068432383460a1407982771e2e2db42d084cf064614cc0bc830f21dd16862ef847185c23022191c0f31e2e2db40d184cf0c2614cc2ef81ab17521bc485d90930d9e26d4191873b14421d0451143238b7606ac0bc8043099a11c49c580d182260c24068878507a5068e14280f304ee25740d182dd05c616843199225261a005c00783230c0e199a191c6d30bf2050c191808f0469168678b8b6d08fb186c26741a381e62574142827708fa1a14303866d244a0b840d1933902163aba0d1c607244a0b84336928f0ee21b442fc90cf0b423abc22e81a28b43128c28284290b411a1623e80f312ba0c7c1af85f9185511f6079895d050a09dc23e835f019e3d1a23ec0f316da3c5c13b810d1d090d7ea038aed17450a160798277050a0d7c1148de51dae00e42e986d10dea1424185833b17ae0c747f886851fdd0d7e14280f304ee0bac172828b176a225c14280f30ba625ec36885810bbe445c299835f089605e44a98515061e42ea1afcbff08f90a16079827712ba06bc1af85d30b021c0c4b482df0f4a18dc912844917d205b48ab870506d2157c1428bd7063a3b5c30d886f1ffd2f5e6ed93c3188125a607985d30da225a46da948f0de925a6079895d035e0d7c2e987030c661b442fc8619136a16fc5eb470381e63c5c40b86150c321c0c38089b486bf03cc13b82eb1f160d7c4d580e31b690d7e079895d04ee0bac7c585d312f617e4867835f01c6130c88b85dd12d13d369078f4c9f173e2c3a7875317413e2e5c8874d17250d7e079895d0ba625ec2fc86330da206bc23e85dd136a0d7c8e881789db33e1c7c548979b6a038476c4737a236205c39b8603258e1aec0bc830f112d3fce07985d312f63e1e30192c71f0e07a24b6c96d00713e2e2c094dd223605627c4c6f50a6602527c3c017055a19b27bec17900860c3c0e48f5d8bbe00e276ac179061e467c01c85330bbe445a72dc2291cb537ee5b4920e850b3fc46fd82851da92f5e079895d035e3d7411a86f50a52523c2998bd708f93d768bd861b06be133c437847c9e9b0d543364f478da2350a793c55b1e353b6676c8de49e375104571874115c93c5e36e8f1699bf33743398cde9e2f4124339904a9db34d443428f85056639fa76bd0050d0a400a36ec6790d0a413a0acd43502b118be5b68db50d6e088c3188603250e4b1c0f483bd0dba019439b85590c5e48da768cea9019d3b3e0f99004924324848004b7596e61d345ba46318bf219ac33389370c62434488b4ec78c02128a757cd17019d35767a28f81056a410a4dbcd5d0e9e1d4c4db4d5d93261d344cb4d179a2e538c7984d179a2e07d47be8ed69a2f345c0f98d5c9d0b35dc3398eeb1e9207d46ba4d779e963bb40fa8d769b6b36d48208685207d36d6345869120912db65b690430ce641025b6c67f0d16413a4b7cb6d12dd30ae6da8e85200607cc7744ba5974a40e421e8d6e974b10dc21c8d728ea32e9461587510e8a2e8a742ce851b693aa67548ee91a2e085c76b4ea99d52082c1068d729d53400c1078d5c9cfb412c7c182bb1cf925a64b48f7d1ffd3a1610081f71dad39760f381e50b4e00340e44e5b975200e223ec47d1ca74104672ccd11c25006e42281e503ce093ca3085a7003526ae67289aa9bef39fc6d282851c85350e39a946128d12fa65f48f4899cb33940fb82031a2d2db69568b6d0e8a324a5d2cba1174a1d2c5c94d019a8635dc15d8d0099cb) (ReplayFast.packedGroup 6 0x1cfc00d48a5897228e2446c1e90669214e0ce885290ff01fc5d94311833e066c59f42f187220c4207bc2f101ed07ae85981eb1b75219e4ec819f148121660cf8aac90ab1b0c8d542198c1e01ac10c4853833e297a366c2d30fed04ae42a86cd025520be28c92ae8fef12dc32d88528f230d14911470b82c61c2a3c2c19b16791d860a88d030b111d460cf8a6a8e6f13442b588128e3b489447385131a851c2e1d293828d9f073479446978fee21bc01c4681881e2afa0eac74103a919a61a28a248c0b18146bc463183ee34f2302c7490e9e29522ffc74f15cd092661c82488bfb0fbc56445b79916317c6418c7d0a4e2cf22bbd37925322f222a0c39d1f41149e0b185768a0f15b43ef88350ec21504446871c86c715e44524325a296428a188c3a9074e2c3a15dcc6106490a8e0549282853b01ac012424984924a94622424990b20922135d30f23f509269548b1e84871f7c41a87610a8222348ed4225903e1e7c9cb41ed833227ca0f5c13b0795078e86a931083ab18fc85a417b939606644f141598af21b2c8aa8802821b00b4107843d25b61c1a079c77d2529034600d80f2803b442c0ec401b821a006c00e80d101ba08840bd40d182b2174c36880d103774ac498a41598376043400d801d0d6e075494392c5286a05620eac1bb021a006c00e80d105ba1e9493d86b7007251bc13541bb821a007406885e50522086c604401d821a006c068801d03c643740ea85a70b6a0ffc0f59287037507ae86e860500be4ae431841e3821a006c00e805f07fe4ae40f1870b1f15078e086801b003a4a1c02f92b916ae043400d801d00be4ae41ff87370ea104ce5d2891e803b043400d80d1003a08740f183ff0ba604cc368881728c207ac4e041e3821a0074112801b01be1a5a0ddc5d30c9206ec149401d8486034400d801d04920a7415690d713810076086821f01a2043400d868124f203ba00dc01d021a0a8c110801b02f74afc3028059257207b47c44133843a0894313860306de199c156836f221e531c20e825d13810076151801d1aa6078c00d810d01a20bac17382910b0e205c0998ed0803b078c086860303d2007496380d10c4e06b4334866702f64ac443f41e3821a0a8c06892b10622354c00d81ad03c616dc2d882ba83c70c4408682a30436088c06883630ba60b743d285fd03c639f2188c0d10c4e0a8c00d92b10577192416e84d68547006c121c3ff09ad078e33c901c82f7006c26b41599d520d7a099c1ad0bfe17649a3861c8037149c0bd810d01a2006c099815905ca2ed4146829103c63e2c40b8d53035a3d8c7f592b1041a533c73e4159a9ba1604170943502b2079c2a6855d0b4e3b92099c1330ba5078e7768e4305763b02099c01b05c2149c0bd810d01a24ac42fe813306c60d7c3248f630b6207540f48d01001a0194031820b042e072465e8cbf04863ba2099c01b05c21e94293817b021a4b9472e826a8037149c0bd83ff176a0a8c14e810d0d9e141c29d80d10d5a354c0d68f47102e16dc1ac801b1f1604cc0f18ea924720c42356c62d051e1794734452781a205ec29388b701a204341728291120e189c7c591331d51149e086817b01a2149c7cc89c08a4f180c356426b84d640720bdc7850a4e354c14e810d035a03441ff86d1102e4ac42db854d177217fc37a850902f516de9588e008a4f0344281d2b124d10a761ff85d283fb1914264410d905e135c43381fd021a20bc7c580d1176a0b9414682911356038c06e89590a0507f6293882f0da204347c580d10b6e07f4921863100aa0a745da432d81360cb2086c82f021a135c3c2c0d105be193226bc7910f090436068810d0c4e135c41789b701a204343138647275216b4a574865a2521de2417c0d107fe24844ae82e70a4e043431389690522191c873913310ca0254417496981a224846d1852692bb03441ff82dd021a189c324909f0b5a51bc2d78bf092b31a449a84921a1b2034245bc2e10c99225e2f286468a4f174c1ff85270ba6034408689370c4e0b743244527912e149c08680d1116e527c34b491fa07e35c421d90368d2f247c34b86911f75247e7dc8693207d165e25e8596912f034444b852724860a741b1489790ce149c2db835e90cf03440868627226520be4d580ce8a4f0344086882f0c4e149c615835e905f034445b810c900f099470743cd82ce0f32399c40908163c62086c97b021906ee31681af16b6518486b410d83761a0408680d1051a17f631684d7a562192220ec017236d09de22b80410c3a135c931841c8377174c0dd83fe84af0ed412b41bb81a217640dd810d821a034413b89af07fe17f213bc27701a204342fe873307fd09de403827703fa08dc1af42778bfa034408685e5052220bc17181c9008609da417c10d100e00e4187855b02aa300a403c5fd07fe034408685e50522247a2c3c5870e8e219a304c60900f918c601f86308bfb034408685e50ba61b4498a41fd83fa17f47904733852217942c094dd102e15342ae8ee48d031a047df86791f751a063408693209517f60fe88071a5d0c8e2508733085e4692086c9c1021a034419182e305be20bc2e94323821a03442fe832305ba20ba191c5fd01a22ed46d18322905f205c95886290c9117f608685d305ba1e9480e83630cb2161e52a874d10cd0d8e1b1874714950d8e617874d1861)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50fa3e3ca9f15c223fc28c8bd324362b4c424882527b23ce456d476589621cec32b88690d3113e64608029014a13e239ccaf5039a0b4ca3c46cd90f627522e8d1a71535173e37d917d0e4a196460044f7985e324c3b28ba3081e0b4c79143a396422c5c3f58af0873f3d541b3c02709862d9a0c0c31305de0a4c11d8366827b0cac18940cf8f36033c04b818113e20604067809713de1d340c080cf012e27bc1cf83a303021484067809713c227cc90d884910ba469c09e89e4874706041d143bd96222c521d1c0cf012e237a0c0c1810b0e033c0c0873f1e7d06060c08a510302173c51a84f7077a294c09180cf0daa287c2b683a902c61bec2bd91a70c7e454444c889d113e29243cf886d07ce478438c818b016a13c41e0873708d60e8c25584bb21a224922e7c4f7077a04f227cc24d015d0ef60a0818111ae234c06783bd0c0e1d5c4a18a35143e47b452283a513fe02546c144f7830226ba09ec0cf076a502409e4181873e066c0c043a3a716194c5358505296104f60678137012e0ed40b6885b23761f1c496813c830313c41e08519019e06044fa89c913b62734120c241234d060606783a3026e0ed439c816d10b646ec3e388ad027b04f40c089ec87474e74454439f819e0ef43ab83f8819f1e6c0674329a6ce1f7a067c0cf1452033c5158329019e1b343a68a2d142e1bec32c8ca91396148490d8849109e21744368725123e0e24a604329819e28a406789e2845f075427b8a3283974ecc2e740cf873e29440e5839f074617443668329094a13e400986cb09e215b409281410b0e0f043f588830a3a27fc0678bb91132226c0df90bf0fce08bc75e8d8d046113e60a084f907f21cfc6184329944e1cfc47742dd9e824af46b541cb873e27bc366839f0746294c5f884f10ada1bec3658125143e161c1e084d50fd618fc28e8899113627fc85f879f0fce0b740df87191d7a1ac417783170652040c0e587df0462186c52245d1873e1b3452943a3935e0e7e1d18521073e1b3452a86cb1442161c1d686590aca12f48e643a391120e7e1cf87430d9a21144ee84f11952174447785210d96159c1d1892e91df0edc5ba84f90fd6013a2e8c6fb0e86159c2e886cb078227244f588ee93bb277446f43a3874612f48fe49dd8a421bec36587430ace277246fd28b13850e7e5ab85211432159c36688df0b0e288c5ba84bd243618fc51b884b109e1bf41cf879f10da1c643588c5305960b7406786a3068a07343058bcd07ea00e2629c6cd11be2dd45118ca90aa20fdc1ff8c53140606fc11792270b6651fa629c1ef068a0b4c0e68fa9291e33125abca1919521b344ed4a19908a1b344f9492f8d96286425e8659075a4732477c8ef125d27ae1e085190d9627749ac89c90ba20eb444a49dd96ae470a422c19b108a222694589d8908b1b3444487431089222627883c10a32158c42286cb0df60ebc8e14845a516276a366c6cd14521b343ab888913de26bc303875711124a2c50f89dd148a2ee40f7834500d6073404a8d2d108a4b1c9628cfe93bb287c46988d70eae1b442998143084a537c4ff80d714920d140e680b71ca11b3636687571112278a366c75711124a2c526874d18a61d5c94584f111120f0463689e10d9a27a45dc93b7068a01ac6a246cd916622bc3ab86d102860d6421289dd0c161b344f54c6d8336314e3a685670eae4a2c44489c907fe2ee49db82cb039a314c4e88c558c7e4d5a629c8a9115a270c3ab8533084a537c06b91311cb12ee606783fe95db3d0469e820b1d75278e4f1928b139526be94589d688d318fc234921a8b9f51fc30c8aec88e31024203845e845f186c30a86eb0dce1b940d883170626489ca1d85bf0b9e08bc20e913b135e11c25abcbb913c20eb45ab4c45862e03f41894c319862275a61cd13f07460e9c6004c3194521fac50f4c2b87422cbc1d08c0d075630da604c1f31a49300e78690210416365a252d13f094a0e8c6064bf197e20eb41d78b1697e34f345a947d3a3921f4c96b4be98e8231aa5efc74118a52f367b88f3297730ebc5ab415d8a0a14440ae4bb38eae457a3b0c5670a421d825b6c9d916da2942526cb6d13b10e861d08b21074a30021d0c3a114990e7e1d1839f144512961d6913e885f128c252842f063d020604080e501de130c981426b808a09aa0f8c1f117663cb484841f1976634940f88d3c976735647968ed2974b14742734b75876e03e40bc4b6d833627c24f1c19b13c52d5e50b83b113c51faea6983ad0fd645f2496c92d11812c2ea5b8d4c95db0a4c14d824f0c8d2afe13f8fb8943b006450e4a8b94be296c8d38a6c94d71ac438b942b0de5292e3a38c5493ab1c948be8659161527063a6874716a926ce17e83b511161f1c4ea8ebc935f00fc01e83168c7b1ad431e49ad8d860c5a4d5c5b50b76199c5b34977899203ba0d8c1b121ed12fe5b084bf0c1e507a4b6c6711fb123be1d6839f1579217e42782d310da247a135c85f1f5501ce1e2807304d64dca38ed0b10e391cee2588a8a8e67087c39d456f8e9223ba0b2c733241103de0b280f681f715bc07d45a185c616821f8c02b0ebd036e02e80da825b0fc409649698ea6375a447c74f111d1c863a08720834b080c0d2495d8d5e45ec3794959a3aa3a8c13c492185c20b8c162491f8e9a3262473c74718d9006e00d8fc0916f) (ReplayFast.packedGroup 6 0xe7437d87a5098a2f8c4d48afd17a911d60768b5917d510fe21080ed087d1106076945517d503b62208b03127624e41e080ed224a2ef423a8421243a21fc162447588ea067c54340ed88ea2a1ca6c83c101da11d61e08441160645e405a893b12721e9488280cd17b615942488be288834a2c8d4443f8f362faa076ca8717de03b45ed852306c224ec49c87a50aca12e42c4884910ba066c581911f0ffe1e3c1c4917d177903b61b0893b12721e945e78beb1b122a1c29080ed17c62f4442488250ffe1e8c5f7921d16064f645d740ed81da36245438bcf17d60d849fd85092732536a076cbcf17d636245438521087e11040768be288832f3c5f58d89150e24e449d87ff06c21e8c5f7921d29b510fe5e78beb0f4a0374271921b26ca2f8c5d7865b097a0b2c3d2884f10da3cbc34f40eda72224ec49c80ed11210b8616582e105f1109e62e93d116750f4e0d791be877b365c0fa8f5a87770e8c7ea8fdf0cea3f821d1c3a30d0e19ec7f143a392da3f5a17cc6770d061a3c84442e18cfa1a5484042c799f6371c1078e3484a309446cf82871c95094614182811b59077e1678a9e83a30a1c7f241cf84de3da20e5c9c51a1e09c42ad4181a1060a1c8234139861a077a067cca517a63252012c0cf05c2009495a83bf1fea05e41db81391416138c41983bb06c20cdc3f680c5217a1424288851304a20604a088f7b0c8d06060728ff5184a48e42208d470de619ac30441518a42496209cc5af035616f476e402582a24a2c09c80cf05c20fdc1c4817902060ffc3ab873f0f3613c40128b5115c6329c6168ca118d215ec0918527234e13442b481630dfe326c44c889f102642fc1f3846b0fbe062c9cd8c90804b054406782e107fe1d5c1fb83d306324a2c09c8389090e1cfc0bc879b07aa15b401286fb03960d8408981cf18ce309c5a689b102c6135432c81230c7e454444c889d192e1fcc3cf886d018e1c6407586b109561a7c1698181173d073e2b681130206121c0e8826b039e2cbc58b8b431d42469a0e7c48703a2147437d85790daa0c6409181cf02c618fc29388390d661ad41638899113a227c85f879f0e6e21b41f387df09ca075423584750316307464680b50cb20394535869f0a0a0b4c9338b97126e49a4a0842c78df61354391872512be256c60e84fd0d92195425d840f087e1694307867d0fe20d2c7d34181837e06020e7cc63039e30320e8c51d0df614cc1638b2f162e18fc8d3865910722274358886d09d23cac0e88af0858f14cc28e86fb0af21b5409182c702c618fc293883905f2226444e889f217e1e7c39b886d07ce13940ea846b08ea062c53580b526ca41f217cc6fb09aa1c9439c8c22858f14cc37d8c0d0c7e135432c8839113a1ac443684e91e562e1c0e8c60b05a61a6a0e7c7df0d7a13520e5c103157229a447d8add0ba2149c44c8ad7217e1f7c56780ed27220cda012c0cf02f2040c17083d5137e2b946358c2f137a26ec5a98ca30dfa058c31f81230a3a20e48a886b30d6a0d840898c9d018e03ac07284ab098601a464991c7106a0094307860d08de0b1a0a8c139019e05e408182e107fe1d5c39f879b241e1ebc945857302a22d445718ca7185a314465088831132226c44e90bf0fce20ac3ef94d327b2324432f8ba082a3033c90785730a964a2c17087af06a204e41fb838902f2040c24383ff0eae1cfc3cd825f07aa0be41de85cf1132226c44e90bf0f3e1e743f3882b06c2044c0e583a302a2313461387eb173d0546268851d0fbe07542fa8151180225cc62393d91e72312a0a8c1230c7e1bec8c584f716e60d14a35815103a2073c1018765084d13de9ec87eb1736249c79c8b96839750440df81ca877b033c90785730ac2152c17087af02f2040c3cd89bf185e2d4c651863f024614741b08113077a02d4063907d193a12c4179915127b211b43b98c930a86209c1698839103e2e8c3588481081a2fd21decca301d6039427c899b00f201dc02c84f685f3040c5348ae511f62a6c56e85cf1132227485f882b0fbe4f641b08113159e3ce456b413989e20ef494582f9019e0b841ff87570e7e04e4290819b16aa2cc41208b1882732aec5738a9d15be12f409c43bd85f2033c17083f707120ffc3ab873f241e1ebc94585610ae60ef4290819b16aa2c6459184bd0cb2473a1decae7153a2ab442d8ade85f3033c17083f702f2040c24383ff0eae1cfc17c928b06c213c4089838907a61b34290819b108a1bec3d1921b1092217439286530cb20ef41cf8b12908b1b545998b1b169e1bf431f84bd24362f4c41c884f168e1ac44368533083e3cac57a860b26a91b36366884515162ff453348458f461f1c47c8a9915aa1354063889f01d6343426190a115991f1e3d184bd0df62f4c2f3884910ba13543928a97152a1ce6329839e8d9b159c2ba8abd15c229b437e816309a2146490d87c7281e212217cc567019e0b841fb838902f2040c24383ff0eae1cfc90787af0a8e15242a585732516211444485210d9a148406782e105f22c945a7921b17a6212c5a390bf0a6621dc27286b1081a2fd49e287388d9b1bec366921a911329b452e8a5b14ce216e3658659097a14648e64845819e05e4081819b06c2044c3e386fb0ace12f43d18845155223e456a86cb018e49349b28acc908b1bec2b385190bce225442486cb10ba)) (q (ReplayFast.packedGroup 6 0x50c2b8945f028615c4013857f0046059c90784d88047008c25988cc832b10dc6bf414380464a2c28088cc8047009414b879b0532008c4d5847d05cd008e0128023052e1e6c2dd85bf0b8616d42d686d10eae19241738143058a2ecc0ca933f0f8a26d484142998f364a2c14c82970f36009420385bb0b5a32ac3278267265a524c4d540238c0e008a162c79b25160a6691a88b2804700942dd8023125a09641db920a852f00942dd8023052e09641204195804e15fc0b384d9032a0efc24e8956852f00942dd85ad0c91099e2dd802304b202c2120c267052e01d20b2c3eb116d04b662d840f18ad02c614c80b100e904a60948b0d18220e74603412982520e64961412996660e6c59340ed871e0e3458d4075a51604b427880ed0a32158c0b287a500ea2a340cd819f161209042108a1517861ffc49082c507ee486c1db884b179642fc37e936707ae13945e986b1081a2fd45f04075825a13c407685190ffe01d4210819f033a29640398a7f01b30df45194075825a32ac22280d9120a01d206cc903025901d63ab83ff05963cfc65586070ffe04b427880ed0ac613443d282e300ea0364972812903362be43c88af682531d5c79f83ff05c613c407684d1025a158c3ff860719560b2c06c92e50b42182c03a87a514fa29ec0e687f715da2a1492f84251eb2103c54140d980ea04b43d286d906b20b740cd8a7f025229f453d8a8316c212fc1ad88490ca6036454242dd80ea1e9452c8af915ee2bfc1a281cd00d60b72120c165128e251450a818b1611059621f817902360f9c1d4871b25160904210812d0a321e940cf88e511c629f44e383970d9620cc3ff833708ea1fb406284ab095e059454243a9a5160ea4120842125d604b21f3c3a90482108438f812d033e0f9c57d8935126629fc504882914161eda1f3c6ff251604b41208421033e0ea428c85630e3e23944718a59138e0d840c58a7d08022c74288914b095e12ac98b8a8487530904210819d02590d3e0e189ac84830f9c1a78241025a066c246424187522d7412043d78a32158c23443a9a6ce1ffc1a7812d07521ac443b88310336217426a8a7a875309043ff91a30362090409b834f025a1e941eb8a7f0752271c1b087c6869f090404b89df069e227c68684e8869f1ffc120812d0a320d3c04b812d0f4a19648d38afb270201d442f921a869f090404b8af684831e9412084b90d9613a4424885d09ee1ffc5af902922820d3c32b8bac869f0d3c57b44f78ffe12e43d284e9109221748148a0489d31e9409684bd0bcd12e65038241025a14643d287ff24361e8c4248bbb10ba0d3c25c448da5162a0a120c48d176e04b428c87a504822e9a246c7ff0df61b2c09685190ac61e9498491c287cf12341f3812d0ac61e945b0884910ba28143d28883140d12e625c8ba6891b123409685190ac61e945b084e91095123609685630f4a2d8442483e7140a21743d291a714110f9e09685630f4a2d84424885d0ffe0f9c04b848d09ee13548d38afa89ef025c096945b15ed123609687a50f5e4e041658c5500e90f9e3ff812d0ac61e945b0884910ba209424684b907ce2d7c57b43e795f24a2c1f344b98f4a13544418af8891b04b43d2848d234e220c5db834f0f462eea246c12d174e004c39494571b7511166af812c87cf479409643d7833604b609683d70f3610821ebc3d707ce04b4297844521e21644262928b033212e45424445888a4a2c4e3444583320f9e09683d70ae24a2c43e85910ae214bc2c79497098a12e458043d787ae0f9c9458a8c87cf04b41eb8571033221f458443d7a8aa04b20c5c361106604ec09b9138825b4a2c096842125d22c143ff8a8909fa11145e3837d1e5e19349f28fbc825b28449458a89088a2f1c3ff86fd09e203b42b587a5025a2c140b383d719562efc5f985fb094a173c79789210d96196444c889d0f3e21b48f08719031602d40668ae8831742cc07585090a2612ac535412d94220d849458a89088a2f1c3ff86fd09e203b428e84d10f4a15ec0918163025a2fcc1d484f9177e0d8c88c8899113e42fc39b83e708d6062c05a848d17ca4d945ee8f2f0c9a10642d2444589ee111458244f7927a24fc27b8361223e0f141db84fd0eba150a27bd495127e2dd2222c7a502824ba4210860717e613dc5df87ff0df61fe444e882b113242fc27880ed14223cbc32685fb0fd64f6403a8be5088a2f749ae85a5881e1f7c0a390188ab718648d0454388421e947d944fda92a108449e893f0f4a11041b0854301da1ffc88f85090a2604ec8a5818d0ada2efc0bc84e3217a040c2fd84fd17e60f2c40187eb04a6226403a895d217e1ac45d244fd89fa10822a1c8330fda2242096c7a50eae04b45448a111e7e0ffc1718bbf0bf601d41a281cd05ba3d0403590cb29bd04b63038757022e2d8c29b88f707fe4cb409644fd99522a241ea893d127e0ba48928361177e447c797864d06860f14802837d178d13e654494d509ef13c40768a89024615e43d284f7178e058c37f83a90bf6469c44c889f217e0f9c0c580b5016e28445f287ff0e6e11ac9b2832917b913de2788a8901da14743ff856b0bf6135444c84e9a17e26ca25cc7ff0e42195c17980ec89231ac438b8eaa88eb159c9ca44419066481a21fc4f101db0f0421f844101da2fac3ff857108ea2c0c5fb859117de) (ReplayFast.packedGroup 6 0x17062e086ae8a17142c2fd418ba812062a306c1b10c190f5e3a683d685731d1415c40278e9a009a23ac74308e91c8e1a88c38894b0c64252463d8ad618f22e1d24904c112b625688b4867b0a9c4a64257835e0cf2093c257004903de09380f682130424012425984b20092201d1d50525034e069802483c3078420143238646170a1bbd41d06ed0a6e0d8872284f309e414d454d8a9a30a2466c1f71a61230602a823e9173115450e8a808d5f01f435748b38236044c01448ad8226046c11f48a79c5a09f46f848a5845a0374175433d8bf20cf2450c68f0f8d0a7e07f83f084ef177413b4023853e008a44acf010876348a448c3c1081e28e21d3ca2f14860e9c50d4889a556426a441c02517d921fe25d8c7290ef03946d04863914a28fa42fc4bd147d1a2e794868b1e49216e533819f1699215e590819f14b921464298b2e908b1b448c147a9895e50da3a3c747096e48343d442c58a260b14851484389ea45c44344839835613e21ddc50100710be617186a085c30eec170868905f109967da8e0b04ca3dfa418c30f061642ba30cc1ff1e41102e44d87e70c3101d69eb807484bf097c205404f84be013a039c25f00e505d612f8174905b097c66a482984be25621e9c3d300e909ae13580749043479c03a4025804a01d238ec25f0e391ffe12f8bb08307097c0c1468584be1a1217dc25f05f51fce12f8d428f8f097c7a3425784be095a3dbc25f25b9042612f810881a7097c06942a184be0a823d7c25f1e5d1e9612f909e86ef0ddc03a479da7ee01d22d1c25f0b4505de12f81768f2b097c969479184be34ca197c32f00e91e3e49880748e73097c453417184be05c2394c25f11c11c8e12f91e88e1f504403a444984be11222bdc57b00e91b6e12f890a8d9b097ca3a46c984be51a235ec25f28f518de12f863683bb097c0ee46b584be4b7a350c25f19851a3e12f92248cef097c986467584be4c3a32fc25f1085195612f90e48c9f097c871464d84be2142325d0db00e90a461488074851f0a3c03a428b851601d2146c28d00e9093e1278074837f06fc03a41c984be0722172c25f05c90b9e12f82e684ab097c12a42e984be0ba212dc25f04b5096612f825885370a6c03a41c7838e01d2149c29300e90b7e16f8074849b093403a46499d8601d2310d00919d601d230cc39723e518362d686f285fb0bf41894609a71636849b88e1b205a0a1c83045fb8a0a14442878ec48beb441c3ca45d1916e414a19ec6330969062e36a851f0679005600a818a8883005422043d3802a0f4a2e7c0152431171600a895c8aef00542bb4323802a0c8a2e1c0150db516fe00a8bc88b7700545f345b5802a380217fc01505fd0dde00a83768b5b005441645a5802a480a2d0c0151fd5031e00a80c68b2300548a5457b802a52ba07cc01501f1150e00a8e9c8a3f00544314501802a45ea053c015014d029600a80a489fb005490344f9802a447a27bc015218d13ce00a8a0a89d300548c9407d802a01f226fc01516b5136600a88a0897f005486044b9802a215a25ac0150b8900a600a8028865342fc19444b386120dc2246c2871dbe3adc0ff8d2085070a0c2468d6703e634da246c20b03ea3cea243c487050633e41058e04890f33b46d981ff1b710d9e310836705060a1c6df447d980611f4106820f1ad511f68768ee2888b3eb42228fde88e33f7c7dd82871be511a63978936888b08047944425804a109221fcc3d0fee2fe2212c27900e9108614182871b71102e98680b0881310d430e42f185e2503459f4407996a2bba16cc19d05b11006a188c73096a31ea1f3c5370de50c9600a832487370e6c3a688e687bb2bb41ee81ff18110f766b581f51dc50ea61bf8a4c873b4e9c571439b97d231a21c6c38d1dde371c1438f10871b0e342799052871b0a0c1408e3886cf3c141408e2c86b310ec0d2433797be314216ec22305090b264e0819b28810b1636886d507950ae616a839b07ba0bd214cc70528490a560d781ab090e475403a4261852a098403a42678b4e485211fc015035e46c20abc0150a6a021c0ab41439a723cf41058eb8823b00545b28179022a4302027d227047e1c3c0e44027823a247a011cf6f1fce0ae47e540158b7616fc2e185b50b5a050c4da84f104ce0054011899d0a3e013a011c2990046009c203840b0812130c9b280dd16ed099e00a81431041005619b82dd0ca60a6416582670286101c2dd85ad09be005416289a10976103c32389b90c7e1a7c83c886b0eba089439783db20b50b1628c804e802b0a640118027002a102c164404f866e0b7432982990596008c90d84bd109e21b49b4891f0d4201d416f804f058a268c3078928866f0b7432982990596099c0a185bb0b7e170c2da85ad132a26d494588f10a42486c427886d123e266216ec29900462d9c0708d52859314cc9b280dd27f50b1601180270a66130c1b384710ca6182c4b44299853216ec2d6864685330b1414c81430c7e26e2162c299058a067c945863f11f90b16133863f13310a6601181790206099c0a1802708160a5c4ca82991316130c9928d4725a10a660a182670b6a170c2df85ad0b7626d44ca8bd305910a5e14b83e907da401214bcfbd07ca3eb2133c0230b7616b4012864b002a0a5c17181c904cd050e0118027098a22e43aa85948047008c94588ac8047))) (q (q (ReplayFast.packedGroup 6 0x28bc0b6808f14761d1c5b28a3e811f04042b89363011d05164f381010ae235e4521808f0a4e4d8c51d4135a30a0f02001c71b0005023e51c8011011d04064fa8bec811f279c52184f107820ca444c84d51435004638d816716ca000e0018a2f02ce28fc46491250276290c6bc83a71436063c37f83610b9e493c51d4003803e059c089817d02de006406a8573078228fc0b38135022604041628a3910c6004400c8ca90366023c26b84cf000605145e942c5826a137416294a484b716a412d4479833e11e2225c44b1e9e07d46bf444b841e2332101cef51d62080c68c40d381a642621cfcf0d1d76080c69242018402085c688427388960e7c13982871ee90e7e6ee8271073d112e7bc8e0504de4012217c43b10c21df422544258cd206ca202cd4d0c323e8a1eac5c3051318cc3138260836727644e481b313b6101414489cf08f2275c2b894010cb20bd444e886d0c7e10bc34f428985121e6c4eb42898366276c20289d90df627241ea89c3004a196416786f7113a21b414443d5804a06cc4ed84051392276404b89cb205222744368659059e0a2625e9310836706cc1448cab139d0a26144945513ad0a2614484f1078214644ec80d913990a260d980f9878a03e40bc41b3a8aa220c4e482cf03660a244e7879b0512273c4ec83d506fe181c4e643d585120a0c4e7428987aa0ba20d9c9c30b0227244ec851b139a0e9411e837f0e161fd43e681b3139e06747da8f671992275c2b8848c836727644e6837f139208f4320828903661094201451b8a36181c4e7451b938627643a789d907023f043aa92c089a744945f64479833a4a2c4e185670df611e41be89cd0e3645a44e583c10a3212f458e4479a516134c4e58803113e3434202819d1386059c89083c10bce146437d88990f3e50f485f856708f24e12269c137251606744e1813b216622a426989d306c2173a269d28b01162722259c55700ae12fa202c3f90e3e18121fcc79b0e3e161a1b1d28b06c60fe40cd88aa86c722c41b18ca911550d8e1b1851b11950d8e46c84b3118622c41b18cab11b90d8e1fc8097117e134c2028743251622ac2908362896722c41fc8097117e12cc467857509a610143039359211e237445588d902421b2c2908743107a1ea2259c8b1114612cc46588bb195623742c888ab0ece45e408a810f0b9d16461fc8097117e134c2028521024a23642ba86cb075a1d0c8c3917c8a37067c1fc44b391620fe4654819f115510be2558bf687f34a2c45583f9119623545ac819911610fe63cd88d487eb155c5b2412d86ae04b214dc5df05350ec61d8899119910ec613d82871999073e057802881a7034c1378822829f053c0e743a184ca053c6f643539f720a0476642c39f02201c7dc428381060342128d3fd18a105c61fb808307f1053e13d82631bc1020e1a98083004a14e4058408387ea00940d7808302e20d8428d4083804a14e43ab80830f360b8c945835307ea0b2c01284210c861d141d8842f05060384128818907422bcc5b58a5715d6053c1618026874332cc1d042838c860ec421780e70d7a1ce4141888b134d10be31b80dd01c610bc128818306ce06243a5848b05862c4a1d0c3a105061a1414243a98a0208d2173d30716d909a68fa85cf09ed092e282888481a709a46fe40838d5e0094173835307ea02c431b80d30752092c0bc84cd099e368421486bd0caa483c2d485730a664744041861b08c9020e05481af0106146c9e444a58e7a460c36443b19dee38741409030875300941a980b10d1e18cc06982e707ea092c0bc8dfb099e1d5c33386d3061a107a069c02506a602c431b836701a619d40c187590f8a43449b840d386a600941b380b10496034c22a43a18842342c106821719da3aa41438d20873f40141398dfc86a74eb40bc835304360fd447c83a107ea12cc3ab83f5074200941d4839f245e2d6439184a5186d0e7e184875b06a60b8c01283a107ea089c1cf43a98b0a0d4c17183a103560fd401285d7075247d46dd85cf097a190c2668e2d11ae41021d4c02502f20fd41d0920b06a6089c17183090b0a0e7e5b1864327750d4e1d081ab07ea0b2c39f802505ce193c945879b11a6175c47784f90b4e17a4908922f241605e4184810302260ea41cf864306a62a4452f83b10eae2af21d4cc2b1292280419a439f8a42066c3218353165a2cc4586802717a6194c32d8b29073e2caa1d0c3f5004a0e8417188e50d410e86921876f07ea00941738229044e05e447c859116c605e41848dfb11ee18dc34786bd245618246d083a107521aa247bc57111ee2d9247cc309066916460d581710382146e853851b0b2123de907816b04a91156255937108aa1f12478c4bd13fd23be2eb81c891cf015c04648e582da05fc0bc830916d116e680282011e91013e12d85a90b72013a471c5050a12019a470d0491aea237e10b900491af09bc7ca48d382f222d62f2804303911086210909690473afc6ee82811ee9092e2b8857d241e092c058474b9c6e413c1408f0e849705fc2ab824a8e8b336c65b828119811abe29c8024891b18dc488824a890f0a1c6774421884238141408ede84d337741348db8849718dc364824b04a90a0e1418d1684a309446fb4425804a0774212401b803607446fc4283890e0a0c246408b8e96022a2d1c0a90b4517ee3ef882313f5) (ReplayFast.packedGroup 6 0x1a24708401381022ea4009407b80f609ec1d0407b9c6e19f471940138062020410e808307ee0ebc357802500f61a3c35e80cf002604242768555050e124a084c4ef08e5033e01283af00f60954055817f01021abc47b86bd0d1e4a2c01886b5019e0224173864308aa070482040cf804a0ebc12a88f70d7a1a3c6c280830062107407584c90496523203dc3af01060fdc0408031007e0da418a8113076e009431b86b50d5e051447b80cf0cee169401493c900f6016c25484cb05c1033e0188081007e0ebc04183f725160dac0e1920f1036158401288f706d20c5408191210d5e0ed41dc836d076e087435a8389028a1cfc129864322fe183425a85170a66307c32981830956033c08492591092213c42e886d288a4c440ef82cf03362c6a084c23702122d3465181e3184d08de5a18c1d1926078e26a82cf03c504262fd840f0a0e09ec7e740cf8c864b2c0678c9119420b3c2078fce819f033c2c491cd10961b2c85f8c490fbe313a040c0830d5e09e2018c6af010609e4041803102120fdc01283af01ca1af41db80a904b216a411b83ad0102186c0e44237804a08dc47743ad82121e6c04180ef09920fdc01283af01ca1af41da83b725161b94375817912a6474c18541098106009435783d51296052c1d6810887ab2d8c0d943ad82960f541d6827b19f10f5613e848682132c2c6794031875e009447b8083075e0fdc1ea80e5004a1abc4a58109085e11540188433a5160d4a217c083075e0fdc1ea80250c6e042443b43d5804a1af41da865e875f020c3578240875b35540a58fac87531b2c23a43a19f7a412433e904e84cb3dac1378df0829f09940a783a0874f1a1c34a8fbc86df1c143664353829606ca1a4c0c709910cfe9828b3686771d445a8430b8afe126a17fc25d0cda477a144cf1514c1097e3f083f0846b246c23d8c33203104b62e5812c834b069469042019a3e083410041c18a9636820cbc4bd10fd05d6026834929a105ce4288b268193216c59c407580ea1a1c33d8f0e80eb3c143388f068043515401081ab038206fc03a868f0676032406280cd005220e43978831297e00e429c84c90b2e185451e8643268501d60df81ab0da20f140b986db117a4dcc0cb830b0c6614242e2402180420b7c1448075035e05d438d88bd06de0c0c2804175a9020bfa010c33f004218cc330817480430cfc1a9802104be08d41d380cd02e908d6006807f219a08d439480b084bf0054010c021105a097a1d3c2c506a70cfc0d786550cee1a3c00b800f078a22f4738832d06060ea219fc28904f21e943ff8791105a150c4b0823100ee01fc066832c85ff0cec36882df07aa0a24934913327664ac423482ff28fd0cee0df81ab03821a3c162432da19a0f1c09d84b8858b059c87a85ba82eb0b7c133817501610a4e0fa8d6884d74f4c4bb42498daa0cea0c8c19104fe09ec82941919c7209f470b418b8df618fc3b2412d887617c42178610820315c42be920f02fe155c2ae8065026a175c2b8920f16b205fc2ab806509c60a5425f91f702020394030805f00ba15c4869928b0afa515429787a7079e2eac28a86d50dca08dc3528fa517262e5453a8b8b171a2de45c4853c8203019414a857102fe12fc2be920f0aae157409a819109c647dc0bc90d304d62d641aa928b118a03ec1849455079e19ac0c58fa504920aec0808f8d206604b47fb41918ae20d54907825d0b6216a42be817f0aae15740328135051e434c0c8870f0c3906462b8920f02f215f40bf85570aba019409a835506123d3414784e3052a12fc8fb8b5921a6515429783cf0322092428f86d5067d080e1c48495006d06467e2819107d20aec833868920c506468188689205d04d614990fd04f101961b080650b5e06ac0d785bd0c8e02c2080d00d20ba080c81540658ae213c416f8355241e05e4032829105160c3c0e3830928aa2fdc07180e1175615c40bf855d09c612fc8fb866b0c722fdc2ab8b590f4e0f3c2be858d0b5a45fc03185bf096a09242f681011ffa40c47058f7f1ada39e47a181ff0a190406124866b079e040409a819104070f9415d4191a0ce1c5c835413587ca16da080c66b202a404c8088717193d01962b890d305be0d5490780650b4e16a42d5825d016232bc2f092270f4e2fdc2c68f2a80cb1e9c03280e3221901962b890d3241e0d545ac817f02d20b7c03286e70c3a51542d885b3079e136491340658ae2434c27884e302fe12fc8fb82df0aae05e40818b5906aa483c2be819128aa14bc1e78c210576018c0c58249026a04045b88b9d0ce212b45cc406380ca018c99193c48323138c2b8817f097e47dc2ab8b5906aa483c10180b11e9a0642101c4e30ae205fc25f91f70aae2d641aa920f24d20646869857d28aa14bc5fb83cf01c20644124851f0daa10cc0c541919df2418c70f8d81065a3a1a0a2c1ab035e098209ac44b0405040681783e5201d023e1a98df0802328fc27883c10a32000c0bc811717da03e45198a2e800735e45218003011e279c2b8801109e2289452083c10ada1b2c1d786fb16be134444c832914724d8c51d8191030e29ba047cb5900070404001808e82032fb409a8011147e14644f38a43144a1b2c1d78a41097a11d2047cca9144a2904521808f147e06cc29086cb10be11d2047c3ad1435004627883c1002229044f38a43028a)) (q (ReplayFast.packedGroup 6 0x3d24071827680cb00ac775812d1aea0194105900480cb02ec05c80651e92088c00e802b01621a142e38e131dd6049c73f4065825a35d405d85db20a200ac77581f500ca007473f8e1300563bac0968d7503ea1de405e413f9d9e0aba096c0b901c6410405d85dd19c902ee01580b1035e02e466d8cdd05ba3d2405d81ef05be08b46ba9005025a413c3198ce30bf2095c34784df0b8104b600e8e7f0c46384a05dccdd19b602e416e8f4900563bac76780b9017635d4071904119ba336c16e8f49005602c400e8e7f1c26026c157904f0bf2445c86784e326c902ee00e8e7f19ba336c05c82dd1e9200ac7758e1303ea02ec827929b0f7a1df405ec2e1120102ee0158eeb19ba336c05c82dd1e9207d40588e13003a39fc671911728aa10d42e894770dce1de482880658f5a293a028c0510582253a015ccdb19ba00ac2ef8733017a3d22015ce1300ca35d4015801d1cfe012c9b38ea7008609b405c9049017602f47a4821b039204b4166806e825b026c43240bb827e04b40ba801d1cfe01946ba804b04da384c04d85eb126e40ec21d94770eee1e1c05d847b208213142e881890e5e40c20bac489025a04fe82780651aea384c00e8e7f027e3d2405e82c10bd6177c81d8359209104fe82780651aea384c05c801d1cfe086c3b7821f1f0a412436e905301060b9412f412da6ce3a9c02180b904ce19ac05e8f490436180c0e480250612280439781010ba102f60328d7504da384c05c801d1cfe02f4145813f1f0902f670980651aea00ac00e8e7f00964d9c753804304da02e40e4830f04524144184900520923fc409685f10b920c74353903b03b605d43dc8435107e53344074065834202f4244801d1cfe384c04d826d0172038c82082a71e920abc827822704ce12dc3db8b73004a01920d0c01d1cfe384c04d826d0172038c82082a71e920abc827822705660af47c2903105161a3c0c183b905c902f600e8e7f054e3d24028826d1c26026c05c80bd0f161e243dd887503b216742f890490bbe1ad40d081a71f090abe02882c112a10a9e05c80e3044e087c13bc9070d5109b60bc80b904da35d4071904103de384c66e82a704ee3342153c0b904da35d40719041209219ec82789070b7109b646f904903de087c0d1c1a31e91087e2ef8cdb19ba0a1205cc0b904f105361368f48828b258c3bc40b99f7a05347a480b903f2401205cc01d1cfe3ef405c904f055e4a6c88387d50742051435a829705b505361538e13003a39fc7de80b9209e1a0c1d09041043e177c0a6843508ba35d447783fa854f02e48278fbd03de1a0c1d09041029a117480282111ae902e613c80b91e92090430190b712fe4f4a05cc279003a039405c801d072603aa05cd0491f7a007473f89750f7a1e3415380511c26026c19e80b909120624818866b0e5e1a4c829414581ca00761858fbd028a037c6ba824106d60cc472b8553130619d424e90b70bda41248188f49042a0f8402682a500390cc60a280df1aea384c015830b04f23ef466d8cdd209e0e843998f4905c207ec02682a906610dae0a2830b04823ef4829859920a6154c6074145828a0c2c8208fbd06d61a54824436ba48a03ba0a2c30b062a004c8208fbd0d060e9c8279049221a051430d9287200a0a5c7a481f9097a2e420a2d10d20820c2c81d8315002605142cb80cb09fa0a5c25e8bfa8617038418583158b2a1742185c30b062a3bac70980e1208203746ba836b01064124172843d041e1c1c20a87b286d70c2c18a8eeb01ba35d4709802b09b63d2402681f50dce4014828929525b223b2185c3151dd60c2c06e8d751c2600ac07081ef05be19d435e904f0d521adc7a49005009a17cc94a8777220e0adc94f9031063a0da47f843158616384c070904105160e5423d903b0c9e08a4354430b9c2603848208cd117fe02c2170c14b20090b3621a843b083640ea11ec1fb042a3d2426d904883bb08f41678f6703ba3ef213ac1890101023e047922884b3004c1ff408f811e09d413d8dbe84ab11b424280b30f0604ac32e862484a734d4640400f84a6174c01889b704aa09e412c881706de18d4380800f07760a867ae81c884b3174c4db803104aa09e4398863305422ed4450844906d22f5c8bf82591f16193c16681cd04e33724794847f1e4509664db83ba84ab1b4417287f311421cc4319836922fe0eea129c241016202b4172424ba84e2cd211bc3691f8e3612100c86714a1078e0f18f9b050e379a0f1c26f04e238e20efd2cf17f6066c340926c8387080468f81c31a1234520e1c20f0df107066b38d6108fe33c20cacdcb1e6a11fc79d413f8f421dfc1f8412781360352084c2ab03120f8458740d580662222067c2df004a2dbc0328dbb16e6067457540c19f72362c7df40bf8616035200dc191003502b61148038806300c42e9407b86c213e2018c73f22360ff200fc01f1afa415c21d905e803f007c6bd843d20b1007e21c819480271abc04182790062009400987b70b52007c1d782592516042a00fc01300620ebc04186af028a009494582790d6a00fc3db85a70b52171c05f83f704b21a140938017003e02b405480ab0d7e04fc075817f086a254c9b2845b089a151c32185150e5a199403d8471088a3ca47338fe30be218443df929a817f009427c83b70d41020605f8005018101ee03d827f04fa) (q (ReplayFast.packedGroup 6 0xc3c184829b007101b60f18cac80cb0be40124051868e0d04553403f87120dc401b402f8b9a07dc861402b85ee0e0a00ece2904de3e4a000c01d000251543cd802b206200bc001402b805600043cd9455079e4efc000402b96b200062e880130002413c2e8802b005e40c4397875c805f0f7c802402b803a00445204001805e41040388001003a00ac03682ec805700bc820802b04524292000c02b00ca35d401f8051005e4104000801d00de089c9d7853111e101be017807120810196017904100de3d24038802b051601947c2406f80a201bc7de86b7005e4294820406f805e1a0c82040519c2600bc82080010056194c00e8e7f0136122c0288f4900de35d402580a31f0a0a2c038c6831f7901be0d5803f043a02e2017c02f1aea0074219900480cf4a2c0d9402f805e00ac329806f00ce0092037c07100de3d22038c02b005e194c00e8703074101be0178fbd0552007414b8a1a80cf1ad41d0402f80560074017828b00ce35d411380bd05d9019e015802f0ede06ac66d8cdd00d201bc04185d70ba245bc2b885050a12057c03384bf16c901be015802f01760a2a017cf85005e0074175806d8002007404185d120a60fe4a2a8a0280cb000448a809f1c2500be01580651aea000400e82290436401436f8f490296013415a81d90f7a1df40d9806d00e204640178435101e40ea032c02b044e384c00e80bd05da00fc0d58cdb19ba05e40328e7f082e01549d78535089a04740a9851522ba1742032c09f005619443e590f301210006015801d03de019473f806f011a02f41768e130516026c7c286510f9643cc0009041012302cc01a92752075000632887cb21e6026c24580b30002028a046c06f00560234048828b1f09024601580651cfe02346ba825f1c2502360f788ef0bbe2382037cfbd03de01bc6ba9005042607e482492bb1e9101be7de8211200901960f780651aea01bc11e8fbc80df01946ba806f0d6e068a037c8e100cb07bc015801d19b633740378e13005601940f7801d208200fc02a80910b72412422b8cd080cb07bc015801d19b63374032806fa1ba07849624065805607bc00e8055007e024422e85b9209100ae7758065005607bc0378d7504f202f4067406f841e081c0fa80c2805709e403280b1011a01bc01580bb803a0ba2046c5f30bde02ea037ce1300ca3bac04690490d6e3d2403787b90f5a4a12037d00500ca02c4054806f1aea3bac00e929f056e0c6418e90311fe2211c07e814b02aa06ca046c06f1aea0234775801d0b9a1c1c3da88050c2210d4267867920a601bc6ba8eeb0e0e1eac8838065016202a4046801d19b6162c05f8b5926fe248ca0182cd00923d242d49293057e126481840bf96b2035a037c65300de019405f88a5209102fe329806f003a1b7482982e91dd6173403290050ca601bc046801d036e1eac883879305d608847a485f5056e3e1481887dd017e4d9c75340bf8152015400e8cdb007a08fc07880fd1fe20c740d490510dd21b8405f40cf803a0baa046c0651dd640140468205041a07cc061cfbd0177412435b8f48811b05e48028065017635d402a8eeb0ca6007401e80f32092033c3d5808d04c201bc116809105da115c295408d817635d401e806500aa125c11f8f4901e203f47f8831d011a3ef40eb87b9018643e42cd408d80aa00f411f801d045a044404640cf81e6412405d8d75007a019402a9107025a125c11f8f49007a4014032801d019e0c347f8811112fa4ebc1168fbc825b440c88380650ca600747c2826100de1adc1168f4905da2102067c055188a033a079c67b2081030e77580c30066384a067c23f016102ee0328eeb00d200b405d8fbd019e1b1435b8f49200a345c0da804d1dd600b407987b2819f02ec7de80650ca6007405880a90d7a18dc2cf9005003a0d4c00e935905d102ee165827880df020c05e9053045a1b7482440659cfe3bac709827900ca01bc05d8d75019e020c3cd85d0819f007417482eb289e07bc7a4929b053e1ee205dc27900de007411680ce80df09e4775801d209201bc0f7820f019e35d2037c06f2076412477585cd1c2600cc05d8d75009610ec09740bb84f2007405d8221019f0bac05ec01d010620442e840bb9dd641242e68e1300660532037ceeb20921734709803304f2401410680bb1aea012c0678ea7025a01bc21a80bd09d64142096ceeb200a083470980330289033e10680330292033a05ed049200a083447685830f6502ee775801d0082114c9c7814c80cb194c03286a8817322e44fe406580ca35d473f8e132082026c24f813f1e91019673f90411c26026c33d90491ca6410466d8cdd0bba01940f781f5050a3d22032ce7f19b6337415782dd1e9100ae04180bc803b007405c8d75017601948248e1300563bac0198e7f200a052c067c145120102f647b85d0817302ec01580b1003a39fc709809b0172038c82080bd04420b8c16f8f49200a0abc827868f030601cc06790310e5e0c52067c2bd03120f7c58740bd8172038c82080bb005602c400e8e7f1c26026c05e8f49055e413c09690cf063e033c2c985d0825b02e400e8e7f1c26026c05d80e3208202f47a482af209e04b43358315019f02e405d801d1cfe020c39782e520620af4067412d8c02138c25140bd8172038c032827681770194824802b1dd602e410781f71aea) (ReplayFast.packedGroup 6 0x2a8c03580fb101e30fc2078d61028e39da027c1790116005c2b8857d020613c45b2920f12a6157405e808d009e034c3ca8420817b001c080404f861e22d40278272811b2f3c9458031068e1e9c8868aad15522a9439f86430956090a045d28b0106022c5b28361097d022e003896b11d606644844083800e4a2c041896b11d6067c5ac89708107020c43e856102f200f427c84e310664a2c91c8d4716b21104018808d116e022c94080bc811722dc0f28031011622dc798900b017e067c60082d11f4603743cb8e730582401a05fcaab151e2a9c25782d12002038c7d1408b806201441a38aab155a2aa4547808b095e2abc2f383c51096244c550408d810621f42b084e310664a2c0bc92391a8e2d6401e8031011a4a0400780bd068e02fa05ec007020611044198c41187e30f45fc8aa30a422f44459884b0fda42fc28984e70d621bcc30582d301790236003808309c620cc94581792472351c5ac80690206059c0468c43188230f45518521095e003c5e887611092048427f88251fd2063a046c08302f24a2c05f819f09c620cc94592391a8e2d6401e808c817f21f44198aad06fa0e044598aa1049a074a046c83318a23004625837d07023dcc61b80b5116609341624083800e05e4081844110664a2c0188b5910fa138c2b080831b7642cc07380e50a12144428984ab0596023400781e50386345c1ee860b0eba1cbc1e284a9017a030c05f8c5106fa30da061cc4f06fa30d205fc5190bce212c42790bf10da139c2488858817b001c620843f187d028e00382e4811b001c04180e50bae0b14172828a810705e4012c833004901c60cd8aa280632e0c4fb8031170251545c2852f179e43c45bd84c516fa195c39082f316fd00c60038b79033e4a2c5384013811a01c4000400f800e004c255800f0ba626dc39f803102ca020c25e94148063001c2e986d10e7e1bc2009c1650186001c2e9801300624a2c04b83c717ae135c5da8ac7001e00847c592c7014607341a28f368027001c3a6873f0ba6003c6de86d1136e43bc37a85db017a0e1400988170b6a168430a886f17f6028c06740bd800e4a2c39f85d30da2518401883c5001e02ec05e80be819f41bc3399070819b405c80d847f1235020e36186c109d2205c2ac8322801f001c29988b707d6142429b81970a52094c067873f26ba003c06b90b3010603cc837863f0ce62b1c63a82010eda033463e40f3800e2fec8a1891c81af001c00785290a664d7445b83eb0a6e065c067930103be1c4c83780838106030a007c0070a5214cc9ae88b707d6174c29b8197019e00c41e2800f2602077c389906e819f001c2e986d10e7e06ea007c0070ba614cc264873f0da251843318661136e170403e84e92562001c018873f001e1e3c0e383690625020e00385d30a6613244db86610cc601f4a4785290a6e142401887310e7e4e641e4830100721a5c27485d902ca001c45b8083190e2fec388871320ed020e00380830e9a1e12061c0070ba61cfc4bd40a3800e1cfc2e989b70146133426780c30b42205a061c0070ba61b444db873f0cc2198c03e86f08147001c2e9873f12f6001c0bc8103018613c4129928b1f16174c01889b70e7e004c6438ac703362cf41e380a327322f5c2618121068a0a7463a40c3800e4a2c255873f0ba61b4401883c528c202fc05e9300817f001c2e9873f055a2f5c3689461176a36f427880bf01861c3c7c592c704f20b4c0e6834d04e1030e00385d30e7e0ab45eb86d128c22ed46de89b7001e190c16786c30d8213a426491991f164b1c36740bf800e1cfc2e986d128c22ed46de89b7017e1c3c42a90ef0dea190c16786c10c363f5c2748400817f001c2e9873f055a2f5c3689461176a3e2c96382d3039a1a2a05ec007059622dc389874d158a1c4438a86530ba61b4439f84f102f2094c08186f5174a182c34e88368027001c39f85d31b7a1d3445b87130e2200c44db8c5d06fe02f426b83c701461c3c3308663258e01f400940bd800e174c018874d18ba1cfc9458ac50da226dc59d816302461bc400383890d861b04274942e8177001c5f640a38da220cc0bc887d1bbe099c45986f5018a095c6054097800e4c02041c74d000e1d4c5634013800e0c9c0094025818a22ca009cdbd1ebd001e051879b0106096417180bb0026001c3578171012e0d7c9458f1b076a289c012842105920d1419b40bb810602ec17186af002600940bc838d00860c3c15040bb8f361abc009801b004902e625481fc8107004c3d38082815b16a421540838d5e09640128083000e181c05185870719028e05180250026175c47785e90541028e0098e5b04b1025ea2a83b9000d02460c88df880db1534907406584f609fc00040078d5e4a2c003802500da1cfc45b80a3015a0b8c0bc8065012251041cd835f068a0dfc525809705910196012842100ca09ca048c8a10162250404840ad82e201b4003867f00da22dc9458025077e0b9a051d30b00db00940518025010601b41c6806500da1a3c35e864d08aa36840c08e308147004c00d408d811a2afc707408d850e229a038cfd704f638b2003c25900e20234003409180721aac14d408d810600940bc86a1061e02b2003c071004a1a3c0418171071a0a0c00387c707361ebc1bf874b0cb2329a038c0b1004a096404182fb01a22d8c1ce81cb00df))))) (q (q (q (ReplayFast.packedGroup 6 0x1cda130cb5914a508d61788261224a000c11a91250006094c5ac8a35143e294c1be82f511321e7c0ea426184c24a2c17b81b285e3094c38d826105e2067c23c81b3076628b2178c71b05e1094e03382530282066417d80f6860310a403942fb96b227c217cc19b03650bde0cf82f196b228a2176c52d00e50a7625584bb019d08d60cf806682130b4c14e40cd846a0332003c007021100fe003803e8513001c14442eb800e101a0b9c00702e50ba6003833e85cf001c65c40c9800e0322172c0070849080e003820285c7001c2fe4003800e000a008c00700210b86003889085a3001c97842cd800e217a164c00705e104a60038128857f001c21342bb800e20ba15bc007062107ae00381ea856b001c15d42b3800e42b2157c00719c10ab600386048553001c19342a7800e0fba150c0070e1100de0038036853f001c48b429d800e522a14dc00725f90a5e00391dc850b001c9364283800e265a13fc007118d09de0038b9084e7001c4644271800e264a136c00705d509860038a2484bf001c5174259800e28fa12ac00713cd094e0038a408497001c4fc4243800e31e211ec00718fd08ee0038c14845f001c560422d800e2e32111c00718b108860038b36843f001c61e421d800e31ea10dc0071909084e0038c5a840f001c5614205800e3202100c007131d07f60038c7c83c7001c64341e1800e2bba0efc007171d076e0038b9283b3001c56341d7800e2b120e5c007159106ee0038a74836b001c55841a9800e31720d3c0070eb9068e0038c8a8343001c1e74197800e30620c2c00716dd06060038c1682eb001c50d4171800e2a4a0b2c0071675057e0038b3882ab001c5934153800e2c3a0a6c007167905260038b3e828f001c5304145800e0f4209dc007079104760038c1a8233001c6444111800e317a080c007188103ee0d693c50a3e3ad207bc007040103ce169865b004e210c48f40a58052029412680ae810f021c03940d98a32453a06bc4ad298a19c46b240d388c601ca067d18100e5022e48f8653108901ee1208897080501ce045807301ee03e406b8073277e0472039c00700e6033c03d928b1566034c080811881a7033c518407380e6034c07b807b01862d12069c08b019e01ec88983c518ca030e32083810a720002039c07300f6022ca2a811101ee034a039c07b019e022c0398b590185033e06c80fb00f60364067819f1952274206cc0cf01ee27a2067c0cf01ee0364079807a81b301ec06c8b590222067c94588f281b301ec06c8b590231036606c80fb96b2044206cc441251601ec5668ad10a32036207bc07b033a033e04594550221022e045807b25162b4c0cc808b019e03ec08840cf8116291c04589a500f603dc5a3817909e6033a07dcb59168d0346003875d01a102fe31f8000811702fc045816d16ca4a2c08880bf011603ec03d9169033e067423c88f3159a298c1b084f90a321c6c1c48aa5097a0ea208ec11900f503ee03d8145023a044205fc74900f5022e09d857117ee051c0a4852f017e03ec04589e881f701eca0c80fa817f4a2c03d8ab306fa283405f84c513a103ee0cc80fa82932d6409d414782760516945807b15a206645ac8b44827704ec03d814706fa05120a3d28b00f604440cf8ad101860e441174145a516030a09dc111023a01ea07bc19d00f5022e0cc807b800e31d4003808b166a059c0bf800701162cd40038145001e04442b9882f2436213c436884b0f3e42fc40f884910ba213431f8c7109a212f42b38575131226144c38a39106604ec61d807b071245f463b86d101f2304c62b86fd27ce0f5c31e81790d66040c45980f709ca02643f680c503a6104c28485110476095405f8d630ca61cbc34c860b0de904ee0038145001e449409d944318ee4e6463094bc811705140c2928b01150516003857116b22cd40a280bf28aa14bc63b91010e7e31d43908c710a4e483c62b4145800e28e4262910c825b0dfc000411d833e4a2c5684119833e04460038c7302322d0c0888ca9159d04466488007028a05044cf8c73025a04645a18a450882323c8e28569023a311c60e8111192640a41c0813f0fd622641778b97217e19220a2c00718e604b408e8c470686324c365856f183904760038c73023a318c08c871b168504fe4018343024a102a096c007023a318c639928b159e03e40cc8b42823b001c639811d02322d0a08ec007023a324c4cf812d25160054269412d9952001c6398c47071632441be88b7159e0d0c60e812186fa44b416a8d90823b001c38f899f148a04745a18351002a0f2c03d411d800e31cc08cd28b28350446003896e81f702fc0798b4328aa2d1c506837d277e2ca2079c19f01af4a2c53140d3833e298a067c19f15a5030e631819f156502fe05f8c8d01862d645a040c3800e31bc9458199159502fe0038c6f017e2d04654819f159502fe003819d18dd0236a288d4c8117001c1258c72810706fc18b40718f0602ca027c007009e020c945808b163e01c4620408ba516020c02788572516013c0cc92ec809f4a2c0188571179e013c034808b011a001ca2a910d01c63e941e68b64811b001c5e78c3b1546148c61f840f0c1e12ec1948b0681170e1c29280fb01c61882027cbcf2516013c2788007011600c461d8aa300d64d7461f840f1a3635841068147238d022e00380311876) (ReplayFast.packedGroup 6 0x45c046805d005600fc13c830f069a036c7d18fb11f5a1c5c04ac095012d036e06d83e91ffd036e0bc8133032a07ec0e0408d82f20a5408d80e5002a0494006808d08060c2412093b321ba04ac04c85e524d202f406d8f651a9637a478f8faf17b21e647b640db822e0abc16c82e90266025c079803182e2066c0a9401581ca02f414a8179001a044c08b811b0062005405d80f7018e023614a80a921ae0a8c095830904f10056018801502f2003407280bd052a0174456805f007e09e4187811707da04cc04b821103f234ec69787171a6d00fe07285a3051e00fa018c17901ca036c04680e5006205e200ac17901ca0054018c05f21ba22b42d8807a802b00c40bc80e5002a036c0774015806205e4072801501b701744568833000500c605e81790226045c08d811f001a039414a80bb018e03dc15180311a9a34a467783e502661a940f993751a26353c356847f1aa900c600680f7017a05e4089811702360a5407280bb018e0a8c07783690296036c08f800f00620f940998171040e08bc0eb82170fed03de072824100ba4ecc86e808d81de005202ec17908060c24036402b82f2017c0f288ad065601b200ac179022e0034072812510420c2418785d7017a0a5400a8d4d1a52355c6a483e5063a1a9c01583571a7e02a4456828f02563554419808d01ed00560bc83ed026607e46958d3b0d4e000c00a831900ba04ea00acd2f1a56013c015801506ae04ac0548d268267045c13b81bb0006066c0f0805d831a0172077c1790296045c077821107da06ea095c13b053e16fa092c6bd048222d420140ef80d2039407786bd0a720902077c17900d2046c00680e5052a2084184812502760a7c07785bf01520902092c17900d2045c0a5811b022600341c480e5016a0a540c685cf00620f940dd8171045e07fc3e940319e4210147ce8249063a00c2077c06901ca435c31d8821038e05e41848117029602f4007811b12a6044c08f800d071202d414a813b053e02ec9e0850b0b7e03bc0638099285249a409284ab08ca182c35188690f9e04ac1f28f21080a3efc48a8f66825706ec0b8822f03fe4b5a092c1790236044c072829500c20d24267406181de000a02ec8330fda22ca01fc00d01ca100c86b8369062600662f0808a801b00341208019080500360bc811b01ca0a5405488ad064a003200cc5e5248605e4184830f1f4a006408d8953022e047c2a880bd001e225c93486291a82069c01c90bb015a428c05d853327f600fc09280ee803305e40729443001a22b4120840327660c24446400da51600347d2817912a6039402f80190612222c01bc27921ae100a00cc0bd001e039402f801902f2154408f830908060c1c01b81a703e20b9a01bc0bd001e039402e806100be1b446a083fd0a2a1bac299826b101a1f1407a400d8006039402f8dfb066a0a540068019006e013c06380ef1f4a005c05e84c902ae025c31f8965017a03bc14a800d0032039406384c9001e3e940bc895300ba018429c93b31042258444b8551023e18a49c98645024b11646a086e5056a41b2072c0e50005048671d8e9b024e3c4a05ecb65021202f4001410982da05ac0bc88290bae22d40e4825b0481041e36881a6820b18fc0ec40f580e609dc0ef8329057615948a640958676066404a8ae2813b118c0998072812b067419d407183b20dfc0da4067896e284c0c04011887601ca001c2530022000c0388067028206640bd8343013a279404a837d03da0ae44f0409d8022019c0a093bf0175025603380030022067ca2a89ee811709e49da840280e300444fa80bb13ea06cc001801100e2022c1b0852f221a15c44fa86d5013a0254507810b026e1544473851f0aae15dc186817c813b1e9c297910d13ea154436a809d0dce08ac22e831722760fd402b409d8a5e15c436a810480e3000ca2a82ad0f4e14bc886857104a613c41e0856b13ea06cc36a801100e2027407a81059e5605fc0bc816b027222ca07ac09d09561b5430586e701ea0e0416b86410d4621ac3cf949d03d903d609b83610f3a0d540d0909d005102767a981b08117066445740718022000ca2a93bf04da06847d240038006515412c801104aa05e408b82f880a7104c23b80b3013a1cda008c05316b20b340298b5904b208d418c825309e20f0400785e7109e21b4425879f103e213465481b3024a03d4083810509a214842b38575002209fc1b1863f0116097c37e837f0c7a0f5c35984e109061204050846f025601c2045c0030da209cc5ac825902ce0f1445e870526e6460c04583030c660b2c0ba921302120b3c2bd824a81eb2d6416684f10782000c5ac8259195206cc368800f0ace00442f380d9109642fc5d286b10e2e03d417082e5083e092a07ac2590782003c2f3884f10da159c06c840d03661d84034817505c214cc8ba860b0c361a8c169824a80a7014ca2a8253046a03d409f8159146a0df445b838b022e06cc1a18121143d056689e8a3502b21d9c0d9415987160d0c89e837d116e0564449880b11d20fca0acc8b723c104fe07c805380a603d60cf8ca90365014e156823502ce094c1308b5922420f041cb8ca9036604fc28e84d102b20d0c401889b0fce0494a3585f700a615ac4688803113a21b444c879f0df615e41b181d50c7e44b41f493610e320ca43b486b30fc62054123846f01ea)) (q (ReplayFast.packedGroup 6 0xa0a1c14300050226044800280f301e40014087810e000a0bec4c50005037e06f800281c7038c001407f80fe000a0bdc2df000501de03b80028197032c00140dd81ba000a00dc01b000505de0d6832c818f031c6b740238b02008a00ec01d207903662b180d882eb1d040c54173886a1062039c46700e505be22f807282cf1184039415988a201ca0abc45300e5050e261807281130224039413f8c2601ca09cc61700e504de227807280f301e40394135885a01ca099c53300e504be3888490825733ec96a8d06825300b409782c7041e4b5474b40938126364a092c39f077a083c318410b80e6434c00140e98c3601ca062c143018a348c0ff8ee0818b07cc149406380c607a2042c085000502f60df8278817703a40014091848208fc0724025812206440e8802481730b0c132827b04c6378a052c0c9050a2b740cc8204812741fc21d9072811b366c21d907880fb01f475981ff1db501f610581f51e6d019603e808d00ca3eda046c07d00ca0a1c7e7407d9bde389413e8e0c8023388c67b8e2b08c60042037c8e30c5e1bca027c4c100e5010e1018092804337046cf89751b65006e0bc88330036031405e80a50037006c892816702fe15cc5b2800f02f2138c859816f032614242888513004204a402185390146013c08580b10f2e08dc7bd831323a21b9c03e845f0b2e0d9a027c0210252010c05190b30a2614240bc830f04521bca021c021025205e402781ab00860a2c162404f804204a416f806f02ce05fc0bc8833009e074c05d406f82ce2d9488d801b2166144c0378735004204a428885091f9205e427188330dce071403e80e708be48e203ec0e30171013e0bc90b30a2600840948833051a06bc28488b301321bcc0bc811b0036008409482df224a013c165816703260f147e4817f0ae62d94007860b26ea0c4c177807d01c6049404680cd068a077c0c2812b04ed023604681d6824b04cc0928341019904ce1a180cc824b29dc53c8a73097a223a03ec02102520b7c037801b224a013c41981e50596059c0c983c507123f240bf85730ac22d9400780e7095601f4092808d026629e44478a7282670d0409981cd1522223c54e41339b963ab44878f3a811b02340ec41258a421624424884f0fca21b40cf86a3024a077c0c2812b8fee08b2092c3450642073431f819680fb01f4092821d03020aa413b865b028504961a18125111e2e841288194824b2e1c60681cd032901f657181d7111e2ae2037c0210252006c0b381932166144c284872f04ce377c09292690162095c37a40218036059c0c990b30a22142427184a90e5e198c3308021024a01bc6de80b1035e01f2092c01b02f206ac02182c50e3a0a2a037c1670036064c27190b30a2212a439790ba8043006c27190b30a2212a4010800c803701bc00d80a5818a05e441980a5017702ec05840a582f220cc456406f803603140bc88330179006e0b38b65034e003c0bc911b09c620cc0b781eb25fe049402180a50a7201bc00d412582ce446c0f592ff02de2d940d38179001e138c41981248253059c5b2934500190496085811b0149042e29c838c81ef03dc1bd838118d104260f7800c81ef078c1bf81a880e302541bf838100e203d60aa819b035101c604a838100e103b6142815e81d705b41bc40e187b606240a9401f803e034a063ccf5050e361a049c093059204a205ec1ab116502ee45985af0b7a191a056c17310a64f52049c54101da04a2033c0e10005016e03984c7000500fe2328072804b06447e04023891a05da00cc01904f100360128179001a00f405e82950aa2044c08b803f00aa23049d788b30126100c02e80c7018a0c3c4a9805b1f6614cc01c90ef0e6619ac0d080230061016e0068179007a044c01f88c10806047c02a834d022e4ebc06f80930a66016c28786e508bd016e0068179022e00f401f8055012614cc14a81131182090420185e5061e18ec9d788b3018a031c02e80b5004a02f4379860b034e4e2404a805b00ce066c0ce808d837608bc079817080cf0abc046877300ce00c44478c0c811b08740cc8ad680b702f40bc8117001a00f401f93af052a015445980c502262304120863b018e02d4012805b16922c5c157877280b705e408b800d007a00fc9d7829500aa22cc06280bd023e032404a8113018e009402d808d026603cc110408d85aa067c3fb8a6480b72f04018c031030100fe0bc8117017a00fc05d800d02f200f405680eb022e02f4271805b01ea0c3c046803881eb04240b685570a9e154488d813480b700340bc803d052a02b425f8059007e154405e81a70da212cc375805b0cde05e408b80bd05ce03be06d92f715e1036e0ce92f880b70a542a88179001a00f405680bd034e1b4425986e9097e01e402d810901d6446c2718309038e45fc26484e9095102b607584ab02f2045c08f8025001a00f488d80bd09c600ac0468039034e1b443798505250214cc00b8059099212a4330872f1f4a02b433780f4815b225c1ba82ff0481023622e80ad01261324899805b09521dd413c403f82f2045c006803d052a059c2dd818f02161afc284851301d61174379802b8d860c3c0454025817a003a006c00d01ca0a540bc802500050056089811b018e000a006c00d01ca02f414a81790226045c08d80c70175003600a80e5017a0a540bc800d023e) (q (ReplayFast.packedGroup 6 0x182c46d80211c9e367c720804106b2391a020c2a50f2e3912010c9550eee1de488380ff0ebe008201ec67d1e02348c7268dc5006a085419940238a72490c14680030c16008c766802d1d9600f4689843b02860394017c53924860a34017403d8a720a34011924300063b340168ecb197606bc047800d010a01dc03f801b097e446c2718b650abe00de20780a4804714e414681090a72008c14680031be200b46f792430a7206e43d8876b0fe237ac6f483e507060d2c18c93a9003207ca011c60b0a720a34921802304720032017c00d0466006c15140238a72490c14680190b9a14e496a8539051a000c0118e6101be3ee2011c0030a720a343168241004600cc2e6802f1cd6175497087ab0f62026400487930ed6088c1c183db1cc6056c9718e5e805f00cc29c9243051a06bc06f80a91fb6175497087ab000a00243c9805500163a7c01e802901fa3e7c3538037048d008e7e680df1cc9000e30584ab0cf61a543488249000614e4146862d248609047db8fd31fa237bc76585cd00664b5488e8e650f6207d43b5838307b612ec0b78fc280071a5412486870006073c7e740038492000c14580230d0e00bc7128eff0b9a010406e89071d163d5c04d81f701a9010634384ab0c1606c46c3402f800605ec14580230d0e00bc6e1804119f20434024804d25463752020c0030516008c255804101ba3d342718573103605cc0738266805f000c01780470b9a4b52023c17900060a2c34886871e2200bc01184ab035e011402389071d6e01d41158469070e21e203ac0b500023bdc27b82bd01c1011e001828b0d0e182c690843d07e21e0c3bd9477042e407a017c0030516008c34384ab0c1600bc72580dd03ea348421e817903f2011440d818904cd00be01985cd000605ec14580230d0e447497087b5000a201408684bb008e3414483802f1ca9011e34380dd250e00bc69b40238cf61a1c255860b1c6e01d42e692d525c23a6400280dd021a06aa001c6870cf6092400181ed0cea1d2c83a805b0699000e124867b0d0e000c3a58bff20e9000e02386870002254c12484ab0c1618cc05181830046000c71282811dfe089c06381b1887a034a001c0a30956000c04485730361011e12486950d0e12ac1d18fcf0cea09e42f580470c9e02ec363808884931a543438249049611ec6fa424b8c161034255843701a6092c04480a284970924305840d095610dc069867b0d0e11ec125828b1c6e370c4838dd503ee06e43da8805005d092e23d82490d2a1a1c6fa42498a720a34255843700c105be39793b304564a5c180816e8483178c323423f8ae207e211ac5e3277249a4067422d8ca611ac0674213859600320f5c30d01d502e60b681ea80c30184006408f81120032009c0b9011e490c0094125824a084a115c72f034d05be176816e845303a409ac135007d02b617e80ac81d703ac056405d80ba02b207bc35101ed088e1a893b0806f0d4401b407186a201c20eec35103b9084e1a8828880870d4402140f981f202b2108c3510d1d083e14c80ac84170d4415f420387a602b20ffc351104107ee1bb80ac83f3483c05641f586a24a3a0f9c351244d07c6a3080ac83db0d4435e41eb853602b20f4d2ff015907861a8877083bf1b5c05641d1a33a02b20e1cd51015906ee1a890d6836b0d4433641a58e0a02b20d0c35104b905b60b680ac82b70da4056415986a2068209dc3510275055e2c0934c826f0b8c15385fe825b10ec67d412b8c8204b207dc47d03861ba407d4129837640ba092c3a5071e05c2090c24f0159047e2b3935705d5036e12680ac817f10c406584a280b745a4056404b86fa02fa016c1d100b600b40bc81c517fe13c48e893930b4e16a43c7827902f607a40f3801705fa0972016d28b03a205645ff800f02ae04dc092811f02f207140ea806702f6006c0a182e709e247442e382670242422c06d876302561ecc094802d21e6001402580b31b6104de0e8815902f2071409b815b034d036e0ea817b0036036c0da8dc31c963adc16081a481b7036ca43411f823e05e20eac233001907465ff8179008a246405881d306aa483c12e85a903a1074e2b9817283a305e402286c6839f2ffc13c41b59c663c2c96a8e94818306d406086950d06412a0e6c4bf039d06f601c81bd034d041e37981070071072622184f5088d071e1e180ac823f047c9c941c1806a1d7a0ddcd6d087640aa0dac0c1207e19f482141a981d20f9a098c131035106ae6cc86871b290186044806083274ef40564057826a015c039406d80da02b20b3c57105da163a088d3ff015903d6180814302cd02b607a80ac821715c408540ad832602b408881aa836715ac8b241b1808205ca0d5d28b035606c40d58abb28aa2af454884d5113a20ac9ec81ad156906c65ac8a5e835702b40da40f581ea13c400d928b0ae214bc0d6858f03562adc0cc8b2c8357016c00d928b25ea05e40aac10301ad044600d819b02a903d600d815509e2084c94581b501ea06ac111857128aa14bc2c782a102220bcc02d40f581ea06b62b8852f02fa163a07ad28b036a006c07a41ab8336064a0d4c1350a2902b6945801b0159067e180816e8327006c0d4928b0159064601e80770051063e09980e91e55063618084a6831706fc1a7808a831304cc1808072830b01cc9ba816681cf0c04251400381ce) (ReplayFast.packedGroup 6 0x24dc27e80dd23a203d200ac1410e3e12ec0d681a7000a066c04a863f002a14e46cd814b204d00560a080950c7e12ec38f81a7000a00540038d9b02f601ac173401584e212ec38f81a7000a4ecc00a81410e3e05ec14882e703020cbc03586591b3900560bc801501c901260278166808f09e404593b30bb251fa022c539025501060718b6502f200340b58169032100f681383e5000100de0cd928b040d00d601a801b25162f1201ad28b0036284c58b40338c7e0892017c1430311009606d81cc804701140b940218e42081a00fc0790269007604f92e08027050c06740118f4e003a005c5e10c8d001e00680070179002625492b2800f14e401240058012002c8418643000a420c71880dd1d26001c145890d1e11001e8418e31000e02c2005c0091c6214e4005828d052203747cb8f091d26027c01980b30f061dfc86f91030baa194484390850bc249a2005c00d0a7200240bd80048013006c07180df052a00340bc81ef0112021403f8077020612fc5b2817f03a615cc004800b0022103c076401181b20292005c069040a1e04207883522a6000c7e98e8f003a11bc8de8f9280130414159819b0c7e078a002ce31000a09e4841800797fe11fc839400599d20a5400d80051d26015403084e3001a446c0bc8595010a01fc05389190abe00dc83940059c62004c0028f0928e200cc3fe40059c62026c7ee801317fe490c2f290731f2e07043bf910312f249a484240038a72000c01186930cfa001c2e68209000a049c005802f001238c471d802d1c5206e43d587ad220e1f5c4ba80111bb2388485b87d10c06071c0a1947d025900260178005000e008c29c9243051a002400f802d0041007e0018539051a490c0118007000a00bc00c80090b9a08240938e2f0ec61eac3d691070fae25d4008801e804314e41469243003200bc00385cd0046082400281270c5a008401a81b90f561eb488387d712ea00440248dce806b08247138dd10d1a1d8a010c539051a490c00c802f0016001c2e680230412001409387d10e5e008470c8e2700220c143b14021841200840dc402f8a72001c2e6802304120014093867d0d26000c70a8e0f1c2e00b470681b90f56441c3c389751b9a42dc3e884890e5e382c1558274801714e400385cd0046082400281270cfa1a4c001802f001638547078e17005a38340dc87ab0f5a441c3c387d712ea373402390b71c1612241558081071e0b6a017c53924860a3400c400b8a72001c2e680230412490c00583e3036e1ec49d487f106960c640f9400b8a72001c2e680230412001409386931c1214e41469243000a008c00382090b9a000c30592d5036e1eac3d887ad220e1fc43eb89750012004400f80471b9e180c005947d06320fa41a58dfe803f374c70d872f0fa100461ec9126801714e41469243036a005c11c92a2801314e42e692d50a7208242e681b70f621fc433e860b001a0fa4703834b06324ecca3f40058046001c10485cd0cfa14e43168009005a004406f80051d1a36bc74083e9037203543d880990ed606841c14005802214e414680090046001c104800d00fe01dc06f802d0b9a490c0d7801f01b600a4078802f1b4a39ec47a80d500321eac0028e830f26002c71e80fd25c639b2017c2090b9a14e418d8539130100861f486e2803f004429c80090046001c10480df0b9a1a4c0178021003e36c2017c0090022037c01180070412173429c801f1b49008629c828d001a01fc044808501be14e401681b70f5a1f5c010862d035e007c65883e905b606d40f086470156099c234893702fa09a46d3872b074a157c20780c8804314e46d4801f81aa02640da40118a720a34305800d0a72490c1468238801318b43058009005e008c003867d0a720a3405d801111ea1ec43b586930c5a000c3058021013a024c6c781f50c8e11a4377801e804318b412040118c5a000c3058241002100260118007041214e4921862d051a000c0d78241006a01dc044807f0012230401e8e0f1c4600840dc403d81e2008c00382090b9a14e4921828d0006182c47a80d50f5600143c98021018240dc00c81f5208a002c75280fd25c63fb2010c7b10ed614e41f481bb0705002610485cd0a7218ec6d58e8911ea035400c87b10132001400480a11d224454014800b1c7e20d407e86b90d4e39ba003c021000e022401ac539051a0032003c0032486001c01180210c1e1a4c784867d1e0e0104759862d04823bf429c8dbf006a3b9c1f4803d054a3bcc024c4690c8d0106316824124863bf429c8dbf006a0a3477380590fa2433439783191de63b6c1ec834b0fde1fec07f83830ebe07fc72440078c1e18b40108241004619f429c9243051a037c0038f011dda39346e283e9003207043c190f30f761f6c4ba82db1d720aac77c853b0625001e0038040808f1e5c397817d034d01069218539051a182c118800c807b0b6c3ec87d70f7603fc4b39290800f008429c828d001a01fc03b808501be18b412080230d26490c0d790b70fa205f40bb8007081e13f405240079e06391c39780071de10086011867d0a72490c146860b004200f4016889501ca49e40ea403d8042490c31680031a3a10ec1208efc804318b43058021005f09040694021804614e4921828d0c1600b40a1802f007a42dc910802119fa346c6768d11006a26343af40218d26)))) (q (q (ReplayFast.packedGroup 6 0x5c4103814701e6134428c85e702c60ba401388490a8a050c116401380320b2c2b2801b05a218fc9ab81ef0046001437e84bd002a14840a880271096213c329879f10da1c6435186b10c163cac09d819b0292054c6a080f30ab2004a010c01b02ca003c00c82cb09e208140f1863f03024a2c01481d7043a05e41b084e30206008409981430602039c06e8184804301ac73b40198022003400280150032068c37e80210232069c25e84f1043614641eb85e714661ac4425837f010600e485f81030fbe03a2010c015003201340108019801a0014a2a80310302078c31f8049037e0014a2a80310302078c31f8049001a1b4402981330a520064102840f0036011c13c808b08060c4c325820b123217642ad832b00064162029c019248e022a024c0f703b900c600d928b28aa00c401bc0050a72190c0388000806300dc002803103360492018c0310da20014024814f04221292024c0370336003427881bf0316081c023801902062f4c0c74037897a00340a6814702a2212c85f84f1037e062c0af80470032040c3ef818e8063001409d8565001a066c0ec817106ca02f414a93a9037e006404585a9027a15ea011c63f026614dc08f400b8da24e22002c005001a0014005802303a200be0df8046800b008c0bd800b034a00c49e580eb05de064c1c4800528aa0604165802f043a074408082a904ee4a2c0eb834506421fa43e082190266050c11a804e80630b2c005800528aa078c31f81d10202003c01882a904ee4a2c0eb8345006e12ec30782190d461f0c43940378016515400281d100620604165802f043a050c01b92c703ca017c0c64037800a002ca2a8181059600bc10e803102860744080801b02ca0eac15481e30c7e003c7b08f510e5e138c067403182f6008e0118178805f0014005945503c618fc007802e80470014005945503c618fc0078023043a0604167802f8052006c0b24029816e1dca011c1130236040c002800b28aa078c31f85390002074408084f1040a0604167802904de0a0400d8165075600bc207802320b63e440328eff046e1dbc7fc8f57063a4062017c53902660c040a1818524fe02240ab80a3076100a629c8df50bf600bc0514021802a06b4010823c8017001400a823f0231001600281d103f200a40189133112e4ecc29c8037051a002a01bd47f0019002e01480050b02083c3688179020600c489986470bc6002c90881170236044c2a4854b01f200dc9d9853900f605ec071806703ce01bc01240378a72161400780a517a604cc069806100ae037414681cc806300a40bc81030a72001436881a50b021614007816d0c4e048431581c30abe045c02e817b05a2029401882e717a603cc009c01305d1002e0d28539001604840f5400582f200a4081863b0b0a003c25e801503f2069c2b980052726086c2f38bd3109e04cc02a886d0c1603a410986a2805300dc02481330b0a003c25e8179020603642068029009f138c0a180f501ce03740304029809e00dc2c2800f097a179c42590bf0a3205e408191cb01b2207c4248825003615942ba80290c7e00041c1870d100243cc029848508da08840cd928b045d00a60a6819727b207f2012c16d223607a40bc84e306c2044c0128028809f006c00a804f056e4a2c0e5404f806e12f42c2800f02f2040c06c840d0bce212c85f851923961ac4427886d0036012402782d10236044c02c800d011204cc114809080b31b443218001009204cc25e82cb025d013e36881f90a92151c0bc8133010e043c09881150352028c048404d89e2086a024c0370aca16140078b610652212a01bc05b006e006c027402f81d20224017402182f20554085401580360044024801500d24a2c0a3804d035a08bc2938020809b4a2c039801b002a01a438f801103ae01640d3800500c60132039c015097612f408581d680d3005494581d880931c7c02484bb003608fc00781a7000a2d8c031c00f002a07640b881d7028e428443d84d4809301240858059010e2d8a02cc01503b2075c3d1822e8093050c38f8049034e003c00a80590312001425e808703ad0166074813f0c1615fc099871f001e069c02c84bd19ce018c00280f51b2601345ff807d03b50166007801503ae06040f182af0cb21bec34d886910ba1bdc392835d02c900fe039802d007d015636c803e802b006c00a80118e7e004200ac0550216015400a8141012a016411087a302c9016631f871f034e01642558075000a01a203ac19b043901a637d856d0c7e04cc23681750e76182c40e888709021c6420686b10dda00fa02cc71f034e066c10e84b10cae420c84293b3252d015600a871f0976016402a81a72566301202ac01500aa05340fe88811056227441d823e80ab148c2b686fb00aa05e4091810300d201d4278824280eb15e423688810a7e209c27d881302c22d92034c6fb0652035c44c86f70475016600a814100d20a0c02c809680d301a402a807709e201d203bc6fb0c7e148c25d840f065206cc40c884b11321ac4a0b81c924b61fe410e860b043e14bc7954075848608043d1820500b30104886405584421e8c32b816505e61c840af4015802a1c7c0d6814d034e059425e8521243e212c002804d0652013e278815e809b04cc0a180f5046a450a00ac71f002a0124180819b0266050c13884e302f2018425080bf01ce) (ReplayFast.packedGroup 5 0x2493484ab2766006c3a780c3001e182c00a800d059605ec14880e3111e102406881110286079c68b8af116e600a45cd4015800a003c305863f00060004004926909564ecc3a7801b01860034165817b0522038c44786a301a2044443881e71a1a345c0a8819d2516295a006c00d000a18fc00180010012191c3168403018606fa009c08702ba00fa007c00f000a18fc00180010012191c31680c30c5600b40998107003e05e42de8361116600ac25f8067015d003e0028179020618fc00180010012191c31585bd24d212ac3a7801b2566141c00784fd25160292007c0cb273d002600284ab0c7e000c000874f003617842ec81bd020e04cc29480a526ce141a001c0050006069c1be80c300123e9400681c7005d002600280c306fa000c0d3928b03f215cc0bc817b0012004c25d84bd096204cc0078015019a013c5cd81d100a100560e291d10bba041a007c4bb02664a2c0fc857302f24e4c027800e8027001400480c306fa4a2c0fc857302f2006c31f83e5014a380c80d9393051a0a4480b8f771db6104400e4009800a030c0bd82cb06fa000c0d3874f251607e42b9801b0c7e12ac071801527660a34148819300da002411586bb0c16176400986a30812031443881431a1a02942f3801703322a6c32d8ad6802f2c5c32d8b48802b001425580c305960df400181a70e9e4a2c0fc857302da006c31f80090c161b9c35181df10d6005439785f903f604e419480a4802b001431f82cb09561d3c061817b0012182c35188711a1a21ac00181a706fa074497286e700ce00b494581f90ae6006c2b683e5014a40647028ccf19a6408c73a8195204a179c23b82c10e1a204c0c38b16801300141be80c300ce009400b8003034e0744071817b09c60054083806f0a0a04cc9638008802b0014061817b02f20c3c071837d0006069c3a7928b03f21524368829706c203ec009c005003603ba007c005096212f400d800795ae06645a44003800600141be86d1001e07c2001c00506fa006c0618003000e4ecc9d48647040618a405c4007800a1d3c31f803c80070014001874f0c7e24dc9589095000a4ac436a837d000e177c2ed80ac800f0014061874f000e18fc846867b210600b4071808d02661bd2001c0050e9e0df400d80c30c7e05141b9906927664ea40b681fb1c42171c2ec85e520ca3bec00192e1013e3e3a007c0050e9e18fc281803c800b001400a801b001e4a2ca2a81ad021605240e5823d02460d6c08e400fa516003c00c8005002609dc0f1804502f5004e007801b003200dc0bd82ea801f003c010928b09e2006425e85650aea006c165800505a218fc37e93570026)) (q (ReplayFast.packedGroup 4 0x1e0cc800480070014001804b000d00367db8cc7199646d46f54003a7660004001862728aa199a001c001000617842f1933d000a0004945801b0e9e18fc11f817902160df408185070019000e000801b0c8e16f431480030012153c11f804328aa002a006ca9903322c52005c0050186000411f837d0216006c5fb8159005a0104094400996ca0002001c60b0012001c0028003111d002600280010036030c148800728aa05647d24007847e0002001c2cb01150006002874f018618fc001800100120034003860b0bb244cc934861f0c5a18ac005800f1f72223c3518f81052209144358ee70f9200ec019400f897a12c414e8c228017001431f80030002001c899862b0c5a1764934800d0012006c00584bd09620a745a4819925162b5a005ccd719b23ee416e8d5c800f001400680090c7e000c00093b30e9e030c0078007208e3ee4146800b013a51647c08d5d1e8a08ac158902c801700140018009000e40fc31f8001018600347dc82911dce17341468f811c1e027c3a79047034e10342f18033001620241c483f3041a0352003c005001218fc00180010036030c25d84bd096204cc0038235169206640098ad6800f001425d8133096212f40048003003602740cf8087000d003e01a8004801b001416a80348013001431f80030002) (q (ReplayFast.packedGroup 3 0x4a2c00a84bb000e00140d6800f0672196c05b9455105604dc3938012800711b4211865b091e20aca2a889d0006469c11f40158036042c000d28b00020252009c00115cd003e0008ad8801b000454e400587320012005c001169500260008b1880072d54000c0050016000c16a80010ada003c11f800906fa44b437e8161001a221a007c005001e002c00182d50002030c0168fb906fa08fa007c00f0001002e00094550002042c002800305aa1d3c31f84bb00160bd432c936c8017001425d80c302f6000c16a80010016223c11f400b800a000c000801b0c16183c57a892b0ae20e6400540038002000c007c4bb0215) (ReplayFast.packedGroup 1 0x4a2c000801b001a001c0044001803600040028003035a002a001c0050022005425d8002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32372 : (runProg 6 (evenMask 217) (s32372,get4 s32372 0) p32372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h56 h70 h78 h87 h90 h92 h94 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u102 := (R u38 Z1943 38)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R (R Z7735 u92 92) u94 94),(R u1 Z3 1)⟩,⟨Z998,(R (R Z4797 u8 8) u126 126),Z998,Z998⟩,⟨Z1678,(R Z5527 u87 87),Z1678,Z1678⟩,⟨(R u113 Z2613 113),(R (R Z6994 u70 70) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z3861,Z7837,Z180⟩,⟨Z1112,Z4956,Z1112,Z1112⟩,⟨(R u38 Z1964 38),Z5774,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u56 Z2849 56),(R Z7142 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z455,Z4192,Z455,Z455⟩,⟨(R u90 Z1284 90),Z5215,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2224 43),(R Z6739 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3143 109),Z7471,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4548 u126 126),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1534,Z5358,Z1534,Z1534⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6860,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3373,(R Z7599 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3674,(R Z7762 u92 92),(R u65 Z29 65)⟩,⟨Z1021,(R (R (R Z4824 u8 8) u87 87) u126 126),Z1021,Z1021⟩,⟨Z1784,(R Z5566 u87 87),Z1784,Z1784⟩,⟨(R u49 Z2688 49),(R Z7015 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1151,Z4991,Z1151,Z1151⟩,⟨Z2043,(R Z5855 u126 126),Z2043,Z2043⟩,⟨(R u56 Z2865 56),(R (R Z7248 u92 92) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z512,Z4256,Z512,Z512⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨(R u43 Z2249 43),Z6789,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3232,(R Z7503 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z830,Z4604,Z830,Z830⟩,⟨Z1584,(R Z5410 u126 126),Z1584,Z1584⟩,⟨(R u49 Z2499 49),(R Z6887 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,Z7640,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7783 u94 94),(R u65 Z65 65)⟩,⟨Z1051,(R (R Z4866 u8 8) u126 126),Z1051,Z1051⟩,⟨Z1859,Z5667,Z1859,Z1859⟩,⟨(R u56 Z2749 56),Z7068,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4004 u8 8),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1167,Z5014,Z1167,Z1167⟩,⟨Z2080,Z6334,Z2080,Z2080⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7414 u94 94),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨Z565,(R Z4362 u126 126),Z565,Z565⟩,⟨Z1418,Z5278,Z1418,Z1418⟩,⟨(R u45 Z2309 45),(R Z6808 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u56 Z3266 56),(R Z7530 u92 92),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4732 u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1610,(R Z5452 u126 126),Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R Z6941 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,(R Z7659 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,Z7804,(R u65 Z127 65)⟩,⟨Z1096,Z4927,Z1096,Z1096⟩,⟨Z1885,Z5716,Z1885,Z1885⟩,⟨Z2827,(R Z7109 u94 94),Z2827,Z2827⟩⟩,⟨⟨Z389,Z4056,Z389,Z389⟩,⟨Z1241,Z5046,Z1241,Z1241⟩,⟨Z2175,(R Z6597 u94 94),Z2175,Z2175⟩,⟨(R u124 Z3079 124),(R Z7450 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z618,(R Z4404 u87 87),Z618,Z618⟩,⟨Z1477,Z5320,Z1477,Z1477⟩,⟨Z2329,(R Z6841 u92 92),Z2329,Z2329⟩,⟨Z3319,Z7563,Z3319,Z3319⟩⟩,⟨⟨Z971,(R (R Z4770 u8 8) u87 87),Z971,Z971⟩,⟨(R u16 Z1633 16),Z5480,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2553 113),(R Z6963 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3557,Z7679,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R Z7739 u92 92) u94 94),(R u1 Z12 1)⟩,⟨Z1002,(R Z4802 u8 8),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5535 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R (R Z7000 u70 70) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z186,Z3874,Z7843,Z186⟩,⟨Z1117,Z4961,Z1117,Z1117⟩,⟨Z1996,Z5782,Z1996,Z1996⟩,⟨(R u56 Z2853 56),Z7152,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4206,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),Z5221,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2230 107),Z6751,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),Z7478,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z732 16),Z4555,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1572,Z5372,Z1572,Z1572⟩,⟨Z2456,Z6866,Z2456,Z2456⟩,⟨Z3384,(R Z7604 u94 94),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7768 u92 92),(R u65 Z34 65)⟩,⟨Z1028,(R Z4844 u8 8),Z1028,Z1028⟩,⟨(R u107 Z1815 107),(R (R Z5575 u87 87) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),(R Z7021 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3974 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z2048,Z6005,Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R Z7264 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4308 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1386,Z5259,Z1386,Z1386⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6794,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3237,Z7508,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1588,(R Z5420 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z6894 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7646 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7787 u94 94),Z88⟩,⟨Z1067,(R Z4884 u8 8),Z1067,Z1067⟩,⟨Z1866,(R Z5678 u126 126),Z1866,Z1866⟩,⟨(R (R Z2782 u120 120) u126 126),Z7076,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z331,(R Z4010 u8 8),Z331,Z331⟩,⟨Z1174,Z5020,Z1174,Z1174⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z6458 u94 94),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u43 Z3016 43),(R Z7425 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z579,(R Z4374 u87 87),Z579,Z579⟩,⟨(R Z1434 u26 26),Z5293,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2314 109),Z6818,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u56 Z3273 56),(R Z7535 u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z932,(R (R Z4737 u8 8) u87 87),Z932,Z932⟩,⟨(R Z1619 u87 87),(R Z5462 u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2524 49),(R Z6947 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,Z7664,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7814,Z141⟩,⟨Z1100,Z4932,Z1100,Z1100⟩,⟨Z1889,(R Z5745 u126 126),Z1889,Z1889⟩,⟨(R (R Z2836 u87 87) u120 120),Z7115,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4068 u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5193,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2195,Z6672,Z2195,Z2195⟩,⟨(R u124 Z3090 124),(R Z7456 u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4472,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1503,Z5326,Z1503,Z1503⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6845 u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3323,Z7570,Z3323,Z3323⟩⟩,⟨⟨(R Z985 u87 87),(R Z4775 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u16 Z1639 16),Z5493,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2557 113),(R (R Z6972 u70 70) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3577,(R (R Z7688 u92 92) u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7744 u92 92),(R u65 Z21 65)⟩,⟨Z1006,(R Z4808 u8 8),Z1006,Z1006⟩,⟨(R u38 Z1748 38),(R Z5541 u87 87),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R Z2652 u60 60),(R (R Z7004 u70 70) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z190,Z3878,Z7848,Z190⟩,⟨Z1134,(R Z4968 u87 87),Z1134,Z1134⟩,⟨Z2018,(R Z5809 u126 126),Z2018,Z2018⟩,⟨(R u56 Z2857 56),Z7161,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u90 Z488 90),Z4220,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5226 u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2239 107),Z6779,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3171,Z7485,Z3171,Z3171⟩⟩,⟨⟨(R Z773 u80 80),Z4568,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1576,Z5377,Z1576,Z1576⟩,⟨(R Z2484 u80 80),Z6872,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3412,Z7614,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7772 u94 94),(R u1 Z40 1)⟩,⟨(R Z1037 u92 92),(R Z4850 u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1828 107),(R (R Z5586 u87 87) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2719 113),(R Z7026 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u38 Z257 38),(R Z3983 u8 8),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1159,Z5002,Z1159,Z1159⟩,⟨(R u56 (R u38 Z2052 38) 56),(R Z6032 u70 70),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z2946,Z7403,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),(R Z4316 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1400,(R Z5266 u126 126),Z1400,Z1400⟩,⟨(R u107 Z2275 107),Z6798,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3252,(R (R Z7522 u92 92) u94 94),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1592,(R Z5426 u87 87),Z1592,Z1592⟩,⟨(R u113 Z2511 113),(R Z6900 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R Z7650 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7792 u94 94),(R u1 Z100 1)⟩,⟨Z1078,(R (R Z4896 u8 8) u126 126),Z1078,Z1078⟩,⟨Z1875,(R Z5700 u126 126),Z1875,Z1875⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7085 u92 92),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z344,(R Z4029 u8 8),Z344,Z344⟩,⟨Z1206,(R Z5027 u126 126),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7430,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z589,(R Z4384 u87 87),Z589,Z589⟩,⟨Z1466,(R Z5305 u126 126),Z1466,Z1466⟩,⟨(R u109 Z2321 109),Z6823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3280,Z7542,Z3280,Z3280⟩⟩,⟨⟨Z945,(R Z4742 u8 8),Z945,Z945⟩,⟨(R Z1623 u87 87),Z5467,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2529 49),(R Z6952 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z7670,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3831,Z7820,(R Z166 u8 8)⟩,⟨Z1104,Z4940,Z1104,Z1104⟩,⟨(R u109 Z1930 109),Z5755,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2841 56),Z7125,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,⟨Z1266,Z5203,Z1266,Z1266⟩,⟨Z2204,(R (R Z6721 u70 70) u92 92),Z2204,Z2204⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7461,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4494,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1513 u94 94),(R Z5333 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6850 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3331,Z7584,Z3331,Z3331⟩⟩,⟨⟨Z990,(R (R Z4782 u8 8) u126 126),Z990,Z990⟩,⟨(R u16 Z1644 16),(R Z5501 u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2579 49),(R Z6976 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3585,(R Z7701 u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R Z7750 u92 92),(R u65 Z25 65)⟩,⟨Z1014,(R (R Z4815 u8 8) u87 87),Z1014,Z1014⟩,⟨(R Z1779 u102 102),(R (R Z5549 u87 87) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u124 Z2669 124),(R Z7009 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z194,Z3882,Z7852,Z194⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4973 u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2026,Z5842,Z2026,Z2026⟩,⟨(R u56 Z2861 56),Z7167,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4246 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1360,(R (R Z5233 u87 87) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z6785,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3179,Z7498,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z783 16),(R Z4584 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1580,Z5389,Z1580,Z1580⟩,⟨(R u49 Z2491 49),Z6878,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3418,Z7627,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z7777 u94 94),(R u1 Z44 1)⟩,⟨(R Z1041 u92 92),(R Z4859 u8 8),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1850,Z5662,Z1850,Z1850⟩,⟨Z2731,(R Z7033 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u8 8),(R Z3992 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1163,Z5007,Z1163,Z1163⟩,⟨(R u38 Z2060 38),(R Z6088 u70 70),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R (R Z2970 u26 26) u60 60),Z7408,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4346,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1409 u92 92),Z5271,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),Z6803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3261,(R Z7526 u92 92),Z3261,Z3261⟩⟩,⟨⟨Z906,(R Z4704 u126 126),Z906,Z906⟩,⟨Z1602,Z5444,Z1602,Z1602⟩,⟨(R u113 Z2515 113),(R (R Z6936 u70 70) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7654 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7798,(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),Z4922,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1880,Z5710,Z1880,Z1880⟩,⟨(R u56 Z2796 56),Z7094,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4043 u8 8) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1219 56),(R Z5040 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6580 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7446 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4400 u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1472,Z5315,Z1472,Z1472⟩,⟨(R u109 Z2325 109),Z6828,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,Z7551,Z3300,Z3300⟩⟩,⟨⟨Z959,(R (R Z4749 u8 8) u126 126),Z959,Z959⟩,⟨Z1627,Z5474,Z1627,Z1627⟩,⟨(R u113 Z2549 113),(R Z6958 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,Z7675,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z174,Z3845,Z7829,Z174⟩,⟨Z1108,(R Z4950 u126 126),Z1108,Z1108⟩,⟨(R u38 Z1955 38),Z5768,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2845 56),(R Z7137 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u26 26),Z5210,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2214 43),(R Z6727 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,Z7465,Z3105,Z3105⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z4516,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1517 u94 94),Z5353,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6855 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3352,(R Z7593 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z994,(R Z4789 u8 8),Z994,Z994⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z5522 u87 87),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2602 113),(R Z6981 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3598,Z7714,Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,(R (R Z7736 u92 92) u94 94),(R u1 Z4 1)⟩,⟨Z999,(R Z4798 u8 8),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5530 u87 87) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6995 u70 70) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z183,Z3866,Z7839,Z183⟩,⟨Z1113,Z4957,Z1113,Z1113⟩,⟨(R u38 Z1966 38),(R Z5777 u126 126),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u56 Z2850 56),(R Z7143 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨(R u90 Z1287 90),Z5216,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2225 43),Z6742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3145 109),Z7473,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z4552,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5361 u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6862,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3375,(R Z7600 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7763 u92 92),(R u65 Z30 65)⟩,⟨Z1022,(R (R Z4825 u8 8) u87 87),Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R Z5567 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),(R Z7016 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3895 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1152,Z4992,Z1152,Z1152⟩,⟨Z2044,Z5856,Z2044,Z2044⟩,⟨(R u56 Z2866 56),(R Z7253 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4258 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1382,(R Z5256 u126 126),Z1382,Z1382⟩,⟨(R u43 Z2251 43),Z6790,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3234,Z7505,Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4616 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,Z5411,Z1585,Z1585⟩,⟨(R u49 Z2502 49),(R Z6889 u70 70),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3462,(R (R Z7643 u92 92) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7784 u94 94),(R u65 Z69 65)⟩,⟨Z1063,(R Z4867 u8 8),Z1063,Z1063⟩,⟨Z1860,(R Z5670 u126 126),Z1860,Z1860⟩,⟨(R u56 (R u38 Z2750 38) 56),(R Z7073 u94 94),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z326,(R Z4007 u8 8),Z326,Z326⟩,⟨Z1168,Z5015,Z1168,Z1168⟩,⟨Z2082,Z6336,Z2082,Z2082⟩,⟨(R u124 (R u90 Z2987 90) 124),Z7417,(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4364 u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1419,Z5280,Z1419,Z1419⟩,⟨(R u45 Z2311 45),(R Z6809 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3267,(R Z7531 u94 94),Z3267,Z3267⟩⟩,⟨⟨(R u90 Z924 90),(R Z4734 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1611,Z5453,Z1611,Z1611⟩,⟨(R u113 Z2520 113),(R Z6942 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3515,Z7660,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,Z7809,(R u65 Z128 65)⟩,⟨Z1097,Z4928,Z1097,Z1097⟩,⟨Z1886,Z5720,Z1886,Z1886⟩,⟨Z2830,Z7110,Z2830,Z2830⟩⟩,⟨⟨Z398,Z4062,Z398,Z398⟩,⟨Z1244,(R Z5049 u126 126),Z1244,Z1244⟩,⟨Z2176,(R Z6598 u94 94),Z2176,Z2176⟩,⟨(R u124 Z3080 124),(R Z7452 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4416 u87 87) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1483,Z5321,Z1483,Z1483⟩,⟨(R u45 Z2330 45),(R Z6842 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,Z7565,Z3320,Z3320⟩⟩,⟨⟨Z982,(R Z4772 u8 8),Z982,Z982⟩,⟨Z1636,Z5488,Z1636,Z1636⟩,⟨(R u113 Z2554 113),(R Z6965 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3560,Z7682,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7740 u92 92) u94 94),(R u1 Z18 1)⟩,⟨Z1003,(R Z4803 u8 8),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5536 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R (R Z7001 u70 70) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z187,Z3875,Z7844,Z187⟩,⟨Z1122,(R Z4964 u126 126),Z1122,Z1122⟩,⟨Z2006,(R Z5788 u126 126),Z2006,Z2006⟩,⟨(R u56 Z2854 56),Z7154,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4208,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(R Z5223 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2235 107),(R Z6755 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3153 u126 126),Z7479,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z750,Z4556,Z750,Z750⟩,⟨Z1573,Z5373,Z1573,Z1573⟩,⟨Z2475,Z6869,Z2475,Z2475⟩,⟨Z3385,Z7608,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7769 u94 94),(R u1 Z36 1)⟩,⟨Z1031,(R (R Z4847 u8 8) u126 126),Z1031,Z1031⟩,⟨(R u107 Z1818 107),(R Z5576 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),(R Z7022 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3975 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1156,Z4997,Z1156,Z1156⟩,⟨Z2049,Z6006,Z2049,Z2049⟩,⟨(R u113 Z2934 113),Z7399,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4310,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1397,Z5261,Z1397,Z1397⟩,⟨(R u107 Z2272 107),Z6795,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3239,Z7509,Z3239,Z3239⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1589,(R Z5421 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2508 113),(R Z6895 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7647 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R Z7788 u94 94),(R u1 Z89 1)⟩,⟨Z1068,(R Z4889 u8 8),Z1068,Z1068⟩,⟨Z1869,Z5688,Z1869,Z1869⟩,⟨(R (R Z2783 u102 102) u120 120),Z7078,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z333,(R Z4011 u8 8),Z333,Z333⟩,⟨Z1201,Z5022,Z1201,Z1201⟩,⟨(R Z2097 u102 102),(R Z6459 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u43 Z3018 43),Z7427,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4376 u87 87),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z5296 u126 126),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 Z2315 109),(R Z6819 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3274,(R Z7536 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z936,(R Z4739 u8 8),Z936,Z936⟩,⟨(R Z1620 u87 87),Z5463,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2525 49),(R (R Z6949 u70 70) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3524,Z7666,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z7815,Z161⟩,⟨Z1101,(R Z4935 u126 126),Z1101,Z1101⟩,⟨Z1890,Z5746,Z1890,Z1890⟩,⟨(R (R Z2837 u87 87) u120 120),Z7116,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4074,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5194 u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2201,Z6697,Z2201,Z2201⟩,⟨(R u124 Z3095 124),(R Z7457 u94 94),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4474,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1506,(R Z5328 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2335 45),(R Z6847 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3324,Z7572,Z3324,Z3324⟩⟩,⟨⟨Z986,(R Z4777 u8 8),Z986,Z986⟩,⟨(R u16 Z1641 16),Z5494,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2558 113),(R (R Z6973 u70 70) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3579,(R Z7693 u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7745 u92 92),(R u65 Z22 65)⟩,⟨Z1007,(R (R Z4811 u8 8) u126 126),Z1007,Z1007⟩,⟨(R u38 Z1749 38),(R Z5542 u87 87),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u124 Z2662 124),(R (R Z7005 u70 70) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z191,Z3879,Z7849,Z191⟩,⟨(R (R Z1142 u70 70) u94 94),(R Z4969 u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2020,Z5810,Z2020,Z2020⟩,⟨(R u56 Z2858 56),Z7162,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4228,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5228 u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2240 107),Z6781,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3173,Z7487,Z3173,Z3173⟩⟩,⟨⟨(R Z774 u80 80),Z4570,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1577,(R Z5380 u126 126),Z1577,Z1577⟩,⟨(R Z2485 u80 80),Z6873,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3413,Z7617,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7773 u94 94),(R u1 Z41 1)⟩,⟨Z1038,(R Z4853 u8 8),Z1038,Z1038⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u113 Z2720 113),(R Z7027 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z3984 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1160,Z5003,Z1160,Z1160⟩,⟨Z2054,(R Z6044 u70 70),Z2054,Z2054⟩,⟨Z2952,Z7405,Z2952,Z2952⟩⟩,⟨⟨(R u107 Z548 107),Z4326,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1403,Z5267,Z1403,Z1403⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6800,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3255,(R Z7523 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z883,(R Z4688 u126 126),Z883,Z883⟩,⟨Z1593,(R (R Z5429 u87 87) u126 126),Z1593,Z1593⟩,⟨(R u113 Z2512 113),(R Z6932 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R Z7651 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7793 u94 94),(R u1 Z104 1)⟩,⟨Z1088,(R Z4897 u8 8),Z1088,Z1088⟩,⟨Z1876,Z5701,Z1876,Z1876⟩,⟨Z2787,(R Z7086 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),(R Z4030 u8 8),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1208 56),Z5028,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6555 u92 92),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7433,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z593,(R Z4388 u87 87),Z593,Z593⟩,⟨Z1467,Z5306,Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u56 Z3284 56),Z7543,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z953,(R Z4744 u8 8),Z953,Z953⟩,⟨(R Z1624 u87 87),Z5468,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2530 49),(R Z6953 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,Z7672,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3832,Z7822,(R Z167 u8 8)⟩,⟨Z1105,Z4941,Z1105,Z1105⟩,⟨(R u109 Z1931 109),Z5756,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2842 56),(R (R Z7128 u92 92) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1267,(R Z5206 u126 126),Z1267,Z1267⟩,⟨Z2206,(R (R Z6722 u70 70) u94 94),Z2206,Z2206⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7462,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4496,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1514 u94 94),(R Z5335 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6851 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3337,Z7585,Z3337,Z3337⟩⟩,⟨⟨Z991,(R Z4783 u8 8),Z991,Z991⟩,⟨Z1647,Z5502,Z1647,Z1647⟩,⟨(R u49 Z2588 49),(R Z6977 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R Z7704 u94 94),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R Z7755 u92 92),(R u65 Z26 65)⟩,⟨Z1016,(R (R Z4816 u8 8) u87 87),Z1016,Z1016⟩,⟨(R Z1780 u102 102),(R Z5550 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2674 124),(R Z7010 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4974 u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2029,(R Z5845 u126 126),Z2029,Z2029⟩,⟨(R u56 Z2862 56),Z7171,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4248 u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1361,(R Z5234 u87 87),Z1361,Z1361⟩,⟨(R u43 Z2244 43),Z6786,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3181,Z7500,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z784 16),Z4588,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1581,Z5398,Z1581,Z1581⟩,⟨(R u49 Z2492 49),Z6880,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z7629,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7778 u94 94),(R u1 Z45 1)⟩,⟨Z1042,(R Z4861 u8 8),Z1042,Z1042⟩,⟨Z1853,Z5663,Z1853,Z1853⟩,⟨Z2734,(R Z7035 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z3995 u8 8) u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1164,(R Z5010 u126 126),Z1164,Z1164⟩,⟨(R u56 (R u38 Z2061 38) 56),Z6304,(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z2971 u26 26),Z7410,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),Z4348,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1410 u92 92),Z5272,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2303 45),Z6804,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3262,(R Z7527 u92 92),Z3262,Z3262⟩⟩,⟨⟨(R Z907 u26 26),Z4705,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1604,Z5447,Z1604,Z1604⟩,⟨(R u113 Z2516 113),(R (R Z6937 u70 70) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,(R Z7655 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,Z7799,(R u65 Z118 65)⟩,⟨Z1093,(R Z4923 u87 87),Z1093,Z1093⟩,⟨Z1881,Z5711,Z1881,Z1881⟩,⟨(R u56 Z2797 56),(R Z7098 u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4044 u8 8) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1222 u8 8),Z5041,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6586 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7447 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4401 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1473,Z5316,Z1473,Z1473⟩,⟨(R u109 Z2326 109),Z6833,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3309 124),Z7560,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z960,(R Z4750 u8 8),Z960,Z960⟩,⟨(R u16 Z1628 16),Z5475,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2550 113),(R Z6959 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3550,Z7676,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z177,Z3847,Z7833,Z177⟩,⟨Z1109,(R Z4952 u87 87),Z1109,Z1109⟩,⟨(R u38 Z1956 38),Z5769,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2846 56),(R Z7138 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1279 u26 26),Z5211,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2217 43),(R Z6730 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3108 45),Z7467,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4520,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1521,Z5354,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6856,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3353,(R Z7594 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z995,(R Z4790 u8 8),Z995,Z995⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5523 u87 87),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2603 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3599,Z7719,Z3599,Z3599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7737 u92 92) u94 94),(R u1 Z8 1)⟩,⟨Z1000,(R (R Z4799 u8 8) u87 87),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5531 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z6997 u70 70) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z184,Z3868,Z7841,Z184⟩,⟨Z1114,Z4959,Z1114,Z1114⟩,⟨(R u38 Z1967 38),Z5778,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u56 Z2851 56),(R Z7144 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z463,Z4196,Z463,Z463⟩,⟨(R u90 Z1290 90),Z5217,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2228 107),Z6744,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),Z7475,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z724,Z4553,Z724,Z724⟩,⟨(R Z1541 u26 26),Z5362,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,⟨Z3378,(R Z7601 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7764 u92 92),(R u65 Z31 65)⟩,⟨Z1025,(R Z4839 u8 8),Z1025,Z1025⟩,⟨(R u43 Z1804 43),(R (R Z5570 u87 87) u126 126),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2705,(R Z7018 u70 70),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z213 1),(R Z3918 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1153,Z4993,Z1153,Z1153⟩,⟨Z2046,(R Z5862 u126 126),Z2046,Z2046⟩,⟨Z2893,(R Z7259 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z522 43),(R Z4260 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1383,Z5257,Z1383,Z1383⟩,⟨(R u107 Z2269 107),Z6792,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3235,Z7506,Z3235,Z3235⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4618,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1586,(R Z5417 u126 126),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R (R Z6892 u70 70) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R Z7644 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7785 u94 94),(R u65 Z70 65)⟩,⟨Z1064,(R Z4871 u8 8),Z1064,Z1064⟩,⟨Z1862,Z5671,Z1862,Z1862⟩,⟨(R u38 Z2754 38),Z7074,(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z328,(R Z4008 u8 8),Z328,Z328⟩,⟨Z1170,Z5016,Z1170,Z1170⟩,⟨Z2084,(R Z6454 u92 92),Z2084,Z2084⟩,⟨(R u124 (R u90 Z2988 90) 124),Z7419,(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4366,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1421,(R Z5283 u126 126),Z1421,Z1421⟩,⟨(R u45 Z2312 45),Z6811,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3268,(R Z7533 u94 94),Z3268,Z3268⟩⟩,⟨⟨(R u90 Z926 90),(R Z4735 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1614,Z5455,Z1614,Z1614⟩,⟨(R u113 Z2521 113),(R Z6943 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,Z7662,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3801,Z7811,(R u65 Z130 65)⟩,⟨Z1098,Z4930,Z1098,Z1098⟩,⟨Z1887,(R Z5723 u126 126),Z1887,Z1887⟩,⟨(R Z2834 u120 120),Z7111,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4064,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5050,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2177,(R Z6600 u94 94),Z2177,Z2177⟩,⟨(R u124 Z3083 124),(R Z7454 u94 94),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4418 u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1490,Z5322,Z1490,Z1490⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6843 u92 92),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3321,(R Z7568 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z983 u87 87),(R Z4773 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u16 Z1637 16),Z5489,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2555 113),(R Z6967 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,Z7684,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7741 u92 92),(R u65 Z19 65)⟩,⟨Z1004,(R Z4804 u8 8),Z1004,Z1004⟩,⟨Z1731,(R Z5537 u87 87),Z1731,Z1731⟩,⟨(R u56 Z2634 56),(R (R Z7002 u70 70) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z188,Z3876,Z7845,Z188⟩,⟨Z1125,Z4965,Z1125,Z1125⟩,⟨Z2009,Z5797,Z2009,Z2009⟩,⟨(R u56 Z2855 56),Z7155,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4212,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1343 90),(R Z5224 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2236 107),Z6758,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3165,Z7482,Z3165,Z3165⟩⟩,⟨⟨Z767,Z4564,Z767,Z767⟩,⟨Z1574,Z5375,Z1574,Z1574⟩,⟨Z2478,Z6870,Z2478,Z2478⟩,⟨Z3388,Z7609,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z7770 u94 94),(R u1 Z38 1)⟩,⟨Z1034,(R Z4848 u8 8),Z1034,Z1034⟩,⟨(R u107 Z1819 107),(R (R Z5579 u87 87) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),(R Z7023 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3976 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1157,(R Z5000 u126 126),Z1157,Z1157⟩,⟨(R u38 Z2050 38),Z6007,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u113 Z2937 113),(R Z7401 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4312,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1398,Z5262,Z1398,Z1398⟩,⟨(R u107 Z2273 107),(R Z6796 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3244,Z7511,Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4668 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1590,(R Z5424 u87 87),Z1590,Z1590⟩,⟨(R u113 Z2509 113),(R Z6897 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7648 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7790 u94 94),(R u1 Z91 1)⟩,⟨Z1076,(R (R Z4892 u8 8) u126 126),Z1076,Z1076⟩,⟨Z1870,Z5693,Z1870,Z1870⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7079,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z335,(R Z4012 u8 8),Z335,Z335⟩,⟨Z1202,Z5023,Z1202,Z1202⟩,⟨(R (R Z2099 u102 102) u120 120),Z6478,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u43 Z3019 43),Z7428,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u16 Z583 16),(R Z4378 u87 87),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5298,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u109 Z2316 109),(R Z6820 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u56 Z3278 56),(R Z7538 u94 94),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z941,(R Z4740 u8 8),Z941,Z941⟩,⟨Z1621,Z5464,Z1621,Z1621⟩,⟨(R u49 Z2526 49),(R (R Z6950 u70 70) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3531,Z7667,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3829,Z7816,(R Z162 u8 8)⟩,⟨Z1102,Z4936,Z1102,Z1102⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z5752 u126 126),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7119 u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4076,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1253 u120 120),Z5196,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2202,(R Z6716 u70 70),Z2202,Z2202⟩,⟨(R u124 Z3099 124),(R Z7458 u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4476,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1507,(R Z5329 u87 87),Z1507,Z1507⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z6848 u94 94),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3325,Z7574,Z3325,Z3325⟩⟩,⟨⟨(R Z988 u87 87),(R Z4778 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u16 Z1642 16),(R Z5497 u126 126),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2575,(R Z6974 u70 70),Z2575,Z2575⟩,⟨Z3581,(R Z7699 u94 94),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7746 u92 92),(R u65 Z23 65)⟩,⟨Z1008,(R Z4812 u8 8),Z1008,Z1008⟩,⟨Z1755,(R Z5544 u87 87),Z1755,Z1755⟩,⟨(R u124 Z2663 124),(R (R Z7006 u70 70) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z192,Z3880,Z7850,Z192⟩,⟨(R Z1143 u94 94),(R Z4970 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2021,(R Z5816 u126 126),Z2021,Z2021⟩,⟨(R u56 Z2859 56),Z7163,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u78 Z496 78),Z4232,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5229 u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2241 107),(R Z6783 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3174,Z7489,Z3174,Z3174⟩⟩,⟨⟨(R Z775 u80 80),Z4572,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1578,Z5381,Z1578,Z1578⟩,⟨(R Z2486 u80 80),Z6875,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3415,Z7619,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7775 u94 94),(R u1 Z42 1)⟩,⟨(R Z1039 u92 92),(R Z4854 u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1837,Z5657,Z1837,Z1837⟩,⟨(R u113 Z2725 113),(R Z7030 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,(R Z3986 u8 8),Z300,Z300⟩,⟨Z1161,Z5005,Z1161,Z1161⟩,⟨(R u56 Z2055 56),(R (R Z6068 u70 70) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2963,Z7406,Z2963,Z2963⟩⟩,⟨⟨(R u107 Z551 107),Z4328,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1407 u92 92),Z5268,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),Z6801,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3258,(R Z7524 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R Z904 u26 26),Z4692,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1599,(R Z5430 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2513 113),(R Z6933 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z7652 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R Z7795 u94 94),(R u65 Z115 65)⟩,⟨(R Z1089 u87 87),(R (R Z4903 u8 8) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,(R Z5707 u126 126),Z1877,Z1877⟩,⟨(R u56 Z2789 56),Z7091,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4031 u8 8),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1210 56),Z5036,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7435 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4396 u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1468,(R Z5312 u126 126),Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z6825,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),Z7545,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z957,(R Z4745 u8 8),Z957,Z957⟩,⟨Z1625,(R Z5471 u126 126),Z1625,Z1625⟩,⟨(R u49 Z2531 49),(R Z6955 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,Z7673,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z172,Z3842,Z7827,Z172⟩,⟨Z1106,Z4942,Z1106,Z1106⟩,⟨(R u38 Z1944 38),(R Z5759 u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u56 Z2843 56),(R Z7133 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u1 Z423 1),Z4088,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1275 u26 26),Z5207,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2212 43),(R Z6724 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7463,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4508 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1515 u94 94),(R (R Z5338 u87 87) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6852 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3339,(R (R Z7588 u92 92) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z992,(R Z4784 u8 8),Z992,Z992⟩,⟨Z1660,(R Z5508 u126 126),Z1660,Z1660⟩,⟨(R u49 Z2590 49),(R Z6978 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3594,Z7708,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7758 u92 92),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z4820 u8 8) u87 87),Z1018,Z1018⟩,⟨Z1781,(R Z5554 u87 87),Z1781,Z1781⟩,⟨(R Z2677 u120 120),(R Z7012 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z199 1),Z3884,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1149,(R (R Z4977 u87 87) u126 126),Z1149,Z1149⟩,⟨Z2032,Z5846,Z2032,Z2032⟩,⟨(R u56 Z2863 56),(R Z7217 u92 92),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4252,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨(R u43 Z2246 43),Z6787,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3182,Z7501,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z787 16),Z4600,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1582,Z5402,Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z6882,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3434,(R Z7634 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R Z7781 u94 94),(R u65 Z63 65)⟩,⟨Z1044,(R Z4862 u8 8),Z1044,Z1044⟩,⟨Z1856,Z5665,Z1856,Z1856⟩,⟨(R u56 Z2745 56),(R Z7044 u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3996 u8 8) u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1165,Z5011,Z1165,Z1165⟩,⟨(R u56 (R u38 Z2063 38) 56),(R Z6314 u94 94),(R u56 (R u38 Z2063 38) 56),(R u56 (R u38 Z2063 38) 56)⟩,⟨(R (R Z2972 u26 26) u60 60),Z7411,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u107 Z558 107),Z4350,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1411 u92 92),(R Z5275 u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),Z6805,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R Z7528 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z908 u26 26),Z4707,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1605,Z5448,Z1605,Z1605⟩,⟨(R u113 Z2517 113),(R Z6939 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R Z7656 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,Z7800,(R u65 Z125 65)⟩,⟨(R Z1094 u87 87),Z4925,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1882,Z5712,Z1882,Z1882⟩,⟨Z2803,Z7104,Z2803,Z2803⟩⟩,⟨⟨Z385,(R Z4047 u8 8),Z385,Z385⟩,⟨Z1238,Z5042,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6588 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7448 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4402 u87 87),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1474,Z5317,Z1474,Z1474⟩,⟨(R u109 Z2327 109),(R (R Z6839 u92 92) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7561,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z962,(R Z4768 u8 8),Z962,Z962⟩,⟨Z1630,Z5476,Z1630,Z1630⟩,⟨(R u113 Z2551 113),(R (R Z6961 u70 70) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3553,Z7677,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z178,Z3848,Z7834,Z178⟩,⟨Z1110,Z4954,Z1110,Z1110⟩,⟨(R u38 Z1959 38),(R Z5772 u126 126),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u56 Z2847 56),(R Z7140 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1281 90),Z5212,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2222 43),Z6733,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3115 45),Z7468,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4528,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1523,Z5356,Z1523,Z1523⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6857,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3357,(R Z7596 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z996,(R Z4792 u8 8),Z996,Z996⟩,⟨(R (R Z1676 u80 80) u92 92),(R Z5525 u87 87),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2604 113),(R (R (R Z6992 u70 70) u92 92) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3601,(R (R Z7733 u92 92) u94 94),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7738 u92 92) u94 94),(R u1 Z9 1)⟩,⟨Z1001,(R Z4801 u8 8),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5532 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6998 u70 70) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z3873,Z7842,Z185⟩,⟨Z1115,Z4960,Z1115,Z1115⟩,⟨(R u38 Z1969 38),(R Z5781 u126 126),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u56 Z2852 56),Z7149,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z474,(R Z4200 u87 87),Z474,Z474⟩,⟨Z1306,(R Z5220 u126 126),Z1306,Z1306⟩,⟨(R u107 Z2229 107),Z6747,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),Z7476,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z726 16),Z4554,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5368,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u16 Z2455 16),Z6865,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3382,(R Z7602 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7765 u92 92),(R u65 Z32 65)⟩,⟨Z1027,(R Z4843 u8 8),Z1027,Z1027⟩,⟨Z1807,(R Z5572 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2708 113),(R Z7020 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3919 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1154,Z4995,Z1154,Z1154⟩,⟨Z2047,(R Z5868 u126 126),Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7261 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z528 43),Z4296,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨(R u107 Z2270 107),Z6793,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3236,Z7507,Z3236,Z3236⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4620,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1587,(R Z5419 u87 87),Z1587,Z1587⟩,⟨(R u113 Z2506 113),(R Z6893 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R Z7645 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7786 u94 94),(R u65 Z71 65)⟩,⟨Z1065,(R Z4875 u8 8),Z1065,Z1065⟩,⟨Z1863,Z5675,Z1863,Z1863⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7075,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z330,(R Z4009 u8 8),Z330,Z330⟩,⟨Z1173,(R Z5019 u126 126),Z1173,Z1173⟩,⟨Z2093,(R Z6457 u94 94),Z2093,Z2093⟩,⟨Z2999,(R Z7424 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z577 16),Z4368,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1430,Z5284,Z1430,Z1430⟩,⟨(R u109 Z2313 109),Z6812,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u56 Z3272 56),(R Z7534 u94 94),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4736 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1617,Z5459,Z1617,Z1617⟩,⟨Z2522,(R Z6945 u70 70),Z2522,Z2522⟩,⟨Z3519,Z7663,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z7812,Z139⟩,⟨Z1099,Z4931,Z1099,Z1099⟩,⟨Z1888,Z5738,Z1888,Z1888⟩,⟨(R (R Z2835 u87 87) u120 120),Z7114,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4066 u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5056 u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2178,Z6670,Z2178,Z2178⟩,⟨(R u124 Z3089 124),(R Z7455 u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4420 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1492,(R Z5325 u126 126),Z1492,Z1492⟩,⟨(R u45 Z2332 45),(R Z6844 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3322,(R Z7569 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u87 87),(R Z4774 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1638,(R Z5492 u126 126),Z1638,Z1638⟩,⟨(R u113 Z2556 113),(R Z6970 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,Z7686,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7743 u92 92),(R u65 Z20 65)⟩,⟨Z1005,(R Z4806 u8 8),Z1005,Z1005⟩,⟨(R u38 Z1742 38),(R (R Z5540 u87 87) u126 126),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u56 Z2647 56),(R (R Z7003 u70 70) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z189,Z3877,Z7846,Z189⟩,⟨Z1128,(R Z4967 u87 87),Z1128,Z1128⟩,⟨Z2017,Z5802,Z2017,Z2017⟩,⟨(R u56 Z2856 56),Z7157,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z486 78),Z4216,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1353 90),(R Z5225 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2238 107),Z6760,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3169,Z7483,Z3169,Z3169⟩⟩,⟨⟨(R Z772 u80 80),Z4566,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1575,Z5376,Z1575,Z1575⟩,⟨(R Z2483 u80 80),Z6871,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3405,Z7611,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R Z7771 u94 94),(R u1 Z39 1)⟩,⟨(R Z1036 u92 92),(R Z4849 u8 8),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1827 107),(R Z5580 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2718 113),(R Z7025 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3982 u8 8),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1158,Z5001,Z1158,Z1158⟩,⟨(R u38 Z2051 38),Z6008,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2942,(R Z7402 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z545 107),(R Z4314 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1399,Z5263,Z1399,Z1399⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6797 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3246,Z7519,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4672,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,(R Z5425 u87 87),Z1591,Z1591⟩,⟨(R u113 Z2510 113),(R Z6898 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R Z7649 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7791 u94 94),(R u1 Z92 1)⟩,⟨Z1077,(R Z4893 u8 8),Z1077,Z1077⟩,⟨Z1874,(R Z5696 u126 126),Z1874,Z1874⟩,⟨(R (R Z2785 u102 102) u126 126),Z7081,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z341,(R Z4023 u8 8),Z341,Z341⟩,⟨(R u56 Z1205 56),Z5024,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z6553 u92 92),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7429,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4380 u87 87),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5302,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u109 Z2317 109),Z6822,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3279 56),Z7541,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z944,(R Z4741 u8 8),Z944,Z944⟩,⟨(R Z1622 u87 87),Z5466,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2527 49),(R Z6951 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,Z7669,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3830,Z7819,(R Z164 u8 8)⟩,⟨Z1103,Z4937,Z1103,Z1103⟩,⟨(R u45 (R u38 Z1898 38) 45),Z5754,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R Z2839 u87 87),Z7122,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4080,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1254,Z5198,Z1254,Z1254⟩,⟨Z2203,(R Z6719 u70 70),Z2203,Z2203⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7460 u94 94),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u109 Z657 109),Z4488,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1510,(R Z5330 u87 87),Z1510,Z1510⟩,⟨(R u109 Z2356 109),(R Z6849 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,Z7577,Z3326,Z3326⟩⟩,⟨⟨Z989,(R Z4779 u8 8),Z989,Z989⟩,⟨Z1643,Z5498,Z1643,Z1643⟩,⟨(R u49 Z2576 49),(R Z6975 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3582,(R Z7700 u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R Z7748 u92 92),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4814 u8 8) u87 87),Z1009,Z1009⟩,⟨(R Z1778 u102 102),(R Z5546 u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u124 Z2668 124),(R (R Z7008 u70 70) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z193,Z3881,Z7851,Z193⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4972 u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2025,Z5838,Z2025,Z2025⟩,⟨(R u56 Z2860 56),Z7166,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4236,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z5230 u87 87),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨Z2242,(R Z6784 u94 94),Z2242,Z2242⟩,⟨Z3176,(R Z7492 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z776,(R Z4582 u126 126),Z776,Z776⟩,⟨Z1579,Z5385,Z1579,Z1579⟩,⟨(R u49 Z2490 49),Z6877,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,Z7622,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R Z7776 u94 94),(R u1 Z43 1)⟩,⟨(R Z1040 u92 92),(R Z4858 u8 8),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1849,Z5658,Z1849,Z1849⟩,⟨(R u113 Z2726 113),(R Z7031 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z320,(R Z3988 u8 8),Z320,Z320⟩,⟨Z1162,Z5006,Z1162,Z1162⟩,⟨(R u56 Z2057 56),(R Z6086 u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2968 u26 26) u60 60),Z7407,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4330,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1408 u92 92),Z5270,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6802,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3260,(R Z7525 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R Z905 u26 26),(R Z4702 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1601,Z5443,Z1601,Z1601⟩,⟨(R u113 Z2514 113),(R Z6934 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,(R Z7653 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7797,(R u65 Z116 65)⟩,⟨(R Z1090 u87 87),Z4921,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1879,Z5708,Z1879,Z1879⟩,⟨(R u56 Z2795 56),Z7092,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4032 u8 8),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1216 56),Z5037,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6578 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3037 107),(R (R Z7444 u92 92) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4398 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1471,(R Z5313 u87 87),Z1471,Z1471⟩,⟨(R u109 Z2324 109),Z6827,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3297 124),Z7548,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z958,(R Z4746 u8 8),Z958,Z958⟩,⟨Z1626,Z5472,Z1626,Z1626⟩,⟨(R u49 Z2532 49),(R Z6956 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,Z7674,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z173,Z3843,Z7828,Z173⟩,⟨Z1107,Z4947,Z1107,Z1107⟩,⟨(R u38 Z1950 38),Z5760,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u56 Z2844 56),(R Z7134 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z429,Z4096,Z429,Z429⟩,⟨(R Z1276 u26 26),(R Z5208 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2213 43),(R Z6725 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7464,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4512,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1516 u94 94),(R Z5339 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6853 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3351,(R Z7591 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z993,(R Z4787 u8 8),Z993,Z993⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5521 u87 87),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2591 49),(R Z6979 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3596,Z7709,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7759 u92 92),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z4821 u8 8) u87 87),Z1019,Z1019⟩,⟨(R Z1782 u102 102),(R Z5558 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2681,(R Z7013 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R Z4978 u87 87),Z1150,Z1150⟩,⟨Z2041,(R Z5852 u126 126),Z2041,Z2041⟩,⟨(R u56 Z2864 56),Z7232,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4254,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1365,Z5248,Z1365,Z1365⟩,⟨(R u43 Z2247 43),Z6788,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,(R Z7502 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z796 16),Z4602,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1583,Z5403,Z1583,Z1583⟩,⟨(R u49 Z2496 49),(R Z6886 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3439,Z7637,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R Z7782 u94 94),(R u65 Z64 65)⟩,⟨Z1050,(R Z4863 u8 8),Z1050,Z1050⟩,⟨Z1858,Z5666,Z1858,Z1858⟩,⟨(R u56 (R u38 Z2748 38) 56),Z7047,(R u56 (R u38 Z2748 38) 56),(R u56 (R u38 Z2748 38) 56)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4003 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1166,Z5012,Z1166,Z1166⟩,⟨(R u56 Z2066 56),(R Z6316 u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u124 Z2975 124),(R Z7413 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z559,Z4352,Z559,Z559⟩,⟨Z1412,Z5276,Z1412,Z1412⟩,⟨(R u45 Z2307 45),Z6806,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3264,(R Z7529 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z920 90),Z4708,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1608,Z5449,Z1608,Z1608⟩,⟨(R u113 Z2518 113),(R Z6940 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7657 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,Z7803,(R u65 Z126 65)⟩,⟨Z1095,Z4926,Z1095,Z1095⟩,⟨Z1884,(R Z5715 u126 126),Z1884,Z1884⟩,⟨Z2807,Z7107,Z2807,Z2807⟩⟩,⟨⟨Z386,(R Z4048 u8 8),Z386,Z386⟩,⟨Z1239,(R Z5045 u126 126),Z1239,Z1239⟩,⟨Z2155,(R Z6592 u94 94),Z2155,Z2155⟩,⟨(R u107 Z3045 107),(R Z7449 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4403 u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1475,Z5318,Z1475,Z1475⟩,⟨(R u109 Z2328 109),(R Z6840 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7562,Z3318,Z3318⟩⟩,⟨⟨Z970,(R Z4769 u8 8),Z970,Z970⟩,⟨(R u16 Z1631 16),(R Z5479 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2552 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3555,Z7678,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z179,Z3854,Z7836,Z179⟩,⟨Z1111,Z4955,Z1111,Z1111⟩,⟨(R u38 Z1962 38),Z5773,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u56 Z2848 56),(R Z7141 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4120,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1283 90),Z5213,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2223 43),(R Z6738 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3121 45),Z7470,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z4536,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1528,Z5357,Z1528,Z1528⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6858,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3372,(R Z7597 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z997,(R Z4794 u8 8),Z997,Z997⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5526 u87 87),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2605 113),(R (R Z6993 u70 70) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3602,(R (R Z7734 u92 92) u94 94),Z3602,Z3602⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32372 ok32372)
