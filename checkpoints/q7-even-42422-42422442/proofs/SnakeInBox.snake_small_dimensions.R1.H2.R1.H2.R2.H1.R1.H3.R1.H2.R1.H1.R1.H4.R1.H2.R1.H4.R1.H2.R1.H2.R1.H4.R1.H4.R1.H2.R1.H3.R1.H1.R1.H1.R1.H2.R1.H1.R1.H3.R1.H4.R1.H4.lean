import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s32962 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457297) (lf 90117) (lf 90117)) (node (lf 8191210140627843072142) (lf 864791194952532022) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 1144008871808172060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 7600959383852160712768) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432583) (lf 3293509) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402149) (lf 7379382255796850196496) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751766673) (lf 7822284257551779889168) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 8265042157312772997160) (lf 5436448841) (lf 5436448841)) (node (lf 131407344877774) (lf 6493992585651732906004) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268876933) (lf 105564055535644) (lf 10268876933) (lf 10268876933)) (node (lf 12550824107) (lf 7600878297068635340824) (lf 12550824107) (lf 12550824107)) (node (lf 2023623) (lf 138551887888456) (lf 2023623) (lf 2023623)) (node (lf 9372081034555501134010) (lf 9002776810074652622884) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1335435) (lf 3522845) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 1008906378532012060) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 7822347338732888768584) (lf 843877) (lf 843877))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10994736873683535806474) (lf 1134986279256293392) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 7527109338470707314718) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 6493920523659648335884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898505) (lf 107212047613968) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308986035) (lf 774702701744455704) (lf 16308986035) (lf 16308986035)) (node (lf 123709085556937) (lf 116559775957036) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 1071946882005975076) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 878307491057238046) (lf 12282159251) (lf 12282159251)) (node (lf 2072769) (lf 7822284261949826400280) (lf 2072769) (lf 2072769)) (node (lf 14564368585) (lf 7084387493895012302902) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902398014) (lf 8707664936990316838954) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 9463472261) (lf 9463472261)) (node (lf 15369314469) (lf 1144019869408149568) (lf 15369314469) (lf 15369314469)) (node (lf 57729796874249) (lf 927851479636181020) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 1004417075240370184) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 7379472327789397770256) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 9371873817837565493278) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 7010528436916257636364) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 774702701744513048) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307680295) (lf 7526983234382605828120) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8265042159511796252716) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 855780696961564720) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134356) (lf 11543273516) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11732696719620923899934) (lf 9371900836136794882072) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1810643) (lf 9298059833138968330294) (lf 1810643) (lf 1810643)) (node (lf 17047716032) (lf 8707746012778725933118) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 1008922877850550356) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 7084306415907579953182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 1071984262045827155) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3457393) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185293) (lf 7600878292670588829712) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 7527091329569755938856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1044923084010487822) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252833928) (lf 900803493190197272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 450585) (lf 7379472332187444281368) (lf 450585) (lf 450585)) (node (lf 680007) (lf 109963645616186) (lf 680007) (lf 680007)) (node (lf 8523849851) (lf 1098986071956291652) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164980977407000588) (lf 12886237248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592305) (lf 11274616860) (lf 4362592305) (lf 4362592305)) (node (lf 8389369941) (lf 9298023806540972556346) (lf 8389369941) (lf 8389369941)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3227925) (lf 548875) (lf 548875)) (node (lf 123705863954585) (lf 900819985864613942) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 13422362652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 9371846814931498893376) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111943) (lf 3424585) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318121808009) (lf 8264825971336519286800) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 138549069316126) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 7674638242969750470664) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955783) (lf 3473789) (lf 113810124955783) (lf 113810124955783)) (node (lf 105564995911824) (lf 7822320286348798918672) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436448785) (lf 9298077839840896450600) (lf 5436448785) (lf 5436448785)) (node (lf 7449976913) (lf 8707655917696434176020) (lf 7449976913) (lf 7449976913))) (node (node (lf 954846693886673028) (lf 112163272884252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845856939) (lf 9371765728147973521432) (lf 16845856939) (lf 16845856939)) (node (lf 1777753) (lf 138552156323916) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756252) (lf 8707655926492527198244) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1008913531397734458) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 900822184887795740) (lf 15503794375) (lf 15503794375)) (node (lf 942183) (lf 9372081006510169096264) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 129204227498123) (lf 6862900443329807499280) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323533) (lf 9371783745845017919518) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108407095464) (lf 792721504743063564) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 82209907429028706310520840) (lf 819734301515366416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 2007219) (lf 864774695634042904) (lf 2007219) (lf 2007219)) (node (lf 1008921229322191048) (lf 6863008545114027376684) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 1044926383753330726) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 13087604776) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 7600959361861928157208) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 7822257256844736544822) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 8560090987698906873904) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 10000375941) (lf 10000375941)) (node (lf 10846928731713944436742) (lf 1008916280780783688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485877768) (lf 954875276826345500) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 122606553661476) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559947) (lf 3408225) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 7084324435803647606824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 8707655913298387664908) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773261) (lf 10201096216) (lf 97317584773261) (lf 97317584773261)) (node (lf 135801968418983) (lf 9371657641756916432920) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 9371873825534146887724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 1062946279820984368) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 837764099630121004) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 756691601501437980) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 9298077847537477845046) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3244351) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 1144030866671910996) (lf 2751782921) (lf 2751782921)) (node (lf 8560262142083443769480) (lf 9297915704756752678942) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 720654014831771656) (lf 15638241445) (lf 15638241445))) (node (node (lf 918813498284261508) (lf 3309941) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 9371765723749927010320) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8264979106917989695528) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 8560081961807954444302) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271735889944) (lf 102264782405656) (lf 1405158271735889944) (lf 1405158271735889944)) (node (lf 974919) (lf 123157785346106) (lf 974919) (lf 974919)) (node (lf 8523833459) (lf 1062977066146562152) (lf 8523833459) (lf 8523833459))) (node (node (lf 1279072873654419468) (lf 13826023502) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691323553) (lf 900812289282998300) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389369885) (lf 9298059835337991585850) (lf 8389369885) (lf 8389369885)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 954870335600754742) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 16912449564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348688) (lf 9298077853035035983936) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111941) (lf 3375437) (lf 110512261111941) (lf 110512261111941)) (node (lf 792726454291169416) (lf 756683904920027152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344237589254090412032012) (lf 7379517371482252951582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860263) (lf 8707718961494147710984) (lf 860263) (lf 860263))) (node (node (lf 927828394321764490) (lf 3383707) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289668611578869858322) (lf 8265060158517142978576) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510223377) (lf 9371900844932887904296) (lf 6510223377) (lf 6510223377)) (node (lf 7315726417) (lf 765702107344224292) (lf 7315726417) (lf 7315726417))) (node (node (lf 2080563219) (lf 138549404860444) (lf 2080563219) (lf 2080563219)) (node (lf 9224227823600260169882) (lf 7600896311467144855576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 138552290541646) (lf 5973385241) (lf 5973385241)) (node (lf 2072827) (lf 9003056033251550101540) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 1135009369000722460) (lf 15503777927) (lf 15503777927)) (node (lf 1892581) (lf 9371900865823608832078) (lf 1892581) (lf 1892581))) (node (node (lf 5033287691) (lf 3490133) (lf 5033287691) (lf 5033287691)) (node (lf 8633913990596238000266) (lf 9297870661063897497616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960629901) (lf 7822284265248361283614) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 1062937482385784844) (lf 7315742763) (lf 7315742763))) (node (node (lf 79724190736521) (lf 864780748316999696) (lf 79724190736521) (lf 79724190736521)) (node (lf 2007205) (lf 954846689523630104) (lf 2007205) (lf 2007205)) (node (lf 1008921229187940496) (lf 7600878308063751618604) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566549) (lf 801734202898137130) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330573011789929414664) (lf 927833893154439208) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211743) (lf 7600977376260437671960) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 7379562420672666271798) (lf 761883) (lf 761883)) (node (lf 17114783935) (lf 8707718983484380266544) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 954875284275494988) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614601) (lf 1135020364117164060) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 107762877620292) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234469) (lf 116557896908816) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644899552838074382) (lf 109962437656616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389501005) (lf 8707745985290935238668) (lf 8389501005) (lf 8389501005))) (node (node (lf 114909770817673) (lf 878301993096364056) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161190) (lf 6862945483724127797272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8117540287063797563540) (lf 109963377180726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783927) (lf 1062947379332612146) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 954857689941966892) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866527) (lf 837756396002066460) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 8265096208204882935862) (lf 1663131) (lf 1663131)) (node (lf 3227907) (lf 8707908152260916215888) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 1144052856904466556) (lf 2751766537) (lf 2751766537)) (node (lf 5167996939) (lf 7379472335485979164702) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 747685508200841224) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288702993) (lf 7600896307069098344464) (lf 3288702993) (lf 3288702993)) (node (lf 44535523155985) (lf 7527136365566029725736) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735147) (lf 738678309751390228) (lf 8523735147) (lf 8523735147))) (node (node (lf 15944596496403) (lf 1144021517937393688) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624193450027) (lf 113259898847256) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777875) (lf 112163071557696) (lf 1777875) (lf 1777875)) (node (lf 16980599027) (lf 1099008062188847212) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960982613777399822) (lf 15033720928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953460897) (lf 1008898681950502940) (lf 12953460897) (lf 12953460897)) (node (lf 14832804045) (lf 9298077849736501100602) (lf 14832804045) (lf 14832804045)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 864779649745617040) (lf 1144021519950659638) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 900819985864507420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 8265096213702441074752) (lf 15101272273) (lf 15101272273))) (node (node (lf 110512261243017) (lf 3490125) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044931881915941000) (lf 837748699420655632) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827939109294114897932) (lf 9297978755151535980574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047028777) (lf 8781587002582412951560) (lf 7047028777) (lf 7047028777))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550856883) (lf 9371873810140984098832) (lf 12550856883) (lf 12550856883)) (node (lf 114912858316945) (lf 105564659515436) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385143260282928) (lf 882795697656070180) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671562903) (lf 13087522846) (lf 10671562903) (lf 10671562903)) (node (lf 1532077) (lf 9371783742546483036184) (lf 1532077) (lf 1532077)) (node (lf 729161) (lf 139652204838996) (lf 729161) (lf 729161)) (node (lf 2072797) (lf 7010555475006696325162) (lf 2072797) (lf 2072797)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 40136939708425) (lf 927847081589604380) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 9372081013107238862932) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 9371702673355143708688) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 9298059819944828796958) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 6493992581253686394892) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992841) (lf 1008913528579162128) (lf 88520417992841) (lf 88520417992841)) (node (lf 1499191) (lf 6715326495137909162008) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 7527109346167288709164) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 1044928582776586282) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 1008898686447255592) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705591) (lf 9298086838244058185752) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 9298023804341949300790) (lf 614427) (lf 614427)) (node (lf 17114833089) (lf 8707908134668730171440) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 1135019269370642508) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906181) (lf 1144052852273938460) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 134154579869812) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 6863008529720864587792) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813078204559) (lf 139649252048936) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127639757) (lf 738678309348737038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674566190327676371080) (lf 864780748853870616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 8264898033328603856920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729171) (lf 123157516910646) (lf 729171) (lf 729171)) (node (lf 958569) (lf 1098982773421408318) (lf 958569) (lf 958569))) (node (node (lf 12550627467) (lf 12215148598) (lf 12550627467) (lf 12550627467)) (node (lf 9371810785588751548574) (lf 927828389891653660) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 7379562422871689527354) (lf 6510321741) (lf 6510321741)) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 83572547584016) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 100066161770526) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 936836692550746120) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 3506553) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477585) (lf 9371783738148436525072) (lf 4362477585) (lf 4362477585)) (node (lf 6510223439) (lf 9371810772940340330536) (lf 6510223439) (lf 6510223439)) (node (lf 140203773485263) (lf 1062937482922655764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981044251920580612) (lf 1597468) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 139648178307096) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777815) (lf 138551351017536) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 6494019616045590200356) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282383) (lf 17046986878) (lf 105014166282383) (lf 105014166282383)) (node (lf 1614019) (lf 819749693805658140) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 9298086856935755857978) (lf 794719) (lf 794719)) (lf 3326223))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 155653) (lf 155653)) (node (lf 8191210140077751713934) (lf 878307492667850806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 12214255644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 7822320312737077985344) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454791) (lf 3342661) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824393) (lf 7526956208386795044880) (lf 97318121824393) (lf 97318121824393)) (node (lf 42336231399437) (lf 113260301500446) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 8560027915313891016712) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3391869) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751733905) (lf 9298023783451228373008) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535388905489) (lf 9298059825442386935848) (lf 44535388905489) (lf 44535388905489)) (node (lf 139654017663182) (lf 8707601874500905631764) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 117108257235077) (lf 107215269134364) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824091) (lf 7822239225953552613400) (lf 12550824091) (lf 12550824091)) (node (lf 1630359) (lf 139651399532616) (lf 1630359) (lf 1630359)) (node (lf 2072701) (lf 6567833613938326896676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 918841538850160698) (lf 319523) (lf 319523)) (node (lf 6912811079) (lf 1135007169977434140) (lf 6912811079) (lf 6912811079)) (node (lf 876645) (lf 9298086864632337252424) (lf 876645) (lf 876645))) (node (node (lf 7379454317793767399558) (lf 3490127) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90068884532266470469812234) (lf 1143993478645252112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323589) (lf 7600896314765679738910) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542568) (lf 738678309214519308) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 26939175837705) (lf 13087408144) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061901273685835922) (lf 10200776728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912724066449) (lf 123156845821996) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 1098968479770247204) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 16980123821) (lf 9298023787849274884120) (lf 16980123821) (lf 16980123821)) (node (lf 14564368537) (lf 7379535399074901999670) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544365527102) (lf 8707718980185845383210) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 1144021520621748288) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485877828) (lf 954873077803057180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 1062926485121818636) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 8264916043329066860560) (lf 26941055082509) (lf 26941055082509)) (node (lf 43435743043599) (lf 9298113863140357341214) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 8707628891700623392780) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 878296495538143256) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015642841255) (lf 7600770210677578252312) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 8265060173910305767468) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040503) (lf 882802294725836848) (lf 1040503) (lf 1040503))) (node (node (lf 972861642219094152) (lf 13087637548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691405495) (lf 9298167903037351002136) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810635) (lf 9371846809433940754486) (lf 1810635) (lf 1810635)) (node (lf 139654889996480) (lf 8707800055974254477374) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 2751782949) (lf 1135023665269669972) (lf 2751782949) (lf 2751782949)) (node (lf 7969930299079227113608) (lf 7379454321087469649950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 1071986467847127148) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218149) (lf 7822239221555506102288) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125297806) (lf 7822239234749645635624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598604) (lf 1071944681774759950) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 900827138058944536) (lf 1204243) (lf 1204243)) (node (lf 532521) (lf 8264916047727113371672) (lf 532521) (lf 532521)) (node (lf 974931) (lf 112162668904506) (lf 974931) (lf 974931)) (node (lf 8389615731) (lf 1044949473497514064) (lf 8389615731) (lf 8389615731))) (node (node (lf 1279072873654468628) (lf 13087801408) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 819747494782369820) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820701) (lf 9371810782835944980538) (lf 6241820701) (lf 6241820701)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 900827140072210486) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840344261) (lf 13690830876) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 7600977398250670227520) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 84122371432581) (lf 3457353) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289445) (lf 9297843639466133225488) (lf 128104984289445) (lf 128104984289445)) (node (lf 59929625468997) (lf 139648580960286) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781927) (lf 8560081958509419560968) (lf 16577781927) (lf 16577781927))) (node (node (lf 711647915559436422) (lf 3506557) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 864788446778294416) (lf 9298059812248247402512) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510223433) (lf 7822347321140702724136) (lf 6510223433) (lf 6510223433)) (node (lf 7449976881) (lf 8560226080294565445652) (lf 7449976881) (lf 7449976881))) (node (node (lf 1237015) (lf 116559171977244) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 7084387477402337886232) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 139651667968076) (lf 6510288981) (lf 6510288981)) (node (lf 1711436586065690716) (lf 9002803831672416895012) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 1135009371618508858) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 918836583665713180) (lf 13490512007) (lf 13490512007)) (node (lf 942187) (lf 9298086866831360507980) (lf 942187) (lf 942187))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 837764100167843978) (lf 7084261372214724771856) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629957) (lf 7379562407478526738462) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 801728703997820940) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750796) (lf 878301992559493136) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12013838485) (lf 900803493189877784) (lf 12013838485) (lf 12013838485)) (node (lf 941365585509941392) (lf 7084369473998944649260) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389566579) (lf 1062940782262845478) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677910037) (lf 837761900606865448) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244535) (lf 7822320290746845429784) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008925627771322520) (lf 8264979114614571089974) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114816751) (lf 8707664940288851722288) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764834) (lf 1135017070347386952) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485861384) (lf 1135019264605519900) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 116009886548010) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3440993) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532859376786292748) (lf 102264245534736) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100948774286038799349235726) (lf 100066832859176) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 9002803818478277361676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817677) (lf 13087473688) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015642742935) (lf 6346436649659320827928) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974708232082422267924) (lf 9371900847131911159852) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783987) (lf 1071953479075741744) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080612379) (lf 878304193461829676) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117023) (lf 774706000279355420) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 9371864823832450269238) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3309887) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 1135030264486920288) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443753096) (lf 9371702681051725103134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 7674485120582419595272) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3342709) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 7084387473004291375120) (lf 3288703017) (lf 3288703017)) (node (lf 44535523156041) (lf 9297996775047603634216) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 8560226076996030562318) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013756563) (lf 1134996726496591896) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 105563317338136) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 138550948364346) (lf 581655) (lf 581655)) (node (lf 8523833403) (lf 1071984265401319528) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 14227767331) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 918826688060915740) (lf 12953460897) (lf 12953460897)) (node (lf 15101305045) (lf 9371846811632964010042) (lf 15101305045) (lf 15101305045)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 1008913531129298998) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311429) (lf 17046683676) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 9371864829330008408128) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915957412) (lf 774698303697944592) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827885064449117683724) (lf 7527091324072197799966) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 860261) (lf 7674728314962298044424) (lf 860261) (lf 860261))) (node (node (lf 927828394321764486) (lf 3408255) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11289920815357227327522) (lf 9298077826646756917264) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 101553310987325458780586000) (lf 9372080988917983051816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315726385) (lf 792723705108496420) (lf 7315726385) (lf 7315726385))) (node (node (lf 2080563207) (lf 138551552344092) (lf 2080563207) (lf 2080563207)) (node (lf 1581243) (lf 7822257240352062128152) (lf 1581243) (lf 1581243)) (node (lf 6510288969) (lf 139651802185806) (lf 6510288969) (lf 6510288969)) (node (lf 16980599021) (lf 9003074047650059616292) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 900827140743299136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 1144016568389681180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925349) (lf 9372081009808703979598) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3539285) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 9371657637358869921808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132676) (lf 9298023791147809767454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960491) (lf 1071944681640542220) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992845) (lf 878307490117713936) (lf 88520417992845) (lf 88520417992845)) (node (lf 2007189) (lf 1134990677302804504) (lf 2007189) (lf 2007189)) (node (lf 696403) (lf 7822239236948668891180) (lf 696403) (lf 696403)) (node (lf 7852564565) (lf 855777398426681386) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122774184073) (lf 954855490918711336) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823350956087) (lf 9298077831044803428376) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 7527136373262611120182) (lf 680011) (lf 680011)) (node (lf 17114718399) (lf 8560226095687728234544) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13221798021) (lf 3195187) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 1008918473160097827) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 1144027563506122780) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 127554087092307) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 123154966773776) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 116559507521576) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 8707800028486463782924) (lf 8389500973) (lf 8389500973))) (node (node (lf 114910844559497) (lf 837759151089598488) (lf 114910844559497) (lf 114910844559497)) (node (lf 1107989974220161174) (lf 7084306412609045069848) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002018649834406036) (lf 112162400469046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 882809991307231294) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 954870334929666092) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 864777994168942620) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056347) (lf 9298113876334496874550) (lf 2056347) (lf 2056347)) (node (lf 3252619) (lf 8781695128555888640080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 7046766629) (lf 684626310076760080) (lf 7046766629) (lf 7046766629)) (node (lf 99740291179273090748661770) (lf 7527046288075924013086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547813) (lf 765699906710355976) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 7822257235954015617040) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 7600923341861002149928) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960527) (lf 765699907515662356) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190509587) (lf 107212987154460) (lf 46731190509587) (lf 46731190509587)) (node (lf 67623924949035) (lf 116558433779736) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827033) (lf 113262583201856) (lf 1827033) (lf 1827033)) (node (lf 16980599019) (lf 1099009161700474990) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777367054) (lf 15033983072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1597507) (lf 1134999473395925020) (lf 1597507) (lf 1597507)) (node (lf 16980353237) (lf 9371864826031473524794) (lf 16980353237) (lf 16980353237)) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 864793387331960867) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 918834384642424860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272225) (lf 9371900858127027437632) (lf 15101272225) (lf 15101272225))) (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 864770297587531792) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 9371765731446508404766) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047028777) (lf 9002947931467330224136) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854093) (lf 3539327) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388627) (lf 9298167898639304491024) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 109962706092076) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657385142991847472) (lf 936838893184614436) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10268893319) (lf 819744752982736926) (lf 10268893319) (lf 10268893319)) (node (lf 2072763) (lf 7379562404179991855128) (lf 2072763) (lf 2072763)) (node (lf 5973286937) (lf 138553498501216) (lf 5973286937) (lf 5973286937)) (node (lf 16980484317) (lf 8560081977201117233194) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1008913531800387648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 954868679756480540) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 936823494854443016) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3473751) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 94567664025616) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 9371846796239801221150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 7010501415318493364236) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 1135014318145765392) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228309043) (lf 6862900447727854010392) (lf 4228309043) (lf 4228309043)) (node (lf 1728707) (lf 7600896322462261133356) (lf 1728707) (lf 1728707)) (node (lf 16980549845) (lf 1062942981286101034) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307817394313) (lf 1008898681950724136) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216705567) (lf 9371873814539030609944) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 9371810780636921724982) (lf 1007643) (lf 1007643)) (node (lf 17114603713) (lf 9003056039848619868208) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 1144026468625399884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 92369580261406) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 950373882396278832) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3375473) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686285) (lf 7084369458605781860368) (lf 11879686285) (lf 11879686285)) (node (lf 131405532717199) (lf 6863008542915004121128) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 747685508603494414) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638247921714299016) (lf 878307490654584856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362526745) (lf 94568200896536) (lf 4362526745) (lf 4362526745)) (node (lf 729159) (lf 138550679928886) (lf 729159) (lf 729159)) (node (lf 958553) (lf 936856485370658884) (lf 958553) (lf 958553))) (node (node (lf 837756402512576650) (lf 13087719478) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019871287689374) (lf 954849988058529820) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8389402717) (lf 7527136375461634375738) (lf 8389402717) (lf 8389402717)) (lf 3326211))) (node (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 6715299469142098378768) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 102265185058846) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 1044923083607834632) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11215908654132547092496) (lf 7379562399781945344016) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412305) (lf 7527172394363048755240) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452495) (lf 1071944682177413140) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981046450943836164) (lf 100066497314844) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819325107) (lf 6863008534118911098904) (lf 12819325107) (lf 12819325107)) (node (lf 1728711) (lf 139650862661696) (lf 1728711) (lf 1728711)) (node (lf 17114816699) (lf 6567806592340562624548) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191075032088930599054) (lf 17047249022) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 837764092583575580) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 9298113878533520130106) (lf 778319) (lf 778319)) (lf 3375377))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 90119) (lf 90119)) (node (lf 88521357598865) (lf 900819985864507427) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115941660810297348) (lf 12482723868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 8265042170506912530496) (lf 2089183) (lf 2089183))) (node (node (lf 92919001325703) (lf 3375433) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289447) (lf 7600743184681767469072) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 116558836432926) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 7674593206973476683784) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 105564995944616) (lf 9371810759746200797200) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223437) (lf 9371846801737359360040) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630414) (lf 6494019607249497178132) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14295441557) (lf 109964249595932) (lf 14295441557) (lf 14295441557)) (node (lf 16845856947) (lf 8264961083723387158552) (lf 16845856947) (lf 16845856947)) (node (lf 2023575) (lf 116561923440716) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675347548) (lf 7010555471708161441828) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3408159) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 954870335869190202) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 1144014369366392860) (lf 6912860231) (lf 6912860231)) (node (lf 827459) (lf 8265096218100487585864) (lf 827459) (lf 827459))) (node (node (lf 7379454317793767399556) (lf 3539279) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10994736881380117200906) (lf 86871082516496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 8264979101420431556638) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 747685508469276684) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398541) (lf 819734300642795536) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466533) (lf 819738698689249304) (lf 1466533) (lf 1466533)) (node (lf 123709085556881) (lf 138550008840236) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315699) (lf 765703206855852070) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 954870333990141982) (lf 12282224791) (lf 12282224791)) (node (lf 2072749) (lf 9371810764144247308312) (lf 2072749) (lf 2072749)) (node (lf 15101272265) (lf 7527109351664846848054) (lf 15101272265) (lf 15101272265)) (node (lf 14093884494345342271550) (lf 9003074050948594499626) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074084997) (lf 3244331) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 918844288233209928) (lf 15369347237) (lf 15369347237)) (node (lf 99135164195684672269221896) (lf 1135017065582231580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 1062965519932293132) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416805) (lf 9297933711458680799248) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556239) (lf 9372080983420424912926) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 7674638245168773726220) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 10200834072) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642841239) (lf 8264852997332330070040) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 9371864818334892130348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974951) (lf 936845490254381104) (lf 974951) (lf 974951))) (node (node (lf 972865490711134344) (lf 819749693805658147) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691405471) (lf 9371954879332323426328) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 17047486656) (lf 8707908142365311565886) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 1135023667417153620) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 7527028273677414498334) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 720652915320127496) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 8264961079325340647440) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092566125265038) (lf 9371765736944066543656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598572) (lf 1098966279539032078) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 532505) (lf 9371720692151699734552) (lf 532505) (lf 532505)) (node (lf 679959) (lf 113262180548666) (lf 679959) (lf 679959)) (node (lf 8389615723) (lf 1062963872007028816) (lf 8389615723) (lf 8389615723))) (node (node (lf 1279072873654468620) (lf 13423370312) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575601) (lf 837761893560287260) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 7600959380553625829434) (lf 8389369933) (lf 8389369933)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 918841538581725238) (lf 123705863954577) (lf 123705863954577)) (node (lf 112713432342661) (lf 14227767324) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 7822338327135587500096) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 3490121) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 9371630615761105649680) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 6863008537417445982238) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 7674647250169005228040) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600770206283894702214) (lf 3539325) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9371846788543219826704) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 8265096200508301541416) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449944145) (lf 8781587009179482718228) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080579607) (lf 116561319460892) (lf 2080579607) (lf 2080579607)) (node (lf 105015911211163) (lf 7379535382582227583000) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 116562057658446) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347548) (lf 8707664933691781955620) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3522847) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 1135014320964337722) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 927843783054671900) (lf 15503843527) (lf 15503843527)) (node (lf 942147) (lf 9298167931624653324364) (lf 942147) (lf 942147))) (node (node (lf 5033271307) (lf 3424597) (lf 5033271307) (lf 5033271307)) (node (lf 1053944578930204834) (lf 7526983229984559317008) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121509793800333) (lf 7527136360068471586846) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255283307) (lf 882793497290637324) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389090457605750792) (lf 837759150552727568) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16443138213) (lf 918817891967795224) (lf 16443138213) (lf 16443138213)) (node (lf 1008921229322190992) (lf 7379517379178834346028) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852679253) (lf 1098969579281874982) (lf 7852679253) (lf 7852679253))) (node (node (lf 1677910025) (lf 878307491728326696) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244511) (lf 9298059816646293913624) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 9297996782744185028662) (lf 761931) (lf 761931)) (node (lf 17114816703) (lf 7674701315354766327856) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 1144024267454660680) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 1144026463994478620) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 122606956314666) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3473761) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532859376786243596) (lf 105562780467216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100949364644900102929465358) (lf 102265856147496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 8707718963693170966540) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559501) (lf 819738698689306648) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802505322663) (lf 92369177608216) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 102266795671606) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 1098975076840013872) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 878307491996762156) (lf 3959660571) (lf 3959660571)) (node (lf 105015911309471) (lf 10603446300) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 7822347328837284118582) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 9002947964452679057476) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 1144037463741677664) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 94568603549726) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 7674512142180183867400) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416605713) (lf 7379535378184181071888) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 9371783751342576058408) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413527748780) (lf 9002947934765865107470) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 109961363914776) (lf 34638576115755) (lf 34638576115755)) (node (lf 974871) (lf 139650460008506) (lf 974871) (lf 974871)) (node (lf 114248139091603013227069498) (lf 1099005863165591656) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581233) (lf 927833887449874460) (lf 1581233) (lf 1581233)) (node (lf 15101305037) (lf 7822338323837052616762) (lf 15101305037) (lf 15101305037)) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 123708011454617) (lf 1135014320695902262) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670172896167502018) (lf 837769590141796380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305041) (lf 7822347334334842257472) (lf 15101305041) (lf 15101305041))) (node (node (lf 110511187435657) (lf 3440973) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 9663905808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7600878300367170224158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860233) (lf 8560226073697495678984) (lf 860233) (lf 860233))) (node (node (lf 927828394254614662) (lf 3441023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289920813158002606098) (lf 9371864802941729341456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858317001) (lf 100067101294636) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657385143260479568) (lf 801730904363253796) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3691241495) (lf 139648916504604) (lf 3691241495) (lf 3691241495)) (node (lf 12953542829) (lf 8264979098121896673304) (lf 12953542829) (lf 12953542829)) (node (lf 794713) (lf 123159530176596) (lf 794713) (lf 794713)) (node (lf 2072821) (lf 8560081975002093977638) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 10773348923201055662114) (lf 918839888039215168) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1646665) (lf 900825483422728220) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 9298167936022699835476) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 92368640737296) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9371810767442782191646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255266859) (lf 1098966279404814348) (lf 8255266859) (lf 8255266859))) (node (node (lf 97316511015053) (lf 900827137522073616) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443023509) (lf 1143997876691763224) (lf 16443023509) (lf 16443023509)) (node (lf 942163) (lf 8264961094718503436332) (lf 942163) (lf 942163)) (node (lf 13724936101522781798484) (lf 882798996190953514) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88520954929289) (lf 954870334661230632) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 9371864807339775852568) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007699) (lf 7600923349557583544374) (lf 1007699) (lf 1007699)) (node (lf 9408965512754617893054) (lf 8707800048277673082928) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7231862348606289805445) (lf 3227955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 1008918473160097859) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035269) (lf 1135023662652096540) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 127557510103144) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 3228003) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234445) (lf 138548129792016) (lf 11611234445) (lf 11611234445)) (node (lf 114912858267791) (lf 123156577386536) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 8707908114877520871436) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844690577) (lf 878304192119652376) (lf 114910844690577) (lf 114910844690577)) (node (lf 1107986125593821334) (lf 7379454317788934766616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9002984002601856041108) (lf 113261912113206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050111280365750) (lf 1044939577892864062) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12550660251) (lf 1008900885470511148) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327646) (lf 900806791724777500) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956932425629850) (lf 9371900852629469298742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3285391) (lf 9003056057440805912656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 5829855753602429288464) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 8264916051025648255006) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 792721504474628104) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477609) (lf 8264979093723850162192) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 7822284270745919422504) (lf 5436465225) (lf 5436465225)) (node (lf 7449927759) (lf 792721505279934484) (lf 7449927759) (lf 7449927759))) (node (node (lf 46731190542357) (lf 107213658325020) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 123155503644696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777863) (lf 116561118134336) (lf 1777863) (lf 1777863)) (node (lf 16980598971) (lf 6494001601647080685604) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572064459407374) (lf 16912769148) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 1144006672784883740) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 7822347331036307374138) (lf 16980353229) (lf 16980353229)) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 864793393975787578) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 927841584031383580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101206689) (lf 8265060189303468556360) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994520700901422022666) (lf 900799095143366672) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871749) (lf 7084387480700872769566) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 720654015100207116) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 107215269134371) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 9372080975723843518480) (lf 16308953267) (lf 16308953267)) (node (lf 114912858284177) (lf 112161729380396) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657384043480219696) (lf 1044925284241702948) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12282175639) (lf 878301993499017246) (lf 12282175639) (lf 12282175639)) (node (lf 16980074669) (lf 7527136356769936703512) (lf 16980074669) (lf 16980074669)) (node (lf 729113) (lf 139653010145376) (lf 729113) (lf 729113)) (node (lf 2089087) (lf 8707655929791062081578) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 11611218085) (lf 1135012670153392192) (lf 11611218085) (lf 11611218085)) (node (lf 44535120437257) (lf 1135012667535654940) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 950373879711924232) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 3359067) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 6715389541134645952528) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 9298077834343338311710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 8707601870102859120652) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773263) (lf 1144021517400522768) (lf 97317584773263) (lf 97317584773263)) (node (lf 3691405351) (lf 7084261376612771282968) (lf 3691405351) (lf 3691405351)) (node (lf 1990867) (lf 8264979109117012951084) (lf 1990867) (lf 1990867)) (node (lf 16443547861) (lf 1098971778305130538) (lf 16443547861) (lf 16443547861))) (node (node (lf 720660063086346376) (lf 11543085091) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216672799) (lf 8265096191712208519192) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 7600959378354602573878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980385985) (lf 9003074054247129382960) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981061849222) (lf 1008919579315667022) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 6715371534432717832222) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1062965522348212272) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3408241) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906250925) (lf 7379517363785671557136) (lf 15906250925) (lf 15906250925)) (node (lf 131405532684431) (lf 7084369471799921393704) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 765699907113009166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638256168252850316) (lf 900803493189935128) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 532535) (lf 6715389545532692463640) (lf 532535) (lf 532535)) (node (lf 974937) (lf 139650191573046) (lf 974937) (lf 974937)) (node (lf 1693418338862825560) (lf 1044942876427747396) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15944730714125) (lf 12483584058) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 1134993975837704220) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6510321693) (lf 7600923351756606799930) (lf 6510321693) (lf 6510321693)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 6862873421732043227152) (lf 7046766601) (lf 7046766601)) (node (lf 13893197963) (lf 105563719991326) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 1062937482117349384) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 106114751766697) (lf 7527136352371890192400) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465169) (lf 7600959370658021179432) (lf 5436465169) (lf 5436465169)) (node (lf 1144045712696983758) (lf 1098966279941685268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268876947) (lf 107214597963804) (lf 10268876947) (lf 10268876947)) (node (lf 12819325099) (lf 7084369463003828371480) (lf 12819325099) (lf 12819325099)) (node (lf 1728663) (lf 116561655005256) (lf 1728663) (lf 1728663)) (node (lf 16846315707) (lf 7010528450110397169700) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627843104918) (lf 837769597188259894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663171) (lf 918828887084204060) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 9372080998813587701818) (lf 1040479) (lf 1040479)) (lf 3408145))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 900819991971561526) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 12885426204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 9298059838636526469184) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 7822104113566684741648) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 123155906297886) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 7674611221371986198536) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 105564995944592) (lf 7600959357463881646096) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395921) (lf 7822338313941447966760) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976937) (lf 8707628896098669903892) (lf 7449976937) (lf 7449976937))) (node (node (lf 14295408773) (lf 112161125400604) (lf 14295408773) (lf 14295408773)) (node (lf 12550758555) (lf 9297978751853001097240) (lf 12550758555) (lf 12550758555)) (node (lf 9076798002143725928598) (lf 123158993305676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1711436586065756268) (lf 8560081973902582349860) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 1008908582051905594) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 864793387331960860) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 9371900862525073948744) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3342673) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 6715326490739862650896) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301325) (lf 9297996769550045495326) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108541313192) (lf 765699906978791436) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10035244958226898321416) (lf 819744752043212816) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466517) (lf 837753097467166744) (lf 1466517) (lf 1466517)) (node (lf 123709085524113) (lf 139649520484396) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 792724804620124198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 1144021518340046878) (lf 12282159239) (lf 12282159239)) (node (lf 138551351525548) (lf 7527172385566955733016) (lf 138551351525548) (lf 138551351525548)) (node (lf 15101272217) (lf 7600896327959819272246) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 7674647272159237783600) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3260715) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 954873085252239432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527523827993837576) (lf 1144024264971190300) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925283) (lf 116009483894820) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 9371720687753653223440) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028197523471) (lf 94569274638376) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250155) (lf 8560081960708442816524) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 10939990040) (lf 114908697043081) (lf 114908697043081)) (node (lf 100617327796375) (lf 9297870665461944008728) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762089264516544363790356) (lf 7822347323339725979692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974903) (lf 1044931881311469616) (lf 974903) (lf 974903))) (node (node (lf 972865490711117960) (lf 878301994438541356) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691372703) (lf 9372080980121890029592) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 8265060179407863906358) (lf 1810587) (lf 1810587)) (node (lf 16913268928) (lf 9003074061943710777406) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 10134610055) (lf 3162431) (lf 10134610055) (lf 10134610055)) (node (lf 3288670247) (lf 1144030864524427348) (lf 3288670247) (lf 3288670247)) (node (lf 8560262138234951729288) (lf 7822176178857304195102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 7674476113383164837896) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3277173) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 9297978747454954586128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 7084387486198430908456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 7674638246268285353998) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 954870333587488792) (lf 10134659219) (lf 10134659219)) (node (lf 335897) (lf 100065759117336) (lf 335897) (lf 335897)) (node (lf 778263) (lf 116560715481146) (lf 778263) (lf 778263)) (node (lf 8389615675) (lf 1098992669026058320) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164980977407000588) (lf 13691805772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 864783491727163420) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 8265042167208377647162) (lf 6241755165) (lf 6241755165)) (lf 3227913)))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 927841589735833654) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 15033171996) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 8265060184905422045248) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370117) (lf 3244363) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289417) (lf 711647907975233552) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 7084369466302363254814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 7674701293364533772296) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 3359103) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 63225878470707) (lf 7822338300747308433424) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436416017) (lf 9298113868637915480104) (lf 5436416017) (lf 5436416017)) (node (lf 7449944113) (lf 747687708834709540) (lf 7449944113) (lf 7449944113))) (node (node (lf 3691192343) (lf 123158389325852) (lf 3691192343) (lf 3691192343)) (node (lf 138001528610987) (lf 7527109335172172431384) (lf 138001528610987) (lf 138001528610987)) (node (lf 729173) (lf 123159127523406) (lf 729173) (lf 729173)) (node (lf 1711436585663037532) (lf 8707718976887310499876) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 1144016570873266234) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 954865381221548060) (lf 13893165191) (lf 13893165191)) (node (lf 106994141370981130044981282) (lf 9372081008709192351820) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885804043) (lf 3473749) (lf 2885804043) (lf 2885804043)) (node (lf 1053936882281627786) (lf 8264852992934283558928) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 7600923336363444011038) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 1044923083876270092) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605734408) (lf 878304191582781456) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1351829) (lf 927825091356753944) (lf 1351829) (lf 1351829)) (node (lf 1008921229322158224) (lf 7527091331768779194412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389566565) (lf 792727003643379754) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677893641) (lf 900812295390167080) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956091) (lf 9371846792941266337816) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 9371783759039157452854) (lf 1007709) (lf 1007709)) (node (lf 17114783983) (lf 8560145030894435418160) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 1144024269602144328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 954876376337989660) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 104464342736958) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686315) (lf 109960827043856) (lf 11879686315) (lf 11879686315)) (node (lf 100949364644900102929432590) (lf 105564391079976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501035) (lf 7674728317161321299980) (lf 8389501035) (lf 8389501035))) (node (node (lf 97317584773257) (lf 819738699561877528) (lf 97317584773257) (lf 97317584773257)) (node (lf 855784546461073558) (lf 6715371531134182948888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406084) (lf 105565330604086) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 1044932980823097394) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 918841537910636588) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866551) (lf 819741997224149020) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 9298086854736732602422) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 3288670245) (lf 1144052854756982908) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 6862963501421172195358) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 738678308946083848) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477613) (lf 7527109330774125920272) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 7379562412976084877352) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 9003056021156922195982) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1144003925751349272) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 112160387203096) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038938879508502) (lf 109964048269376) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114833147) (lf 1071986464424575084) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581217) (lf 954855485616750620) (lf 1581217) (lf 1581217)) (node (lf 16980386013) (lf 8265060181606887161914) (lf 16980386013) (lf 16980386013)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1138823) (lf 1138823)) (node (lf 123708011454609) (lf 1144014371850010678) (lf 123708011454609) (lf 123708011454609)) (node (lf 7822338331541218279556) (lf 864791188308672540) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304993) (lf 9371873836529263165504) (lf 15101304993) (lf 15101304993))) (node (node (lf 110512261177481) (lf 3457357) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957384) (lf 819734300642738192) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939107644646129676) (lf 7822239229252087496734) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 860201) (lf 8707800026287440527368) (lf 860201) (lf 860201))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 9298086833846011674640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573325) (lf 102266124582956) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657385143260479536) (lf 855774099891798052) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10268893331) (lf 139651063988252) (lf 10268893331) (lf 10268893331)) (node (lf 16980123835) (lf 9297996766251510611992) (lf 16980123835) (lf 16980123835)) (node (lf 6510288921) (lf 138552693194836) (lf 6510288921) (lf 6510288921)) (node (lf 2072813) (lf 6567833617236861780010) (lf 2072813) (lf 2072813)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 918841539252813888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 918839882200645660) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 9371954912317672259668) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3408215) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 7084306408210998558736) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 7600959365160463040542) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7181262891) (lf 6272631652368769122316) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059469) (lf 918841536031588368) (lf 114908697059469) (lf 114908697059469)) (node (lf 134152365310100) (lf 86871619387416) (lf 134152365310100) (lf 134152365310100)) (node (lf 679955) (lf 7379535393577343860780) (lf 679955) (lf 679955)) (node (lf 16980549875) (lf 936842191719497770) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954912905) (lf 1008898681950502947) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576148511) (lf 7822347312344609701912) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 7822284278442500816950) (lf 1007691) (lf 1007691)) (node (lf 17114833121) (lf 9002947953457562779696) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 1135019267223158860) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 114912455598217) (lf 1144030862041055260) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 129756533358700) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686309) (lf 139647641436176) (lf 11879686309) (lf 11879686309)) (node (lf 131405666967695) (lf 138549740404776) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 9003074034455920082956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6493974569610265067656) (lf 864774695634100248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974220062870) (lf 7822176175558769311768) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002017000365523092) (lf 116560447045686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974965) (lf 1062953976402378814) (lf 974965) (lf 974965))) (node (node (lf 12550627475) (lf 1008913530458210348) (lf 12550627475) (lf 12550627475)) (node (lf 1144019871287689398) (lf 918821190502694940) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321749) (lf 9372080996614564446262) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 9003074071839315427408) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670217) (lf 6346364587667236257808) (lf 3288670217) (lf 3288670217)) (node (lf 15772262603) (lf 9371720695450234617886) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 855771899257929736) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794827) (lf 3473785) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288670225) (lf 9297996761853464100880) (lf 3288670225) (lf 3288670225)) (node (lf 44535523123217) (lf 8265006128515753967656) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523735119) (lf 1044923084413141012) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190509573) (lf 107213926793244) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 138548666662936) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023641) (lf 123158187999296) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 8560036937906308562980) (lf 17114816755) (lf 17114816755))) (node (node (lf 88521357615247) (lf 16913031292) (lf 88521357615247) (lf 88521357615247)) (node (lf 614467) (lf 11543085084) (lf 614467) (lf 614467)) (node (lf 1135030266232471756) (lf 8265069188806141919290) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3293455)))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 1204363) (lf 1204363)) (node (lf 1008911880453030032) (lf 878307492936286266) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1630279) (lf 954863182198259740) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 9298077857433082495048) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736881380184383522) (lf 927820693310242832) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 112713566560397) (lf 7379535385880762466334) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 720657313635139596) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854089) (lf 878285499884830736) (lf 26939175854089) (lf 26939175854089)) (node (lf 12550824083) (lf 711652306021744664) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573265) (lf 113261241024556) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679219) (lf 1062939682751217700) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671546515) (lf 864780749256523806) (lf 10671546515) (lf 10671546515)) (node (lf 1581229) (lf 7600923333064909127704) (lf 1581229) (lf 1581229)) (node (lf 15101272277) (lf 139654889193596) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 9002803834970951778346) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 4630814725) (lf 4630814725)) (node (lf 11342749829) (lf 1135014321366990912) (lf 11342749829) (lf 11342749829)) (node (lf 57729259970569) (lf 1144019866924613660) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 936823495659749384) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3391835) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 6862963493724590800912) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 9298086841542593069086) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 6494019602851450667020) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817679) (lf 107212584484888) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228309031) (lf 7379409281792660979736) (lf 4228309031) (lf 4228309031)) (node (lf 1728659) (lf 9371783753541599313964) (lf 1728659) (lf 1728659)) (node (lf 1135041812513980628) (lf 801737501433020464) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969714099905612644488) (lf 11544059948) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732696719620923932726) (lf 9298113859841822457880) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1827037) (lf 7822320307239519846454) (lf 1827037) (lf 1827037)) (node (lf 17047716064) (lf 8560226096787239862322) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1008922875703066708) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 6862945487022662680606) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 1062977069569114216) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3441009) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 7527091316375616405520) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 7379517376979811090472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 792721504877281294) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638256168252850312) (lf 900809545872900120) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 450601) (lf 6862963498122637312024) (lf 450601) (lf 450601)) (node (lf 729111) (lf 105565599039546) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 1062957274937262148) (lf 2056315) (lf 2056315))) (node (node (lf 1279038238836817932) (lf 13087752250) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 1144001175226662940) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 7822284280641524072506) (lf 6241820749) (lf 6241820749)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 3260741) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 7084234350616960499728) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 109961766567966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 1098966279136378888) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3244411) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390276241) (lf 7600923328666862616592) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395977) (lf 7822320299542938452008) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654017663206) (lf 6272631656766815633428) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14295408787) (lf 107214866432028) (lf 14295408787) (lf 14295408787)) (node (lf 16845889723) (lf 7379517368183718068248) (lf 16845889723) (lf 16845889723)) (node (lf 1826967) (lf 123158724870216) (lf 1826967) (lf 1826967)) (node (lf 16846250171) (lf 8707628904894762926116) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627843104910) (lf 878304194132918326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 954857684640038940) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 7527172407557188288576) (lf 778271) (lf 778271)) (lf 3440913))))))
set_option maxRecDepth 524288 in
private def p32962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a54158867f0c9a0c8414083a91d0a0cfc3758d2a8f9b090c12082d104521afc158839b0dc91e4e015824304be0b5c74480b9017e399c735811b05f505ee16b879302f61e6e3628fe082f70b440bd47938486090416882290d7e0ac41cb86e48ddb19fc35e46eb8e9a0d4232ec223067a0c4a20ec7cd0015071e0fc8e7880570b5c7448229056a00ac319866f1d2e0b1c15d8e67209a3a1a0bdc229055d00ae15a82d71d120cbc736817b005600d401e8e671d26107474b82bb038e3a1a20ec4af0cb9071e1148e3d1c8202e40e380ee82f70ad41978e6d05ae3a240bd8e97058e0aec7338e87009602e407783251d1a0cc474d80b9045238f472086eb0a861072375c481017208a471e8e41048a127420ece93038f12b424f81c70d8e17541c382aa82f70ad41978e6d02f6399c0258331064a3a6c746841d0cba12042578e93048a127232ec04b1c7a390407786ed0f361e4c7ee441d8a82150c74983f9095e107224ec3f50cba150c203417b865e39b48318729056a0b5c74482b91d0e08a435f8ff51c7a39040b7817b064a3a344288e930dd623a424e46eb87f21074375905f0be612ae2d08552893b12ac24e85d491d31afc1148389055921460b2871f056a0fd432e8543048a101c24080d70dd61e0c474417b85ae3a2415c8e87056a08a4007805320b60ac47498e8d06d60fd432e8543044e1c7c0b2831710a21f2c402887b02f6035c203424385ae3a241148243056a410474983f520fa091c007802b0096013c7338e6d05720b1c7438e9720b61afc15883311d1a0e6c74d86eb0cba150c83d507d84860ad48208e9307ea0b5c744864f0cde19cc74b8e9b058e0aec7338e87009602e419783251cda3a340778543007a41ee2408245080d205647d88508fc31f8440a50798f660f5a837c5cf097123a639a817b0fb31f64474504b80d6161a473c3f908391fb603785868fab2364473424386623a6c114824300960b848254243864a3a341978e6d06623a6c1148e67006a090c8208e9307ea19742a18245080e12043ea848d1d2e19bc35f82470dd6003c1cd82b08fab399c12190411d260cc474d865d065e39b401a83f50a860c947468245080e059416b8e8904523a1c837866f048e00343ea87cb100a21340bc817b01a20d9c1b282fa8fab02ac1978e6d064a3a340b283311d361c7c11382291082214415083150d660cf474c8e850d120962122c1650e3e089c43d887f0f961f54428880b20f60c52121c32f1cda00d41928e8d02ca0cc474d871f044e0b5c16882e3048609141cf8e871d2e1ac405582a1108221143e587d30fda201442a831520f212042468e9307f210742a0907b86c205e283cce8901b20be417b8ccea0ef01a412c507591fa213a839c0bf0e49410e3e59042a0e323ec41d506f9d26399c74b84b7091a347226ec3fb00d613743438432a0db0e04743506b8d620a7a35ec7b30dfd1aee35d86bd0ba941a60d38356a0b7012c733800f05ae3a2411482c71d2e0e0482d505581560ae414e504791fa210a16bc2d70452415413f9047048e003412c8685097b3a5419884bca097091c334904a99930d941f58cc8a0cf1afc157506582ca0c4242bc7d510ad415682a906386623a6a830d0570fd9417e1fc80530cea106282ec3f900a619d420d505b8d7e0ac282ad0551d0920360bc87d98fb2203282ad05520b30c94746505791f6210282ac223065e39b416b81650e3e0cf418a88510f9621ec82a90411d260fd432e803d0a8610143ac84350d4e3a5282ac28b2095414e41e905191fa214a827c1491cf1413605c82aea0971d6474a5049800e0c52823c6690ce63a5425ec7591d3512de25e85c3096d411623c84b8a087210415050418452014c33a824687d30c1c1f48e78a07f196c01d823aa07b1b2406282b091ab1f4c46a862ea07739ac74c80bf20731b1415750378bd6167c30f503585ca1ba637486330dd940ce112805b049940c64888822a05f199c35041138ba212d2088c111002e044a5a7c36306ba0d945a7502d86be0d9c5be4fd18a021a547e8502b80b219ec12650298ae615c405e80c10ba9409e05f86bf0565318e34a869718c523de47b888b91c6222a812c6010b4a149c30f46a98d2a2cfa353c6a90c621a9a811c6010a72167c2c350058c02145c23a84e088b3180c802444d88b211342c350218d8a1c0280fc6430559407636086fc8eff1dfc3be864ca0373fcc10186c383a600a2235c42908560972232c46b0aea1192360c6c30d82175280cc5a90385405e2d481c4a02b2324809c905115540462f1854703c222b447a881aa01f2064806c9051191402e2378490914718142c387a90ba91f7e3ef88a2a01306140e145678ada159c3d050078c06109c23a851509c1401621384e4a007109c300851b09c1400623a84b28e4b1b1415947058c7a190c39287010f691c0e382863b0e053ffe2ff81cf0ed607c47fec7a11ff720ac46889189ff307341ba4ff78d9217520e3cff505620e242ea41bd838e15e40de4ff5870e030c1584ff3833e07441014ff18df2043a7f7c6650d411b6636c86dd0c993fb617c85091fd703440954fe78bfe072c7f34fe983aa07f27f3c3b11fc53f962fc858b0bae183a7f1c19503dd3f8674c8e970e163a227efc5f90a22165c3094fdd816e02ec2ea4fdb844208da7ecc04901d1) (ReplayFast.packedGroup 6 0x1474483e100563a0413782351cd608ec05c8e670586046c01b823305f508ee0e38005045e1c9415986bf1fc108d60e38005045e02fc81387251fc108ce83a8830838f071c836417b8d0a05ea0e3c37b1d1e0014744802b1d020adc1f0836b04de088471e8e41070a0e0c01b882f106223ec47e8841109e415483582fb1cce3a5c08b84b101e30b94076403780563a040028e8904de197a002c02b1d02071c733803701e2001411d8221046a0dac1c587cd1d0e08cc055882f106623ec47688410fde0a8c35586b10d663a5c74c829f0902036408b83e8853f1af43734235864e00141f2802b1d02071c733823b045e088471e8e411cda08d474b82c9207e20bc47d8841074e39e43c88799053e3a1c81e82ab0703030c2ea429f838e399c0158e81059208ec3588850846b00141f2823b11d5071e078823b045e00ac74082350f363a1c0e382bf1d2e0ca432f83271d3620dc73688c50076220473c814901da1204257849d1d25071e117823b000a08d43cd8e8701e200ac740829f1d32071c05a8e6b0c423a141a183da853f0014117823b046a1e6c74383e501e200ac740829f1d0a18847358135060d0a7e002823507ca0d0c83c41c7845e08ec11a879b1d0e03c40158e810442071c7358623108a23b4419865e838f08ec09a81c7001a039a0e3c005026a071a11ac37b000903c6002802b1d02098c1398e8510863a52002c005046a1f34733823b00563a0471e8e4107020e141c18e87057e3a5c258904f01db03b400780f0853b08bc31e87230e0a097423a806900de138211ac3f1046a08ec1824235800a0dac0158e810442097c1f58e87046a3a143e5829c846b097c142802b1d023a5432a83eb1d0e001411d831906d608bc0158e810442189c12e86891d321acc14f884511da20cc11a46279d1e3904034806d1a3234541d88c6d0706080a1f5c381000b3a3c1f5800511d23a52002c25f050a3a1419f823b045e0fb4002862710761f2e47d882f0cbd189e0158e810442092402d8e6b060e04d473382bd05923a1c8138e96800b08bc0158e810442197c41788fb1076210412582490c4e19f4002805b05421f2a1f5c3eb00563a041398e950476273469543eb8fa608ec0158e811fb63a1c5a582bd1cce39e41f5814906152d2e11d8b4b199239e27edc23b045e00ac7408fdb05560ab405c86bf1cce0b2474b465f80563a041108329064e3a6c736865f007608e27edc23b198d0fc61f88e788fa708ec3e98d2b9d2e0fb4475c797074d1f4e11d822f00563a04110865b11d23a544e687d310ba236441a88eb046927360158e81047608bc110825f04c63a1434282cf1cd623ac4e68e870d6202bc150884511da20cc81f83271cd92736155801704b123ae01588eb1d011f4e4748e95139a00ac740865b03523a3c11d822f044208d441788fb108234ac74386b11fb60ce419f87d31d093f6e1b483df1cf221460158e8104420c1c09e88511cd534ae0d48e8f047608bc72082ab055a005c007801f004602fc3218323067206741b4901b1a2e0eb463649cd80563a0411d822f11d70afc1648e870f36399a474c75906523a6a421c22f06861f4e342828504ad0d160cc834507a9188e3598850859f1a14142907684770b3c11d8e868c43016c1108623049a188431382350fa62142311c221107620f447d88fd105e210c11a862310a1214e6658319199908ee15a802b1d02088416e82db1d2e08ec7334851815e0a82426c5eb0aa51f7605f82ae838f071c08547d3a0ae20ba3e7c8c511011f360158e81057a41b235ec6310d7912c625084b10ba908ee35880ab208608ea3e5ce6b1d0e41cc74c47c9893e17523cdc0b905551e4e2158028880b0fd42a184048dd708bc31d864304ba006419143db845e005c00f825d0c7a0c8a16bc67d0d660b5a1bec22f00563a0415a82c3056e399c74380b907020aaa14ec84110760a7c14e8627000a0932130c54302f108ee417802b1d0200dc110837d1d0a08ec119865b04c20f6c74b44bd8b42161a1edc2dd1d110df61be8e950d0a20bc0158e81006e088411d82330c9e097c351437d905e00ac74080370caa09cc7ed42438fba23aa015c24300560a0425e432183b2075c014417b80d20972015c17b1d0a3a1c112824304be00ac1928e8d067a092c41e87cf10a605ec7438225065e39b40b283150e3e418a16bc225107621041268005054100ae314824302f63a14743822504be0c84192832f1d1a39b40158165000a0b5a190c3211d0900ae0bd8e851d0e0894015824304be189c31482a1108621143e787d3107a215419e904904910c8619e905885af0c54829824885a31f24005424187be39e40fc87b307b505ee16b8e8902f60f84747837d05a208a415686bf0f3505ee168802b05ae3a24190817b0dd63a120bdc17b1d1e0b441148241067a3a341c582ab02f63a3c120833d1d1a0e2c19c82d10452007c80f832284830b4401582d71d120c840bd8e8f05a200ac11482ab1a320f0c68a417b85a2090c12f822902f61f2c41d82411d0a088c19f824b049219f402d903a84831bac05c80bf04811bae12182811d2a0b4416b8e8904521c4c8338e968483399c168802b05ae09047444321817202fc733824182b639ac08d8aba82f721343c9824304820b4401582d71d1208a40bd89cd0f9a3a5c7f087130d8a)) (q (ReplayFast.packedGroup 6 0x427655e80d11a5d426e0b781e29fc717fc1de8fe2a133031c0f050978b0606fa84ac3470ff922c646888b0a12704bc401c87910054246035810e9137244444d508f9a320d8c663508d8082039a845c6eb11b542262dd85af03c5153e29c854e846b14e411a48e191c62382843c319054512ae29c85f30e7612aa74ac5390be63a52842c1990c0e08140fd81c5038203fc0be9036a1071d9c3a19074a10305d40f1507f8a723a5283ec68b10e141ee3b5907587763ff62fe8ffca09f14cc0ba904ea0e7061c0bf8028a0db181c0d281d5040541ae34a8448a0cf160c2c08352920711d42ea48ab8bc222aa2a9c81703c90d4629c81a5040203cc1a887290aa6061c1938e6d00d20d3a1a8c7430bfa16742f487891206242c48288d111e21ff4489881f0eba1e7c0f1870f035e04b21a7c34f0b0a0d42831c81f11a2242a455c7610e8614cc2c787311155416e747875c9ffb3ff40f75059833a41562d181c0a0a714cc827c7310a91413634a871a8d7b181c35e50498bd21674398883085af0b5c1f147cb8b462d2a2dfc5c70b7e1f2a821c3cf0dcd40fe04a90169157152445588b1120a2344478891312161d743cf87070f0940ee80988f0a06f022c0408028a04f1d9c32a501f8e8612ba1f4c5f90b2a176c1f44861920a218245ac911116a15ba806c74b0e9e193235fc5bb0d7d21de43c88769fc3245c450c8e311413f6e0688eb09d3716542ee860e9d33181c1e88fe89d2b06142a9460b8b26142c3054e938a7a1752352c6850d493a3e2b484489d0f1d8435f4e8580ea06c2419c60710653a0630383c71cda017c1004e6d8c0e0f1c3e6823b03a200a2467c5930a1a1832419c3c51fd11ace2ee86b2904721bc43a891111a2208c467883303dd213629c884c9cd71acc0c688d303de20b643c882c9ccf17b4292861e902723d44094e41920a240c3c542d785ae243a3e9c7d3104538fe26b87009c7b1de43bb864c9c77007c077482b8a7a1ddc393470590561c141f14d2b8c0a1dec1e887b4999304142704b4b8a7217c42a949cd8a72154a2a7c4090a9d23ae06381e491d307940638156915b14e42a7488191a2233a433c1cd03c521460f1884f868e2042421c1cb031a09340f74841831a19f2052c42b0b0d028e051800d014920ee377871a9067157c307483182ea0fae29983ea90331d9c3c443f18bfa0fc23e9c911118d1f3630383c70f9706940fe43f18c1e231c4888823121e0fc2226c5e908991e6e48588d1103e078a391c1d301fe07ea382c8d110e91bb646386eb9222243a373c31906a51afe2fe8749077a1e8235ec3cd034a3fa2226c3b508991ace2cb860e8d57109c234468b920a240a33ec5ff075a073c0f7465f91923f9232ac8b111a2242c3c446278896188e4558621920a221a258c8f5115912be2fe8761053a1e84250c903120a244a245c8ab120a2042226c5fd0ec20a744818905104a244c1f8c1ef0ada1e821f5c549115a23d440d81e287d31e2430783dba01a240a1e0c19d03810e2e07a812c870716ec3c4437d8e521e221b8c8d110550dbe1d481ee8693403c0f14347920a206217dc8cf11a223e216bc91110dd0a8e0ce875106a50a763b08788849b078c4118911102d090630090368477074c0fe4237807e08da11ac5f108121542119c47d2005071e05c903881e31a343458586806f191c31d806304b100ae2c18462801308b405c82d50561001609a80e6800300ac0028001052200247408e8904de00dc74783e1053d00de0008e850012071c01b882f11f600ac74080051d1209bc1198e8705ae3a6414880f11cd6090414f423381e208d473540f180023a140048037105e23ec41d802b1d020014744826f0442188402d8e87049a08cc33e867b1d1e3a6474a86c50dd900060e38009006e20bc47d8841000a08bc0158e810442000474783430dd60f6c11d82b31cd63a1c3118e990d12095c37682988003002401b883111fa213c0158e81000a3a24137822f07c2000419c82fb01e2399c08d8e6b047701a40bd829904a903c60158e81000a3a2413781c700020ce41f08009006e20c447e884f05f6045c1d4882f11f6210411782211c8208cc37583db1d0e0a7c14c868502f60974735800d0032188c1918e990dfe0a740744009800a0df47444001800a3a241f0802b1d0209bc1108e4104663a1c15b8037105e20c447d88fd1082213c17d81170476000474c8fe10d66188c38782a11cd63a540558069021e1a1433187971cce1a8481a84270942137a000c23b00563a040028e8904de08cc74383e1056e00dc41888fd109e0bec08b8837118a220441788fb10ce210411782211c7e38f471d8e410dde1a240788e970cb61c4c358906b1d2a0a841b783710002002405980af1cd601a40bd810b068e0d240f583c10f3a1d0c37f879f0c66244c3508905086a113445f8e930b7a122c20140f18d1208ec0028e8904663a1c1f0802b1d020adc1378037106223f442782fb105e23ec4338e410d721c0437f879d078207ac078800d00d201bc73584e1023611d473382e501dd0a7e663839f199d03c608b80051d1208bc015825902160a64735866302361a84733900701e108ee0028e8904663a1c0158e81056e071c01b882f11f621041178221002e008c05383db05421aac35886b31d2e3a6434482590532198c18e864c8467) (ReplayFast.packedGroup 6 0x112a8abc0c7097545563a883d30f69454e24a9151912e207287ec1cf21f9453e02f809ca29b1d848a4c743229123ce07a88f2a297228441440a580ce02923b9c7730ba9452637b879ea28f011c02084b6a28b0124073514388ee19323a6c74d063a1c9a8a0c4c9227f16dc3cf4fe39fba03aa35fd0310dd61afc7f1513d92261a2c841513b8ec244e63a1879ea26f0754101512991f644a231ec6651fde18f439f51058342441281cc0bf207144d6413889f11e540b634a844b08920ffc2b5856903621d740b7902ca267150c3ae51318d9a1c62897c76b21831d0c3d046c18e52430226dc6c109b611fa896c42709c144ae0238416a25323f404e51278e62416e34a905aa24b15a43ae51238cd61b92890c3ff0a89447e23b85d4a23b02d407748f5834e23d288dc18d039607b288cc5dd0c1e072c463903103d9445e376860ea22b10042a3848f112e22ba889c54720264446464860ca1b7177c20090db0a8d239626487150fbf1f7c472462188861884247506b884241aa887c19f005144363a187610f41442e0fd81d507ad44263688718a20f241c3c45105863605b2881c6710831440606380f302b143fe23a84dea1fb1dac1db8ffca1f716e426550158bae1cc430690150a9143e61d48202a1ef1f5c31750ed8cce1062858c7070991420e2f48818a0d30dac1d3448b8b3a05d4827848b036141961289068a037406c3ae502d8e52155a815c2d11009406e2b48442a02311bc264432b86560a041aa500986320d3a7ffc8ad139a061c20c4e9b80a21062740c6f7099139b63338414922311e40144905883a1f9247fc42708c123f602180470aa123ee0d380650b0d23d60d08028912313bc368848f0992226c44848f38bf643b2476c1a51cd9238e0d28e80908717fc42148318bc620c2411c5f910452366303901a91af14cc80848d1839e420a467c1cf216123161dd8ffe918717e446742378cc208da460c5e9053922fe2fc8e9a917b0d8c8164227844e4192136c26d205521e62d1900883e317fc0f8424984460922309c5f90c250c5611383148627089c1894317844e0c5a188c2270621092e111824a8543089415042a5844a0a92201c3f50805101e1fa84068a9714cc2a544cb8bf6132a2a4c5330a91151629985448c2317e430847a18bfa1e820fac5ff03e907b62ff81ec83e717fc0f947a38bfa1e8a3cfc5fd0f3d1e9e2fe87a689a317ec26844cf8bf6133a264c5fb099113362fd84cc8473088411c486590f2219245dc8d11175207e468881e911b234444647d191da1f42404c8ed10111f9e47687e6883b23f420e487d91fa21f2403c8fd100d225e47188969097238c425480191c62002447c8f5111d22e647a88f2916f241445b4893920a224a453c9111171217e488885e90db21b4453488390da220a3fbc8c50fed1fa646287e890bb236442e480b91b2202a168c8fb05a11fc647d87f08edb23fc3b6462f91ae18ba2dec8c30b7922ee46085bc917322f42de48b7917e16f22b7c8bb0add223e45c856e8fb722dc2b74473911e11ca005c7db00151f463e8800aa1eb1d0c83ac76b039e41d2879c67b049f088c127460b8bf2182a878c19503df17fc0f7460d8bf218322a7c5a10be2153a3d2c5fd0f49399e3008e66a17316a485c423b8c0e08ea24ec03d093905ee115817a8fbb08b43ee5077845641da0e3c22d038d11ae115846aa0431a248104725845a1c9220ac3f90829106e1fc841a8e4f14f43934ff5845a3fd20b6c53f02d9091e114824684b708ac12d425d84560972155c22d0555187e300861e84b308ac12c42578456095a12ac22b04a9155e29c85568aa314e42a845558a72155223fc3fd08fd105e1fc84169fb302dc7ec441987f21062270c60309c110ce1fd8432856708b415942ad845a0ab2158c22d05610abe11682ae89c7180c27144df8c06137a272c60309c9139e30184e68f6b18143da4e8d80023a32191c22f06450806303820083f7181c0fd4fe98c0e3fa20fec60703f907fe30381fea1cb1694872506d879a41b2415c74b10550b3e11582cea07b08b481e4ff38c0e3fca877c0470969080e3038202885310a42c350ed83da16e426550eb88ea12e2874c0410135439e1e985be8e47181c39150e58c0217b4290861ea1c70bdc38d50a38bd2219a444d0a311114386485889991a2226286fc8b1121518863108892a1bb078c2a18442a1b7188c22146b38bf21aca86cc0ff020200a2827c59d0bd2413a86bc1991d31183e2fc860ea1ab1d9c1f45083831a420a869c209038143462f685170965433e10486bca19b23c43ae50cb830a4162864c5ff031a07ba863c5e302ea219a862c4f32149430e285871aa18305bc4e650bf82de07023b9c7730ee2193285ec519096542ee47a8888904321e441050b98332081404a81be921f24442fe890f0f4121564768854a16f244448790b58ed617f41dc87490f410fc62ee876b039a0eec1f890b38abe15747fe50b18b2a1dac1dd83f09993181c213851d19913a562d18e94a15f038c01445478a66151a856c0d103c942ae1a38870a15321bc1f150a7860a3d1a3ffc88911ea1ffa852c4210891428e47a88dea143084c81243eb8bc60faa84fc40108851f5e00588c50fad421e1e790869cd717740e585ff1cd53a5639d8e94a07308b481c436f8bfe1d042b6836f06a5))) (q (q (ReplayFast.packedGroup 6 0xedc574457393ea27dc326426d8afe15cc8c54223844609b2874c14521d14ade11682b10c8a00a295ac0b905554ace33492b18096091a957c71f062d4ab64048844a55719a41468045048d4a9e14392a6a52f0f7c94b40df81be00a294dd29b19694aa61dd8da0a54f1a14031825aa54b1ac415052a3a1764292950c06304b14a7e0d480788f1b046402b80788d6b1ad435b92230f1943f63a490fc9c07164c701529d877a0ee464e529b876e378a94cc36d06760c4a127c059049d4a5e30286010f894a561ef87c4a527333466c83bb18b54a461da8cec8db71b6c326528f817e1c92946c1cb0bba0782945c5950c2547962c591e4a5131a2483b4e3f8d721a2471f52878b4e084c73352858b4e08540e052838d721b8a3b9c5f50ee54a060b480bd0051492e2c9924aa4ff164c309527d9736153c5ce527b8ab615ac30687d303dd49e60d283c70416080293bc5990d2a468a264c9171232228444084c90ab6183232ec71f0cb949d634b86951a0149ce7b78f4b0e263daa169c2d3009603ba938c695130949be0a18151096949b62f985f511cd49ae34b8be893ff1a5c66349fd93fa27fc80641f783ee02f40855269957e2fec0688d3894931a545245267803600748064a5d94ba142c2828a4494bb292427a8a5ca13b42745fc52659006234a931c20703f94986068812ea4bb497492fc0d7019e2bba92eca9901a630aa8c8c0d7019e2b7a888d19103d93e867ee91449f2f403c0f24f93868e44427c0cf811f260aec7c546c58d8a0ab27c6c08d010a00a27c1c2bf1df13dee7bd8f831f560adc7c64f8385760afc7c14f7b9f423e5c1628f7aa4b73f7491e80e683d3179c06b81e683bf077c2d881e8a4b31e7490752578bb2183292ac3cb21b1494e2ec85050c1949460278556a49f013c0298550a49b18fc3228700a41b06543a38595077a48348f7d1ef0c1d492e2ed860ca49320a445088270bfe03d4210888f0b66132a923c42101ea44d28b6c5e522d949162db84c8a2db1d84368859f0bd60904274846f229a244c449868b091e45b43c251c788de1bdc24a91c70f3d490e1788ea8a48317c42ab523f8ede1752217cff3247e080c46c85d1085e138291fc5830346138423e8028846b168411a4ec58a120344762523d809201342a850d9833e4364361c19f040207fc0d186c2a47702d4087523985e23d2291bc5cf096548d60ea81fea46715e42c18466820710bc08184e0a4630b147be419f83a2067c0fe48399072100a1e2c3c503fd48be37084baa45b11bc26651158dee1e92887c1a3221d3a06280846f08423a02858c50108de42c488a522b8b76079a914c58f0b322eaa913c1cb2191489636887670f15488e45d890aa4431b4423788e48cab178439886550a91487e3bc87b4a43b1b5c3c5521b8e8e1d0c6eb5219812e11925dec5951779485e2d7860e977b163c2ce8bbc8d07177c2a446818d061a042c352158a02189a909c4010a8d484686f829ca41f1d0c3a38b88a41b16c42d78ffca41715e40fe5209839a17a40f241239d3a39a40918edea40f144430851a18bba4682902c5dd117e403c8d05203813248060ce9016a3ff1d841dd908309421e8283dc743031a072c83d485190a206c232fc3470cbd47f6342825ca3f71cc43c451f9a10647de3458824a3eb003c04e51f38b1a44528f8d1e3102d002e441800a88e72354239434982ea178c0e583490d6547be35f88c6a1d3018c87451ed87fa17528f5c077025947a62a291e787fe12d28f2c5d70c19478e81891768dcf0edc0e788c7206243c21e1c6c9018a0aba048c5790aee0f0c37340898112024401451e18d3a1a7c32651df8c5e1f3c20151dd8d3e102c230517381ea45cc26651db8b7212528ecc0f503d92ff63688bfc9073220c41c46fb8df61be432651d78cda10628eac029020f074c08381faa3a71a542cc87430bfa11bc21086f70992227c45091af122e16d43cf51d181e60ea410051cf902e078a8e6c1cb03dd472e2198586a1fb065487e51c992021e128e3c899123140ee2a2903b0eb947163b388a6a283227c48a9140a35f42ec4478449031646ba8e1c56d0eb9470602f810ea37f0ffc25d51bd902e40c444d917da2fa07b28ddc4011d9d46e6039912690cb0dd4432890ca36f4684807860ea36b220430751b3816a039a8d8c77b0f6946be03981c4a35b06740e251ab884e137a8d4c085033606fa8d3c5f11696154439483ff203546962db8494a34722e485d901aa2bb1b448ae848ea343072c0f1519f92162204308519d88de229a8cdc5770b0a06fa8ccc5d10971465e2109010a227175c2c584ff0802444a8cac41b0cda12e2479c42111e51abe35788a6a327055c25d82e90d9a1c728c8c7d30c19463e04981bca31b1b3425d518b812607128c4c4cf023e1c6a8c3c5750b06070a8c2c0f3023e20ec2735127a17622e489351838cea239a8c0c585038945fe0cc81c4a2fb15ac265517b89da40428bcc3ff08cd45de1db81cf21e145d637b84cf099a15ac8b9c5b903d945c623183ff0a8d45be0318292a2db0ffc39488aca2d70f4c0fe51699142245c3d246278802177c3138546a2cf03d4462502d80ea40b2218c4312045459686f8784a2c713247f0879ea2c3108407a913522bf42ec224515d8b6e1e128adc1a50ea20f4c1a951598b361ca42ab83ff0eb2) (ReplayFast.packedGroup 6 0x4c4c5c853c18d2a1b442f29225261e4edc5db53bf880239b29dec4210c414eee48388b9120240c43ae856d0cf94c369868786a3ef47dc8bb53b991ba1c7224bd3a1092d4ede210846f0a02240448589091136226444688e109961254852871d01e6031c03982e902ad2b1636886d515894ed62cf884ca7671694213851b08c51e4e1fd8792a7631a2c3c353af85da349a9d6c74715b53d6e28480d30daa1252736cf5b1cda3d8a9d5c561116d4ea630e8e64a74f2bac87a8b04a74b147c08153a381e6400a9d0c3ff273f1ca4979539d8cc61a82041c23d05fe020a9cdc46f13154d4e2f29352a7330bbc691539785ea33529cac3b11ab1116628e8458a7271a54280871aa433147490c539188de226c453856120214e3e6bb938d875a35a2432c86510314e2e3988f70a71318fc32487551f014b9e324864507fa4b9a9c3c6390c821a829c2c6370c7e1a82340c6810d4105ee148817b05314b8631f83fb0c8a0ff497053838a0210047e453818c721904351537f8c72190411582290d420a4a9bec5b709214dee1dd8b8ca307014c8c153798d2a10047ae537787763f0220ac417082a417c023866705314dd6237898b12254dce36a871ca6e302d408546358c6618d43c0536f8b3e213488192be8833115c47e8418a6db1b549b5c2f101a63b2299cc2f126714da621584bca6cf40f42ea4083810609441484499853247847f74493892616b424c53658dd643027f7c29905221a147f7508ba1161c729b1c2f70d2e1c72980c69719fd43b6980890888ab115487653618b1e414a9afc6630d4218ec371535d8aee15e41a953558af215dc1aa932d26a91c863908780a56303d4265457f8afe0eec1de8ad88f0b1d843c246738c66190c39f42d98ce60b649584e7d9df206bc73e534d85264d3414c535b85d63ee29abd35b26ad47263b391c523911e163c2910c8e4b1d4439287b4a6b718d432186e2a38b17fc8e253598b1e166471253578cd61cfa9a2c74326894d561288028a2df45bc14c53538ece48729a8d2c3047a45be8b7809ca69f0eec897521f8cd64a0c90f86e2a69b018c12e534b8d1e11929a4c2f915a94d1e1778b5aa68b063483a53438d2a46ba6d7c3b1075a36ba9a0c5e5244a41f683e83e2a67f0034007810a8d57169428d86aaa67b0bd41778cc69f6f3d3430e8fb6a67704640f653399e9218747da5337a34a1e2a99ac8db11ba1bac44987a1234b16bc8d253338da21e1a998d0310dd607c42dd90c0a65f073c7d2c3ad2609352663b8d4901ea2b1a731c46f08424c7272fc7470e8636ea72ece5d1cbe1c3c7314f9f847a0a427c0c3fb0a76161a18fc6d50e3103862ec860a81b7036c070802882db0c7c0b64ecb9f023b2c16282b71f493b2e7de82bf1f3d3a8676585431d4105b60cb816ca65b08bc1158354a12f15d484b4467812a4bd4233532b88d2118c33388e6a653244c4308374931714cc2ef88b692fb262c4c6802892f725f44bd8028a4d71a549355327830a463a313c5010d2a189a992c6f70f4a3f8491651c5839e47128b2c19d231526762c791649337266c4ce802895c317fc56c8ae115ce48943b381cf08de488a991c3ad07622b62990c19b010e06fa98fc09903794c5e1d79316a25b1474896531d8e861dac37b9162a62713bc23786d10d2a4c4a98dc6d10d2a140498cc46f0842239298bc7430bbe1cc425753158b4a146c30f53138b3217943988401234622542475311840207fc2bc85c70c3d4c3e2f2873108022064986d0df0a894c2e2ba861ea4d3147c30f85750af213842e881faa427177c90949fd8ea227f28f7c5dd23dd497692e9268a53b179491250ad8bce42b290ac58d2429189e2c68626a1b7163486d43b387664a72226c1cb08991536338854ca1d30a0c87452638332498a169c0b905a548a62ce9228a2d702fc1554237834a45aa110c221046d22ae2fe88aaa57f167c95f53098ed60ebc860429b861a0de414d832505cd4c1e0ce9284a5af1bdc92287a290c70dd4431886106e2244c96b53058e0a07c2981c60b0a162334980c8e10e3912f629c84bca5ff40c42ff87670cfa073c2b288a689b7175406084daa0871d44821489188de179444852fd83aa181c3ba85f50ba94bee0ea81faa5f308140cc81c50e4640da97bc9e30756276a97ac63f0c6e1a8a32ac58b0ca91e16489868b0f09471e27791c6a1a30fe41fe90d0a5e7167c2f588aca5c70ff432283fb0c7e147c97152f187f20ff42f6852509654bbe1fc83fb0c7e18dc2d2852708c2118c04b86a2a5db148c96652eb87f2168c0c28550a5d3437c3c352e78f0217528b2c73122c94b9604c8466a5c71bfc26f52e18dfe139a96fc289048d4b76079807302ad4b6e34a8962a5b31bdc4fd446787f20fec2d48466a46748cc80b52d7839e4b561dd87a125a715b40f7438d871a1752968c6050a760fec963c751258d4b3e3ba85d4a59b0fe41fd80950b52118a965c5d71f2e4792964c28b25654b1e0ce8586a58b06941ab52c3847a0bf414c52c194b6293c2008a68911313d485288890e3942c621085e70b3610040ba854721b622a444d90b0a2cb17848b28548a213142488452bf8bd615422a6c54d083520c62c88830a57b0bc495e47878f0e16bc3c752bd8da61c6295cd2b91a3d40562ca9014a57718443e981f0a57303d455d457f95f2)) (q (ReplayFast.packedGroup 6 0x222c40e4055890a4a5c1ef8539048217ac0c28bb70f824bac95f877b093601542ea492786ba25ea02ac1d90482061495f84a50b4e17ac29085170a4a432c0f5835d124e07040cd8055021a281c9c38a0f0d2a03d477049278482061495f84a50a4a432c2f585a7124e01540cd81c0a0530d7460f4e4f890a0d746cc90871aad2ede2428859830a09042f585a70ce34afc4e68671083206f2406c80d10b12e0e17683e296e30ba40ae4a878f3a4f7a244d0051775121624283df0f82122431ec365164512261b2863d09122dc487285e9039617b494b81eb1706187c2b88575150e11d498584e10f5640a42ea810b0032076a543ca870e62393c53c4b83a45217a40e58517150e1cc47278a7d1502420c34a93ba950f2e4c5db8fa5150d1f7ea0287df21052dc62f6848921ca48a431e852507be0e9c0728b730e6250145b447df818e242c40f92088c7b0d941ae84890bda43949248b710c3e1f7c5c18a7b16fe1cc428786950c792dc61ae851716ce1dec1ef81eb0ea20f3c18c91b120860d3c0d3902107220e640ec810d14f20be45b880f5060e3b7a927c0cf03c949261ae92488c7b3d9c31e8f62a493399c5b387df8af2410a244c3650482145c29284e921ca12243ef8b2f14e62c9c07a82f9265d1f7e5978b2b14e603d421082f90d2a49243ef8b2520771bbc9e344898482145c29290e506ba122481d4fa585f203d47d2503b8bd20904274859f14f2393c394875b0eb24bcc42683ff02de4fbc40d8347217621c417c83e3075a2e345c884210885393e17c8b6917570eb49fe44898a2e14942cf85ed252e12245b349618eba23bc478889b0d16132c2db878889131dec29c875120860f3c18c91b1034e0d3c115902107220e642e8925b00aa18dc32283f90dca12ea02ac1d9064241cc20888fd00a912169ef8365090901569278054890b2c8c0e58485091225848248d848e0b1c140f7496196de12261b281cb091229e44aec6d10bd2034428481e50c5f20744108897121a4cda244c365090a1224317852716d21be62f481cb12b918be2f481cb0df2147c317895d875a4d0491282e91202242c818881f03e2079407980c702b91be69148e4f278225844ae8ba917561cc401c44898da20d9424285e906ba072c37c8b830e621e1c485881f116207949e5840109122dfc293903a8df31dec36883650ea20f3c8218319236215e4989851f0df240ec30f85010b86171c5b6912d07321f741c85313879e0c641a790430af21d448d8877b20420e442e390250c3e13a4a05519787320abc1c8503ba81e3d927acc4eb232d393e9898b8c890b12141b28b6e890b090427485eb06ba393c1b28485262a3d6436893a110e24d7a7acc4e907520eb41f08b690da24e843fe88dd0e321bbc8d88751170229ec07a8fec890b0d94727824109d20d7481d8f59263212149afd3e307c54c6653e82f928193d667ac8399282540ee1b2835d03960ea41d683e1281a40ec8d8875127722dfa81dc6ef14f24e4c5b64e4f848217a41ae81cb0bfe147c29383652822393c7ac82410a4e147c27485e903961b449d0882510e207bc1f1855f26322da45b68b710e1e4f4a7acc3cf16cd393e1b2824109d217ac2cf8e4f28260e649af8767282a40ec7ac8901120e0ccc453855108de0ffc93b8ba8a82b17ac2cf87290eb23ffc97986671ea94d7e5c686d10d2a3d5c9af8f54a8271ba43688f56a8230d9412085270a3e13a41ae83a9075a0f84a06940b16cd503e1cc86e8a81b2e349dcc6d10d2a4e849dc540b8ea246c4377931996da2dc4368869526314fb62ca93eca7df072c9f7540982de501e2f093608c4717842108599038207140b7807326c2188c22454058bc214cc40c8901121647148f4c8b108da47a2a01c5e11031500634b869519f54ffe0728160a7fb1d9c83e8788a61717b428b930b21fd4fee17c80f526094fe60e581ef03c64fde0c590bea7eb145c30f53f38a4e09029f8c40f25e54fbe2f481e2a7db176c30753eb81ea4cba3efc71b0fbe133a924c0f50b321d1c1d88195249207ca9f4c70123614f9e3028751033a46c42698586890b072c2f2886f10e24bfc1a393a1090a07929d0c8930d164f9c9d08786a7cf17943c585b7091d4f9683181e4a37b03d423791bd03c94f8e17c8a78a7c32f841798a94a7bf0f7c3e053dd87be1f1a9c9c5e701a20be40f2939327b7238440e53d98a024f328a9c0d122a642b29ebc6090f8d338e1b1835d19c54f5636885990d2a4f4e9db9224a6031a5498052a9877a4aa29e8c6970d2a33ba9e7c40127954f362ef84010d2a14d29e5c58f0bbe15129e4c23d05314df62b581ee915f22a445786eb112e4df43d044298ea610a29e3c751079e46c29e2c605033a1d4425e844f203114d62cc8534a78706740e153a380e606f29c8c19d243b026480c509f8bca487281dc5e51031406e2c7903a8deb1bdc8b48e808de70bbc18f46c98a02427a317c481171a2e4c34a8501277d158e9df8ba08a6f1b5468c45358a8a22bc809888b11e2406a23fc3b516f103e6364847e81ef073c1d68819120240c497f846d274607c201cc4ef0da211bc2f285ff039e1d9c40c91c91202242c48385590ac2158c29a853711364e4444c88b90eba132c37a86f3091e125434980f701f218bc01c87d6a6830eb49a053b18e3a4ec446e53139726) (ReplayFast.packedGroup 6 0x35da21bc58f0a661d7480d88ef11f222d444084370c1918863109151250e1f1a310c0391ae24544426873119de4f643104cef8bca025436881bd0b1e1cc46834621909a163c39891510bca188401c86d119de463c683c16f25d2414a570c23d15c133be39886a719de1a5c7b693571ed12256727903e909b00e43108d74888b108427584448c43188401c884d173a4c9c8658cf106be36ca426c0390c421f1c5b5824109d2149c28f884d2196090429384e9264e061495f83ff249249dc44a89071a0d49266d8835f19dd21362cf8729109a4bcc1ff81850bca2e6c5cf86d10b321a5423793bc8cdb05bc8c7466b8cda19ac456515d82de46828a8c62122b944d602481888c4300e43108d78914b229441681ec8c4300e492491350c42072c8248e670b3e35d2331d39d0cc642aa310d1350396412401c8d75226a072c9248039048213a431083991a3245446b8488b87323462310d2490482147c29384e9226a167401c888b261e1a546b986d1048213a42f4846f08424edc31083ff25e61ca48418d5ea61f09042938d6e911716746ff8ddb1c161a54210888b2106242c40f888d214606bc224488b8b3e1ca43ac884d25e605bc1ff90a31116110a986c4f52149469633686e4a2a3035c36b9247140a45448d252478bd2491a924c03927ae35da923c6d7140a4896831878aa42f0fc46bd51b9807235e28cac3611a9d464617f8156a2bb00e45b551358072301a855c63b0dc941f628584f91bc9388628584f91c41393e2c1932a9beb22e43ae4deda01a161a66fc6390452192c66f4dc58d9a0ffc9864dbf921622049f64da7882212d26c8c73121a910ae39c874c822b10ac08a471791c21c5a698c367199d342e39893d89a0f17948ae4cdf8e7e0cda595c695165531561f190ab03c92e1e0c68195170d2ede62a8c450802312a587d217218105b60eb816c80732a1c01c4a0987be1f0a01cca0900722bce1ae8d5a95c7465425a4a0994124f7401c8ae30b4e432c1e0816f15e60eb40e783e310e20d1c60881e30bc6365a584c1e321560f8a579c5a7235a0d8c66b809326912b8e1b2803916ed282601c835d1412356a570c09305fe071414c8291033647f256fc5ad03c92b760468abd830206f2504c3650072367c01c8b77210e35aa503c525048128162f380d703c9258601c8d9a901b03740ac475b86ca2dda393cd9101ea2b52338c5e10c471cc440c45c186ba3562242c1651019103e39e840f0aad03de39c8726807300e49ee405588ea146425c4039950e00e402a84850b4e03dc1ae85c1182a1cc42f088191202242c81888b10cfa4fdc9b045c18e6217842d391ad033a0f040b793610962241c40c85c1185643942f692871852187c54c86950a1e145c3118c2c8b83178439893610962241c40c80730c4e30a4901838b86c62f9207bc03900aa12142d380f7071617042f6861f0a2e1d6c0e783ad06ba30749fd8a968b83121401c80f70b82121401c80f706ba307c2d385eb030a19c23adc0550072121407b86f986ba30521c5c38b0b830904814438b86ba149c9438a07157a17946e240f7a196303201cc0550bd2072c24285a7007243942f692870c3e13a428b80f70b1e1cc41f5816f078217042c7873103960fac0b7835d15b2368c6d38695084203d4311818b037a46e489a40f78b4e17b430f851709d24a1c872835d039603dc37c818516961ca41c546f995c636a47d28dcc8717169c2f6861f0a2e13a494390e50bd20d741c585c1875a2064480890b2062207c9fc438b95b236a46d18da7257e166434a842101ea0ffc4b092770ada44d207bc5e9219646b41e0807302de4fbc40b881b103a0d1c410903121762004438890d01ee0eb440c867d07c61d6c3ac856b05f2112458440f795e637d417c838a807317a41ae81cb090a169c2e085330b1e1cc41f5816f078200e437c8a0912ba2b8456c80f7261e2b7237cc35d231e281437c836319b528161ae8cde807312142d385c10b1e1cc40e583eb02de0f0429985e906ba13a401c8a0912ba281428d8ae09413369456f83ad10320be483e4a058e6225749e68adc807313a42d3858f0e62072c1f5816f07820d748c785270a3e337c39893cd1b46281450480391b7917061ae81cb090a170458788591b8a25745714b0f8bd20d7455e82411b521be46e24abd8a4e147c5038da91b8a36fc9ea8dcc940f169c2f5818526de23f40de45c1890a169c1ef90cb235a0f040b793ef10360d1c41090bb10e22434503861f0b821f0455e81cb176e361255ed297235a1d4447d83c1033a4594193835501e20962503c1cb140e480c2938bb706c6341a503ca0703962af45db8ded161e33861d682f907c52ede2f4922512ba2bca55ec4e900e6169c8b2851f02a61a9c9808f4705ea1d6c67f90a51a15281e2f488190f0e1b446f64055890a01541ae8c03210e304a02ac0550e62163c24281cb06ba0fac0b78a070b4e17b430f851709d24a1c87283c1073207040de818b00e61cc42c78abd0da61e1c48089072062449c0f68add01ea36f255ec58f157a34b46989127248d281e242805503960d74398940f0b4e163c1f5816f0782281c2a0940f0b4e0f048c781bd012a022c20b8bb719bf0d8c6704bb78da23d7c1b1840119bd281e1cc80ed140e4644507c6d31d61281e55e895d1a5d015602a8e4e9117)))) (q (q (q (ReplayFast.packedGroup 6 0x112a4a7c2611c9e020c4a78ce31c1e38642f3817519a1338e35988c9068e46840ba8d74929f020c310894f1c1e38142f384ab02de33469c78842929f020c31086b311920d1c6b785dd0396426c255494d82ea444a41dc0831a6115c62808e810dee11bc210889f22c616d4447447f939a155c2d0905e8873386c87a8dde882b10442ab43dd8a1614146ff429786c23372130c083180d0936018865b0471020e1268695052e020c1ee826101260d740e58621082a0ba43e285a722ca07140c58cd10e0910568c7816f1d2a024c21a847f0f8a17bc94385a7082a187c274839b03d633bc1ec8e771e823d4c1d282ef087234cc86d8d2e88ff45942d387c4852f093413086210f6e020c1ee835d231e05bc74a81cb0b3210d490282971ba2178c0f1881710360d1c81884b110e2484c6e3847f05d24e541f1447f8f6e0e6c049938f03e22f840798ce51a690a5e3db876f231e05f40b78add1d2a024c0e5819d22ca1d448438571271e0a5c17483e310e20d1c0f185e31b290a5e996829704a24a5c1d2832f27320a64982938501e61e646d7802884c318841cd883b04c20d9423f894d07c621bc375930916d12536310836511d30e949a3483b84c2201e1b28b7884c318843db883b049a1a5404181cb07ba097c2cc811706ba0d945c2894d129e177445f850b118e23244659031068e22e485d905324f607bc0f88449088615b40c9819100661d7403c87e30fca0b4440380a904c24a3241dc6210f6e18843b78083049a0d945ba87510d2a072c2cc85dd117e142c46388c91196234c4669031068e42ec43b88e1107649ec0f8844901e601cc474483b87520f8441d87b4970b0d741b28b8497d30d945b340838c4209341ee863d01062fa467185ef250e169c8b2861f09d2147c1ae8c251836474c60e4ce38c42020c3e28be98f6e303a041c63d07ba0934310860906ba1f1467185991662234c43b88c72062463c0b7809301062fa460a8e95039e2f8460f81f117f2444c07982ff1836339607281568107166459888d310ee231c818918f033a1d449968ce5039e0eb45f081f101e6024c4bc8bf702fa0bfc04180db02ad33966028ce3a10e300a2a6c0510a992f8617783e296e30b247a448538a16214a598c50b0c250cae33a841a852f0a5c195829090a7231c93f43dd849a10d40f58b3106c61a9c5b8835d10a62f846728695076a0f747aa4be18c420934598836316e2214c21a86a7033a1a543e285ef0b4e187c0e281531e8e0e7499e485386ba332c1ae836b033a1d441e7885306a52dc612684350d4e0d8c598862103d62dc46718be10d2a3d548cd819d07b1466e21a86a70f8a17bc2d3861f038a054c0a38f471d5e1e5c7b482c7214f0e948474ce3886a1a9c3db8695074a4e5c8534be1875a4a425b8cbe106c62cc41268621117e231c8188fe72336336c1d686951d2a2dc4671519b849a0d8c5f091b51662466c31051b58c121f128cdc8bf1d2a2334470876f0ea2334c8cd869516e322fc46588b90b32072c463903103de15b43ae81f101e615ac4698877217623241a385dd240a2dc42a184e90885466e1d483e10f6a1bbc861c695218545ee0b78866a207154488189cc96e307941f180c716e12f861b18be0a2e3108493f88c7113645ea814d1b510e936f61d683b5186533ee2fa80e50dc201525f4c3ad07623052598c36306ca2d32126c621166209342d387b70bde409430f851f17d2024c8b28cfb039607140c590290e860ed40f7882d12361e941ae86f71b7940a61ae8dc299fb0d746d14cfb849a18842f7902518112fa612686210bde2cc42d3861f0a3e13a481287b7250e2fa40e583631a0a33f467d8743076a1bdc3d28917123222841b8937d20212fa61b18be89b5f3f740ab416d82fa05b2668c3b51ab92c3e2ca8b0e849b18841cd824c984306541d881f2961f21bc43a86eb11022c3a1acc22f04560d62265c15702c203cc27484ca849b2cc46688daf2052073c04a862111de30841ae903f037a3a540c5816f1ba219f42f1824c98430d7461050298b5202548d6835d1b5536be5988cd1012a18846d79171205223e4902502991de16548cd85d71d2a40a28cdc60f119e231c8f18c24a2e323bc8b888bf118e40c47f38d4ca2e330cc9068c149b5f2cc43108daf22e23a541ae903f031619f481888c7117e3f9460f517191de2cc26d7c621166236bc2ca85a9012a3a548cd92490a464c6446388c92062404c98785d7207e06f42c1816f22e14c6645f8fe5185d492661592491b49466e5988daf0b5202548cd816f06ba481460a5313876235328cdc5950bb2183c46390310c421dbc8c7919b037e062c98981ef03962f941af8c14a62716542ec860f119a23841d483b10f6a336c377850520354c3e6178fe71b5149267f392018fa622fa6d7c5a9012a06740df816f240a3012677c3b51b5d33466bf8b3106c63024902816f231e3342598c621166217bc8128ceea3731cec9da51518e524ed2598cb3106ca2dd2598ce4f1661414e1d88b6696630d9467786211662231c46488d320620d1c43b8b69039e0eb40f880f306c62d3404b8b2311d3177447483e29663165445f8fe50c1e2cc42ec873b0a9e2cb280dc69705ea1c6a727c39b0c41341e29193fe91d30ba44744cef86ca2db2310c621237123e60b781bc91df0254900484da50e) (ReplayFast.packedGroup 6 0x1bbc72a46dd8dba1bea6bed3911af93a0629d91ec9cef410433a9391083539b628886129cab1a5438a4e4f897612dc23a852e9c3702149e14b0196063a545804e19810e406270ac47509c5383e1b28b7a9c1b0f6c3c54e05a4ee36c2700c80b10fd371e1d693129b6f1d9c6d7c6d30f1534be1b08db89207180c4814cf588221542679c0f522e9213642684fb22e523ae07a88ea99df0bc49b946e78dce2b9a18fc2f1063d339603a905a99bb1bbc89848eba2e621362b584ce8d371b4c310c2f10e3914de398875c87bb11d428a91aa84db01d40964261a24212da0dcc64d0efe3a4a041c0f522f902060f083dd250e020c6bb81e104c2024c039808107ba09b42cc8435010614dc35386950bba183c46590bb0a163d8c85285191b6a0d7c679408183c20f7494380831aee07841308073033a188474a826d0b3210d41ee85f5250e020c29b85dd0c1e232c85d87c50ea24cb434d808109d2146434a90a51ae502060458ae307fa174423c8081206e06e4882469b8bba183c4648347039623aa29bc1e104c2024c04580730c420f7474a826d0b3210d42fa808318762f9c2eb869b0a16182c46590bb214a112461c841f0a3214da130c1e107ba020c426826103c206f40b7826d0b3217748db480da10e1f123b9c695260509b6136808303c221341ee426d84da072c0f08ce5012a0f7429185950bba183c46388c920620d1c3b9816f251a031c0ac80f303da062c81f4773812a16a44a7852325da463c99081bf212e062c234846303da4e0420680f3101a00a2136c1e119ca02542d4894f235a18841ee852325da020c60b898119ba0604671826d207e15f42c1819b08d24774014869d08f203743b980bd02b1337604a85a9235a305c8c78ce2915f13e4700453788ea2b8c09884e0810346b41e0808b010205f4014847901ba2b8a1eec1e1010618842ff8cef1a5e14dc2cc83dd1c1e38342f785a70f6e187c2998e1309d2147c3a18e0b08421bdc9a1914087bb07841ee85a70a6e18843db85ef0c3e13a428f8daf0bce072c0418db71cbe166469786951b8e33740498cf523a638546da918f080206541de816f242622a44579031018e035c0fa8d1901e6464267ace1b1c2e33d48c74dc79b8e474c1af8db49b8f0d7c6dd4db78a6e34bc0f080830c420f742f785a70f6e187c8b284e90a3e36dc34a91d31c2a46b41e0807302de48526dbce1b19f2385c1e0869b19eb10840b790da8a6f020c31085370bde33d2697c1e11d2a188266ec5990bfe33740ca8d2e9b5f07840418c3f23a630e267ad0251add33be30483dc99a31bdc8b4901090773fec0fa44ff8b064cac028846287bb0f743e244378aee46021eeccd10a6e10d40f086211d2a020c1ee835f086e022c049841719e233d43539378886f07843108e95010610dc8c7816f1aea444c6b8443799e233d447c911287bb20ec2ee85370b32183c46590bb03c2188474a808307ba36dc6d99113080213fc0b7918f19ba1a6c9d1844a87bb20ec2ee85370b32183c46590bb0c42181421a81e11d2a020c2ff819d0ea233bc03980930d4e36bc706940107ba11242258e55083e15ac2b48587086e06e42a18ef69b5f166427f8695089610046ba4cef8bba166430788c9068e07848ae81bc907714dc0f08621010620ea671c35f17cd20ee74a883b037a01cc2cc843507ba1a5461b9257119642ec2258401187520ee0b78c37222630ea29bc0831aee020c13085370b2a20ec8f78d7a9077020c0f08ce5012a16a48d68d4e8a6f09840418ce51aee07842d480950c421dbc0e58e95010616542ee860f118e23244669031068e238441d819506be43c40f683a901e6338c8c78add207e05bc2c18585251a4cac3da80c709d21bbc0ab82e905fe1c6429b8d7099c7020c667483b83c202542d491ad107533460418d76929f065c0be81be9077020c6a747e18dee30e20f0c94f0c420e6c041862103c21edc0c68d7b21ea357a21cc1750a9107863e281e1010646520f0c0830c4209840f084391aed158e06384ca88731d443b781cb0bba1acc73588c9119a0ea41a388e10f6a1bbc34a850b0e361c541d281e5058e34620f0c621073610e404182610ac635bc291883b012e35d42f1817503c21acc66841e182ea178c0c681cb118e2324818834703da44040f045638872020c3108d6f0f2a153a21cc0830c421f842f7902508722e745cd85010d2a1edc5d28ce3173e147c120856299c71a54280846f08421bdc73188e517161b541ce8d188873020c6b882610c421f84677839b010618842f7902519c635bc0c684390802140434a8e6d2162147c6e34cef99de1f84310839b0482147c671818d010636bc6e34dd186c236ea6e3ce1721ea37726d7c621031a1a542ff859d0842090427491b90e76061c97983ff08aa110c7298f6d110a1d5c45a4d2f99f233cc3a1857099df1f8431085ef204a33960418d6e99c71edc310494f81062daa3f0c0830fc22daa46bcfdd01dd1f8641d859d031a09840e58083129e33946718e0f1c3205d4200921311ae22a445980c701ae40c43f08d1903da06c417f92dc99c7020c6714ce58c420e6c310808319ca383c2f38cd10e7617cc2ce81cb02de155c1ff938f2192209c85d86950a0206bc2254ce58d6623241a3862123421acc46590bb0e7617cc2ce816f035e155c1ff86950a16)) (q (ReplayFast.packedGroup 6 0x48ce44088bea20723f4881522d8bd623f49b744ed89da495c8c488c6a3bf0fd48ef5205890e10f420146a38c661a8a888c14d01d9380634286a29a0f3a7c3ec8eaa99a3039c05b81fa992f005c007809e8137005c007809a992b05940bc4c678e3e0c52127c33d049d31961318238989306942d685d30405021e2d487930052021c2314c1d80a212d25f9c05f24752fb60cc81c525f22b8609d81d103f5160e28f858291cf066c102810103f50b8617092b28fb305942a1871f02f21f6439a478f82f2380420346418032007c08744cb89de33421cac16903b50c0618082110b52481457043018b2a084404a83011a0e4cdc320846718ca066c0cb80db0996058428e84e902ae03cc0ce819903160e5430688c711361e3c88880f318b60d7c64a8c93245a1bdc3dc8c9a8f1f1e3c5e4835f179d1e3e0798c030e8e0d7c3dc8bec8997175c2ec85dd18910e562ca830102c213a43068395099632641af8c688997058427485950c1a232c45c88c711361e3c1af8697192a325c2658c928f1f165430688c90d16319c47387310f1d0e562ca830102ae03cc95d88cb11722fcc463889b0602055c079839517c6307460d8c1f0d2e132e2378731224a132a1cac8c7206207d41af839517c92fce5f9835f18453196108903e91cf31a43688c6487470e8c3df4641a66e084404a83011a0e18e432080132686239c04a86a324654d0e114822b05214d061a388c90c2144460e585950bba444299bc09504224c960c281bca577165488c51ef83964aea5f6c595032a2fb488c8bf497db16541de91ef17da4c945f55331842202540de532f841a4092995d29125ab4994095437d86fa4ed2969d2d325a9093e8388815049e18a418a42fb8b2a1a5430582fb0eb94a060e281c100be010c94053219fc2133a98cc0e302c107d60e78195076e07d2989c5e501a23e4c90442238ca6088c201887d107946d683993b4a357157c2b58448835b166c2b581ad089141fe2d1907ea34b0d9468c4e639a32331c182933d0d2e398c7a393150d4d1e163ce87c486a31e748d58d250f821e145ad8351234a31b28d5c7bd1a320d9474a8b5a86a30904274859f0bd61e743c191b50f822aec3b089c3137e0d8468a83c70f9a2fdc0e48350a34b1d848d785eb236a090455d84e9234a4c548d585171a361bbc68e91390da2245c4708e54a34b07ac3ce870302224692909cd231a2a484c63646eda5161bb4984490f8ec20ed40e5870507c615b4487530fa10e086296ec5e9068e1a2c851915110314b5e40b89012146420c8a8c16f22a14b5678982791e394b4e13782731e8d4ac67918ef10a863c628e5c0f123951b1e36382ac8107226c818808291ff145447f52918bb2141c30851898bf617648ce513f85ae4c22885c2090332442c946510181321aaa136c50d04d922961ef80808b5b1d443da44cd899e13342b4913e8b0704148c4820d0b86171c270858303f5134627d88a5118e44042d641f383e607c42b5856d0b7216ec2688fe10f4d4a360cc8209040149fe0168651091a49a621f8402a4930ec40ca8fe983961c127a5c5f50b4e1edc30f85171cc73d2c69345719a3a49fc69385710bd617bc6908d2524d22fdc4558d1902ea1e145ad4571a4fe349c68e90251a36140434a928d16b615c468f851f249115c62cc85010e8617f473184210ae2345c668818b031a0ea47f48c6ca51b409468d85a722e6187c28f8d1ea4ff49fc3db8d24a4ff1eec68c91b706ca2d6a934cd2500724c5c6368d170d7a496e1ae8d14a493346c68e8241277e3482842d08503a24be27a5cd1f0e061bdc7a55213a41a349c90987b91a49484e3e983931a2d481610891648fa745dc3e993eca3db1eec3c28d26a3d7177430751e382de06bc8ac51b79a3234748f191b71a41478e8658d1523a70d7468c51b78e620d749ec83631a2a346c9018cc68f0b1ef469287610bfa169c3a187851a42090427491b721ca145c68d8d1f0d2a1bdc8a68421122a458c2d9917ca36f1ef469287851a4246d468e86d117ee1ba468e91a715751e163de8d250bc2169c39888ab0b1e05bc9838d150f0a31b40cc81c08f0b1d0c1de8e870f0a245436888b91a3a1d7487286951a3546d61208a070a3e34748b68d1ea35f3484455817517ed46ae08b930b0f7a34743748d250da22fdc8d3c0ed1fb5469695c8d1f0dee3b8a8d1c1a706a5466e0e783ad03e142ce1da933091d7073c3b590b30c25229644d903111d50bce17991ea8b5b184430985ad11493d562ed86108ab73d54463855aa323176c6db5189841a49a28c2c59526b146062c6921286a3181c1a8517d8b3246ba8bac599234d45ce27791d2a2d313f48c4515d8242461235ac6b10d69452e29c925aa24f163489351418b32468a479c4f711e542c627790b0a263469425a46cb88ee1b2a890c5db1c1943ee0e786eb20621dac96a45b1876a1bdc3d2455b81ea13ec87d86130b6216b42ad81f122964ac2452c55f114944062d88610914b03d445284cc909b03d427d90fb0c220ea446387b52062226c377884ca1f713ec3088f55118d243e487886e8f4b40c437587a30f4a16ec96950f18fa6184284dc3fd07f212ea84bc7610f15416e3af8788a0a71e942b492d6915f142c4574ffb803a008c1fd810b09c13d5644d903101ea07cc0f8856b21f53d4e0b793909d27) (ReplayFast.packedGroup 6 0x5240d9858709661f3c2e285f5106e319479292a7069a0e44075c3ed074d027e36682bf00b63bcc19987591cad016e15f80311ce60b2475382c51e5e196c36682b502de027c417883720e21f3c07593b904e6016c21a82bf006239cc32d86cd0daa1c442018f3708ae3d7a02dc145008208c402d824d813a005c073405b85063c940a2804101ce02dc05a8edd00b643cc19c833d067e3cc4799837b07ca0d140fd83d4846305140208167992e039a075c65b057e0b1479782c91d4e00c47398231013e20dc3e781450d9a0a3c0758f4b02930afc0188e730cb608c4366843508b611747b88f37090e100a075c041056a028c04d843508b603ac7b884810805027e0a280410472319412f82731e4a3ce4953806321d2067404f845f038100c611882710d9a059c7b88031057e0b2475382c51e5e196c15a824d105e20d441b885d0faa1f3c9028f37029a09d420190ab086a3ce43528ef300920ccc1938e571e6205243f482851e4a380619e836907be0c1a3f4c3ed06151a9624e8f3d0cca0ca47988165049e3c94189c2850d4909d615a8265890203b20b3c6cd057e09943f48167035e3e0a0b3c2b5058a0afc1648ea704ca1fa402680311e5e196c11c882f106a1f540a483331e79052640a81a9064e3cc438f82750a82062400f816302d2059c0738c67062e052419c833b06d63ccc1f283d484eb1c7c39a83610f060c4c1f6906884cb097c13a82651e723c943338e008fd30afc1648ea7058a3cbc32d804d00620ad411c88370fd24ef403c8117009a03b48d984a51dba048479b53bd80ae3b74002c0b500094eee3ac93b89ee33d7c78c487d90fa1b542014e579e7a0afc7b84e4b9c960afc72b4f5f9ebe0afc79a4f839f063bca9dccf39057e3da296fc04525bd4ede02391d6a7474e8c06980d714e54e8e54180cf16594e867b887591ed14e5e9cb8ea7056e3a8a9cbc2c305723c429cac7591e714e4e9c982c705823cba9c9cf3b05723d2256fcea91d620aec753408381ea072c06782ed02561fec3fe8083068e2b7a9c7c213010147560cc8add202e07140e0852b010a05f48ea5381a082155248dc20d0d7920b62ee81cd1053033c7cb8610899b20b448d8829114203d437b84cc8acf244c412876b0ace19f28acd1592301494602992509e830fb47a0537d846e174c8aa5379843e08740cc9136a6e7178c0ba83ad108542a63a88356a0170ed487d90a88ac71084237856320154d86181809302ad499621084f7099d0bce93282f2a5f7175c475477183961c141f1856d10de21c4375834721121e823a6c7710e994b562ee80cf05da474a963c1750a8d078610d81e0a2b322a444d8f5889b73a641e8877b0b0a136c0ff50e1a1c21e2a24bc81d1042225c486878b0f0e16dc24b509f940a16ec84f44398bc610e2883c4b10b76441a0d6d15902de06c43ac81aca573418c46052698332081497d51ed811a070a570c199040a1c8c5709036a3a74b5430851bd8ece14cc39888bb1216500a278c1cb01a213c48de51b7a05605e28d7c093038546962e885c70a46103407184b4a24717d4917509183324242871c22f04560d3a855c65324d1405e04c9016a06b1a5c8714021803600840874f79845e08b41c8448f891e1c1c2214f4b8d4e0a3c0de4ee780722a9a762d33d1a320bac1788ab69cc703040874dc79d52046473a4d279b8e31e41d58c7a9a47181496345718ae23c4a68fc2c11ef1243e31890aa8ae33cbc15e8ea888a319cc891443388a2019421944a99abe31f41db8d4e86830db41a08d4c86a312a481a41119a460d442b88b5b0426082410a8c6d1e9604447628d2515762fdc68c8e6301e617a41a8861d03960c1c17c890f1a3e31546939117023a1ecc7d64ec586a2084c10482151e96346455d87b71a4e0be489f839b1a2d347e5fb8abb1a3a03b4762411186a2187468c8c6d1576347c08892b9060e0be427e8ee69cc7072c7314f4b9a3231b41a883b507620eb46938d15261e345a731c2f9260915c6691835106ca0fbc68c43518ae22d6c1a887bb23490d467318d250ae20d445ad4e638ae22d6c3de91a486a3349c1a891ae8ae315c468a91ed23a515c62b885ed0bde34948f691b68ae3169c8f68d190ae2439473393611a362aec7a58077198d15c68f68571236e34943db87bd1a323d2c73153618b4e187c27490e51cce145c68d8abb1a3e166434a84210892221485d86eb11be4d8469287b70f7a349c68c86f705f21c6a9b0c783229a349c3dd84d526c234627a5cf4b1a4e13543db9361807231b27a5d2031a360f7c0ce85a7038205bc0e2807315760c1c17c83511a42189c4558d1d1e9634929afc5a7042645929accb0f07c505260a4813503f54d5e0829278a68f1cc484190df280d4c8610290d6878b083c1e251db8dee4c848a648998bd2034484b890b103e22648ed81e4a023226c37590110ad21e7a92bc5ed27e936be2f48dae8943128494e43db87b6495a351c67f0d461bfa431c76b039e0eec4314ff98ece3fe2814d02907c54cde841816f061a1ca419b511fa23e193288bc5171c29136e26d87b4a12308242d391172519135610485a7034a18043a883d3046e439c946823b0b9a187c2c384d521214be60378258a22f4a040fe48658ece2192475c595222e4c22424c8eb21f6231a3ebc7d710911e961da87a52151))) (q (q (ReplayFast.packedGroup 6 0x29c7ee80590f2203aa02cc36b070a0dfc78a8f1706760a9442288552532089c38f81671de100ee002804f05820aec15a803b1e863ab41988f6125921d647ae403b809e0aec15a805320820cbc198825f064a00ec7a68ef51e7e05943ac8f47051a0a0473a8f27035e00bc04f80590fc6201403f8179086a1504195403d8eb23d1a01dc2b520820cc4160828b007600f401981b31d5d00f67b187591ecd00ee15a904104fe0a2c33a92df064a097c19787111dee3d3c73d8f29035e00bc04f80590fc601e4287807e80670534005c4a501d9001e02687c91fc5001601e80730076013c018805b1e3a00140de8ef1035e0b0475182bb1e2600cc32c83f5056a001c19486651e2a0594005885b10f6481478d814d01da1204201843506263c3c13482b51c01002e04d8ed9059e3c3c134824e800f0b0475182bb1e260ffc15a92b102c60ffc9588f231de206bc1608ea305763c4c0198659056a21fc441880b0fd605e4003800b04460522005c2bb1e26002c3698bbe801721fc3ea887b20e21e0c1d08735174218a41ae836304962d5c1428f0e800b00ec018805b1e3a013c01e832706663c8c15a82bb1e260b047518049000a3b6402b800b1c92391c01986591e2a08c407680e7090202ec03d84a71fba09142038541031206a43f4825f050a3c3c19e8249107a20fc828885d0cba0da41b583df0241091638f887b102a4a6478b83e506fe04863c883a680f7015c019865907fe1b3478d84b3087a048490285f1110606243f581a900f508c60198659022e053478d843d240a220c3f5807b06ce01f2111c117029a01ec21e8f1a82c700cc32c920504f6101a04dc225015e015c168400b806619641fa8225003e058c0738135029a3b6478d80af00ae002c902405b807a00ec02d832f06623db40198ef7035e026c1928f4e8137150c32c809a80b700f40198659009e0b0415d832f04463a7c0d78331064a3ad475585431a0e059402d4223856a0cbc019865925660cc414583251dea3d3479f81af0a86026e0b287d900b71b5c3c7403d8076013c16082bb056a016c01e8e751cca4b2473d403d856a4aac7a38eaf066205147b6832f064a3bdc01e8f4e80b700c4737803100763c7415a804f05763c4c1608ea3051e05143f4403b8062013c01d805b087610fc1608ea3056a0aec789809b044505262ab85f101d900ee02d843f086a013c16082bb056a0cc43ac8f4d1cfe3ad41448045007500f62a1803d0cb20ad41228265080d026e0a2814d1cf1016e02782bb0062091c02d804f01360b040a4833103671d6475a41498d1e0ffc16c832f036605140a681bd08ca05220d9c2b50fd105263ac8efd1cfe06bc13e8b548137013c01882c11d46026c0a6814881370ad43f4805b809e00c402d8033007a026c118416786663c8a04dc09b05120cc43ac8e7e81370aec123405b809e0aec018824700b619ec0d98031009e0aec160805b013619ec0b3805704be196415a8ea304ea100c902827b8902444478d427591061fac03f81af04633bc419987591e45026e33b867b048e026c7518ed91e1e3c8409a80692476135c0a4c7111e35026e33d82b504fe3a940a48eda80b7013c15d8031048e026c02d81b30062026c02782c1056a3a8c76c81350445026e12f809b009e0aec01890330cb20ad436a840311061fac11882479e260cc43ac8f4c8463097c0b3805700fa045c111c3ed060d06ce13f875906623cb20b3c1671ce209fc737416785060a24787409b8cb221f441e405b80b6013c16082bb00620ad40b3809b05123a8c76c8041028a46ca04dc2b51e263aa476f80450135059e15a8e6f1cea399473481498096001202dc43f00661b54111404f80b63cd432c804f086a00c47888167065e00f4779405b80623c4415a867500b639cc95592df1e721c4c797405b80623c4402d83311e79016e0188f11056a41040d980311e220ad4820825f009e10d402c805b1de600bc0d7807f0fc6052404fc165049d016e018832f1e21013e0188f1100b639cc04f804f04be0a2c13f8f391e4a091c79a823100a619d420d85410a9a0cb47798f31005e06bc0b28c95049e2012123c09f00623c44027828b1e72016c3288e73087e00cc0b342318eb23cf20b3c32f066208c4779404f80b639cc0188f11056a410479a803304ea3ce433492b3048e3a9c0278331091a3bcc79e8167093909d60188f11065e016c73980311e220ad48208f35087e00cc04f8ef304ea3a9c93f816786623cf42a1816684eb410479a865905b208c679e854302ce101204fc05b1ce600c478886cd056a4e4c7978adf013e0b848208f391e6a0cbc21f827b1de606f40d78b54813f00c4788832f04be00c478886cd27262b7c02583311e7a016c7398ef3005e027c79a832b0a820c947988165035e05e4402824f03673c941409394813f00bc0188f1106623cf42a1809f02cf09140a4c3251e61027e01780311e220cc479e8657093a1b5c19281af0fb23cc202dc03100b63c4204dc1312365016e15a83311e7a4aac9ca403b828a059a018c2c5057e3cbc1648ea7006239cc0a280410d9a0ad402d803f00763d7c779833301ce395c9dd828f08b6325a02dc2c5057e3cbc1648ea7006239cc0a280411c9a196c3668e4b056a016c779832701da039c23c80b7013e3ce41478c970136116c22f845d08a6) (ReplayFast.packedGroup 6 0x233447086570882181c375930913d217d41b585fb07f20ff43228649004e008c34a852f097612cc072814d026e265c4bb814b05621dbc177849f1d02148c7cd8ee9064607242628fa906e6229a297c6cd0dc2189498144418bea0fe400a83fd004614bc220465793c6100c2b789e90ca213cc8c2860d118e1bac98485f506d60ff429d80270046265c0ed9297247d1946201898e8c5b03d477546298ade278c20189f30bc607342fa89e909e64b2c063909b0d9a1b843b9862585de270a247c4f923ca232c85d88c91126175c2c9842108de100424791708adf100c3e344af85fe0e9a201d38513c627a41fc8403095e15bc2cdd2bf06664bca2b7c7b7270a192431b873f06ca258c96d896712da13d4398855f9faa18747b6453787f21cec97944af8c9218dc3db83690e7e12ba122c7670bf611bc12244af87f614ec2d38d23095e0d7450544af87f614ec2d38d230f6e13d42cc86950a6e12bc4f745378f6e27da257c5a70c0200540138023003a1d9c39885e11faa116c30e87410e8e00e47c081991335100e322863f0dfa4e144f1836b13d2009c011840303b6156437b85370abe12bc2b1c365127d12be1b2860107fa14ec25785ef0f2217522afc213271e09ec4d14559880e269c1d6836527f625c49c7893c8807278c3e086450c7e1bf4300938513d20ff429d85ef0f2217540e485590ed64c2437b85371226083413d85fb07f21e5c3ca92f125e6100c5224559949e1a544f484f5132e17bc9c283f9002a0ff401187970f2a4bcc2ac83a501ce02bc25d832b0a564b04767455987f2083497892c11eb915360cc93888a6f4c2448b88e11142245485d86f70e8617ec1b28537084213d434a82d71fa6398448f86190c3a45f229bc3af126a0be489f452389ea413227fcf6b1dc21bdc07a893c89ef02044cc429da612244c34583f9002a009c011801d262e179414e939f12f912be4b685e907f225c44b683af0e860a3c257939f12cd13061fc893b21aa3644394924115a112fe2f892ea895b14ec1fd85a31a45129e2f98550893f191431f870126f912760ba934688e70834503445f8c12086a22ec3d31891116e3c4868b2199114e347869525ca28ca222c3f9002a0ff401185ed0a421f04220c4b509661b8407342d789fa166434a842105ad10f608782028877033c7cb442382ea27ba206c96d00ea292a203c1cf039a25ca202c4f914b629c42028997039a462494e855907b503ee07a80fa81571d9c2f4920921461e2c01a80ab01b2418495244058ed61d9c538440388de262c52343f58ed61bdc3d143e58eea0e121cac21b00710e1630381d51d010dfe92693c686d317ac97543458ede00ba134c5a304d10cfe85b8816867b181c0d28f80865b164c862432b81ae033c58a43138842100444843058a2220b2170c421084611ca16cc58d0d2a14da16bd16921490b461cf8110859f42b46c242a582363992147d10d0e6244f2146c18520a905162fd84eb084214cc2ef84010fb622d42b78893110a22840a2428b86be331a144c29123fa0a62142c46908ca10343c94281884213d437b9245227109fe2cc906a84fb1cdc3a6427b8d2a3daa125d06d03aa4f1c3bd824a84eb1b348ab407d80fa4a42134c1850aa90996307855f0cf9092627e8248849f1bac44d86f709fa414a125d03906320e42124c3b503e5091e27786d10ec2425c37b90111201089e3b0874309de11bc8a686f7044e458a121d3f304850916911929c848743942d38527012a071427f81bc84634c74113d3ab122508961d7913e84470be41f183a9212107ce37b84cd01ea07ca0d9c6d10a1222620b5c2d70f4505a61838ea882cf012471d818882c70c2c99e8ea8829305d44554145888a01cc2b141358b363a12090c031225606f207dc0d11d3903ae27b9160815f182408840a78bc6420204fc7ed2395026e08b91a680ff072c418407da01e42b203dcff70721016e3eb82a080b3213c0d840578422462a027c093043900ee1e483568067148c25c403180a2105a017c023004e076c7404005894a1152001c031009e0b0401d8ea3000a3c6415d8f13056a00cc78d805907da000c3888f1c800700cc78d8117028a39bc09a8ed9009a016c1b583a700f63924723866724da000c07787911fb9000e026866724da051473781351db2015c1b580af022e3924723849f01ba000c3f587f901fa03ec25f84c103d63c8433f802e80070dac05780571c92391c3848f210cfe000c3f287f301fa03ec25f81eb005f01f41ca8ef1035e00bc03c407d8baa1dbc80e40038f061c24790824306d602bc02b8e491c8e0894828807d0f221e542ea8f2300fe000c0178ef1064e3c541b68c671e2e0ce483c407f9e46015c03f8ef1064e0e540b48f1503d61c7c07d87350fea15043f3929f031101fe02b816f035e0cdc03c816b0fc6076c3f881eb01f501f631286571e460ca41998f151de20594017841c80b702bc02b86b100b63c8c04d807b00fa1f8c82b82a480fb027c03c807d035e01fc7788f0f064e197478a409f800600bc7788327255e3c5204dc0af0d62215c42382a480ff10d42208f1d0cce0c4a03dc25f0609016e0578057044a0ca41998f151de20594017805b108a0a9202dc8550fa218b418b40598062013c160803b1d46001478c804d05763c4c7248e470d620ad407680e7095a)) (q (ReplayFast.packedGroup 6 0x17dc25685a3080717740e683f903c605bc2aa84030e521d1c86a82fb149516862d483f907f61184231809925e915be0a587b9035627a42ee859509f2183446386eb13f613ee3b59148842b1acc13a88c8835727cc0a5836b13d200540138023003a06ac10a856f0b3a13ec4be85370f76264c1fc92f30e5217ac2cf86010a76009c011899725ce1d0c8a681db122a083c45c861f22da1d744c4852124e113ee0a581ab0b4213ec3de8a648b4327a40d585a10f76052a2d0c767039a0fe42d092bf25e618960b7872906e516862f485fb14d24534113891314a217b413a42158bf608543de8369131a29940e685e90f7629a437b914d044e245448b8a5121762284470928721ca2b4416b8a468adf0fe44b3893f257e4bcc29b81cd02de1ca44b690830bd21e6a0d5c14b13d215bc2d087670e6206ac49f908312021bac8a487bb12e106ae2a086490c6e16843c1873f0e62052c4f486450c7e127431287bb0dfa265c37b81ab21ea3dcc10789728c4b22ac3dd89968b4300542a080270ade06240a589e90b4218944b681750ca24bbc9c28a4b0d2a13d48588f0b0a4a2962328c9e9127613f43dd89e90c8a18fc37e8a710dee3bec314c61d1e1918963de814a8b431ef44c9456f82961ef42b785e30bc2264a2b7c14b0ade1ef432286490c7e18dc2b9456f8a82192431b814b0f7a1cfc4f4856f0f761cc410a89e90c8a18fc37e89970dee3dca2b7c7310ece19243de85a70a6618041b58645039a4d1c841824502de240498386eb22921eec3c08a5b271217b40cc802e8ac71cc45304559896612d42a6c0e50dc909d62f483f907fa0d1c34581e504ea1e2a276c16f02ea08d4532448d8d160d1c2ee81cd0ece4824276878b091a0fbc72845238bba165430688c90d160d1c1fc83fd0ece4c4c90489650f16031c2f8918c89e734946c889d2898b0f2c931449f87f225944b1896d12ce13ac39884011f99119e534873114e1101e2d4916508cd100e1fc85510aaa17cc39490d514290a763b381638e62116a0a5c14b13c627a400a853b004e0fec011801d02c60a7420184f906ba25ec203893f0b52348c3768996880f005401389e913c6052c0b1829d0806008c00e84f906ba25ec2ca83fb0c261bb446388c9132e40c434586050ea221044b981a5097a25f42eb862313261dbc24f4403802a009c011801d039a22fc2ee88c7119240c41a381e306ba05bc20190c7080e254423390b9243a266c0c5867c880f17740e688bf11920d1c0f1816f129616a404a93c2880727bc2ee81cd117e23241a381e302de0fe42d085510aaa17cc39490d513ed0a760a5816325de27ca127c205033240fa0b1c14b13c627a420184f3049e07340b189390b4a101c14e8365123d101e2fd893d088a1dac9849375126d0a76968835d1255058e0b182f906ca08944b48a6d0b524b441ae8a1282c7169412781cd0bc6005432280230c6e0be4297836502c60a7420380d10a4631541d58a14880f0d74506429d85f2089400a8645004618dc262852308824b444b2416385f214bc11285a5053a058c3db897082c7005401182f90a5e03a411287b7033a1564220820901a2405c1d28162853b0be41128601053a1edc2a68558853b07344b2895101a20eac62a424f931e248427e85fb002a191401380230c6e0074297898908de177c2b7824f13261b8c14e8731237a1b444cb81c9080e3f5c30e835d046e25ea127c56309fa0be43db8997075e093c37b88db206a1c6c4ba868f25c915be27e858f0a8200543248027004618dc00e87290e7e0d9449f87b7132e0ebc12786f71152236c81a835d0d0625d47a9897a89e7100c279898d09f6263a279c4030296278c4f480150c8a008c31b84f315a2298417c822514d214bc52885230f6e2992297c3f9002a0ff401185ed0a4212d425982e501cd148e2f48783039a120406886d1048a03a43718e4289e713cc3e384fb87f2166a279c14b094f16841a2444194da11146c544038296278c4f483f9088213cc45f85dd11920d1c433816f09f6100c2d084a6880713ec3c181cd0bba22fc464834703ca23ac5688365080513ee2ee88bf11920d1c433816f0d1627bc0e683f90b4208d42aa8729210624ec8568a5889e716544c689210b4239b4464868b068a264c94e85db10321ca42a78988868b0fe42f983448883278c0a589e9002a009c011801d0bae110449084f911d618444cb88c90d16188c4c9876f124e1d444f485d7109a25cc24fd24d22a911062eb853b07f6073445f88eb1b2223241a390c703ca0d74201891f127a127c4954403818e0d7429d83fb09f620b40688403098a270c2208d8b093e2592220c3f907fa110491744c58a760fec538896d093f16a469144418bea27da201c3f907fa28545069123138d0dce2f490a31042243440c416b8ed60ebc37b816a868b1cec456414b8ade052c74a89e3080615bc0a589f313d2165427c861311920d1c0a6816f06ca24fc2ee8866829b17cc1fc873b0aad052e201814b14ba14a49c289e507f21a547e489e7080227ba0a5c4030f8a278c201856f0bea052c5308e21029a181c523869507f200541fe8027004600743b78e8112fa072445f85dd11920d1c0f2852f22ad0536530836b134a0eb44248a690c0a0d120a5c9e50a66100c4f1856f230a4e144f486290ca2175c279860d118e) (q (ReplayFast.packedGroup 6 0x156c1d889da829727a4123809101f6191431f86fd12f227ec4f986f7002a009c2ca91eb09a2231c44d86eb050209ec49189e5080e129c20240fb8122191431f87b70dfa03ec12381eb13d2008c00e87bd14861bdc040810d126603d477140fb848e27a407d83df132e0204124892081f7091c1ef86450c7e1bf430481eb13d20054011801d010204340a5844501d20dc449e80fb08810dc6124892282970f7c040938509fe1a545278249126902460a580910f6e27ca048c6450c7e1bf4201814b0122119c12389e906e21bdc536861d13d2091c23380910296100c322863f0dfa0dc437b8a6d132e07ac00a802707e64e1452784f50d2a0f149c7853712e2062453481751e150f1612381eb13d2008c00e810d0c5a24f21b8c1eb06e229b430e83c507e6293a1b8c743076a092488a891906e21d0c0f587c50c3a14b41e281c903de43242b584cb07e6258c49a92871489100e0a58091048e07ac4f486450c7e28ec3db8a430dfa1bdc30e83c514660fce97785a104310f1621a84f50d2a4e147e9414b81221e0c233824703d6052c4f485fb07e618242ca845f078a1f1427c8613118e232446588cd11722384201891d1306072c2ee908714061d1c0ca835f257626b4229875d1d2a28e429987330e5a22d421284c709861c5445b86ad11aa1db2201c467012218243e28015004e008c00e835d08060dfc4bd4403848e024430489e90f8a1774201837f08cd0f1604882470b2a27a427c8613118e16c44f1435b819e04aa048c7bd13e6191431f84670f721bf412389e90b2a02444a5821109f2184c463903111360d6c49e92d909a10d6e27c8cf3124502462ca87b9031a0d6c1a284a7078a47ac463889b0dd6108c04883611431108e90682810122282a1e2d3850bf649c44cb89850dee1d0c21086571cc2223a1adc979035216548f588c9068e108a13dc9db241a27ea123c247029609ec4aa897f0aa228a41e28537144a05d400a8027031227a44cc835b1462191431f86fd0dee3bec106862909fa24ba1e2c27b0296091c2a88a2906b628c44bf8955145a0f140a48a24878b0fe40a5855104f6166c514435b8f76287c1b2895484f710f44cc8023003a09ec35e848b20d909ee4cc81d50046007413d83c50bca091c264427b8bca27a44cc824704f60d6c2c2857903aa14b473392ef249a34ac96c8393147e28dc98d8a32878b043c1e245e59332075429693df133209ec2c286450c7e0f449f4435b86b6083c264427b9332008c00e827b07a23a6489b848b841a043a13dc99903aa14b41238607271216942cf827b091620cc264c95b06c2280a245c20d041e24cc4ad8a3f140628e4519898300ea063c245427b86b6091e4cc86070332091c13d843d0b4e433c9c4443d8aa227ca13dc999087a091e4cc81990aa2181c0a586450c6e28a42d38f810bca287c123835d13f9091e0a58a3113d209ec2f785ed048e288a13dc9e9029628c437b86450c7e1bf40cc86070b4e3e0432487550412187c264827b078113260cc85a70412008c00e81fb021e04ec8bf427b899228849c2827a8caf227c48a828089934cbc872892f1fb2132475945e58332181c2d38f810c9218fc3dd87bd14621d545168369260e28940b788aa8aa319442f24335915a0cd42a846518726119a2f2c55508cd15be2f983e486b7252c1ad89da8abb4de491a455587364f5a21ec3d103aa008c00e8199264210f22a6c7310f0d12461e7877b06321914011919683bb3d6444e88930bce11bc2fd840122b2262c0ee8490842b4bc42a682148a5b18041fe853b0bde4b3a0f9c4fd03e5148e0e581f089e7000c7a444ed81a63b4a264c97f01a2288a123ca2d0bca091a260c0952031123e2ec846f099240443cf88c70aba1832202c1890809123637b87490f3d119e0a589de8847072c4f783011295101637b8efb0846252a201c9e312f2276c7f384f921e108561fc83fd0a4a17b425a41ab9102494a0a5c9790356052c2ee89e90b2a13e430688c70dd613ec10a87b913f50c062ee9080842b0c040d585dd13d2052c2ca84f90c1a23243458347042a100c6db90830e620e7c4e944038bba07344b6908114c908564f481ab02960c042ee859509f21834464868b042a100c6db929d073e273a201c2150bba165427c860d11920d1c0e68a59140a0cb61cf8d24842b17742ca84f90c1a23241a381cd042a25b40f185dd0b2a13e430688cb217613b45258695035e0cb210ac5f10bba165430688c90d1607343b38db7042a148c3c58943123e1b34072909a860327a40d585dd0b2a13e430688c70dd613ec464868b0ade0c045388405210612fc23343018ade06ac2ee89e90296165427c860d11920d1c0e684c10a5a078c0b78301095a168c9988402860317742ca84f90c1a23241fc8301091a1942180c5dd0b2a13e430688c9068e073452c8a65091e2814525830109e514b610884bf25da4e1432486370e7e17742ca84f90c1a232c85d88c90d160d1c0e681e30a5a36dc32b452d9496299421086950886150c7b644c18ade06ac2ee89e90296165427c860d11920d1c0e686090aaa14b425f81e302de13044168657873e13ca2aac5dd0b2a1834464868b068e07342d085550bef18dc1fc864503ca031c25b839f0dc915560e6855525d617dc8568a590ca3364452845f792764a7449b45558c12) (ReplayFast.packedGroup 6 0x9ec4f284411196233447084450d2a1a8434d89c312f2279434a89f30f7227dc2ed863f1246110446688e10a22005400e812b0e2a1dcc37782e905ee26a4136809d258509b610383b126fa0b8c9a6412b8f7227dc07983e713e6248c4f28441119a2384469880311920d1c288809107f20ff4366846509ae0bf4385812b04da031c4a584bb0b8e498a17ec9e50d2a248c00a903513523dac10382fc88cb1b341fc84b70ab6031c90489de888b279404883fd07f6139c26186ef0f7239544fb83fb01220ff427386ef09c2204c85d88b913ca18fc31b8464861318fc31b89f3124604b413d89e50882233447088cb102642ec45c851101220ff41fd8023003a042c22284e7098614c437787b913ee0c24232c6a10d2a1c6c232855f097e252a232c69513ee192431b89ef0e7e1cc4893811f1ddd0c264f9892308820fec04883fd003a008c08584e70dde233447085111ca90bce3dc89f70da2154213dc12d124609ec178839f138509ee09689f31246144404883f92516234c466880311c225e417987b913ee09ec079812b018e03444f3851507ba337425b42f38122191431f86ff09860f740798feb13cd09ee04883fd07f6139c80386ef2212279a096c9f313c625e42ee812d13ca09ec1b2894a825b27cc491851113c64a2c46688e1025a277c297809107fa0fec34a871b0dde137c273849101e60bcc4d4427b92f204b44ef852f1246024400a80230b42145424889e701d226a497a830901a21a5c763412d93e6248c297851101220fe41fe83fb2516234c466880311c209ec4f784ad09c2137c07986ef025a1c6c039868f0d2a11944f2427b8c7e18dc322864913e6248c28889e32516233447088d310ee232434586ed13f614bc2eb86230ae61dbc4f183e307524bdc1d683650ea216b44cc894b067a1bbc2d4827b0e3512b64f189f309d21bb44fd928b11a621dc29783e325ee0d94256894a89231f1c27489f31246278c94588d310060ff429d8023003a25e424884c301e6042c7f692fd13cd12463ba84e913e64a2c46688e10a5e02441fe83fb0046007424883850bca042c28a84e713ca1bbc8264491812225e427489f31246278c94588cd11c2234c401852f07fa0fec2e385f513ce14c47f6926122ba124434789db25ca0d844a545e593e6279c28285d90122180c4bc861111920d1c3ba83fd0a7617540e48a05073a270a2efd01b135202441fc87150e323954347852d243227922acc09107fa0fec2708105133218fc31b864513e6137c37f80f307f215644bc85c70be227bc2c59119032a12444ed45b181220fec1fe84df0c7e18dc94189e70b624bbc3508fd113c916c64f38979002a008c49180e90a12034476945638122146436889e68abf13a42ce80910da2279c28a85f1205a27922adc9f30bb602441fc83fd07f6138407986d10da6279c4e184b3096e03944bc85c70be2031c491844513de14441e88f5523a62324297901324c6413c4a545518dde248c4f985110bb6154446688e1257a270c38c839f0a5d154630889f28a5f278c296c2f9124513fe1fc8fc107fa02441fd84e1225a279421f8e9102a23d5a254cd27095113c610592548443141c989403f807e0882016c02d0f1913460ce90a8899b08449b044cb8b224b1a264c59f245910e62c88438888b0ff422240398f0600e2261d2e1012103e69718090818b031407c44a7a1a2024224fd0770c761f72245c59919c90bf617e935088cf0f3c9f3405380a639da18fc509063d117e2848cee88a706149e2444d8bbe47ca222cffb012111062c98b30887b0ed495444258f3e3f849324423a3f245da203c507265510162f384050b7216dc91290ac880b179c068849522a6225c2dd89090f150bce17988c28807072c92743f3808246ca1e2c0410172051c073427986624e02110c66110720882139c3e707ad09ae16282c71d45099e2f88cf484c709cc131826704d63e1a139c27904de09cc7ca42799eea09e47bb41ffa2d607fa1d8d273072b0e54385870f1ed10e567a487071e8d07fe0ff81d305550d067ab8f511e760d04795437f99661cc465843718bba47ba134ce990b0a34aa123c1cd0ed60ebc43381e506ea0ddc01a816501920a84956817881f7083429293108123024432893d701221914324863f0c6e15cc07d865113c503ee12380910ca203ec13489e903d600e41b886490c6e1cfc10c861d07e6052c1b2849e86e3091c4bc835d0122194407d826908ce0fe49798729089a0d944a8837f12e109a60f58395147503ee123809112f2194423383f901f628ec535835d1426421c536844d0e5209a41b840fb93d2091c04889790ca2119c0f58649004618dc00e83690e7e4e3c08680fb147e28e4499873101ea3b9430e84fd1dd903ee9c7836901f62b4449d873106ba11344959087127903ee1b485a707620d742f484f101f62944506873125a211346c540fb87620d749c786490c6e0da439f85a709fa14bc9c280fb25a21f0207dca1114161cc407d43b18b4e14ec1fd824905f229c49248d2314290dc62b18a6a84f71a544f2421581ea476c266856b23b1052e3228637042903ee34a855e8123119c0a587b901f6024412389e9010209ec51d89831266165426880f522321bbc0ca93c7140509ee233814b0f7203ec12380910c8a02044f4863f124613f438093c713e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20463e44958b4e45fa17bc2130b4e125417b928d0b8e050430f44958606084c94385a7095e17bc3db84952142187c28f938f18fe320c8b98c8a895f0c0c257456f83360cbc14445638a121b44232455f801a0c0c11f828882b317442e380e30a32041425a804702b1156e23a90bc8ab33e340de45318bba493c5c192d5039214c22a8c7650d5e1e2a29dc5bb23f514c607990f88a5f0d746a6452d842e281a28ec77b07210af60dd8f891f3a0af4764451b8a1e1c6a157c2af07860ab40ec85d48a2b3fd49b345038a0614547be82c11d75145616482bf1d81140e7668f8f057a3e8a27fc36317c513de9798e9b27690c563fa87f310aa411c18a862b05410a5e14b8b4f16a50a5e5a7829689cf135c29544d98bea12e225fc0031d623cec15e8f1e895b17bc98a44a78be243aa24acd71114a3202248c5f5096912162ee934103bd11962dc85bb21c2125222bc1cd12b9111639e89cc815702ac1bc443f8a16478a1f2c1cd0bd24f9484143e18c1632421edc6a707610e8e28283db25390e5e8c8838fa53a02aa1c6c25306ad0d6e114867520ba10a432643418cce19944564323842223ba0b2c165006a1214633430988421a6491042fd8ede1f1a17bc199041207f2179c5e90ebe17141a3868b03c61b043c442e3a2621ba216fc87107c50a4e3688c7284f71b44876929c84db0734122425d9a8e1bdc6a5424788ae44aa105c36506ba2d720f8c29304c6331a0ddc1bb05860b1c15c8f7e837706cc75e82b71d8506ce15d82c51d6d04fe068813e82ab11d4571414d86c60d7462e413f8a0646ea096c6030af613642ea412b871e0e32085c2f915a503a6890861281c34e5c2b8402785ba0c1a011c731279d005604883f907fa191431f8637004e038400a89e70a2e129c2f684b5004643944f286a10f6e1eec34a814b0dca14bc16f8f4680470244013801513ce145c1fc83fd0bda12d41fd84df200a0384301853b003a04cc0fb87ab0ba9005607080270f6e27dc36886370c8a1204371802701220054011863f12f216c428f851b124603a44f286a101a21a5476a40e18122009c1fd83fd0c8a18fc37f84df0a36279407c89230256252c03a801d002a027401184c3021603844f1820f0c6e1a8434a8e7a8257009c07c801d0046130c08580e113c60f9c04883fb07fa191431f86ff09be146c4f2851713ce1ef493189f70b8e4bac68589ee81c3024401383fb07fa191431f86ff09be146c4f280f91246007400a80e11296027403a80910a2e279c4918015004625e407480d12751038607087fd068e1fec42f802701f214b44fd83df01220fec1fe86450c7e1bfc26f851b13ca145c4f38923003a008c261810b07f200543248637035208244bc80e901a2179c0d98ea91d5a3acc2b983070c2a100437883e5056a091c4ef40e1804e03e404883fb07fa191431f86ff09be145c4f38923098603cc7f68978804f02441fe864507f618fc4f9812b004e278c07086ff098627ec26f80f3020a14744cc89e52166214a070c9f30256024407080f3020a2664096809102560384082899901e627cc01389e307fa0fec4bc81cb09ee22fc09f88c7119a137c2d0903111c21bbc4f281f10a161a541f0871a81c325e4105894b0256009c4f189f301c205344cc83fd01220fec27084e90c7e18dc28c89e709ce1bbc89689e50882233447086f31386231c818853b1fce276c69186a109ee06ec80d8155279226a2105c12b004e278c4f980e1029a266404883fd225a279422088c9068e231c81883fb09c2146442089df0bca25e42f981cb060227ba0a6c9f301220ff489689e507f6138428c89e70bb225e4105894b029a277c2b7894d13dd05364a589f313ca1104464834710ce431c0b7814d13dd082e102819904020d741e989da81c327dc01389e3025618dc32289f301220ff41fd80e11332041466484e709c2279437784e90a32158c92589e70dc62324466868b11c24a7438a871913be0f441f084fe81c3009c4f1812b13e602441fe83fb01c22794285820b13ce14642ac84e112f2277c07983ad06e1082e31b864513e627dc095802713c603844f2850b2496233447088c90d16231c818809107fa0fec240929d0da21b8c4ef820b04ba139c37785de84bb024407984d718424f1c4ed420b81220fe41fe83fb09c2137c7b28fcb0dde04e438a843f1d2d038604883fd0415009e09589f301220ff4013899901c2082e28e912d259a03cc096c94b0b2e063488c897881c3009c4cc812b0c7e19144f9809107fa0fec09686ff13f6137c28c89e70bb20384467839713bd038631f864513e62794048812b07f60ff409686ff09be14644f380e111921a2c2ec89fb13ee1b4484b412d93e627942c98027133204ac048812d0a3225e42ee81cb23d623241a387b90bed04b64f2812b0c6e191404883fd07f61ee4371812d09be139c0a0813f270a0ec2096c6ef13e6279c07088cd11c2142c4fb86d11ca9009e095809107fa1914324802707f6008c31f8637003a0414105927907ce139c27084c3246a097419185190f720acc4fb92830ac60d02095c09107fa19141fd863f025a09ec09589e70a62137c17986fe825704b44f9892304f6279422088cd11c2234c40188cb0a221114079812b12f209b41d189c284db0bc41ad412b861204b43dc89f70c7e18dc49189f30a22) (ReplayFast.packedGroup 6 0x155401d81cd0bba02ac6ba8c85075a208c1f182ef1a4102ae2aa867f007604ec6ba8c85056a06740d481cd0bba36141d680ab0206219c0f28ad102de00d467d84c11c4218441b888c7015240c406c867d0fde064440481788277155401d8d5706ba1c1c6584125867206a42ee83ad015622fc46388c910be1a2c0b28d96820707342ee83ad10460f8c05581e5024a046c1b840ab902e0d1c81888c904c901462ee8d9911d635d201dc67f0aaa17746c280510156066410383cb098a1ee40cf823b04021734081875100764df4871859324061374691858902822b4430788c9068e1b8c1cf813b13a6428c0acc16f0ab105061038add0c05040e0cc8207079613142e3823b033e1ee40e685dd073e040c568813b0ece22fc464834704ea1b8c8518d3313a205bc1af8559061d04ee1828d248207066410383cb04021ee42ee836b22d6365c45f8767020623240018e408207066410383cb040204140488d3313a20a2c56e84f0815715542ee80ab02062b42055c5550cfe014409d83c905461ee418681cd0bba045c1088323073e02ac45f88c71192217c1a3868b03ca078c0b786370d4e05043b386c10f150506687930105d60fb47a340ab839a349445f8767118e232442f83470d1602aa09dc8bf118e40c433c8d56826f48cc48585dd117e231c81886ed0cf236dc69940519b0a155433f86f100a21ac2081c8bf11920d1c37186a480a3081c0cc81cd0bba1824391805102b237542ca81030c1a23241a3835f1a22024c31b816f0abe05f4379810121321332081c4e909f2040c7184051840e0f1c3e683230dfa49e49ab85bf0c06174409d8141026e128402885290f7d056610381990bba16543848919110218342748103049e3882081c72308ea041408184c303f6138470a81d102b21a1c37f864700511c2685a8d568e0f48048bb46fd84220f1c3e686030b7e174425080e318391bc63788c848de729a453380288de30fc46cc46ed9ba645dc66146e3839a493a360c2c106f119fe33f8b7306ca35d233fc67f0aaa177436087b916e6365c35988c90d1636dc35246c196e63664359876b07e2231c64286eb229236349ab86b195a21abe18286a5873e3482341c76b0ece38e233fcd5706c22dca33dd02b192919e68bb8c848cef081435e45558aaa359a33ac3d30ea241940cc820311b217340468181230e348a2aac3930aa919a61ae8d568ccf173404f46658d720b9a2d9c5111051166e3dc8d988a5b0c8407184b881bb0374857449fa49e16ec6d743db85d64c0a1a6c2f1019e3b2219ac5b50b650c0e10485a7235a238c021930682cb3fe484190a302ca4822138c1cd0ece491a0abc21727e6167c2f5852d066a0fb410b93f30bd60c0c29687bd0b3e0d3447e923d02ae0f6c1cf86a70dd2127c0dd8cc713fe09c4745826f1d050f6e2f5859f069a23f410b923d02ae4fcc18186a70a5a1ef41cf86e903e206ec1c9916a82570314095434d842e4fcc296936f0666167c10b82410a3e1eec2f5852d27e613dc31886330dfa19ac10b93f307b60c0e2f58217048214b42cf93f306060cd42cd834d09ee18cc1a08299028e0e4c1cf87bd0c121ba415681bb02210d3619a873d08323fba1a5c34b069a027a19ad05f066916ce2d991628cc31d0c5d88ba70b321a546fa865687eb0eec1fa465d818a175232dc6d526b508c627d846f046106fe2d38209033206fa329c5ed120504b6035857b0baa04b473146519e7a192679182b71e9918fe29c923d11ad18ee0ab916b037518de108918e81df003400b80ee8c5b0fec1fe84df012116ae2d5809e8c5717ec9cd401f803e3c02301d0e326ae024486c42bb8c060aea249c5010802124a314d35d1695184e00186290c263d22314c0031e75184e15b8f1e84d7184c1358f1f05863ac2309cf1316e23aa215ec04107e633420ddc1bb0579030e155916b018607ea294c3ef0f2e058425d8528857f17cc2ab42bd857a0afc1648d1e857f3ae415f8ebe8577184c7c2401f858a0aec7814011803e00440734623a1f6205a309cfb1057e3e62301c6031f1e0adc7d14603857648c22fbc3810555179615f8f08858b3c1c78282c51dfd1136237844c8bbf1bf41d845d987de0fb47a444d1879213422dcc07324c1095e80493c706321a2412b45b18ea206941ab8593a6fa4a2410040e98ece03a22b9c6951a05095e12b82590ea2468a2b8c1cd10c91286108808b037909de0cd8e1884e309c413b8f8687ab128485a430f8332081c14683cb040213140e881d30ece0c3c8bf81c102de1954021805f136a26cc014430f8332081c14685e90b5243543988cff0c1623243459191073e331a0e3c1c718b507d62ed929d0a0a467a0e3cccd19960f545f8835d19ee17a44db89bb076e07d4686830f10862d640c284230e5245dc0e38825061a21847fc430f937626dc0fa8d0d06ba33dc1db816f08461ca48bb882510c23fe418681c706c22d620e3c5a3038d07d63a385e9076e073c3b381950bfe14cc2c78731268e420c22d886502ee05cc480890b061e40c442f91c5116a22c40fa83770d6e02c402e86790a8a194c87b43d58fa6332a0e3c337073e09e2024c049038e0c8428e42f789be138437780f310761e9a139d35f05ee09cc3dd935f05ee084c2d383d50adf024c8bf42f785ee4d7c10980930b4e463c2b781c4895f)) (q (ReplayFast.packedGroup 6 0x1dc2000c3df004e00042c383a9083e183c1f146998a1e0be41f18fe910e642ec8d5440b896e12e4205914280ef14242c680770d32100493087ff0895040e08180ae8d07145c87f467f8b0e03c497c457b8af6401233cc5e31062441c21c4647997a31a43238cb88a9348442a4455b8bea1b6425d855b08ee1c02336c5a725a206743a8932d07a64242323c699242918be0ce8751265a0f4c26a82050402164c082809100e11846818919a8c1f457c439460d847a2094124c34710c20922301c6df0db5166e10490d68abb15dc2c291ae8aab08148c7452d830247b213ac3470d1609d2294c51721d514161d6902889f3069482144d58ea20f4c96244a18f2e1f1a247c75107a60bf617e87b4804b0f440ea8390802708bc00980250452062419b4407a6462a9a037c1990c0a01bc1ab42498d160922037c06f22aa11742e580f120ed01be1e981990d124a2412c820300de173469143f190ce468463d43dda0c61e1a1c7c3ad0ece07341f1886f10e2217c1a3868b06ee36dc1c74343838e31a2189c399060d0bd683e8de720fa13d46fb42cf848a2ea2143cb9717222e341898b8e84bb22c4241854484933fe499b90a2841f08242d383d30b7e08dc9be928d2142173426e8d2280a304dc0288668823b1a5c13d4051850e014409b8057023a083c56882f904920d0c8678c8484931354642420f823a169c109935f041e1f042f790a10c3e4c04353851f0e0609747b5420f841e160c642420fa6be4a1c6c287b70c12365c6698d8d190a0bd434b84ef041e09ec6b3411da71e2b4408e82f91b320ed412482cf1b190d0e6b382251b3104760ce90870f6e0d8c669875105f2072c1a18d671b2e0eb42f4845727fa4c140668d850eb203cc08c811d0a2e445c3d980008687072c6b38fa51b190b3e0e587a507c64c14377887101e60d1c88b82ce81ab17b40d5861e819b072c1d68c5480a304dc3348137019a035456882f91b2a0144068840701e60d0c8368c84868722fc2ee80d111920d1c1e38d6681ab033409b82871b2a035433b8c8481ab22fc46483470bba0f746428d67040a19b44334071840a45942ba918f012606743918add02fa43649aa80290686040403840cd826e0a1c0668d9501aa01421eec36319a503560e588bf11920d1c50283991a4103360d48d9500a2177445f88c7119240c41a38d670cfa0f1c43389eb13da06440c980cd01aa46da1e3c1cd03c90dc61e8855c84631dac2fe82308613083474c85791ccd0a1e5b98365026d09d62f4849e844f0f7421391dd0df5083e48d8d9483eb07ac10c803883a34084380851d08ee1ae429640278b92396c01382db097100061a9835700020a1c1418fb283570f4c0d287510c0a148430e823726fa08042e684dd0c32161a09bc0571ae902ae1f68ec880af30341c98d6700ae2b4405587bd0d5e3652055c0ab1b0a015c568820f026e06ac0558d8515a2083c0e880d10a1207d42d3879d0332181c9c4822714c60f9c84841f5a60e09d40b78a65039a179c368862f03cd07463ce87be8357142406881cd0332179c0d587bb1c721b4431781e702de4a120d5c1cd00fa142406881cd040e179c71b8e3514be298426286d1253a07440e9862f1212079c470816f0ab24d8c686405783ea015c09b80ab1b0a0c2428283710e1224642ca81aa86e31dac3ce8d8526ae09742478d8c86131ef46ca41f580ae083c09b80ab1b0a0dc41138d9680af166c09b820f0332081c0558d8503ea169c12187bb0b06015c7138e3904ba38c46888501061107d609b80ab1b0a0f1c0fa8d96878f083c1038e3714be2984278808b15790dc610383c70c060cb60c084a085ef0d1c26141379ace321419687bd05ee04da196cd67026e32140558d851b2e1dac2f386d10f1643ec48042f787e2365209bcd990f7202ac09b8ad11ace361422b8d96826f359c6cc87bb041e02ac6c282f71b2a0e7c09b42f78bce0c8c17b8d950c2223241a3868b09864a7419642f78a0a1404712420f841e3032132c6d5015d083e1c9820e84bb366437b8d8c841f0bdc3de820f16e5089e1ea8d56841f0bdc27c820f06e202ac6c28265044e2b4422b825c844f160c113825d86c236a2113c0ab1b0a07342fe85e707aa089c6e6420f9b2e0bdc27c82651ace0bdc0558d85041e115c568420f841e1f340e48d850ec2491c3dd85830e060e7c6c286e90da209747b744f996e613e42948d6711a23212294cdfb268a330a27cc26505ed10163688509080913363458347213d0bde1c982f70742365a261c1cd14090bde6b38d95015636145de83a2842b073c3b583bb05ed02ae1c980aa81b313f410a40ab9ace02ac06c84c1873e02ba212d2a30cad036660683a1015603641f786831b2e36bc48086eb1b3244ec27d86ef261636321b8c3611ba50c3e0ef8303a12a04ba13ac3c721c60c0a132c7bb1b3105e637b842482831d9c09dc5e91b5e418c92740d98f7602ae2408d9500a3303401dc5550c12361433f803b015603643e38d7500a21dbc8aa86ef02760f4c0cc875106b217741028723046e08040cf81050122436481b91a51c421844464834711f2219a09dcad10bba144490382f9119223341a388e106c6219c38d8cd302de1a546be41258bba481a081c0cf05da315206ccd5706ba00ec6ba40ab990a155433f803b027602ac0928d748157) (ReplayFast.packedGroup 6 0xf34125409b8902026a201c50f09150b7e1028bec83bb13ac0ee42a78776159a121c5e90805085e10b8242829b00341ef82a705be02040c1932702990b7e153806b001a0d7477342a783060664006828c83b32a2c01c8a7480d700340ec90cb00d50a9634b857280d70a940ec800d00d60d746d681cd05f20a9c1468c9903161c2a152c1d907be00343e082410b3e14e4152819d1a464f1c0e284670d0e10ca157c60121ca495c04f42a587be00343e081d921ae01ac16f41d980d61d6a091c1231b8e047c152406b801a090427485eb007201ac0ec90cb20fe061439492bf07fe0a9c157931f02990abe1579083120e0d7493b8c90855f0d7464642a783320a320ecc00d085600341ef87c103b2045c2f58601054e4c540c181a50ea20f4c100823b26d2043a153c1170482060c0d2937d07a6139c10041d98b3e03540c1c365070901ae006811707be0a9c86587c10ef601ac2388185257e17ac0b690cb007209042cf86010a72060c24d85d503b20d740a691a913350a9e0068039022e0f7c3e0806b088e0c6482183cf034e068487182a706ca10c2153c77b0bd6167c300853924ae099c0488321054e01ee28e807b055d111e1ef800d022e1f04035803906ba0d9459c406b8bd6180429c806b09b510c62f486fd168110ae01c8740880f0d746ae43738dae125a18ac319069e094c12883210dfd08d63a9843081671df421540b1875e2da2006c3df0f8200341048213016202cc11a82df85f207dc644423595622b9c9a4924883ef49246ad40b38162003410482130b3e14e41ef8d230166107c0c292bf230e0ffc2298073269232246b583ad07c6360443990bb054102c60068209042606a42f5859f0a8217a40fb823525ae4b74478888706ba0c5483f81850e5202c417c86fd05be324c3128c910d2a143c8ba40b186e60f9401a90310bd22a9c4928929080e19f497f919b0ae206440c980b10cf50c5696e88870412084c2cf85391a46107c0c292bf230e0ffc229807305422b3c63f82f905bd0a8634a8599088d08d60fb85e9001a082410985eb20fe061495f83ff05420c5437e847b046a0d746d2447b85f21ca467e86950a1e45044398d2707c50c561ae8ad8854300340c292bf0bd641fc0fb82090426167c29c8d2308a6461c0398acb18f6358434a869907520ca415141f78bd200341b483df016607dc37e82a1062911c62f486fd062b0d746a942a1830a4afc1ff85eb20fe1cf439482f90ef617a411a835d1aa21a54287914110e6206c46f890707c61c7438d878907521b3437785bb2362079430e80c70972174423b8f79201907de00683df0166084c096c35d159102ce1048213261d00361ef87c106ca2ddc0068365016617a437e8b6f05f20f7c08b821903ee4b741ae887107c60d8c1d48b670b3e099c39985eb0c021d440d290e3067a408c0968b4c83ef0f7c08b82190542254c4aa859f04ce1ccc08b85eb0c0214e43a883d3034a408c096867f09a904b60d2875109aa419412988d91c7a07dc09640b386ca02cc1068a7881670d945bb8365016611ec1ae92d710be40c43b381cd0bd22cdc5b783ad0dda4bfc33e919b0da2125c7fc837708e206440c9831501f911ee0068b68816702cc106842f86ca29e2059c75b001a0d94059838586ba2d9a150c35d16f502ce0598b690c4a2db2059c3390bd21a542cc8b69039a1d9c96b903110be2cdc16f83ad25fe19f41778ff906ee1adc059856d03220a8422d884510aa319a084c2350666153a006d3df07be190408b821903aa17ac2cf86010a721dec1e885d5070a3de438c861d0e6e11ec23e8109001a061c8da84450e72403437d8d2a821318042f585390baa11f423d859f085e443c08490730e251cde0ea877b07a21cda38cc06b043119061ef87c107be1c6410c84f906ba0d9453d406b87a207543bd85eb0a7201ac48186408e330d7438c8be88e9b0e640884719841a1d6c3a0836503961c645b786d1092e0e645ad4719879e438c0a587188e830d9459b441988324afa39bc5eb0a7218042ea80c507221cd61938329276901ae30085eb0a7207543bd85d508ee11e41e88f79070a167c133910f005244dc035902324ce1cce39e93f089b7075426d434186821a82133c18704cd133e27a84ce8e5b05bc8dc471f868e1a2c0f191510f0d125e2f480d7092e281216fc3ad25ba0b7a38cc77b03ae0f3c29285eb2086069c12b81d186324f1c1e7900904a607420ebc5250bd614e423a8653274a075c06e8da7064113761e981a5041a4cbc9be84dd04011bb681886ed0aca19f2389c539025a11146f64711891e19d63a8819d07a60d6429c85a31a464b440c281c300de026426e86748e170eb4382463185f22b5a2efc1a704a20d522b8c5e90ae11156979851f0a4e149427b91d708aa18c431985de8e132b4403e803a8307060c13342a7864200a4153851c8e0f1c5447288dd0b6e3902320c6411fe50e0e1a3868b070642b22b1c03b01a2177494888c9068e0f1c0f285631bf51bfe3bf911e8dfb03442b1895c8de713840484625846a18942a746bb8d761b9236fc3ff0dbd1bc6287812e8d83040410981990e46160c04886c08ddb17ec8ce46df88da12ca36dcae10c3d1b0681b8029030206fa027c04f27851ac64fc801500511abe9d78ad68d4b072c1da81028c1f05bc1e04027876a))) (q (q (ReplayFast.packedGroup 6 0x178c0a68d6d0dc60d1c4388015191627e41114155874a00020a6c39b0001020e1ce800080d700041b2806a80b7163c398854880032a1c0b6808302da169c02d814d02aa4a1c1098d9f0002083c9af83c1235a05bc03980950c8d00060aa816d0002016c1398d5b06be335a0e8c58f0d2a44cc150400182da0004041c3df271e0552000c05b02da00048679087198900060b6805b00020f7c041859b1911020e58e8cc514de020c885416d80b61d6a0aac00100b62b5209fc5a7013214848c3846281c71a448ef405b829a163c07181cb0e620fac0b7835d00020f7c02d938f027e2b24565819d06c60eb43388571156a2404483830d272240c445c8acf06de0b6209fc0e307be016c9c78001027e00e41ae81eb261e2b2202dc14d0002038c2c781cb0e620fac0b981770bfe0d942f1853302aa25144a48b69071e1d9c1d68671237a0f941778901015a40c442f91cd06ee064c35a805a82ab0f7c07181f5029a000409f81cb0e6200e41b281830ea20f3c30e8617063200544a38363169a4194821839920ce062c5ad86d30f0e24044859031103e07b450280f316de40140e8413f87be115440340e3829a1cc4000813f02aa07dc07185a70cda0a14943821302da067465093d9207e327a142c14d000204fc0aa81f701c619b455240e3829a000409f815503ee0d942178b370ea20d9439885e30b1e18040d283d30b0608341ac8091046e4df4873820121b217342e886ef265e137407985870c32038c14386711202242c483889b116222e45b6802305b22ec42b484ce81c7038c25a8dc5097107de0c1812d250e084c0fb82130b4e06641ae836322fe0704049816f268e336a0aac13f029a0d940008155210e0a1448d8b36850b13e453a415586ca0e142cd8155250e084c0fbc35d0e62324c999890b1162501c1b1816f231e31720aac365070a166c552413f8002053409f8155100e169c0fb8213050a05b465442858426169c0a6858301220a1448588b10c1e501a142c731280628bc84241f78b4e2acc57c820902db183c9a3415587be132c1eb835d15d2326c50b82132216067c360413f80020554403835d027d05561b28001067205542d390cf1566084c1b1849682ab0004546891b093104fe5748c9b142e49a4041c16d0d81000617c8001050a053404181f7027e072c08b85e3001a35ac1b283ad019a2ddc98280c701a2169c0ce80f30e4e362429690070bda145c0aa413f86c6335a041c001050a020c0fb8365210e2dda041cd9f00030a140a6813f05f2020c00083828537143c893400183960f7c08b81f50b4e067419087510536163c39883eb02de00e430086091ac64f0c1b185ed00e633349c880a51ac2044434a850f0c3a00021c1c083053614ba041c3df022e07d48438082814b1b4c1ee824281070f7c08b81f506ba07ac2f1860913b2005437e83631aa6332c0528d5509fa020c3a6413f829a04fc14243218b1e1cc41f5816f0bc60e0c85687fd10362084258890d0a8a15340e184870b7104fe14d813f1ad90a6e39885e30ce22eac1f289010236184209fc117027e0e64357413f87be045c0fa816d03960d746ae83190b4e163c39883eb02de4f0c0ce801513f200e42f1836319b2487470d808d1b061ac4190829b001a185c30e83911b1644ac09f439188f22b8a14dc0c7017231540f283a910420e44486905a850b4f7c14d8c890eb619b45794089a3c21484044828485374f7c0a684eb05f2134c27385e305361bf4640429b8a6a1d44269819d0bc61cc4273932d0b4e0d8c9688c7b039a1d9c338934707ca4ff409d890102de031c1d48c6d10be4f0c151835718b60c7412982830c060a6a29ac2f909a6139c39885e306ba323469393fc89d705349ef84d309ce06e684384ea814b17b41ae85a7022e178c300851708ea14d46a89101044e400c34e869f0a7a190c3a5933f0372029419045358e621a54287853507fe12cc36693b089d70d7463c44e78cda08240cc859b0b4e0d746a690bf268d134e1b28b3706ca178c26986fd16dd134e0c181ab09a60f4c0d2875106b20d9439885e30b1e07343b3867107ca04ec48580c706c62d6c458801509aa0d4c5a6854504a60c741ff8603096d134e1b28b6909f2060a265c36509370d745c4449986ca2d2224bcc6b22ca326a0a6c051001b003474a814c88fb45cc65142818dee1c6c46d889b0dd60a0222ad38f15ad05361b2814c85d30e94057414d88fa053400691b902de126c24b847d029a1d0c3ce800d2372061c39d85370b3e17ac24c8583265e08347ff82410c72115486c82e9075208945c78b910dea2e3224bc47d029a00348dc816f092e126e1d280af05de009c1128b3a8933053423e848a892f11f40a6847309174f8c1128b6888fb0e6c006447b8d2a32ea0a6c00d00d71edc5bc400d801a01ac865814c80d711ec006814d07be1f04035808119121d442cf85eb0a7218040d284dd0b0d01ae035847b06ca2a2a23dc00d029a432c1b2800d007205341ef87c1166e1d44120859f0bd614e430081a5046e0f4c9be844703a608042c3906509a61374087447187de3d02233c2050add111e1e985b083670b1c0d94279865e09e2219c3c9054500963bd802487e704c41f944318bc6132a215c05718750016026800487ef15bc8ea41ad8b3206b21e6d34309310b861fb82e08497) (ReplayFast.packedGroup 6 0x20340cc81d9025906fe45f88d310ee23241a38199037d076645f88d310ee23241a381bf8a2214c203ec03301fe01f431780b080fb03fc03782b5006600041ef813d022202c41e982a309aa1c44247825300a21bbc3628ad300020ad403e93dd0bc60c7487183df060e066400a8d690dc62074470831f1b0e1b643ca8327064a3b2c90e87590a3635fa081c35f19d101f61768ad280ef03b42f8914a80df00cc08188bf119204f403b806f00fa06fc3178abb03b20e9456a41d98c5e0734345867115a219d42d182f322a906fe45f88c9068e1774019807d10ce05bc1ae806f159208148c7814d86c6332a03ec06f0a5e18bc565406f917e233447088c9068e17740cc800107be07640e6886700fa05bc0a6806f091e1bbc853921d074a346c17c81be80df066408b81d9117e0d8c0e6807d029a23241a385dd10ce05bc46688e10d1600041ef806f243a1c4424785630dde36446c09349037d01be3a883d300de335c2d1867119a505361ae8d151aa605341d28d5a829b22fc46483470bba219c0b7835d0d1619c486a814d1aad076603c8d16837f14448264071945e28c457c807119d9053639487ca827b0e6c006410382060032088c00106c63352081c3a5022103fe0008d9c816300042e0407780024a52019c3df000200cc10d810300ed020e3b08dae806700cc0008083029a2dd2041c03300021e741ef839b0f8500ce0df82ef070a069403b807900020f7c0418b750b2a177445f902916f223241d48751091e0d1c1ac86c509aa0d4c344831b0066040407f81052512024438080290d7208fc5b483c7018e12fc09e81ba806701dc0df838500020bbc5ba8b7907be123c45f84d50d1200340d287510bba165481483a906a60c741ac88c9068e0d8c30382030b8e07242e685d103ca28140638015169a2dbc83286d90ab6236426c8033082214642d54083870a13e45bc407780ee020c05888bf11a621dc0df8be1076a082c53a407780020f7c10f81f700ee22fc4698877037e2f841058a7503b20eb41cd8a7c841722fc46483470bba0c1413a924f03962cec1cd8b4683ef00041ef821f04ca177445f88c911a60d1c43b820b037e2f841d481f7034a07f40e4924f14f107de1ae81f7060a29ea105c00107be087c03c86bd04160a1424d420b87be087c35e820a84cb00041ef821f00f22f145b182ef050a0a1c0d2848f07a60804947830704c90a1e0008b84850b0bbc00083df06e209a4183903904cb128427940b18106000403c8b6315122d1406782ed03960ed462a8b830b5e0992041c079050a177445f88eb11a621dc0418b5f14fa02c45c1428580020f7c10f807916c62a241768225172a1af45c241bf80f22d6a0aac0010f3a4a520a6c5dd11d62da2081c081166d020e00083df043e1af41c24079874a003203bc00116e901ae2f88414804f0004504400da7ba00061b2800d07be01ac03b938f00a2178c0e58001076a009c0aa80af05de06fc3d2930518aa1bbc37b80f301ae2e4488b8b8e804f01ac03b88a50c3a0dac035800106c60ed43a18077114a003402885e3022e072c3048083015e0bbc5f087a5004e4c143828c5510de21cc37b817702e615ac0c980cb01ae1bac45c90bb01fa43043fa87f90ed221543f3886d062e01e40e885131d1a053c7d3837b1f59000600087b707be01ac03b938f16f101de03581cb001a01dc1da810315a2178c0a68155015e0bbc0df93050f4a315407986ef0dee497488b8af0837f0ed40e5876b054e08941a38861078e0ae41bb410380d601dc000800d00a2178c1d286a4819b178c2f38d8480ef00043db8077001a01440a6806b15f20eb49b98363151a2ae42d3863106ba2ba42f181cb07c61c1443888730ad615b41a388b92176078c0b793c3272201cc0e88b0c80ef00043db814d00d6003402885e305f201dc6c580d1019901de0df82f9001a01442f1814d00d6072c142807702050a162f1806b000217bc3708529018e03360668d6c837f05346c9806b03964fec03bc3ad1ad901ae0358077050e169c0a680010bde06fc85092870426187c28f8285193e11f465041bf80d601dc552806b00ee05340df428780d601dc0a6800106ca2cec142c22505de0ba20dfc2f9044a31ea03bc79d000217bc00681bf0b4e082430f8051029a01dc99780f9050a0d8c8bf82df012626ba142c5830a6613a410485a70e8617f434a8285261224548be8363084245fc16f809313610a1610485a706c645fc16f8093135501de0a6800d037e014410485a7033201dc2f18acb2612244c1a3917b038101de17c8225029a06fc10485a700ee0d8c8bf8ccd0132358203bc2f9044a05340068001037e01442f782090b4e187c2748273002a27746b292571ac60fdc03b8ccc850313d413941bf86ca00040df8b6911d208920dfc1bf12360e120dfc365037d09ce34a828084cb4d9443741bf829a122a0b6c421111e195a035c0010bde00340b6805100d6169c85092870426187c3db84e90a3e362c0df8cbb19821a5421090db02de463c1e08c6b06be326a0dfc00104261edc07c85ef0b4e187c85081bf149a119c5708d05235a088e1af8dc2837f003400085ef21424a1c0df80510f6e362c2d386950802119c3538797074a09947e741bfa25600c40df416d80021edc0b641f786ba383a0b6cad702aa02bc403800d00a2)) (q (ReplayFast.packedGroup 6 0x5720c4c41b1df20b1c77a400f82ae0e4c15a832f001e0cb494681ff223a06ea007c19f056a06240b3800f055606ea217c0cf01ae2c4a20ec0cf01ae497c556828f87760a3a20dce9f1d5a150c75a4231856a03b43748230882b0cc4197847e82db17f45a38bad177249645c3816c801340f425984b9009a106c3198008880f2d1c5cb81cb269e1dac1dd93288043169c010925701210f5e1eb92f28043169c848928d24ae00821faca8b168e2e5c17883bb08e10fc695f83d7894609020fbc58f0e86178c398816303ee47fc35443c7872607fa0b1c7430ec2058a0fbc743172e2e343b081f6873b0cc43398613001209aa0f4c00100fa07340f440c3841a069406143918102327209ec0031edd04d6000813d02690e3e00085e70bd238420f4c00100fa0adc489834703d20e361b08db2870b020465942c58bfa000403e876b056e07340858912856f1dac85a91491b69042e0ba85e3068e4264085401f803e0b1415b85e486f700045ce85e706f50e0e10980950a4e22521bdc001173a2e2c06b86d50e861dac8e38b9f0b062cf49a782f785ee244a1b8cc6106be323a1acc5ed0bfa1364294846d173e22ec48c914880e3376403a850f0d2a01c219ccdd91bba0bc41394335a46e12dc25985c91f410c862f19407116612c441089070a76079a18fc0031df10c5e9a38d3e85fb1dac315891307e90bce0089134855f0abc1aa42ed8a6610c436f85bc85d3450448342df8e622e82153c00108ae32b2143c5a705010a166ef87311bc10a060cc90d284eb000465983e5193909360008aab01a232b2020c0410499099625b84b50ba21aea12fc66b0d7508fe45488b30dd6208491587a0846b2c5c01a8b0a84632ac465e821f8daa02ae06782f10155087636986d51765082e86f802284071d843a187310b1e07de34a845a83df17bc3cb852883b34ae412141d18da61b5470841bf839a03fa0dcc001019e035c57e419395fe00d457d4191995e00d465541798a721204329927d05022e7a0b9c6d50899026e36a809a82cb0fb41a88ea882ab000406780d7160a4a1c709414da68a35aa09ec3bb1abd04d60c681cb108616bc3a18ffc823f4d1c6f58d0b1be5046e37e8dda815311e405482350051046687d92d682232df49c78ada8217178c2999013116e10c423691be81ff13bc11840b18dee35ca054d3f1228501f61b08da080f30c343144071a35604d2037c7310cf1013e34a85990a1e1d0c0bc8657084209cc85d811f089100d63a186f7006a108419a40358e8617f434a8657084245f2019d14d170100b62f4901e804f1d4c1c6400186ca0002006c7290e6241fc0284001805a22fc46688e111920d1c2ee806f0066013c000813d001a009c03c83f102de157401a83a91a4e0ed41d693911ada345c6b0876f0f6a1bbc17790c2806b00b445f88c9068e01bc2ee813d00f20fc402781cb03ca05bc019800d1d2a000412f88c72062234c43b88cb217622e40f78523031615ac2b68191032648740288be1015200d44e089bd037e346a013c13d009e072c01688bf11920d1c2ee8079004e0eb4565924f1a2d009e01688bf11920d1c2ee8079009e072c0f288d310ee231c818852307c6046c5f08aba8003013c01685dd0b2a0f7c0008027211e0d8c17785051999009e1d28026800300cc03e819d00020f7c82187c4804f00b445f88c72062013c7f388c90d160d1c42f802706c6335c0388ccc804f01f4019819d2086009a03ec02d117e231c818804f1fce0532027c02d117e233447088c9068e231c37585dd00de00cc00083df01624c241ae886702de322c63c875100fa4e440278c7f00a23644644810b07520bf437790c305de03fa085c06f005a02c41ef8001006622fc46483470bba219c0b7835d18f201f402780511b223224469887717c203fe1d28c6c816301bc63d800107be1e14019806f0372322a03ec06f06c6316a038c3ad0215013e2d1804f20b100b600083df0f0a01c4000800d016201f407f802d074a4e62016c155022200cc74a80510bc606743a8932d0126072c0009087271a05940b79391230e046413e801507c64c143828c5510e221cc2b5856d0326031c0548347117242ec096817702e6097c000802d1c3a28141d28d40805b163c34a81d10d9200b452a8a53120906fe20e81d10fca00b20b2c5e316110466000938d0bc6163c0e580011b1e35fc1f184210d2a13d4438887302320d1c85d90dc82ab0004569412d8bea146487586dd21fd04664378873206222e48e181ee821719c40b2407180fa01c4037800107be045c10e80330162432c9c6810b039600041f18705260a35a46ca887110e615ac2b680f301ea178c1a388b92176363c62a90ad10ce04646c381d1200e35fa03ec00100de321a038c39b00de00041ef8117043a2584643406f82aa00cc037807d0bba22fc1b188c9068e07640968117040a01c40ec812d040a22fc464834706c617740df918f02de219c29741bf86ba332a038c62f00e2219c0b7918f19b104b60ec812d037e2b5c1778363117e06fc55a800107be123c37788cd11c223241a385dd033207dc433816f243a430c56741f783320f4c3a8835321862bb4193921c825b076409688bf11a621dc464834706c617740cc80cf0a621b8c0ef850d02de0d7466d921d1b4507660ec86772642101a0ecc00107be) (q (ReplayFast.packedGroup 6 0x2c72060c2f1019e3bd41798ea8817b0fd45e340b9a4521cc405786d30f0e242c458940702de02e40d78e7d08a239fa05cc7310da61e1c48086eb01722c7c59a934f164d02e639886d30f0e242c40f85e101721a540b18b4904862a3205cca81175e076459f4067a1ca17b41cf83930c02169c8d681bd086e071430f9257065e0c9c27485c1015e486c11a8067228a0d4405c8f7b05760cec6eb8c991b5a459c6e740678afa048c033810d017a03040dd85d50c6a1aea11ac235163917060de816f073e0e4c2b7c5e10e6215bca0384b1120e1e1c40c86d31a7d07ce21481f28b7b02c46bd45b98b722e2a0f9cb3d03e62e7a29fc3b3253636ea21ec43d1609139e1dd8c7c84bf14e412f443d89ce2aaa1d9c43d076510a65c583bb16790ef61dd83bd1829004629f80110852102a162c175058a07a22dccb3d21fa2df219fca7f16fa0cfc37145b78736357a2d8c29905220d0612983408b5f070c9e1818b1cbe41d45828dbb23e21b8a19ac5e302de0cd40f183ff103612c42a345ab94fe2cf42c9c6230dc50e0681e8381256d1636974904e8b0f2cf45ce8b8b03960dcc445440982120e9c1b38ce705fe08f47f7829905224bcc342840882234b5c8188111167a16161b08c8e822307341b5811722ee044425490c88787376c6858dd885bb2e740848b9a85b70e9c16e82db143a376c1338911097100960ea8025078617522b8c2f11e990fc637483f106660f5a08cc1cb0ec2046453e813b16bd15be0de816f030a22ac02b4569827e35e22b3c72d00a1158e292931887670ecc647455d821238222adc13f180d153e17690808a932e7437e8a7e8a6b003c05745298da602aa153cc9d054e2aaa267c30b1d91126e6b885e90dfa1282128c00105de2fda112c6950e2d04fe29a813f00020f7c1b2835d044a2c949c78bce844b000459181f58b4e14a20c1c5830122083448d84d5034a0f4c9be83a704561a242c982512042067c38082ff047a036c332413f830608943c183df0f82000429a81f5073214bc267908706ba2a5c84385a7073217b40008bf90da615241b1878717c6242c4838909121a223445888b911c221dc1f183a90936169c2f0858f280e15140b783ff038604fc2c28c192362143c74945498e521cc483f8c1e899f1e0c1b284ce83eb14d40c182250f060f7c3e0800103ea14f62a7878300020d9426785a7180a00042a4887110e61a2c45c90bb0ce20d7424dc45d183e143c34a818522e907d600083df09362a3c54c83ad03ea067443c848715a2178439893fc89371d443c1800105f20d9426785a7033a4f0c0b781850a620ea41f188712026501c606445d9832042460f4413981a042460440df845606ac31680de81e30c741a940df834a06ac2f6860126fa455422e861b0b96173c2e987770ef201a407891050c06193424d84b30826037a0c1c2250f060f7c3e080010a7a060c29b83990dd203b41ae8c1b152e2f3c5fc80390c3a13b22a7c35d152d14de00085370df21526000835d152e33845e74537800221bc43890310d1614dc37c800122ee4a7460d41838a7a13ac0c1453d8f0600041ef87510a6a0d9426785a7033a4f0c0b781850a620ea424383e310e2404c3459087000214f4a038c2e8a7b000494e8c0a899f0f7c267453b8a5a00045478bd717a22f2408ec509023914de5eb929d17a114d600084eb0c7914c619383528a5f000417782f9152514b600093e08a53084c8d64523971a342c5c9427b8d2a140413d451b8a1e01d41838e8887130e2432e45198dee13f495e42258a0a169c112820922fd089626987b700020e6c1d280af0a322f7c1128bd08a3314141ef938f09a60e6c1ef80010f6e11c41d280af1826144e177800120161e941f18a990dde1bdc4378871185a1bac8598893218203cc2d785b7222e3d6c61541739ba637246e081731b9d143618381ba89db142436a84ec844b0bbc112450586ca12fa275c20909290bb640d882109620bb2273c3bb15d5082e5cc8baf16ca2f04105935289cb00046094023986e008c61a44e382ea0c8226ec5e108b5134e0008c10899f000459981f5163d132e2f091fa897f000459143fd89ca138c2ba85c30c3d0fee0988bf283f30fec1fe86f2802f005c8fa4133826601a40fc93708813102481744a1959a000454a449b8b8a41ba159c5c7233104ae6bb8001181d0316062812b056512666e88ba4892f23d41aa446388c62faa086c0bf021a412c033c0670219118e1b18c36822b16949d9811508c505162c68144891f1f8461f43ab980e30141d58c02891730141d78c12890f301c17c8a9488ff0614264447d989a100462342b387020aca238cdbd180d119e54d80f51871106e398842a878f32b43688cb285a70b4c70983ad1be50ed66c582d319420ebc65642d3876a0eec6ed421d843a02bc36a8c4a843b1b4c5fe401f856a0f1c00f4189834a0d3c87188ed00d20802066d183065e0cc406682b50dd20624169841b063e0ad43748175043a2d1c5cb83bb1f8e150c7e0441b856a1ba418f82b50dd205d410e84668313062415880d70835062615a86e903120ad43748175043a425c48086eb08e2035c76b85431da111c65a0934f171d119e1ce938a88ab37c41dd8cbc889b0ad4374821d168e2e5c1dd8ecc856337c45d9934519790aae33987210562180428a80bf0c2a) (ReplayFast.packedGroup 6 0x1bc5c5876702d1038e27580e326fa0f4c11b81a5088e456c2df875120ca074c10083290e6a043c028931509ae01bc3988b9b0a1e3d9a0b4cb7d0e8e17a402882df0b1e47ec22d890b0d1e1a544588295173615142d2846b22f1038e275919516d502a605484b880cf002c2ad800b027e019c071816916062aac3db839b031a4e9a0b4c06701c6002c0d48219027e0d840b4839b073228fc51e87c11b723464178904306320f3c9e380cf034e0c1c0a68ea900923bd20b4c00b01c604fc0b483a51af105a60058067027e0e9c3c887990352086468c82f1019e18040ec80510b3e452c0b441d9835215040cbc17501830c1c06040e38016019c09f87830f8212840d4821900de01440cb80e318f9065e2f5859f0f0618041cc877b1a32452c1f880cf141d038e2028d5f031a072c2cf92d7206247646b892571ae5019e005813f00ce186c10c80e3032e2c0c5558b010f6e0e6c1d281cb0bc62c145758d190b5e43ec0b791ce832f038c00580670432186c30e813f032e32cc3db839b074a3a5465a8c9d1a3201442fe876b039a033c29985e303ca205c37588a7218244e427d846d07520ecc3778caf2786067426f85810a61065e071800b00ce086430b861b0c3a04fc0cb839b1af1065e0e5800b027e18040cb81d91bc236843cb83a51d2a4f0c68c80510b1e0cd407684ed1bb507660e5800b027e18046bc87970f6e0e9474a8d1900a2033c2f1858f03ca16bc40b833521f603b42768e128387178c0284197839604fc0cb8de10f6e0e9474a8de31a32014435f80cf0bc6154a0cbc13f22ee20941a38569074a3a5468c80510bc61b8a071c00b00ce185c30d861d027e128410c800d01c60e6468c80a518f9038e07193c302de0614028858f0e624d1c1f581cb1939038e2f486fd01c632746568c8f0ece1d1c0cb907f030a04241be8729257e070c65541978ece17a43c1805106fe163c9a3845b02de1a3c34a918708d232aa071c5e90dfa038c6d98da10ece065c028907f030a04241be8729257e36c40e1c90707fe143c93b41978ece072c2f48533268e47ec0b789010386461c81891c5031607b48ec846d01e613846da40e38f060e9c2f486fd06be048c6ed8a1f19ce08f4071907f10f204240cd819705b63fba071c5e90dfa048c6ed8a1b0e8e06540e5878300a20a142c783eb02de05dc8c381d9104a209c809868b11721514265878705b21d7432c86ad0ec6038a0ecc1ed23b203cc8028ddc824745dc21190310e624b5c0284067801604fc30080670f2e1e443cc87b707360e9468c8123174a29fc5c581f30b56178c2f38051173a167c8a581ee8247346430085a7129e06f40e291ad03020cbc2be819b07b214fc7d080bd8702140a033c13f0f8235e42f48067167a29fc37e8b9d21ca2e6c34a850f017a34641cc8b8b02461d440c485390b3e1cd496b9257055e40c444d8b9f031623ca0c4c7670a1e166434a81cb0bd2014416f91fb07ca116c48089070ada40c499d912682472df445e83b722ee18345a940bd84864f6c34d4067a64a06f4028816f280e22cc2588821120e4224265400b8f7a002c60883ef07da1eec3de8067001613ac091839f072602bc3698189029a02f45518c330ece267402b83f1247106261788a94817b0e7c0a688ab017905360d78e7482470e7c1c98a7316662c9c59a8b210da60bc43b580b9017b015c1f885d8817317848fd858f02c624043478b2b0dd61aac8a68b2e8017019c3de83ed07de0f9c05c800b06c22b541cf80af09d6033c1788e751d5206bc03a80ed1dea03048728327030e37042068188801702e41b0839f00ce1ef43dd83ed07de0f9c005806f00ae1cd41f880bd158e2ba449e86d30312061c73e400b81720e7c1c980670f7a0fb41f783e70292015c12083f1015e1b4c73e832f066607fc979800b037502e603384eb0f762de403384eb0f7a2ddc1cf806709d61ef41f683ef01720fc405e8a78823307fc0dd40bd848213a40ec80ae81731d842f4839f00ae47ec2c78731120224240578163005a1bac42586d30d1e1a5434b913b229a1c3c05c8a810d562a1205cc39f0726033c2b882cb06520cc42288fab05320db45a8406781721ef43dd83e707260e7c03380af017a367c0a68c8880cf019c3de83ef073e0fc41c980b9048213a43dd83ed07ce02fc06c82f302462a8c08c8c0085e72a3c5e581d98da64ce2091d34517f6046454c40d994e62c7c5938b3516420eec36982f11f6102fe05f80d902462acc6548c77028307340a0412395ae101409181191a7d048e0e5859f0ece4b5c09d90311a8a446c92b8d4881b3167c06c8aa50bd21bf4091811918dd048e3b0859f039a4b5c09d86eb18e6453492b8c8281b34d1456581cb0ec2101409d80d91a72495c69d40bf817e2d9454681198da60bc42ec40bf82322cda05cc06707de4c92033c0570f7a1eec1f683ef07ce0e4c1cf80670dd202fc0ec858f0dd2178405c8731015e1b4c91c8787121622c4a03854502de0ffc73e93b315064e8c5468a7d150a03fc2778464817f0e7c07683930b4e46b44a781bd038a0604197819b05e602bc0dd92b7017e048c5508ab1162610bc2bf8351958a3b32179c1bd02de15ba033c39f0726015c3de87bb07da0fbc1f390e500ce02e40ecc0af017a04360868c5917ba4d14618410d82ea03045588af7268a))))) (q (q (q (ReplayFast.packedGroup 6 0x446c079807182b60bfc667405b839617fc028807f00e21d9c142404980561f02004c04b0056002c09f80090f6e016c024830903aa0f44134923507323464374903903a239f4193851c80930e6468c80b10dd2074473e832701020d9c1b089a1133e32b46308c8f01ae1d449e383cf0bbe012475840bd82ce3ac2058ce670af2410c040858480b7002c015804b00121edc0d48601074e016c2c1818301620a5c17f823d05220a240bd81a30402057c0fd87b10c32149c33340b1835222f202dc02b0016012c00487b7074e04fc1c2839101020d9c1b0849d18c2323c02882ff047a3e7c2cf85eb27e60d0414c4009827e1f043cb879907360e9400484af0b063464812805b1b16382470b86d50d2a140423784210b7a239202dc5831a32016c06180b080b70b1402891b902de07a2004cd19204a149450380091af6281c028805b0b0602c605887030279016e1c881cd010232d42fe876b0216244c273912e809704fc015800b0096083424a8b6a809700ac005813f00961edc02d821316d502d62c38b9d05be0f74502405b870a00cc0de92870b4e4c940c08051070602043988cab27b232b2025c02b001604fc3e087950f2e1e443cc839b074a02bc025861d04262cf45d28b8b039610a41bd934f0ed643d487d89130aca205c4308377009a031c15c82b306b205e40e1404d84c20792025c6010066169c0fa9287129e06f40e2853f065e06042be819b11ae0f6405e403381022cf2015c00b07ce0fbc1f687bb0f7a055c07c805707260e7c2f1802b035205d4019801321b2158c374804b1a4a016c18b404b8ac6055c02b8175073e0e4c00781ff063d004e31c864b0e7e004a019c02b0f760e7c1c9800b02ae015c3de83ed07de0f9c07c80330096367c05786e903520ac406686d51cfa059c31d404b81f200cc3748175042a06a429380af02c21b4c0b38e7c80671494733816102be031c06e84e306c236b464c93451bad00ae00587bb0f7a0fb41f783e7006612542c1815700ae178c299839f0726012c071858f0e6200ac05a81730f9a058c33081c90d2a0b3c291402b8b4a149c812816102be171c88e81fd009a00aa071cbb3172e2f1c0df8bb8816b160c2f181730b1e1cc40b186610d2a148c1ea8b7e8097125407c8e670ac6439486c896f12d6038c4af40338f7a1eec1cf800b07ce0fbc1f68393030e055c02b803303ea0014293816102be02d488e804d02290016374804b168e2ecc0578b97178e2eb434a80d70daa10041dd844d0a023f047e280051f85012e0b9804b167e0a3c5c6404b8bc6080a019c00b07ce0fbc1f687bb07260e7c0c3815700ae178c29987bd01fe05840af80ef223a0cb4026804b276602bc0198b4717662e5c5e38bb903960bf2019c03317322ed41368bba80671d8404189010dd600cc2468e871685012e0b0804b073e1ba41c9855f256a0954353826303e24a4c15d40ff89d2186428f852701fe07dc5a38bb3175a2ee45c3920f028907de0fb817384162ed207fc1bd038a05bc0c580af042a05cc07f8e2f1c5238cc90d814481ff178c11f8cb91bd2387c71181cb01fd08fe3a485e3006a32fc7158df9076e035c11f9180842b178c02d811e830f055c02b87bb01f21ef42928e67250e43940b0815f030e03762bc857721c64d741ab831b00d203720c3c5890bc6061c5e38b99175e483c34a829c832f1d9c22d41878b1215d42f1853324b205b40718731167e47fc5c6416da4b22d1c5cb816d170e11d410a40e38b12019e34a81628017019c005855a80e314cc2f181750a9e078c17288171036229c258846d23ce10c2033c067001604fc27580e3030e01c4250418787360e643e08ba3049634ba038c0e3001604fc03880bb8f6e35e2038c067001604fc3e087950f2e1e443cc81970c3a186c1d284eb1a3207645b5827d034a033c30082f10a3600448dc8345229605bc0bf818709da077c40b881b0dd642ec40980a90112376c0848070815315746c54089a25e0ea487180a91ae100461b381a51a32033c3008051002605d40ef881b103a42ec40984b111c210e4218875907fe117c0448295143e339c6ed801100e102263008a4319f2362c7048011896e12cc00880bb08ee022214ac1cd0bc617f43b5854f1ae109860ef85e30acd07661d28d19019e180424c81d900a246e48a5816f03be205c375826106c2368415b84ed03de36ca130cb8b216a2df20ecc5fd1a32033c2f181d906c205d46d081df039a1dac17680ed09da36ca0cbc3a51a3213ac0f98051032e2daa0f9c3a50c02167c8dc914b065e0c1c13541d9867e2e2a071c06709d6002c09f87830f82038c53f836115b613e48ad8aeb0e6a05a624e805081c7002c3c187c100ce13ac09f860101c6187430d861702d20e6427c81d50ef6346406786d305e20764028914b04be0c4c76441d98bd201bc2c7873116fa1e1c3a3890b120e22c445c854505b21d741ff934b173505a609f800b00ce13ac3c187c10bd2038c37e861b0c3a0e9c0b483d3034a13548ad8751067a438c2988735063a0144037858f0e622e2c5ce908307ca037c48580c70d1222c4301826082d313ac45e8297047a05a48ca81a78e6a17a437e895b12b22e2c5be8b9d05ba1d9c3a387330d2a1664287845b0e524bcc9da882b07fe05bc851881b2176110c20f8421173e1bec341416980a2) (ReplayFast.packedGroup 6 0x439402f4005873e0e4c010815700ae1eec07c87bd07da0fbc1f3800900e600b43748047015e012c0078005012e007c5cb836719d5007e5bb907b1911003e0ab8013073e02bc02b85e30726160c86c800f01c601140ba801e800b0ac400281750c4e32e49a28de88097024c04580950d4e105c152804b009e295c8488454809f1b5432d8fcf0802340a025cfc51f5e1b541758d08808f1ef41cf800907ce0fbc3dd8021072600b4374815700ae178c1f687610b1e058c265868f12021bac1ca913a805b055c02b853301f214949438e6721ca004c021802d008e322483d8d6a808f16242ba840702da0c349ae402d8b12178c0a4873102c600b434a937b0d51010e73385790a4a17b42c180fb21b207f41fd8047022500863de87bb07da0fbc0048073073e010c0108c5918022a8c369804b0dd203b49b58c4c80970bc436990e5188e166434a850f0d36222446f8c53224e495c2cf80568043010c1cf87bd0f7600840578b1d00961ba4076821f1c5d012e1cf8021015e1eec3de8043163a033c17883ed07de0024872804b002e4234754404b8bda0e7c01080af0f761ef40218b1d019e0bc41f683ef0012169c30f80a324850086021839f07261ef43dd83ef00421ba4076804b0da60cac758404b9a7e2b1c22b8d448043010c1cf87bb07da0fbc1f3800900e64394010807b00ae02bc369806f0e622a345d787870a1e449c4834021a1ca17b42d3802124ae187c27480af0da600343c3890b1212207c44688e100962c6413f8b0c8097090c23d869a80870e7c3de83ed0086016c0578aa100961ba4076821d26d6312a025c7bd00b6010c1f383ef07da1eec1cf8393186202bc55082f100962ccc1b08c230ed6264c4c880090bda439400b807b188a423402b804f021a3144471851708ea43ba025c993132242445ee83bb00961ba410e8fb08097169c2f690e524ae187c274804a80b7010c1cf83930f7a1eec1f683ef07ce016c03f86e901da087405780b3017202ac04140b994e64dac59640b3873e0874076839301b202ac02b85eb082a09aa055c59d0a8217840b1868f073a4e8203fc3e707de0fb43de8393073e010c02d87610012439403d80570bc202bc369878b1202241c37588b90e8644ec8a482d90dde017e9858c4080b71d842d3805b0dd203b410e885900ae17843c589010dd6163c45590c12276058c0b7870f05024c1c76483bd179e0ee492e405b8b4e17b4872802124ae187c27480af0da6016c54f8c2d18822f64178934f0d2a422a021c39f0f7a0fb41f7807f0dd203b402180af085e490c5898ac51d61010e021839f00fe03b43de86e907260fb41f783e709821b4c055805f14f20524041c0570bd6105408c405f8982010c1cf807f01da1ef437483930f760fb41f78083017e015a021c39f00fe03b43de86e907260fb41f783e7001202cc05780b90462498c143928d033e074c021832f00be4adc0dd40b9885e490c57b8b1307760d42059c85900ae03b43de86e9015e22ac04180b182de0a1a041c08312021bac89d86d30bd2163c0b1841d0e1e3b2203fc39f0f7a0fb41f7800921ca01fc00b807b211a02c40578ad505e2033c75440b180ae178c87287bd0ec205243a192290e6222ac26580af08b605bc48586d30d2a22c4540854505e2033c05584511d4101fe1f790e50bda0e7c3de87bb07da00242d392570c3e13a403f80af046a0bc40678ea9014705941e284f280ff17b41f785a70c3e13a492b83e7004243941cf83930f7a1d842f4800d00fe230402b8901120e06141f886eb257e45241ff84a524ee02bc2948b0680ff1d842c784cb02c6240434a86eb229232dc9a78de480f7028c30085390b3e1ccc133809d00c21a048b78331065e4ed2033c1cf05f9016e01a914d153a245c470851880973164622803518a101266558d0b196100f63b385330bc21cc426591c923d2242a018c5090a1e37fa015c03d1e99002e9148ba317362e2c16f8b7d17421d9c34a874709b9002609f800b0012301a005c00900160f9c1f783ed0f761ef40ab8057009600ac1c9839f00b608743748e7d02de059c0b08527006214d4024405b805603e42928e6721ca05840af859101ba0d846118c2518321784033404b82ae015c2d3917f250e085c0de812102de0e7c1c98049843a012c0248bdc80970874374804918622edc9bb8c58809322ac4ce8767186500ae59a8b330ec202e2004c00b027e00ac0258009041a01243db8c7d073601c40ba805a80e301448dc816f00b704d46bd40498016002410686170c36012c015813f0092016c6bc80710ef61804058836100de0e6403f8c8f00a2072418c83cf0a7201ea058c1cb00ff0e6468c806f00a20dcc6b84071829635e4300806f00a21ccc133919500db14e41e780b321c60c5412b405b805604fc6bc813f001600ac02580090c3a186c30b804900b608341b3836100de014463e83a7082a1cd41c781a900fe01c40b793b5257e1114394873907f201b491388250d1609243c386d11bb501b63a882b50752487c14f90e3069e1d441a9806d0342036c17f8253079a0b9c71e82a90e4901c63a881cb1086078c1d4881721c60d4c1a79031034201b488d80f303f2036c038407f8222368202dc20d1af20e9c02d836706c201bc6308c8f00a208f417f81090b61016e1d380e500b6102496b83672062)) (q (ReplayFast.packedGroup 6 0x16c9c78023000200c410793210cd2000402f838a8063007c01e8d0b17ad008e9c7805b250e02540189321026e178439880470786409c0114031809232b2010c0050f061f0400480210732421c018800100fe020c045809906ba13fa045c47f0cd1020e2f6800900420e6400287830f82421c018807f000201cc334907f030a4afc39483ff01060d7422e40838b321a5492d86d30f0e242c483888d1172020a03fc00100e61cc492d86d30f0e241c1ae8363152e2f8c04c829b183101ee1ae8bf8806300143c187c10042166c84383990b4e002468c86d300f603b4374807f006210ac02785eb030a111420c40318b4e01442f588fd030a00349b78787086a242c40f803080ff03b468c86d300e61cc43c3890b120e207c45880390062305c03f802280631e0c3748d19037200c404c80879d8a133a03dc0210732001468c86d30f061f042cd80090bda01ec0438a9b085641fc0c28109257e1ca461a83ff0f0e1a5428782e8810f17b43698005001201cc00680510f0e061408492bf1216241c1ff881f111a22e401885990d2a020e89282a080f73464369908700e61cc43c38907007201ec61a8c1700ff0264671407b80e6421c68c86d30e621e1c48380391216207c2cd803101320dc40528adb06be2ada01cc8b9224e0b6428793ac80632bec1218caa804300240188001004200e4041807b185630bc6858c2901320e2a03dc05f00f6026403f408383320824146407f8a5a00046c28ad1023a2fba03dc47f000236145688c4305f209ea02fc671121622c40589406807306641048001000a1e0c3e085a7001201cc2f680d521ca187c274828d0cd21be40008671120e449c1ae8c18804300c400080050f061f04004807f007200845e8853b17ae0be404c827b003d00e601c81b5036e14dc3a8805f0106180495f84c9089e12f202fc0010bc21cc402f836318562f94685807a80ff00c400080050f060e9c3e0807f0e6a0da4084808706ba2f3c0ce809f2195021e03f81090f060da439a8031000200141d387c1001200e40da809f0a7901fe03f803101070004606407f806200045e68731006200142f0800100be301203dc0991851017e00083ad090e4ff2018c005180e00143c187c1001200c4104805f008e21640284047808e0f0c04c8ce70cda0d7c6d0405f8332082400287830f82169c00480730bda035492b90e50c3e13a402f828d00a1017e2c780471bb236846ee86950e8e429447b82d8808f02c49a34031800a1e0c3e0800900be00c402885eb030a4afc00684c908a601ec04140318f061f04398807f0c3a020c03f81b50e62163c29985e900e600c404c808f00f61d449968047005a2bf484183e50da2242c12e91c8808f16840e587310b1e17a4023895d0ece420c678890112161a5c81888b108b615142b6836f07fe07b48ec831b010e03cc1198e0a80631cc42c785330bd20f0c84183e51202242c48391c5116215142418afd1bfe00c4893407f8e621e0c03f8083849a09d203fc7310b1e169c0e583eb02de0f0403dc07f008e420c480903107ca01fc8bb80d11b65017e2f480050f060e9c3e085a7001218042f6800d00be18740da81b70106014429c873506d2042439992bf0d020ffc04f808b00f601fa045cc8f003e32743a385990d2a065a03dc08b0a1e01ec6ec409f8bda41fc39c85390c3a169c30087511a460a8c99683550d1a1ecc04f8603222e04cc253408b811637646d0869524ee06547df882706764732045d08302463814483408380be18742f6800d000a31f46af858f0fbd01fe016802102462b6a02fc5ed001a169c002800900e6495c872861f09d2017c02890cb030a4afc0e083ff031601fc2cc869524ee241c841802d193a03ac6ee405f8b4e17b430f84e921ca495c00680050f061f04004807300be06741e08751064e0ccc72c82ae80bf017c893807f9bb232ac03dc1231b61017e41389070996420c2dd802d193a37746d0819523b1016e109928710b1013e61b8d1909da2a6a025c1d103723ac2023c0010bd2046a022cbd321fa305a021ca350002261a01eccb100022f6a016caeb00022a62010caab00022a3a00fccab00022f52009cafb00022a72007c51503750016010815700ae1eec07c87bd07de0f9c0048393073e00140078c59186630042f087310b1e36dc369890b120e22c42a2801308fa025c10b8bf506ce2cd2009c58f132a01cc2f685251cce43940218575188e2f7c893803d09ea04c48028c52801f00141cf83930042055c02b87bb01f21ef41f683ef07ce002400786e9002602bc71780d70daa007c5e38175017a3be200fc093012a344c35382a50cb5004e2c785e30a66055c39880af0da61e1c4858907116222e42a28013209e0ffc5cc8bb502e6073412280970b4a149c8128bbb0b86109c26f86a308c1004e0498095023e05bc983801304463412009c40105b21d1c6e5400f8b1e01cc9438e6721ca004c2ba8043001e37f45e38cc5039a05d40c68059014d003e94385250bda163c0398731001e1b4c3c3890b120e22c48278b99175e2d24893803d09ea04c4244400f96ca127469f40058f7a0014608802102ae015c3dd87bd07260e7c002858f07da0fbc00487610bc21cc40b184cb0d1e1a5448080af0dd61b4c89d91490dde1c3c386800f0dd239747de8fb50662051c15581ba801f) (ReplayFast.packedGroup 6 0x50c0a8807305be01443c385330b1e2404485890707d622c445c81770a8a0ffc93785c908da11d413288a7173e193c3b187650092477c34887450eb9012627a91268087001400c83991a3200f43bd87b7039607ac009800900e6180410c8043031a008c028859f0bd60fc48a5804b008f17ac2cf88fd0a7218048728733013a0184032868120461ebc18383b0808729fc5d180cf080a02943698b9d0e520b7c1eb92f3048212947584019807a1edc0e580050026002403983a7003200842ce818d00460144021838f10a205bc26480971a61010e002800900e600840e5818d0046014439a87b7021235e403981cb031a008c02887330102185c30d88fd0a72054409c81f90286053c30080430ea223ec050937f008a0ea43d99227222e20941a58031092e1b3482240458ea20d3c1a9825311ea38f423c80f70c0612e2021c07d03d64b5c81884a9244d00860028b6a803300f43db81cb000a07ac009800900e60864010818d0046014400b849b1af1005e2f5859f11fa14e48728733002e027400c806100ca076c451902308ee499a010c60114fe2e8c5c5840502462e745be85ed21ca1d445cd8021031100f60e5800503d6004c00480730c021f043cb87910f320e6c1d2802f1a3200f4040814f02a2050c021859d031a008c02891b902de0cbc0d881bb101e204481e9031068e13649138a0505a5010e00480050102050c30d8151029e1f041d28d1907361e643cb81eb00e618045d28b8b0b720dec87d90f504fa120425c84b7110a062c2b585c9207a11dc1ff82a103760b741ad403d800a1f041d28d190736072c009800900e600f40c6802300e100f60e58a7f174a2e2c06790fb102e013201ac005180d00c62f4871e80471644053817500b1008629c859f2251001e28b80068027169c00280090042004c000802301260254943821300b64e3c353926b00621e5c3cc87b7074a187c07c933d015e13a40a9851f1f7200f436a804315c100c604a912b1322264c6228bb718962f742808ae11f91008e00980010b4e001400480230f2e1e643db839b074a3a5405780310412066415e861f006a011c02283631521011e104800903320af40028099011a0214143852b065e05f408392b70a190116000830b26da118a01ac4e5041243942d392570c3e13a40008045185a00d46144045841243942d392570c3e13a40cc82bd0a5e00049848913122a0a1c80990bb02de011c25d83ff008a310c1398c4e808f169c10492570332174423c91c103f501162c780730a961d642258c08806314bc3db87990f2e1e540008005001201140768047006218742768d8b17ae0ed42894031808e187c27482470061011e0008aa31532402c5474031800200c45ef8bd717a21d0c06986d5075e3b5c99a875908bd00c600084710062144c2568d8b18ae11f406986d51da1011629787b70f321e443cb8001000a0024022861d000e011c23880310a262a8a023c00117be2f440b58bd8800f451c300847503de12cc1f980e7016e15ec00340458002495c872861f09d200f40188a9d154609cc54f403d97be2f641398bd480630004238851318664fac62940238026008426940138042169c00280090026024c04a8213271e4f440118c3d1302260c5e987990db5008e004928700b6025489582130126169c002805100461e5c3cc87b7074a423c30f80f909d2054c0a3851f00622b84114822d037500c60c88cb48047025404986a7147e28f41c28e071c222b849c14013804200140048013187a2a6c3ca87970f321edc1cd83a51d2a34642158023186e03b406986d5009e4dac123830b1da202642008c348047309c61f876b1536169c018820924ae008c8a48c388063309c61f876b0e862a6c2d38bd3269e11c40e7891310c20dd418680230c3a06dc02288c5066e119c02990008047245c47088a1122a42ec92b90e5091e30e416b8c348027008400980050175004e2d38005001201cc3e087950f2e1e641cd83a51d2a346402885e3002608240cc82bd0c3e13a401181b900622bf449989310daa0fdc04340319a32178c27480230372066410485a705e20a1c0b7804700622904521803d1b15011e68c8a1d143e376c01ec3f70daa0c2c9b54031839a079c40b881d0dd6200489791d10251008e10485a724ae439401181931609008e6bd80cf041243942d39257067207340118913068e02c40f340238ed645246b940138f823a5402885e31a32008c07680130c3a00c421e8afd160a00b417b912e806313b46ed8cad0b26384a009cd1900262c1404d8d8a802734640dc8e9500a200c421e8afd005a2aac89786d500ce244c57f8893095a124c009403181da34640dc8e9500a2178c03992430616026401840238f823a5402885e30b1e14cc68c8073004618740db803d160a378c65a815505e21b8c40e8801024e04bc07980f50a1e385c7048475200500f668c8e9500a214cc2f185fd007a10f40168aab225e1dac0e690fd21f6218c4898adb102e0c3445b81e5066e11b40638053092100f66af86e3102e43ec63e4031819e0bc40188c9d1bb2072c2878303009900c606782f10dc6205c40e90fb10021bc400f40238b4e187c92b90e509d2008c5828de3196a382470b85ff0d2a03ac21086e30ada45f440d4023832606442c983388043001400487830f8200840498095250e))) (q (q (ReplayFast.packedGroup 6 0xe4c0028b1b15ee17742cb86b3039a2324465834721760c040f18057021217c4585850b0d2a10fc0d78e8f05f5005e35988c911960d1c34590bb1b6e36bc3c390890e62015c08485f1087e2bb2009c0cf05e2004c00785110d66121446981af2125004e17880cf07da0e7c36985d902ca243c7a2850f0a223aa41cf800509c60d9c02b810900824e746808299066200aa008c1ad0805003e0028d9a80170c145cb40099512002453e4007873e0e4c00280ed0dd2001c1f68d1d0da60d345778b11001336fc8c840079a4a38b458983051be100160028365002612fc002c005180e002c00c8013000a002430080070022005c3ca87970f221e643db839b074a346400d820d265e007402885390b3e46e42398241065e13dc31f81530c66003a00ecd5f1af607342c185bd265e17f43b591391ae635bc48981dd021635c200dc005003231f200bc0130032002c0038011000a32cc3e081831a5d0046002800900e62e8c59e87990f6e160c9978ba5173e2e6c2cc869509ea1092003c007003a46e40bf816f0c020e942cf879100ee1e641a280051a320e6c3db87970f2a006c0f9861d002209f40d284a10b3e002447e800500e60bc406784ed061e077c28784fd102e207405486eb1002049c04480f31bb637648038ddc802300840028031000e001400e87970f220e9468c8799073607cc30e859f0f6e004c0ec4007800a128400e802107360e94028800704fa05d40028d190f6e1e643cb87950036004c004807305e2033c18784e90a1e004430d80c0800f00140048073000e2bac56d81cd031e008a003c175000a34643cc87910f2e002403982f1019e0c3c00b84fd0a12063c6da80071b65007600580051af1006e005801900260014004807319662aac10c87b707360e9465a8c9d1a3207343b582f1019e013440b881d0dd6200427d9139025e049c65786ef09d203cc1fe40178b2205d402c81de80170064002800b17a6004c59487830f82005c0c1801a802f0064002800b17a6004c59487830f82005c27c801b86c2305a00bc019000a002c5e9801316521e0c3e080170e6a0d848ad8c16802f00143c183a7056a002c61387671536004c594859d00322f4c3e08009083610ac2f091fb1216241c44688b111721514201836706c22f9c60b823d09aa121c8ad828306523e2c01f85091f6d002e00287830f82006430080170016008400d83991a321b4c01a80510a7217ac00e820d09b500760028c7c803700840058017000a1e0c3e08019001218041d3801b041a160c048801d00a214e42cf85eb11fa4fcc12084152206051c0a9833325e613dc9db86330c720b9c86c87ad0189007600280170f061f0400480190016008400d81830039006e3c183c7193a32b401a929d00a2242c40f90a302de132404b836718c1002e00b85e9000a1e0c3e080190296002c00d83990ef60c2468c899f0da600d4028810903ae007c6578695084213d41b087072076323a00dc00b002e00143c187c10036060c2398051003b127403e401b802e00143c183a701ca002c2ce8525029617b43e08019001201cc4cf8c9d093a01442cf873511fa04243998a07003e04e41b3869506c23184647823d008a0ea43d98249222e221c9868cae8017005c00287830f8200640098b3d03060c24239800a802f00143c187c10032004c300801707321dec68c86d3003a1ba40dc80ed1c8a006c01a80510bd61cd40128aab04323f6c656401d800a005c1cc8d190da61e0c3e08013001217b400e803500a2167c47e8109229e0274030806520461ec489b821907e2011a01ac7310b1900762f68481000a005c1cc8d190da61e0c3e0877b0032004c00480730c022cf453f81d509f20bc4067803516fa1d1c53f80cf05e21b4c2f482df00a21e1c2c78321117a242c483890902ee22c445c8039109615143ae82cd0d2620e411c4017800a1e0c3e080190026005c00d806f00a21cd4153915b000a0074018c36115b500762f480050dfa0e3200dc5e90a91005e0028783074e1f0400c8013001217b4018801700de01442cf88fd02121ccc8a7809d00360074030806520461ec43d487af0e9e1d2c93386c30c0611dc365861d05aa12e200bc7830f82327410c801702d100c62f680050f061f04004895b12b22cf453f803d0ea213540d281ab07a600c201ec0050f061f040d3800b96fa1d1c5c581cd0ece17b42f4878305be014400588190a66163c2d285211216116c458868f07ca151406383ff096a23fc2368b9f0bf622ea01ac3130b3e452c12f8ec88063018c29880df0d1203c4301914704b2027446c85a5044e48ec20540218026008200cc01906ca006400080131645006601a803d0f6e072c0028013001201cc300801907321dec68c80430102053c09c81510c36185c0a181f9009216740c6802300a214e4018838f0dd2105442881bb02de08b41c3844509924ed41c487390df61162018c0050102185c30d800911fa14e40a8813903f2050c1cc8d190f6e072c039860102121ccc13283ff009635e4369803080971ccc2ce877b0c02221c1b0806d140236c40eb8695089613d46da4049800a02041cc8d1906d6072c0f585ff17461b4c05a8005073234645d186d312b200240a8813903f2185c03986010902012401881d705ba221c5cf85990d2a4c32024c4811a322e8c36985e912ae) (ReplayFast.packedGroup 6 0xb8a00cc01d1551004e1c98005194a2bd45148a2707961314103819904021b4c17885c70ba64a0400685770b521e1c3da8de712121bbc11240118026002c00180050036008c0088057051a06646434011800a008c3b385e90b1e1cc49a3816f00321d1c64383cb033208ec0cf81c108b616a41f6835f002229242ac8cd480471d9c0e6820702762aba00dc767039a17a40018433061a0ca419283ef21960fb402b873123f6240442f864906f100660028d588017072c0f585e900060e4c002801b0422002c01188bf11920d1c34591a103ca05bc998918f0032071c369835f05d61dcc6d140198866432c186805707da00642a64023800608441c980050da6008c6d5802b00ae4c9c081402b800a1cc43c3835f121633a445894090c6d008e0138002801717a43b3800b0045009600183ed0049009e108839f072610cc26890cb06520c9c192805707da463c0de8731254200dc48782ad1d950096108839f07260014369802500ae06142d19327051a4c949988279038e1a9c030927504c60bac12d890f1f71009636982110a821cc49a3816f2662463c93a81c70d4e0bac7dc84511f75008e001801b000a008c2f48db7120240c48bb8d58804708441cf8393086613448658329064e0c9402b83ed231e06f43988037055a194200dc1cb0bd2000c1c9801b117e23241a3868b099a493c0098aef0da600843c3401b80060e4c002801b15ea10140528def0043003439885f100ad006e0018005003610cc194832507de432c02b83ed0e620f947a682c31e45006e3b3801b15ca47dc6d7401b8ece072c09d40038006006c1cf8bf68037000c60880030726006c602401f8726301200dc003003500769f688cd11c2232434586d30a221e1c3ac862080371d9c00385db0015001e0028c0e80070e7c0018b5b0006001c00d801f073e0e4c68b839f1a4a01bc02b86b3119642ec46483470b2e17a43b390d521460024394816f003a26fc00a83a309e201ac68e401f80060b4200ec6d118e604242f8843f18e1006e1cf80031a4a001c1cf82d103961acc46483470602015c34588c710be39ac08b83931a2e46840b783a9039607ac2f4839f000a1d9c841800924260e5c39486d106f201e468e40038036000c5bb401b80060e4c0028b7516d2004e3b385e900171b4c004ce0d27d9000e0038003001e0fbc00d83e707da0e4c1cf85dd0d6623241a38605003a015c00586c503fe1b1c2d6800880170e4c1cf80210be2007c00581c9039a097c9058ca6801717c40f181e502de031c00580e10dca08a419892510026191486c800880431ba400f81ff194e130c65e401fa72607940e68d6a803b0d8418081c9039a329c11b8dac80370fbc00786050692015c29c818d0396165c2ee839f07260fb43599119119203cc1a391a1140a07940b780c702ba36242f8801b207a1b1c2fb401b8be2031c9c980e10946006a00bd1771ab5004e198832f064a18a2004c3611931000e00380090bd20e7c1c9879d27da01bc4648057068e1a2c00983e707de0fb400e801703fe000c3c587870b761ca40f280c72726038437482290cde17c437292510c8a436200ec01307be4fb446688e111921a2c1a388c70b2e17e42f48117039639ac0c69119234207940798171018e032c0ae84e906c20efc434886b10aa1fdc18880190f161e1c2da87590eae22d402e80fd098e1c5200cc0c70d9a0b1c13583251e7d005e9f688cb21762324266868b068e32843698daf021217c43c39089087e327a009d3ed11921a2c1a388c710be17a41cf81cd21aa1d9c90490a30e521e2c160816f058e0de4186833707da0fbc0a692ab0055002600982710026002400c801680370cc42ab4019839a412402b8767000a1b4c6d789011216217c40f90a302de00641b08d588033002c1f783e702120e7c002801905860ae417583791afe3354186869526ba0d3c5a5825306621a8478e4019800a0fb400883ef07ce3d2400d890f0dca292471e86b90b59005e2f49209104224346db4011845608a49c3937f04c626e2003c39f0726001400380111a4a005c5b18b5f14ee16541104017800a005c35988c90d16101494e8abe802f2b0c22b8d3c8023004400385e70726001400b8bc315162e5c2ca85071f26130a00bc017000a09c45ca4017a7da13344644013800a0e4c6b44011800a004c2ce80070726004458d8af724a6403c2614013873e001c24086e901da087a008c39f000e120437480d701da1b5c1f78eb0801717c42074009800a361a003c39f000e002469285e9073e0e4c002800b16c62d7c53b89410bf2144445f8595039a1d9c6c890d501d2231c46488cb00ae1cbc39586cd0d9e0d1c85d81090be248245b080c701921a5472783ff0886158417088a680170e7c1c9800500162b0c55f88bf21aa364446488cb00ae0d1c85d81090be2428c21f8ac080170e7c0088fdf119601bc02b81090be2002c68d4011873e0e4c0028d3d00de015c08485f11a820d8469a83c907da002c40d89072146420c0b787290aae2d2c208857926ba0c941b38cc7004e40bc8b7400b8a1e01d445c90bb10260042004c3ef000e0e4c002801300160024545400b8726001400b800b1785005e2f48017024a23241a3868b093d005e002839302822e52009c393002600642f486d3002e004c0028ad2803717643318f468033)) (q (ReplayFast.packedGroup 6 0x1c00083e310ea22047f2801118ad004e001800700020e6c2454011800e0ebc9ac400f80020bbc600400d8a0a001a005c00109160f8c5878c12800f000c00383a1180d001e00685dd00060e841d28d190736001c0058c9d005a072c2d9400b80060e841d28d19060a000c1d084a1000f004400183a1074a34640038e95001601447f288c9068e130c6b8400b8006001c74a848100763f944639031002645dc0e685dd11920d1c0f1816f0742002c2d480952786353a005c0030742001c74a848100763f944639031039a1774464834703c6004c8bb88cb217600341cd800f095236c4285800a801f000c1d083a51a32001c74a848100763f944639031039a1774464834703ca078c00985f50736003400786050ede00bc06388cd11c2232c85d827d033a1d449968015115e35bc00583a9054616b419286ef0d8a430c0d98e5480171a542c585dd001500562fa8055025a10b436c4013801a000c1d08c7c801f000c00683a1242e31f2005d1cd24f615b4221854305f5001e006800307420e9468c80050436001c00784c3068e23243598032800f000c2fa8481001a00141d0821b039a177401986b31192232c1a3800b03c61cec084816f057e0ffc003801319550036001839b074200346af401180060e842db400d801a073400880031d2a17741d083a51a321c247f288c9068e1b8c00183a1159900360088205002a18bc006401580060e8400287c48023000c1d0839b1abe00440e685dd00060e841d28b6b0d6623241a381e302de3464261800b0be61cec15f83ff1196004e28590bb087e49da008c1cd0bba000c1d083a516d61acc464834703c605bc68c84c3001612ac6b7400d80060e8474a824f001a0664391839b13c200546038d5f1aea353c6b785dd039a142c34a860b119223341af834720262384667855501262b740b7817d0052444c2a381e70202239c6b883ff018e171c2e89192801f001c6564003800600143df400d8b16380a005c03b039a0c02004c751033218142d4939104ee19fc12c85cb0d124552001c003000a1f1a003c1eb03c1000e1cf8003000e34945fb800b073e0e4c00280130bd20e7c1c9800f117e002446489cb139231bc69483470796131410381990476067c1af81c9198e05640f140098ece17a486a8d910012003402b85c70be21314149400f873e0e4c1e484330ea2067487185310636003c4e5801118dd004e4ea8d3d13ae31d400c83cb040e066411d819f002215641458d348017072c2ff85e9073e0e4c0098211002e006c2ca800b117e4cc48c781bd118e23244658cc70d4e27fc03983470d1642ec72981e50aa20d7c69489c51a5a0e8c86a91c50a161124395872f015a0b8200dc211073e0e4c0028d3d1a6a00648c7828a803305bc0c2934700ad005e108839f079210cc3a8819d0a620c8c8658329064a463c1f68057198e1a9c4ff87311f2209bc7dd4013839617a41cf83930026005c00588bf11920d1c0f28d171b2243543e980570e521f2c84e4017873e0e4c0028ac31a7a34d420284230042350a009c39f07260f243a8819d0a620b4445f88cb001e2afc1f790cb078206f402b85a900e60a6c69b400f9b22015c1f790ca800f003c0038c10802306741e482070476156400d400f801e001c001839300220cb41088013002e28b45158dad09e2329c005835f231e33aa00bc0030022001c00b832d04220f9c64481990402041404889f509e1005e009800f000e16548f588c72062005a009c0030022084400785950bba001c1e483230c5e10cc3a8819d0a620c948c781bd07da00640e5801280331a9c65c8c6318d2142c1758fb30ee63e1c0a382c91d8d004e35385dd23d64b4c4648573068e3d1c78e82c303c90046007800700060e4c00c8011003a1314103819903920a3402b801315ee033c28892ca8027001c009800e802300442ca83050dce47aa00cc00f000e000c1cf8393079210cc3a884d1033a14c41928019003a1314103823b26fa439c10085d1037a42341f686c500d2043c0dd8ff109ae0b8a00ecab1060a329a00dc207088d0066007800707260044009c30515a900460e585dd0b662bda007c007001d002e0b781852342197c02b40078006002c00f8767000e00442ed876707d2002439487310dae015c2d18b4b181500460b781850caa015a005c00b00060e4c0028011065a08440098019003a0f2c0cc8201049e0a34082805701220bd486c801b20290076002839300160044001832d0422004c00c85e90da6009c6468747003a015c0c293272662317c63183db193d0076398878705f6242c64f88b128124cc200ccca51452289c92a401380060044108832d0ece004c00c83cb03320804146810500ae024432a90d9003705bc1178cde8033004c3b380030022084400585e90726001400c801b00ae0614993933106860d7c64886d305d61dca00dc2110726001432a91fb02de242c998918f11020d0c1af83e08033000c01380108027000c0088211065a001400983cb03320804082809113e24362009c0030022009c0124011801617a400183930022004c1f78019079613140cc82010b8e0724006801b003a24bc4968ad925021d1c2d482fb15d900762f4843b27d9006e26285d10b8e0f2c0cc820104760e7c1c9843309a24df42238329064a45ac03483ed15ba3b2c7f880e71c7e) (q (ReplayFast.packedGroup 3 0xe8409540018006003474a800700020e941cd800917f630bc17785950bae3f9481488cd075223841b1835d17ca30540ce800b0ede1d442d685310dde48748618c288017000c1cd800b000d0026001800d1d2a002400880070002000c1d2800f17c201ea008c0090006001c000839b07420eaa004c009001a000c74a8007074a003c12883e2801f001c000887511023f94220859524a6104c6c24009801e001c1d483ad001a001c00183a504a2000c3b78751033a0d5c2d686ef0a623a540038001179a30340048fe51812233447090c2801f000c0068e95000e0e940098011001e000417792fb17fd0046001800d1d2a) (ReplayFast.packedGroup 0 0x280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32962 : (runProg 6 (evenMask 217) (s32962,get4 s32962 0) p32962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32962 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z775,Z4474,Z775,Z775⟩,⟨Z1742,(R Z5101 u78 78),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5754,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z172,Z3639,Z172,Z172⟩,⟨Z1019,Z4742,Z1019,Z1019⟩,⟨Z1943,(R (R Z5227 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6787,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨Z1241,Z4862,Z1241,Z1241⟩,⟨(R u56 Z2061 56),Z5385,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7190,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4150 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 Z1497 94),Z4995,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2238 107),(R (R Z5557 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3153,Z7421,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5133 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),Z5796,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z191,Z3684,Z191,Z191⟩,⟨(R Z1065 u23 23),(R Z4766 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1979,Z5260,Z1979,Z1979⟩,⟨(R (R Z2675 u120 120) u124 124),Z6905,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z360,(R Z3980 u78 78),Z360,Z360⟩,⟨(R u90 Z1287 90),(R Z4906 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2086,(R (R Z5425 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u113 Z2924 113),(R Z7304 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4216,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u94 (R u90 Z1558 90) 94),Z5015,(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u107 Z2270 107),Z5653,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3234 u64 64),Z7584,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z924 90),Z4586,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1856,(R Z5158 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z6008,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,Z4804,Z1105,Z1105⟩,⟨Z2006,Z5297,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6963,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,Z4061,Z389,Z389⟩,⟨Z1371,Z4929,Z1371,Z1371⟩,⟨Z2155,Z5476,Z2155,Z2155⟩,⟨Z2999,(R Z7335 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4315 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1597 u23 23),Z5046,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2314 109),Z5678,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),Z7799,(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z4676,Z990,Z990⟩,⟨Z1884,Z5198,Z1884,Z1884⟩,⟨(R u49 Z2532 49),Z6677,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3829,Z285,Z285⟩,⟨(R u94 Z1138 94),Z4842,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2044,Z5355,Z2044,Z2044⟩,⟨Z2780,(R Z7063 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z405,Z4087,Z405,Z405⟩,⟨(R u60 (R u28 Z1423 28) 60),Z4957,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u43 Z2216 43),(R (R Z5533 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3108 45),(R Z7381 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4382 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1630 28),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 Z2335 45),Z5715,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z810,Z4479,Z810,Z810⟩,⟨Z1768,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1768,Z1768⟩,⟨Z2435,Z5760,Z2435,Z2435⟩⟩,⟨⟨Z177,Z3654,Z177,Z177⟩,⟨Z1027,Z4746,Z1027,Z1027⟩,⟨Z1956,(R (R Z5233 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z6823,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z344,Z3877,Z344,Z344⟩,⟨(R (R Z1252 u87 87) u120 120),Z4870,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2065 56),Z5395,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2843 56),Z7234,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4160 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1501 94),Z5001,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨Z2242,(R (R Z5564 u23 23) u87 87),Z2242,Z2242⟩,⟨(R (R Z3181 u30 30) u64 64),Z7430,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4536,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z5139 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2496 49),Z5816,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1078,Z4773,Z1078,Z1078⟩,⟨Z1985,Z5267,Z1985,Z1985⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6920 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z376,Z4003,Z376,Z376⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z4911 u78 78),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R Z2096 u120 120),Z5443,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,(R Z7315 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4260 u23 23) u87 87),Z565,Z565⟩,⟨Z1572,Z5022,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z5657,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3238 128),Z7638,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z957 u23 23),Z4604,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1862,(R Z5166 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2518 113),(R Z6236 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z249,Z3759,Z249,Z249⟩,⟨Z1114,(R (R Z4814 u23 23) u87 87),Z1114,Z1114⟩,⟨Z2017,Z5317,Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z6978,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z393,(R (R Z4067 u23 23) u87 87),Z393,Z393⟩,⟨Z1401,Z4936,Z1401,Z1401⟩,⟨Z2178,Z5493,Z2178,Z2178⟩,⟨(R u43 Z3018 43),(R Z7339 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z618,Z4326,Z618,Z618⟩,⟨Z1605,(R Z5057 u78 78),Z1605,Z1605⟩,⟨(R u109 Z2322 109),Z5685,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7818,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3609,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z997 28),Z4692,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1888,Z5206,Z1888,Z1888⟩,⟨(R u113 Z2552 113),(R Z6732 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3848,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1201,Z4848,Z1201,Z1201⟩,⟨Z2049,Z5368,Z2049,Z2049⟩,⟨(R Z2784 u120 120),Z7113,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R Z1434 u26 26) 28),(R (R Z4968 u23 23) u87 87),(R u28 (R Z1434 u26 26) 28),(R u28 (R Z1434 u26 26) 28)⟩,⟨(R u43 Z2222 43),(R (R Z5537 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3117 45),(R Z7388 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4396 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1659,(R Z5079 u78 78),Z1659,Z1659⟩,⟨(R u45 Z2339 45),Z5723,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,Z4492,Z820,Z820⟩,⟨Z1775,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1775,Z1775⟩,⟨(R (R Z2459 u16 16) u64 64),Z5766,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z183,Z3671,Z183,Z183⟩,⟨(R Z1036 u92 92),(R Z4752 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1965,Z5249,Z1965,Z1965⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6859,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z350 u87 87),Z3881,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1275 u26 26),Z4878,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u56 Z2069 56),Z5407,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2852 56),(R Z7294 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4182 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1518,Z5005,Z1518,Z1518⟩,⟨(R u43 Z2246 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z7481,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z4552,Z883,Z883⟩,⟨(R u107 Z1830 107),(R Z5146 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2506 113),Z5842,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3713,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1093,Z4782,Z1093,Z1093⟩,⟨Z1989,Z5271,Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R Z6928 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z380,Z4010,Z380,Z380⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z4915 u78 78),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R Z2101 u120 120),Z5447,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u60 Z2958 60),(R Z7321 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4286,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1578,Z5029,Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z5663,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3244 128),Z7663,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z4628,Z970,Z970⟩,⟨Z1870,(R Z5176 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2523 49),(R Z6265 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u94 Z1126 94),(R (R Z4820 u23 23) u87 87),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2022,(R (R Z5331 u23 23) u87 87),Z2022,Z2022⟩,⟨(R u56 Z2748 56),Z7018,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z397,Z4076,Z397,Z397⟩,⟨(R Z1408 u92 92),Z4941,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2203,(R (R Z5523 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u107 Z3044 107),(R Z7349 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4346,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1614,(R Z5062 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2326 109),Z5693,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3321,Z7833,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨(R u28 Z1003 28),Z4732,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u45 Z1899 45),Z5213,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2556 113),(R Z6765 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3859,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 Z1217 56),Z4852,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2053,Z5374,Z2053,Z2053⟩,⟨(R u56 Z2789 56),(R Z7173 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z460,Z4120,Z460,Z460⟩,⟨Z1481,(R (R Z4972 u23 23) u87 87),Z1481,Z1481⟩,⟨(R u107 Z2226 107),(R (R Z5543 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3137 109),(R Z7393 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4402 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1671 128),(R Z5083 u78 78),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2360 109),Z5730,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z824 u78 78),Z4512,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1780,(R Z5129 u78 78),Z1780,Z1780⟩,⟨(R u128 Z2478 128),Z5774,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z187,Z3677,Z187,Z187⟩,⟨(R Z1041 u92 92),(R Z4757 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1969,Z5256,Z1969,Z1969⟩,⟨(R u56 Z2647 56),Z6871,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨(R u90 Z1281 90),Z4888,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2079,(R (R Z5421 u23 23) u87 87),Z2079,Z2079⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7300 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4200 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 (R u90 Z1550 90) 94),Z5011,(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5576 u23 23) u87 87),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u128 (R u94 Z3200 94) 128),Z7570,(R u128 (R u94 Z3200 94) 128),(R u128 (R u94 Z3200 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u26 26),Z4568,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1841,(R Z5150 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2510 113),Z5862,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,Z4798,Z1098,Z1098⟩,⟨Z1993,Z5283,Z1993,Z1993⟩,⟨(R u113 Z2708 113),Z6934,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z384,Z4032,Z384,Z384⟩,⟨Z1360,Z4925,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5456,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u90 Z2982 90),(R Z7327 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z606,Z4294,Z606,Z606⟩,⟨Z1585,Z5040,Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z5670,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3294 128),Z7678,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),Z4644,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1877,(R Z5192 u78 78),Z1877,Z1877⟩,⟨(R u49 Z2528 49),(R Z6286 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1133,Z4838,Z1133,Z1133⟩,⟨Z2035,(R (R Z5339 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2768,(R Z7053 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z401,Z4082,Z401,Z401⟩,⟨Z1412,Z4947,Z1412,Z1412⟩,⟨(R u43 Z2210 43),(R (R Z5527 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7375 u16 16),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4374 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1621,(R Z5066 u78 78),Z1621,Z1621⟩,⟨(R u45 Z2331 45),Z5708,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3326⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,⟨(R u28 Z1007 28),(R (R Z4737 u23 23) u87 87),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u109 Z1925 109),(R (R Z5223 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2578 49),(R Z6773 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,Z3863,Z318,Z318⟩,⟨(R u56 Z1221 56),Z4858,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2057 56),Z5381,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2827,(R Z7184 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1491 u30 30),(R (R Z4978 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z5549 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),Z7411,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z758,(R (R Z4418 u23 23) u87 87),Z758,Z758⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5090 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5736,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z776,Z4476,Z776,Z776⟩,⟨Z1754,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5755,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z173,Z3641,Z173,Z173⟩,⟨Z1021,Z4743,Z1021,Z1021⟩,⟨Z1950,(R (R Z5228 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z6788,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3874,Z333,Z333⟩,⟨Z1244,Z4866,Z1244,Z1244⟩,⟨Z2062,Z5388,Z2062,Z2062⟩,⟨(R (R Z2837 u87 87) u120 120),Z7198,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z500,(R Z4152 u78 78),Z500,Z500⟩,⟨(R u94 Z1498 94),Z4996,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2239 107),(R (R Z5558 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3158,Z7423,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4524,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1792 43),(R Z5136 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2491 49),Z5800,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z192,Z3686,Z192,Z192⟩,⟨Z1067,(R Z4767 u78 78),Z1067,Z1067⟩,⟨Z1981,Z5261,Z1981,Z1981⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6917 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z365,(R (R Z3996 u23 23) u87 87),Z365,Z365⟩,⟨Z1306,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1306,Z1306⟩,⟨Z2088,(R (R Z5426 u23 23) u87 87),Z2088,Z2088⟩,⟨(R u113 Z2934 113),(R Z7305 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4220,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 Z1560 94),Z5019,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u107 Z2272 107),Z5654,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3235 u64 64),Z7608,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z926 90),Z4588,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1858,(R Z5159 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2515 113),Z6085,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,Z4808,Z1107,Z1107⟩,⟨Z2009,Z5301,Z2009,Z2009⟩,⟨(R u113 Z2719 113),Z6967,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z390,Z4064,Z390,Z390⟩,⟨Z1397,Z4930,Z1397,Z1397⟩,⟨Z2175,Z5483,Z2175,Z2175⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7336 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4316 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1599,Z5049,Z1599,Z1599⟩,⟨(R u109 Z2315 109),Z5679,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7804,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z991 28),Z4686,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1885,Z5199,Z1885,Z1885⟩,⟨(R u113 Z2549 113),Z6690,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R u94 Z1139 94),Z4843,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2046,Z5357,Z2046,Z2046⟩,⟨(R Z2781 u120 120),(R Z7065 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨(R u60 (R u28 Z1431 28) 60),Z4961,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2217 43),(R (R Z5534 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3111 45),(R Z7383 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4384 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5076 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),Z5716,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4480,Z811,Z811⟩,⟨Z1769,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1769,Z1769⟩,⟨(R Z2456 u64 64),Z5761,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z178,Z3656,Z178,Z178⟩,⟨Z1028,Z4749,Z1028,Z1028⟩,⟨Z1960,(R (R Z5234 u23 23) u87 87),Z1960,Z1960⟩,⟨(R u113 Z2616 113),Z6824,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3878,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1253 u120 120),Z4874,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2066 56),Z5397,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2844 56),Z7278,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z512,(R Z4166 u78 78),Z512,Z512⟩,⟨Z1503,Z5002,Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R (R Z5565 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7432,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4546,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5140 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2499 49),Z5821,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1089 u87 87),Z4774,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1986,Z5268,Z1986,Z1986⟩,⟨Z2681,(R Z6921 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),Z4004,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1341 90),(R Z4912 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2098 u120 120),Z5444,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 Z2947 60),(R Z7316 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u28 Z568 28),Z4270,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1573,Z5023,Z1573,Z1573⟩,⟨(R Z2294 u124 124),Z5658,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u128 Z3239 128),Z7639,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z958 u23 23),Z4616,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1863,(R Z5170 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2519 113),(R Z6242 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3760,Z255,Z255⟩,⟨(R Z1119 u30 30),(R (R Z4815 u23 23) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2018,(R (R Z5328 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2731,Z6980,Z2731,Z2731⟩⟩,⟨⟨Z394,(R (R Z4068 u23 23) u87 87),Z394,Z394⟩,⟨Z1403,Z4937,Z1403,Z1403⟩,⟨Z2179,Z5498,Z2179,Z2179⟩,⟨(R u107 Z3037 107),(R Z7340 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4328,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1608,(R Z5058 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2323 109),Z5686,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7819,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3611,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z998 28),Z4704,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1889,Z5207,Z1889,Z1889⟩,⟨(R u113 Z2553 113),Z6742,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3849,Z296,Z296⟩,⟨(R u56 Z1214 56),Z4849,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2050,Z5371,Z2050,Z2050⟩,⟨Z2785,Z7158,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z449 65),Z4114,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,(R (R Z4969 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R (R Z5540 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3121 45),(R Z7389 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z724,(R (R Z4397 u23 23) u87 87),Z724,Z724⟩,⟨(R u94 Z1665 94),(R Z5080 u78 78),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2356 109),Z5724,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,Z4496,Z821,Z821⟩,⟨Z1776,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1776,Z1776⟩,⟨(R (R Z2460 u16 16) u64 64),Z5767,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z184,Z3672,Z184,Z184⟩,⟨(R Z1037 u92 92),(R Z4753 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1966,Z5250,Z1966,Z1966⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6863,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z351 u87 87),Z3882,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1276 u26 26),Z4881,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2071,Z5417,Z2071,Z2071⟩,⟨(R u56 Z2853 56),(R Z7295 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4184 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R u90 Z1546 90) 94),Z5006,(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u43 Z2247 43),(R (R Z5571 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u94 Z3193 94),Z7484,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u26 26),Z4556,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1833,(R Z5147 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2507 113),Z5852,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3715,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1094 u87 87),Z4783,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1990,Z5275,Z1990,Z1990⟩,⟨(R u49 Z2694 49),(R Z6929 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z381,Z4012,Z381,Z381⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z4919 u78 78),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5448,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2960 60),(R Z7324 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z593,Z4290,Z593,Z593⟩,⟨Z1579,Z5034,Z1579,Z1579⟩,⟨(R u45 Z2306 45),Z5664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3246 128),Z7673,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,Z4629,Z971,Z971⟩,⟨Z1873,(R Z5177 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2525 49),(R Z6273 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3764,Z263,Z263⟩,⟨Z1127,(R (R Z4821 u23 23) u87 87),Z1127,Z1127⟩,⟨Z2028,(R (R Z5334 u23 23) u87 87),Z2028,Z2028⟩,⟨(R u56 Z2749 56),Z7023,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z398,Z4078,Z398,Z398⟩,⟨(R Z1409 u92 92),Z4942,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2204,(R (R Z5524 u23 23) u87 87),Z2204,Z2204⟩,⟨(R u107 Z3045 107),(R Z7370 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4348,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,(R Z5063 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2327 109),Z5696,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3322,Z7834,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R u28 Z1004 28),(R Z4733 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1913,Z5214,Z1913,Z1913⟩,⟨(R u113 Z2557 113),(R Z6766 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1218,Z4853,Z1218,Z1218⟩,⟨Z2054,Z5375,Z2054,Z2054⟩,⟨(R u56 Z2790 56),(R Z7175 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z466,(R Z4124 u78 78),Z466,Z466⟩,⟨Z1484,(R (R Z4973 u23 23) u87 87),Z1484,Z1484⟩,⟨(R u107 Z2227 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3139 109),(R Z7395 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4404 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1678,(R Z5086 u78 78),Z1678,Z1678⟩,⟨(R u109 Z2361 109),Z5731,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z826 u78 78),Z4513,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1781,(R Z5130 u78 78),Z1781,Z1781⟩,⟨(R u128 Z2480 128),Z5778,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z188,Z3680,Z188,Z188⟩,⟨Z1042,(R Z4758 u78 78),Z1042,Z1042⟩,⟨Z1970,Z5257,Z1970,Z1970⟩,⟨(R u60 Z2648 60),Z6872,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z356,Z3886,Z356,Z356⟩,⟨(R u90 Z1283 90),Z4896,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2080,(R (R Z5422 u23 23) u87 87),Z2080,Z2080⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7301 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4206,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 (R u90 Z1552 90) 94),Z5012,(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R u43 Z2251 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u94 Z3204 94),Z7573,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u26 26),Z4572,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1849,(R Z5151 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2511 113),Z6005,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3721,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,(R (R Z4799 u23 23) u87 87),Z1099,Z1099⟩,⟨Z1994,Z5284,Z1994,Z1994⟩,⟨(R u113 Z2712 113),Z6938,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,⟨(R u28 Z1361 28),Z4926,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5457,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2991 90),(R Z7328 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z609,Z4295,Z609,Z609⟩,⟨Z1588,Z5041,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z5671,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3300 128),Z7680,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,Z4648,Z986,Z986⟩,⟨Z1879,(R (R Z5194 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u49 Z2529 49),Z6470,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3826,Z276,Z276⟩,⟨(R u94 Z1135 94),Z4839,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2038,Z5352,Z2038,Z2038⟩,⟨Z2770,(R Z7054 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z402,Z4084,Z402,Z402⟩,⟨(R u28 Z1419 28),(R (R Z4952 u23 23) u87 87),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2212 43),(R (R Z5530 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R Z7377 u16 16),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4376 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1622 u87 87),(R Z5067 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2332 45),Z5709,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3327⟩⟩,⟨⟨⟨Z163,Z3632,Z163,Z163⟩,⟨Z1008,Z4739,Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z5224 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),(R Z6774 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3866,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1222 u23 23),Z4859,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2058,Z5382,Z2058,Z2058⟩,⟨Z2830,(R Z7185 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z484 u26 26),(R Z4142 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1493 94),Z4991,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2232 107),(R (R Z5550 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3147 109),Z7412,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z772,(R (R Z4420 u23 23) u87 87),Z772,Z772⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5091 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5741,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z808,Z4477,Z808,Z808⟩,⟨Z1755,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5756,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z175,Z3652,Z175,Z175⟩,⟨Z1022,Z4744,Z1022,Z1022⟩,⟨Z1953,(R (R Z5229 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨(R (R Z1249 u87 87) u120 120),Z4867,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2063 56),Z5389,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2838 u87 87) u120 120),Z7215,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4156 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 Z1499 94),Z4997,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2240 107),(R (R Z5560 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3179 u64 64),Z7426,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4532,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),(R Z5137 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2493 49),Z5802,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z193,Z3688,Z193,Z193⟩,⟨(R Z1068 u23 23),(R (R Z4770 u23 23) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1982,Z5263,Z1982,Z1982⟩,⟨(R Z2677 u120 120),(R Z6918 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z369,Z4001,Z369,Z369⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z4909 u78 78),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2090,(R (R Z5429 u23 23) u87 87),Z2090,Z2090⟩,⟨(R u113 Z2937 113),(R Z7307 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4232,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u94 (R u90 Z1563 90) 94),Z5020,(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,⟨(R u107 Z2273 107),Z5655,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3236 u64 64),Z7628,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z927 90),Z4592,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1859,(R Z5163 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z6086,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,Z4811,Z1108,Z1108⟩,⟨Z2012,Z5312,Z2012,Z2012⟩,⟨(R u113 Z2720 113),Z6976,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,(R (R Z4065 u23 23) u87 87),Z391,Z391⟩,⟨Z1398,Z4932,Z1398,Z1398⟩,⟨Z2176,Z5487,Z2176,Z2176⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7337 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z616 u92 92),Z4321,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1601,Z5050,Z1601,Z1601⟩,⟨(R u109 Z2316 109),Z5681,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7808,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,Z4688,Z992,Z992⟩,⟨Z1886,Z5200,Z1886,Z1886⟩,⟨(R u113 Z2550 113),(R Z6715 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,⟨(R u94 Z1141 94),Z4844,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2047,Z5362,Z2047,Z2047⟩,⟨(R Z2782 u120 120),(R Z7066 u16 16),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4092,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z4965,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u43 Z2218 43),(R (R Z5535 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3113 45),(R Z7384 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4388 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 Z1653 94),(R Z5077 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 Z2337 45),Z5718,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4484,Z812,Z812⟩,⟨Z1770,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z5762,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z181,Z3658,Z181,Z181⟩,⟨Z1031,Z4750,Z1031,Z1031⟩,⟨Z1962,Z5247,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z6833,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z348,Z3879,Z348,Z348⟩,⟨Z1254,Z4875,Z1254,Z1254⟩,⟨Z2067,Z5403,Z2067,Z2067⟩,⟨(R u56 Z2846 56),Z7280,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4168 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1506,Z5003,Z1506,Z1506⟩,⟨(R u43 Z2244 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3183 u30 30),Z7440,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5141 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2502 49),Z5830,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1090 u87 87),Z4776,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1987,Z5269,Z1987,Z1987⟩,⟨(R u49 Z2686 49),(R Z6925 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4006,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1342 90),(R Z4913 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2099 u120 120),Z5445,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 Z2949 60),(R Z7318 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u28 Z573 28),Z4276,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1575,Z5027,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z5661,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3241 128),Z7661,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z959 u23 23),Z4618,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1866,(R Z5171 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2521 113),(R Z6244 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3761,Z256,Z256⟩,⟨(R Z1121 u30 30),(R (R Z4816 u23 23) u87 87),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2020,(R (R Z5329 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2734,Z7012,Z2734,Z2734⟩⟩,⟨⟨Z395,Z4073,Z395,Z395⟩,⟨Z1404,(R (R Z4938 u23 23) u87 87),Z1404,Z1404⟩,⟨Z2201,(R (R Z5521 u23 23) u87 87),Z2201,Z2201⟩,⟨(R u107 Z3041 107),(R Z7341 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z628 45),Z4332,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1610,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z5687,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,Z7821,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,Z4708,Z999,Z999⟩,⟨Z1890,(R (R Z5208 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2554 113),Z6758,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1215,Z4850,Z1215,Z1215⟩,⟨Z2051,Z5372,Z2051,Z2051⟩,⟨(R Z2786 u120 120),Z7161,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,⟨Z1477,(R (R Z4970 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u43 Z2224 43),(R (R Z5541 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3127,(R Z7390 u16 16),Z3127,Z3127⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4399 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z5081 u78 78),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 Z2357 109),Z5726,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z822,Z4508,Z822,Z822⟩,⟨Z1778,(R Z5127 u78 78),Z1778,Z1778⟩,⟨(R u128 Z2475 128),Z5768,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z185,Z3674,Z185,Z185⟩,⟨(R Z1039 u92 92),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,Z5251,Z1967,Z1967⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6869,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z352 u87 87),Z3883,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1278 u26 26),Z4882,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2076,(R (R Z5419 u23 23) u87 87),Z2076,Z2076⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7296 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4186 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 Z1547 94),Z5007,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5572 u23 23) u87 87),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u128 (R u94 Z3197 94) 128),Z7507,(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u26 26),Z4558,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1837,(R Z5148 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z5855,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z4785 u23 23) u87 87),Z1095,Z1095⟩,⟨Z1991,Z5276,Z1991,Z1991⟩,⟨(R u49 Z2699 49),(R Z6930 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z382,Z4016,Z382,Z382⟩,⟨(R u90 Z1353 90),(R Z4920 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5449,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2971 u26 26),(R Z7325 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z596,Z4292,Z596,Z596⟩,⟨Z1582,Z5035,Z1582,Z1582⟩,⟨(R u45 Z2307 45),Z5665,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3263,Z7674,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z87,Z3557,Z87,Z87⟩,⟨(R Z983 u87 87),Z4631,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1875,(R Z5181 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2526 49),(R Z6274 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3769,Z265,Z265⟩,⟨(R u94 Z1129 94),(R (R Z4824 u23 23) u87 87),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2029,(R (R Z5335 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u56 Z2750 56),Z7027,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z399,Z4080,Z399,Z399⟩,⟨(R Z1410 u92 92),Z4943,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2205,(R (R Z5525 u23 23) u87 87),Z2205,Z2205⟩,⟨(R Z3047 u124 124),(R Z7372 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4350,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1619 u87 87),(R Z5064 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2328 109),Z5697,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3324,Z7835,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨Z1005,Z4734,Z1005,Z1005⟩,⟨(R u109 Z1918 109),Z5217,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),(R Z6767 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨(R u56 Z1219 56),Z4854,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2055 56),Z5376,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2793 56),(R Z7176 u16 16),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z472,(R Z4128 u78 78),Z472,Z472⟩,⟨(R Z1489 u30 30),(R (R Z4974 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z5545 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3141 109),Z7399,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z750,(R (R Z4414 u23 23) u87 87),Z750,Z750⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5087 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2363 109),Z5732,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),Z4514,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,(R Z5131 u78 78),Z1782,Z1782⟩,⟨(R u128 Z2481 128),Z5791,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z189,Z3682,Z189,Z189⟩,⟨(R Z1063 u23 23),(R Z4759 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1975,Z5258,Z1975,Z1975⟩,⟨Z2664,(R Z6885 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z357,Z3934,Z357,Z357⟩,⟨(R u90 Z1284 90),Z4903,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2082,(R (R Z5423 u23 23) u87 87),Z2082,Z2082⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7302 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4208,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u94 Z1554 94),Z5013,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z5580 u23 23) u87 87),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3211,Z7574,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z920 90),Z4582,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1850,(R Z5155 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z6006,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3733,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,Z4801,Z1101,Z1101⟩,⟨Z1995,Z5290,Z1995,Z1995⟩,⟨(R u113 Z2713 113),Z6942,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z387,Z4048,Z387,Z387⟩,⟨(R u28 Z1362 28),Z4927,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5459,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2992 90),(R Z7330 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4313 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1591,Z5042,Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z5673,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3306 128),Z7683,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u87 87),Z4656,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1882,Z5196,Z1882,Z1882⟩,⟨(R u49 Z2530 49),Z6478,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3827,Z277,Z277⟩,⟨(R u94 Z1136 94),Z4840,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2041,Z5353,Z2041,Z2041⟩,⟨Z2777,(R Z7055 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,⟨(R u60 (R u28 Z1420 28) 60),Z4954,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u43 Z2213 43),(R (R Z5531 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7378 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z676,(R (R Z4378 u23 23) u87 87),Z676,Z676⟩,⟨(R Z1623 u87 87),(R Z5071 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2333 45),Z5710,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩⟩,⟨⟨⟨Z164,Z3633,Z164,Z164⟩,⟨(R u28 Z1009 28),Z4740,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1931 109),(R (R Z5225 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),(R Z6775 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3868,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1238,Z4860,Z1238,Z1238⟩,⟨(R u56 Z2059 56),Z5383,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2834 u120 120),(R Z7186 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4144 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 Z1494 94),Z4992,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2234 107),(R (R Z5553 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3150 109),Z7415,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z773,Z4470,Z773,Z773⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5094 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5752,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z809,Z4478,Z809,Z809⟩,⟨Z1756,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5759,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z176,Z3653,Z176,Z176⟩,⟨Z1025,Z4745,Z1025,Z1025⟩,⟨Z1955,(R (R Z5230 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z6812,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨(R (R Z1251 u87 87) u120 120),Z4869,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2064,Z5391,Z2064,Z2064⟩,⟨(R u56 Z2841 56),Z7223,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4158 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u94 Z1500 94),Z5000,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2241 107),(R (R Z5561 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7429,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4534,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5138 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),Z5806,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3696,Z194,Z194⟩,⟨Z1076,Z4772,Z1076,Z1076⟩,⟨Z1984,Z5266,Z1984,Z1984⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6919 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4002,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z4910 u78 78),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2093,(R (R Z5430 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2942,(R Z7308 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),Z4252,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5021,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u107 Z2275 107),Z5656,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3237,Z7637,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,Z4600,Z932,Z932⟩,⟨Z1861,(R Z5164 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2517 113),(R Z6234 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3758,Z247,Z247⟩,⟨Z1111,Z4812,Z1111,Z1111⟩,⟨Z2015,(R (R Z5313 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2725 113),Z6977,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,(R (R Z4066 u23 23) u87 87),Z392,Z392⟩,⟨Z1400,Z4935,Z1400,Z1400⟩,⟨Z2177,Z5488,Z2177,Z2177⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7338 u16 16),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R Z617 u92 92),Z4324,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1604,Z5056,Z1604,Z1604⟩,⟨(R u109 Z2317 109),Z5682,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7813,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3606,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z994 28),Z4690,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1887,Z5202,Z1887,Z1887⟩,⟨(R u113 Z2551 113),Z6725,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3847,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1144,Z4847,Z1144,Z1144⟩,⟨Z2048,Z5363,Z2048,Z2048⟩,⟨(R Z2783 u120 120),Z7112,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z4967 u23 23) u87 87),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u43 Z2221 43),(R (R Z5536 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3115 45),(R Z7386 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4392 u23 23) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5078 u78 78),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u45 Z2338 45),Z5720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,Z4486,Z813,Z813⟩,⟨Z1774,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z5763,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z182,Z3665,Z182,Z182⟩,⟨Z1034,(R Z4751 u78 78),Z1034,Z1034⟩,⟨Z1964,Z5248,Z1964,Z1964⟩,⟨Z2628,Z6857,Z2628,Z2628⟩⟩,⟨⟨(R Z349 u87 87),Z3880,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1267,Z4877,Z1267,Z1267⟩,⟨(R u56 Z2068 56),Z5406,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2847 56),(R Z7293 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4172 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1507,Z5004,Z1507,Z1507⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5567 u23 23) u87 87),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7464,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4550,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5142 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2505 49),Z5837,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1091 u87 87),Z4779,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1988,Z5270,Z1988,Z1988⟩,⟨(R u49 Z2687 49),(R Z6927 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4008,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z4914 u78 78),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R Z2100 u120 120),Z5446,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 Z2957 60),(R Z7320 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u28 Z579 28),Z4278,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1576,Z5028,Z1576,Z1576⟩,⟨(R u45 Z2300 45),Z5662,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3242 128),Z7662,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,Z4620,Z960,Z960⟩,⟨Z1867,(R Z5172 u78 78),Z1867,Z1867⟩,⟨Z2522,(R Z6261 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨(R u94 Z1123 94),(R (R Z4817 u23 23) u87 87),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2021,(R (R Z5330 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u56 Z2736 56),Z7016,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z396,Z4075,Z396,Z396⟩,⟨(R Z1407 u92 92),Z4940,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2202,(R (R Z5522 u23 23) u87 87),Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R Z7348 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4340,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1611,(R Z5061 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2325 109),Z5691,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z7823,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1000 28),Z4730,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u45 Z1892 45),Z5211,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2555 113),(R Z6764 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 Z1216 56),Z4851,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2052 56),Z5373,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2787,Z7165,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,⟨Z1480,(R (R Z4971 u23 23) u87 87),Z1480,Z1480⟩,⟨(R u43 Z2225 43),(R (R Z5542 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3134 109),(R Z7392 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4400 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z5082 u78 78),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 Z2358 109),Z5727,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z823,Z4510,Z823,Z823⟩,⟨Z1779,(R Z5128 u78 78),Z1779,Z1779⟩,⟨(R u128 Z2477 128),Z5773,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z186,Z3675,Z186,Z186⟩,⟨(R Z1040 u92 92),(R Z4756 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1968,Z5252,Z1968,Z1968⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6870,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R Z1279 u26 26),Z4887,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2077,(R (R Z5420 u23 23) u87 87),Z2077,Z2077⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7299 u16 16),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4188 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1549 94),Z5010,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u43 Z2249 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u94 Z3199 94) 128),Z7567,(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z4560,Z906,Z906⟩,⟨Z1838,(R Z5149 u78 78),Z1838,Z1838⟩,⟨(R u113 Z2509 113),Z5856,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3718,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z4789,Z1096,Z1096⟩,⟨Z1992,Z5278,Z1992,Z1992⟩,⟨(R u49 Z2700 49),Z6933,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z383,Z4020,Z383,Z383⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z4923 u23 23) u87 87),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5455,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u90 Z2979 90),(R Z7326 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z602,Z4293,Z602,Z602⟩,⟨Z1584,Z5036,Z1584,Z1584⟩,⟨(R u45 Z2309 45),Z5666,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3293 128),Z7676,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),Z4642,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1876,(R Z5182 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2527 49),(R Z6278 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3773,Z267,Z267⟩,⟨(R u94 Z1132 94),(R (R Z4825 u23 23) u87 87),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2032,(R (R Z5338 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2754,Z7032,Z2754,Z2754⟩⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,⟨(R Z1411 u92 92),Z4946,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2206,(R (R Z5526 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u60 (R u28 Z3056 28) 60),(R Z7373 u16 16),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4352,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1620 u87 87),(R Z5065 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2330 45),Z5707,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,Z7838,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z160,Z3619,Z160,Z160⟩,⟨(R u28 Z1006 28),Z4736,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1924 109),Z5221,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z6771 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z315,Z3862,Z315,Z315⟩,⟨(R u56 Z1220 56),Z4857,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2056,Z5377,Z2056,Z2056⟩,⟨(R u56 Z2795 56),(R Z7183 u16 16),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z477,(R Z4132 u78 78),Z477,Z477⟩,⟨(R Z1490 u30 30),(R (R Z4977 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2229 107),(R (R Z5546 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),Z7406,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z752,(R (R Z4416 u23 23) u87 87),Z752,Z752⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2381 u78 78),Z5733,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),Z4516,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1784,(R Z5132 u78 78),Z1784,Z1784⟩,⟨Z2483,Z5794,Z2483,Z2483⟩⟩,⟨⟨Z190,Z3683,Z190,Z190⟩,⟨(R Z1064 u23 23),(R Z4761 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1976,Z5259,Z1976,Z1976⟩,⟨Z2670,(R Z6901 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z359,Z3976,Z359,Z359⟩,⟨(R u90 Z1286 90),(R Z4904 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2084,(R (R Z5424 u23 23) u87 87),Z2084,Z2084⟩,⟨(R u49 Z2902 49),(R Z7303 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4214,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 (R u90 Z1556 90) 94),Z5014,(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,⟨(R u107 Z2269 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3232 u64 64),Z7576,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z923 90),Z4584,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1853,(R Z5156 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2513 113),Z6007,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,Z4802,Z1102,Z1102⟩,⟨Z1996,Z5296,Z1996,Z1996⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z388,(R Z4052 u78 78),Z388,Z388⟩,⟨(R u28 Z1365 28),Z4928,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5463,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2993 u124 124),(R Z7332 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z613,(R (R Z4314 u23 23) u87 87),Z613,Z613⟩,⟨(R Z1594 u23 23),Z5045,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2313 109),Z5674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7718,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4674,Z989,Z989⟩,⟨Z1883,Z5197,Z1883,Z1883⟩,⟨(R u49 Z2531 49),Z6674,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3828,Z283,Z283⟩,⟨Z1137,Z4841,Z1137,Z1137⟩,⟨Z2043,Z5354,Z2043,Z2043⟩,⟨Z2779,(R Z7056 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z404,Z4086,Z404,Z404⟩,⟨(R u60 (R u28 Z1422 28) 60),Z4955,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2214 43),(R (R Z5532 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z7379 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4380 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1625,(R Z5072 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z5711,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3337⟩⟩,⟨⟨⟨Z165,Z3637,Z165,Z165⟩,⟨Z1016,Z4741,Z1016,Z1016⟩,⟨Z1939,(R (R Z5226 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R Z6777 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3869,Z328,Z328⟩,⟨Z1239,Z4861,Z1239,Z1239⟩,⟨Z2060,Z5384,Z2060,Z2060⟩,⟨(R (R Z2835 u87 87) u120 120),Z7189,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4148 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u94 Z1496 94),Z4993,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2237 107),(R (R Z5554 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3151 109),Z7419,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z774,Z4472,Z774,Z774⟩,⟨Z1731,(R Z5096 u78 78),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5753,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32962 ok32962)
